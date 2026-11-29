import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79146__k12_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 64
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def posOK (T : Nat) (p : Nat) : Bool := Nat.blt p 64 && T.testBit p
def sepStep (u : Bool) (p acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif w.testBit p then w else Nat.xor full w)
  else bif w.testBit p then Nat.land acc w else acc
def sepMask (u : Bool) (T : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat) : Nat :=
  let m0 := sepStep u p (Nat.xor full T) z
  let m1 := bif ka then sepStep u p m0 a else m0
  let m2 := bif kb then sepStep u p m1 b else m1
  rest.foldl (sepStep u p) m2
def sepAuto (u : Bool) (T : Nat) (posRows : List Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : Bool :=
  posRows.any fun p => !(Nat.beq (sepMask u T rest a b z ka kb p) 0)
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {u p acc w n : Nat} {ub : Bool} (hn : n < 64)
    (h : (sepStep ub p acc w).testBit n = true) : acc.testBit n = true ∧ same ub (p, n) w = true := by
  unfold sepStep at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw, Bool.cond_false] at h
      exact ⟨h, by simp [same, hw]⟩
    · rw [hw, Bool.cond_true, tb_land, Bool.and_eq_true] at h
      exact ⟨h.1, by simp [same, h.2]⟩
  · simp only [Bool.cond_true, tb_land, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases hw : w.testBit p
    · rw [hw, Bool.cond_false, tb_xor, full_testBit, decide_eq_true hn, Bool.true_xor, Bool.not_eq_true'] at h
      simp [same, hw, h.2]
    · rw [hw, Bool.cond_true] at h
      simp [same, hw, h.2]
theorem sepStep_le {ub : Bool} {p acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub p acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases w.testBit p
    · exact ha
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem foldl_sepStep_lt {ub : Bool} {p : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    l.foldl (sepStep ub p) acc < 2 ^ 64 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih => exact ih _ (sepStep_le ha)
theorem foldl_sepStep_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
    (h : (l.foldl (sepStep ub p) acc).testBit n = true) :
    acc.testBit n = true ∧ l.all (same ub (p, n)) = true := by
  induction l generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons w l ih =>
    obtain ⟨h1, h2⟩ := ih _ h
    obtain ⟨ha, hw⟩ := sepStep_bit (p:=p) (u:=0) hn h1
    exact ⟨ha, by simp [hw, h2]⟩
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
    (hpos : posRows.all (posOK T) = true)
    (h : sepAuto u T posRows rest a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨p, hp, hne⟩ := List.any_eq_true.mp h
  have hp' := List.all_eq_true.mp hpos p hp
  simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp'
  have hnz : sepMask u T rest a b (nb o a b) ka kb p ≠ 0 := by
    intro hz; rw [hz, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  have hex : ∃ n, (sepMask u T rest a b (nb o a b) ka kb p).testBit n = true := by
    by_contra hnone
    apply hnz
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.zero_testBit]
    cases hb : (sepMask u T rest a b (nb o a b) ka kb p).testBit n
    · rfl
    · exact False.elim (hnone ⟨n, hb⟩)
  obtain ⟨n, hn_bit⟩ := hex
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb p < 2 ^ 64 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u p (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 64 := sepStep_le h0
    let m1 := bif ka then sepStep u p m0 a else m0
    have h2 : m1 < 2 ^ 64 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u p m1 b else m1
    have h3 : m2 < 2 ^ 64 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact foldl_sepStep_lt rest m2 h3
  have hn64 : n < 64 := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hn_bit; exact Bool.noConfusion hn_bit
  unfold sepMask at hn_bit
  obtain ⟨hm2, hrest⟩ := foldl_sepStep_bit hn64 rest _ hn_bit
  have ⟨hm1, hb_ok⟩ : (bif ka then sepStep u p (sepStep u p (Nat.xor full T) (nb o a b)) a else sepStep u p (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!kb || same u (p, n) b) = true := by
    cases kb
    · exact ⟨hm2, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit (u:=0) hn64 hm2; exact ⟨h1, by simp [h2]⟩
  have ⟨hm0, ha_ok⟩ : (sepStep u p (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!ka || same u (p, n) a) = true := by
    cases ka
    · exact ⟨hm1, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit (u:=0) hn64 hm1; exact ⟨h1, by simp [h2]⟩
  obtain ⟨hxt, hz_ok⟩ := sepStep_bit (u:=0) hn64 hm0
  rw [tb_xor, full_testBit, decide_eq_true hn64, Bool.true_xor, Bool.not_eq_true'] at hxt
  have hsepOK : sepOK T (p, n) = true := by simp [sepOK, Nat.blt_eq, hp'.1, hn64, hp'.2, hxt]
  have hsepEv : sepEval u rest a b (nb o a b) ka kb (p, n) = true := by
    simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
  exact sep_sound hsepOK hsepEv

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

def hiM : Nat → Nat
  | 0 => 0x2222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f0
  | 3 => 0x0000ff000000ff00
  | _ => 0x00000000ffff0000
def loM : Nat → Nat
  | 0 => 0x4444444444444444
  | 1 => 0x3030303030303030
  | 2 => 0x0f000f000f000f00
  | 3 => 0x00ff000000ff0000
  | _ => 0x0000ffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff
  | _ => 0xffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigN : List Nat → Row → Row
  | [], r => r
  | i::l, r => sig i (sigN l r)
theorem rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a) = rename (fun r => g (f r)) a := by
  apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 5) = true) :
    (∀ v, W (permN l v) = rename (sigN l) (W v)) ∧ Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v => ?_, fun r => ⟨r, rfl⟩⟩
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    obtain ⟨ihW, ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hl.1⟩ r).2⟩
    refine ⟨fun v => ?_, fun r => by obtain ⟨r1, hr1⟩ := hsi r; obtain ⟨r2, hr2⟩ := ihS r1; exact ⟨r2, by simp [sigN, hr2, hr1]⟩⟩
    change W (permN l (swapN i v)) = rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v), swap_ok i hl.1 v, rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true] at hT
  obtain ⟨hW, onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T, Nat.eq_of_beq_eq_true hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, hW]
  rw [this]
  exact r2

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, i => f i && span f m (i + 1)
theorem span_ok {f : Nat → Bool} : ∀ {m lo : Nat}, span f m lo = true → ∀ i, lo ≤ i → i < lo + m → f i = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, h, i, h1, h2 => by
    simp only [span, Bool.and_eq_true] at h
    by_cases he : i = lo
    · subst he; exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
theorem range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc

def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := zAt c.1
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2) c.2)

structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List Nat
  nKws : Nat
  kwAt : Nat → KwD
  nPerms : Nat
  permAt : Nat → List Nat

def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp

def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := i - 2000
    !u && Nat.blt j t.nKws && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) (t.kwAt j)
  else
    let code := i - 10000
    let pi := code % 64
    let nj := code / 64
    Nat.blt pi t.nPerms && Nat.blt nj nextN && beqL (sortN ((kidN rest a b z ka kb).map (permN (t.permAt pi)))) (nextAt nj)

def kidOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (hints : List Nat) (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k nextN nextAt t rest a b z kk.1 kk.2) ||
  sepAuto u T t.posRows rest a b z kk.1 kk.2

def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u T k nextN nextAt t p.2.2 hints p.1 p.2.1 z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e

def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List (List Nat)) : Bool :=
  asc s && !(mem1 T s) && allZip (pairOK u T k nextN nextAt t s) (pairs s) hs

abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts, CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T) = true ∧
  (∀ i < t.nKws, kwOK T (t.kwAt i) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2

def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n, Impossible u (W T) k ((stAt j).map W).toFinset

theorem cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat × List (Nat × Nat × Nat)}
    (hZ : ∀ i < nZ, SliceN u R T (zAt i))
    (hC : span (fun i => Nat.blt (cAt i).1 nZ) nC 0 = true) :
    ∀ i < nC, CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [Nat.blt_eq] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1

theorem stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs = true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ s ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with (hk | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ s := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 2000
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 10000
        · rw [h2,cond_false] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
          rw [←kid_fin]
          apply perm_sound (t.permAt ((i - 10000) % 64)) (ht.p _ hpi)
          have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 10000) % 64)))).map W).toFinset = ((nextAt ((i - 10000) / 64)).map W).toFinset := by
            rw [←beqL_ok he]
            ext v
            simp only [List.mem_toFinset,List.mem_map,mem_sortN]
          rw [this]
          exact hn _ hnj
        · rw [h2,cond_true] at hi
          simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hi
          obtain ⟨⟨⟨hu, hlt_kw⟩, hlen⟩, hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
            apply List.dedup_eq_self.mp
            apply (List.dedup_sublist _).eq_of_length
            have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
              rw [kid_fin,List.toFinset_card_of_nodup nk]
            rw [List.card_toFinset] at c1
            rw [c1,List.length_map]
            have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
              intro z l
              induction l with
              | nil => rfl
              | cons x xs ih =>
                unfold ins
                cases Nat.ble z x
                · rw [cond_false,List.length_cons,ih,List.length_cons]
                · rfl
            unfold kidN kidW
            cases ja <;> cases jb <;> simp [kept,il]
          subst hu
          exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · exact sepAuto_sound b.lt ht.s hk
  have rp : (((s.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (s.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((s.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List (List Nat)}
    (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j, 0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j) = true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj => stStepF hB ht hI (h j (Nat.zero_le j) hj)

theorem lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E = true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN) = true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h


def sw0 : Nat := 0xaaaaaaaaaaaaaaaa
def sw1 : Nat := 0xcccccccccccccccc
def sw2 : Nat := 0xf0f0f0f0f0f0f0f0
def sw3 : Nat := 0xff00ff00ff00ff00
def sw4 : Nat := 0x7700770077007700
def sw5 : Nat := 0xffff0000ffff0000
def sw6 : Nat := 0x8888888888888888
def sw7 : Nat := 0xfc00fc00fc00fc
def sw8 : Nat := 0xfcfcfcfcfcfcfcfc
def sw9 : Nat := 0xcc00cc00cc00cc
def sw10 : Nat := 0xfff0fff0fff0fff0
def sw11 : Nat := 0xff88ff88ff88ff88
def sw12 : Nat := 0x44cc44cc44cc44cc
def sw13 : Nat := 0xc8c8c8c8c8c8c8c8
def sw14 : Nat := 0xee00ee00ee00ee
def sw15 : Nat := 0xc0c0c0c0c0c0c0c0
def sw16 : Nat := 0xff0cff0cff0cff0c
def sw17 : Nat := 0xc0ccc0ccc0ccc0cc
def sw18 : Nat := 0xeeeeeeeeeeeeeeee
def sw19 : Nat := 0xaa00aa00aa00aa
def sw20 : Nat := 0x4444444444444444
def sw21 : Nat := 0xfafafafafafafafa
def sw22 : Nat := 0xffccccccffcccccc
def sw23 : Nat := 0xffeeeeeeffeeeeee
def sw24 : Nat := 0xeeeeee00eeeeee
def sw25 : Nat := 0xbbaaaaaabbaaaaaa
def sw26 : Nat := 0x3300330033003300
def sw27 : Nat := 0xffaaaaaaffaaaaaa
def sw28 : Nat := 0xfeccccccfecccccc
def sw29 : Nat := 0xfa00fa00fa00fa00
def sw30 : Nat := 0x3322222233222222
def sw31 : Nat := 0xfac8c8c8fac8c8c8
def sw32 : Nat := 0xaf8c8c8caf8c8c8c
def sw33 : Nat := 0xf300f300f300f300
def sw34 : Nat := 0xffaa0000ffaa0000
def sw35 : Nat := 0xffeeccccffeecccc
def sw36 : Nat := 0x44cccc0044cccc
def sw37 : Nat := 0xf0c0e0c0f0c0e0c
def sw38 : Nat := 0xff00aa00ff00aa00
def sw39 : Nat := 0xfcfcfc00fcfcfc
def sw40 : Nat := 0xffffff00ffffff00
def sw41 : Nat := 0xf3f3f300f3f3f300
def sw42 : Nat := 0xff000000ff000000
def sw43 : Nat := 0xf0c0c0c0f0c0c0c
def sw44 : Nat := 0x3333330033333300
def sw45 : Nat := 0x33330000333300
def sw46 : Nat := 0xfaeaeaeafaeaeaea
def sw47 : Nat := 0xff333300ff333300
def sw48 : Nat := 0xcccccc00cccccc
def sw49 : Nat := 0xccffffccccffffcc
def sw50 : Nat := 0xee00ee00ee00ee00
def sw51 : Nat := 0x1100110011001100
def sw52 : Nat := 0xbbaabbaabbaabbaa
def sw53 : Nat := 0xff444444ff444444
def sw54 : Nat := 0xfafafa00fafafa
def sw55 : Nat := 0x3300000033000000
def sw56 : Nat := 0xcc00ff00cc00ff00
def sw57 : Nat := 0xfa000000fa000000
def sw58 : Nat := 0x500ff000500ff00
def sw59 : Nat := 0x3300ff003300ff00
def sw60 : Nat := 0x5050505050505050
def sw61 : Nat := 0xeecceecceecceecc
def sw62 : Nat := 0xc0c0c0c0c0c0c0c
def sw63 : Nat := 0xfefcfefcfefcfefc
def sw64 : Nat := 0xe0c0e0c0e0c0e0c
def sw65 : Nat := 0xffffaa00ffffaa00
def sw66 : Nat := 0x5500ff005500ff00
def sw67 : Nat := 0x5454fcfc5454fcfc
def sw68 : Nat := 0xae0cae0cae0cae0c
def sw69 : Nat := 0xfca8fca8fca8fca8
def sw70 : Nat := 0xffaa0000ffaa
def sw71 : Nat := 0xffaaffaaffaaffaa
def sw72 : Nat := 0xf3a2f3a2f3a2f3a2
def sw73 : Nat := 0xccaaccaaccaaccaa
def sw74 : Nat := 0xeeaaeeaaeeaaeeaa
def sw75 : Nat := 0xffffaaaaffffaaaa
def sw76 : Nat := 0x3322ffaa3322ffaa
def sw77 : Nat := 0xcc88ffaacc88ffaa
def sw78 : Nat := 0xf000ff00f000ff00
def sw79 : Nat := 0xf0a0ffaaf0a0ffaa
def sw80 : Nat := 0xffcceeccffcceecc
def sw81 : Nat := 0xfff0faf0fff0faf0
def sw82 : Nat := 0xfc54fc54fc54fc54
def sw83 : Nat := 0xaaaa0000aaaa
def sw84 : Nat := 0xfcfc0000fcfc0000
def sw85 : Nat := 0xc0caeae0c0caeae
def sw86 : Nat := 0xddccccccddcccccc
def sw87 : Nat := 0xfeaafeaafeaafeaa
def sw88 : Nat := 0xfc00fc00fc00fc00
def sw89 : Nat := 0xfcfcfc00fcfcfc00
def sw90 : Nat := 0xfc00fcfcfc00fcfc
def sw91 : Nat := 0xfbaafbaafbaafbaa
def sw92 : Nat := 0xff000000ff00
def sw93 : Nat := 0xf3f30000f3f30000
def sw94 : Nat := 0xff0c0c0cff0c0c0c
def sw95 : Nat := 0xc0cff0c0c0cff0c
def sw96 : Nat := 0xbbaaffaabbaaffaa
def sw97 : Nat := 0xffccffccffccffcc
def sw98 : Nat := 0xffffccccffffcccc
def sw99 : Nat := 0xff00cc00ff00cc00
def sw100 : Nat := 0xccffcc00ccffcc
def sw101 : Nat := 0xeeaaffaaeeaaffaa
def sw102 : Nat := 0x3333000033330000
def sw103 : Nat := 0x33ff330033ff3300
def sw104 : Nat := 0xfaaaffaafaaaffaa
def sw105 : Nat := 0x5544444455444444
def sw106 : Nat := 0xf0c0c0c0f0c0c0c0
def sw107 : Nat := 0xfff0f0f0fff0f0f0
def sw108 : Nat := 0xffff0000ffff00
def sw109 : Nat := 0xf8f8f8f8f8f8f8f8
def sw110 : Nat := 0xffff8888ffff8888
def sw111 : Nat := 0xf2f2f2f2f2f2f2f2
def sw112 : Nat := 0x2222222222222222
def sw113 : Nat := 0xbb00bb00bb00bb00
def sw114 : Nat := 0xcc00cc00cc00cc00
def sw115 : Nat := 0x4444cccc4444cccc
def sw116 : Nat := 0xfaf0faf0faf0faf0
def sw117 : Nat := 0xaa00aa00aa00aa00
def sw118 : Nat := 0x3322332233223322
def sw119 : Nat := 0xf000f000f000f00
def sw120 : Nat := 0xcccceeeecccceeee
def sw121 : Nat := 0xf0f0fafaf0f0fafa
def sw122 : Nat := 0x5500000055000000
def sw123 : Nat := 0x5500550055005500
def sw124 : Nat := 0xcccc0000cccc0000
def sw125 : Nat := 0x5555000055550000
def sw126 : Nat := 0x5454545454545454
def sw127 : Nat := 0xaeaeaeaeaeaeaeae
def sw128 : Nat := 0xf0c0f0c0f0c0f0c
def sw129 : Nat := 0xffff00ccffff00cc
def sw130 : Nat := 0xff003300ff003300
def sw131 : Nat := 0xffff3300ffff3300
def sw132 : Nat := 0xccff0000ccff0000
def sw133 : Nat := 0xff00f000ff00f000
def sw134 : Nat := 0xafaaafaaafaaafaa
def sw135 : Nat := 0xccccffccccccffcc
def sw136 : Nat := 0xa0a0a0a0a0a0a0a
def sw137 : Nat := 0xcccc0000cccc
def sw138 : Nat := 0x2aaa2aaa2aaa2aaa
def sw139 : Nat := 0xa0a0a0a0a0a0a0a0
def sw140 : Nat := 0x8080808080808080
def sw141 : Nat := 0xaaa0aaa0aaa0aaa
def sw142 : Nat := 0xfe00fe00fe00fe
def sw143 : Nat := 0xfefefefefefefefe
def sw144 : Nat := 0xeaeaeaeac0c0c0c0
def sw145 : Nat := 0xffffffff00000000
def sw146 : Nat := 0xeaeaeaea00000000
def sw147 : Nat := 0x2828282828282828
def sw148 : Nat := 0x3c3c3c3c3c3c3c3c
def sw149 : Nat := 0x8282828282828282
def sw150 : Nat := 0xc0c0c0ccccccccc
def sw151 : Nat := 0xe0e0e0eeeeeeeee
def sw152 : Nat := 0xdcdcdcdc50505050
def sw153 : Nat := 0x44444444cccccccc
def sw154 : Nat := 0xaaaaaaaa00000000
def sw155 : Nat := 0x54545454fcfcfcfc
def sw156 : Nat := 0xaeaeaeae0c0c0c0c
def sw157 : Nat := 0x5555555500000000
def sw158 : Nat := 0xeaeaeaeaeaeaeaea
def sw159 : Nat := 0x2a2a2a2a2a2a2a2a
def sw160 : Nat := 0x3f003f003f003f00
def sw161 : Nat := 0x4c4c4c4c4c4c4c4c
def sw162 : Nat := 0xeeeeeeee00000000
def sw163 : Nat := 0xcccccccc00000000
def sw164 : Nat := 0xf0f0f0f00000000
def sw165 : Nat := 0xc4c4c4c4c4c4c4c4
def sw166 : Nat := 0x8c8c8c8c8c8c8c8c
def sw167 : Nat := 0xf0f0f0f000000000
def sw168 : Nat := 0x88888888cccccccc
def sw169 : Nat := 0xc0c0c0c0cccccccc
def sw170 : Nat := 0xeaeaeaeaaaaaaaaa
def sw171 : Nat := 0xffffc0c0ffff0000
def sw172 : Nat := 0xeeeeeeeeaaaaaaaa
def sw173 : Nat := 0xffffeaeaffff0000
def sw174 : Nat := 0xfefeaaaafefeaaaa
def sw175 : Nat := 0xfefefefeaaaaaaaa
def sw176 : Nat := 0xffeaeaeaffc0c0c0
def sw177 : Nat := 0xffffffffffff0000
def sw178 : Nat := 0xffaaaaaaff000000
def sw179 : Nat := 0xffc0c0c0ffc0c0c0
def sw180 : Nat := 0xfcfcfcfcfcfc0000
def sw181 : Nat := 0xa8a8a8a8a8a8a8a8
def sw182 : Nat := 0xfcfcfcfc00000000
def sw183 : Nat := 0xfcfca8a8fcfca8a8
def sw184 : Nat := 0xeeeeeeeecccccccc
def sw185 : Nat := 0xfafafafaf0f0f0f0
def sw186 : Nat := 0xffffaaaaffff0000
def sw187 : Nat := 0xffffffffaaaaaaaa
def sw188 : Nat := 0xffc0ffc0ffc0ffc0
def sw189 : Nat := 0xc0c0c0c000000000
def sw190 : Nat := 0xe8e8e8e8c0c0c0c0
def sw191 : Nat := 0xcccccccccccc0000
def sw192 : Nat := 0xeaeaeaea80808080
def sw193 : Nat := 0xfca8a8a8fca8a8a8
def sw194 : Nat := 0xff808080ff808080
def sw195 : Nat := 0xcccc8080cccc8080
def sw196 : Nat := 0xecececececececec
def sw197 : Nat := 0xe8e8e8e8e8e8e8e8
def sw198 : Nat := 0xfafafafa00000000
def sw199 : Nat := 0xcccc8888cccc8888
def sw200 : Nat := 0xececa8a8ececa8a8
def sw201 : Nat := 0xccccc0c0ccccc0c0
def sw202 : Nat := 0xecece0e0ecece0e0
def sw203 : Nat := 0xccccccccc0c0c0c0
def sw204 : Nat := 0xecececece0e0e0e0
def sw205 : Nat := 0xecececececec0000
def sw206 : Nat := 0xececa0a0cccc0000
def sw207 : Nat := 0xececececececa0a0
def sw208 : Nat := 0xc8c8c8c8c0c0c0c0
def sw209 : Nat := 0xeaeaeaeac8c8c8c8
def sw210 : Nat := 0xfcfcfcfcf0f0f0f0
def sw211 : Nat := 0xeeeeeeeec0c0c0c0
def sw212 : Nat := 0xfcfcccccfcfccccc
def sw213 : Nat := 0xfcfcf0f0fcfcf0f0
def sw214 : Nat := 0xeeeeeeeecccc0000
def sw215 : Nat := 0xffffeeeeffff0000
def sw216 : Nat := 0xfcfcfcfccccccccc
def sw217 : Nat := 0xfefefefecccccccc
def sw218 : Nat := 0xeeeeeeeee0e0e0e0
def sw219 : Nat := 0xffc8c8c8ffc8c8c8
def sw220 : Nat := 0xaaaaaaaa88888888
def sw221 : Nat := 0xfefeeeeef0f00000
def sw222 : Nat := 0xff00ff00ff000000
def sw223 : Nat := 0xccccc8c8cccc0000
def sw224 : Nat := 0xff00ee00ff000000
def sw225 : Nat := 0xffeeeeeeff000000
def sw226 : Nat := 0xeee0e0e0eee0e0e0
def sw227 : Nat := 0xeeeeeeeeee000000
def sw228 : Nat := 0xeee0eee0e0e0e0e0
def sw229 : Nat := 0xffffffffc0c0c0c0
def sw230 : Nat := 0xeecceecce0c0e0c0
def sw231 : Nat := 0xeac0eac0eac0eac0
def sw232 : Nat := 0xeac0eac0aa00aa00
def sw233 : Nat := 0xeecceeccaa00aa00
def sw234 : Nat := 0xeecceecceac0eac0
def sw235 : Nat := 0xeaeac0c0eaeac0c0
def sw236 : Nat := 0xc0c08080c0c08080
def sw237 : Nat := 0xffc0eac0ffc0eac0
def sw238 : Nat := 0xfefefefefcfcfcfc
def sw239 : Nat := 0xfcccfcccfcccfccc
def sw240 : Nat := 0xa8a8a8a800000000
def sw241 : Nat := 0xc0c0c0c0c0c00000
def sw242 : Nat := 0xeeeeaaaacccc0000
def sw243 : Nat := 0xeeeeaaaaeeeeaaaa
def sw244 : Nat := 0xfafaaaaafafaaaaa
def sw245 : Nat := 0xfcfcccccf0f00000
def sw246 : Nat := 0xeeeeeeeeeeeeaaaa
def sw247 : Nat := 0xfcfcfcfca8a8a8a8
def sw248 : Nat := 0xcccccccc88888888
def sw249 : Nat := 0xffff8080ffff8080
def sw250 : Nat := 0xffffffff80808080
def sw251 : Nat := 0xaaaaaaaa80808080
def sw252 : Nat := 0xea00ea00ea00ea00
def sw253 : Nat := 0xeaaaeaaaeaaaeaaa
def sw254 : Nat := 0xeaeaaaaaeaeaaaaa
def sw255 : Nat := 0xffffffffc0c00000
def sw256 : Nat := 0xffffc0c0ffffc0c0
def sw257 : Nat := 0xaaaa8080aaaa8080
def sw258 : Nat := 0xfcfcc0c0fcfcc0c0
def sw259 : Nat := 0xea00ea00aa00aa00
def sw260 : Nat := 0xfcfcfcfcc0c0c0c0
def sw261 : Nat := 0xffffffffff000000
def sw262 : Nat := 0xffaaffaaaaaaaaaa
def sw263 : Nat := 0xffc0ffc0c0c0c0c0
def sw264 : Nat := 0xaaaaaaaaaaaa0000
def sw265 : Nat := 0xffc0ffc0ffc0c0c0
def sw266 : Nat := 0xffa8a8a8ffa8a8a8
def sw267 : Nat := 0xfaaafaaafaaafaaa
def sw268 : Nat := 0xeeaaeeaae0a0e0a0
def sw269 : Nat := 0xeeeeeaea00000000
def sw270 : Nat := 0xffffa0a0ffffa0a0
def sw271 : Nat := 0xffffffffa0a0a0a0
def sw272 : Nat := 0xfffff0f0fffff0f0
def sw273 : Nat := 0xfffffffff0f0f0f0
def sw274 : Nat := 0xf0f08080f0f08080
def sw275 : Nat := 0xf8f8f8f8f0f0f0f0
def sw276 : Nat := 0x8888888800000000
def sw277 : Nat := 0xf0f00000f0f00000
def sw278 : Nat := 0xe0e0e0e0e0e0e0e0
def sw279 : Nat := 0xf0f0a0a0f0f0a0a0
def sw280 : Nat := 0xfcf0fcf0fcf0fcf0
def sw281 : Nat := 0xf0f0c0c0f0f0c0c0
def sw282 : Nat := 0xf0f0f0f0c0c0c0c0
def sw283 : Nat := 0xf888f888f888f888
def sw284 : Nat := 0xeca0eca0eca0eca0
def sw285 : Nat := 0xf8f88888f8f88888
def sw286 : Nat := 0xececa0a0ececa0a0
def sw287 : Nat := 0xececececa0a0a0a0
def sw288 : Nat := 0xff888888ff888888
def sw289 : Nat := 0xff88ff8888888888
def sw290 : Nat := 0xf0f0f0f0f0f00000
def sw291 : Nat := 0xaaaa0000aaaa0000
def sw292 : Nat := 0xf000f000f000f000
def sw293 : Nat := 0xc8c8c8c800000000
def sw294 : Nat := 0xfafa0000fafa0000
def sw295 : Nat := 0xff00ff0000000000
def sw296 : Nat := 0xfefefefe00000000
def sw297 : Nat := 0xeeee0000eeee0000
def sw298 : Nat := 0xfefefefef0f0f0f0
def sw299 : Nat := 0xeeeee0e0eeeee0e0
def sw300 : Nat := 0xfefefefefafafafa
def sw301 : Nat := 0xfff0fff0f0f0f0f0
def sw302 : Nat := 0xeeeeeeeeeeee0000
def sw303 : Nat := 0xc8c0c8c0c8c0c8c0
def sw304 : Nat := 0xc8c8c0c0c8c8c0c0
def sw305 : Nat := 0xfafaf0f0fafaf0f0
def sw306 : Nat := 0xeeeeccccaaaa0000
def sw307 : Nat := 0xfcfcf8f8fcfcf8f8
def sw308 : Nat := 0xeeaaeeaacc00cc00
def sw309 : Nat := 0xc0c0c0c080808080
def sw310 : Nat := 0xf0f0f0f0a0a0a0a0
def sw311 : Nat := 0xfcfcfcfcf8f8f8f8
def sw312 : Nat := 0xffffffffcccccccc
def sw313 : Nat := 0xc000c000c000c000
def sw314 : Nat := 0xc0c00000c0c00000
def sw315 : Nat := 0xffff000000000000
def sw316 : Nat := 0xaaaa8888aaaa8888
def sw317 : Nat := 0xc888c888c888c888
def sw318 : Nat := 0xfcccfcccf000f000
def sw319 : Nat := 0xc8c88888c8c88888
def sw320 : Nat := 0xeeeeeaeaeeeeeaea
def sw321 : Nat := 0xc8c8c8c888888888
def sw322 : Nat := 0xffccccccff000000
def sw323 : Nat := 0xeeeeeeeeeaeaeaea
def sw324 : Nat := 0xcc888888cc888888
def sw325 : Nat := 0xccc0c0c0ccc0c0c0
def sw326 : Nat := 0xcc88cc8888888888
def sw327 : Nat := 0xccc0ccc0c0c0c0c0
def sw328 : Nat := 0xfcfcfcfcfcfcf0f0
def sw329 : Nat := 0xffffffff88888888
def sw330 : Nat := 0xeeeecccceeeecccc
def sw331 : Nat := 0xffccffcccccccccc

def s10_T : Nat := 0xe8e8e8e8e8e8e8e8
def s10_R : List Nat := [0, 1, 2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 0, SliceN true s10_R s10_T (s10_zAt i) := by omega
def s10_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s10_permAt (_ : Nat) : List Nat := []
def s10_t : FTabs := ⟨0, s10_cutAt, [3,5,6], 0, s10_kwAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st2 (_ : Nat) : List Nat := []
theorem s10_I2 : LevelNF true s10_T 2 0 s10_st2 := by intro j hj; omega
noncomputable def s10_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2]
  | _ => []
noncomputable def s10_h3 : Nat → List (List Nat)
  | 0 => [[],[],[]]
  | _ => []
noncomputable def s10_chk3 (j : Nat) : Bool := stOKF true s10_T s10_t 2 0 s10_st2 (s10_st3 j) (s10_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s10_C3 : ∀ j, 0 ≤ j → j < 1 → s10_chk3 j = true := span_ok (by decide +kernel : span s10_chk3 1 0 = true)
theorem s10_I3 : LevelNF true s10_T 3 1 s10_st3 := levelStepF s10_B s10_W s10_I2 s10_C3
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchF s10_B s10_I3 (by omega) (by decide +kernel)

def s9_T : Nat := 0xe8a8e8a8e8a8e8a8
def s9_R : List Nat := [0, 1, 2, 3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_S0 : SliceN true s9_R s9_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s9_B s10_B s10_L (by decide +kernel)
def s9_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s9_Y : ∀ i < 1, SliceN true s9_R s9_T (s9_zAt i) := by
  intro i hi; interval_cases i
  · exact s9_S0
def s9_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s9_cutAt (i : Nat) : CutV := mkCutF true s9_zAt (s9_cAt i)
def s9_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s9_permAt (_ : Nat) : List Nat := []
def s9_t : FTabs := ⟨1, s9_cutAt, [3,5,11,13,14], 0, s9_kwAt, 0, s9_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_W : FTabsP true s9_R s9_T s9_t :=
  ⟨cutsGoodF s9_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s9_T (s9_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s9_T (s9_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s9_st3 (_ : Nat) : List Nat := []
theorem s9_I3 : LevelNF true s9_T 3 0 s9_st3 := by intro j hj; omega
noncomputable def s9_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s9_h4 : Nat → List (List Nat)
  | 0 => [[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s9_chk4 (j : Nat) : Bool := stOKF true s9_T s9_t 3 0 s9_st3 (s9_st4 j) (s9_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s9_C4 : ∀ j, 0 ≤ j → j < 1 → s9_chk4 j = true := span_ok (by decide +kernel : span s9_chk4 1 0 = true)
theorem s9_I4 : LevelNF true s9_T 4 1 s9_st4 := levelStepF s9_B s9_W s9_I3 s9_C4
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchF s9_B s9_I4 (by omega) (by decide +kernel)

def s11_T : Nat := 0xa880a880a880a880
def s11_R : List Nat := [0, 1, 2, 3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_S0 : SliceN true s11_R s11_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s11_B s10_B s10_L (by decide +kernel)
def s11_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s11_Y : ∀ i < 1, SliceN true s11_R s11_T (s11_zAt i) := by
  intro i hi; interval_cases i
  · exact s11_S0
def s11_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s11_cutAt (i : Nat) : CutV := mkCutF true s11_zAt (s11_cAt i)
def s11_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s11_permAt (_ : Nat) : List Nat := []
def s11_t : FTabs := ⟨1, s11_cutAt, [7,11,13], 0, s11_kwAt, 0, s11_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_W : FTabsP true s11_R s11_T s11_t :=
  ⟨cutsGoodF s11_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s11_T (s11_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s11_T (s11_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s11_st3 (_ : Nat) : List Nat := []
theorem s11_I3 : LevelNF true s11_T 3 0 s11_st3 := by intro j hj; omega
noncomputable def s11_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s11_h4 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[],[],[]]
  | _ => []
noncomputable def s11_chk4 (j : Nat) : Bool := stOKF true s11_T s11_t 3 0 s11_st3 (s11_st4 j) (s11_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s11_C4 : ∀ j, 0 ≤ j → j < 1 → s11_chk4 j = true := span_ok (by decide +kernel : span s11_chk4 1 0 = true)
theorem s11_I4 : LevelNF true s11_T 4 1 s11_st4 := levelStepF s11_B s11_W s11_I3 s11_C4
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchF s11_B s11_I4 (by omega) (by decide +kernel)

def s12_T : Nat := 0xe888e888e888e888
def s12_R : List Nat := [0, 1, 2, 3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s12_B s10_B s10_L (by decide +kernel)
def s12_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s12_Y : ∀ i < 1, SliceN true s12_R s12_T (s12_zAt i) := by
  intro i hi; interval_cases i
  · exact s12_S0
def s12_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s12_permAt (_ : Nat) : List Nat := []
def s12_t : FTabs := ⟨1, s12_cutAt, [3,7,11,13,14], 0, s12_kwAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st3 (_ : Nat) : List Nat := []
theorem s12_I3 : LevelNF true s12_T 3 0 s12_st3 := by intro j hj; omega
noncomputable def s12_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s12_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[0]]
  | _ => []
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C4 : ∀ j, 0 ≤ j → j < 1 → s12_chk4 j = true := span_ok (by decide +kernel : span s12_chk4 1 0 = true)
theorem s12_I4 : LevelNF true s12_T 4 1 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchF s12_B s12_I4 (by omega) (by decide +kernel)

def s2_T : Nat := 0xeac8eac8eac8eac8
def s2_R : List Nat := [0, 1, 2, 3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 0, SliceN true s2_R s2_T (s2_zAt i) := by omega
def s2_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s2_permAt (_ : Nat) : List Nat := []
def s2_t : FTabs := ⟨0, s2_cutAt, [3,6,9], 0, s2_kwAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st2 (_ : Nat) : List Nat := []
theorem s2_I2 : LevelNF true s2_T 2 0 s2_st2 := by intro j hj; omega
noncomputable def s2_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s2_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s2_chk3 (j : Nat) : Bool := stOKF true s2_T s2_t 2 0 s2_st2 (s2_st3 j) (s2_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s2_C3 : ∀ j, 0 ≤ j → j < 1 → s2_chk3 j = true := span_ok (by decide +kernel : span s2_chk3 1 0 = true)
theorem s2_I3 : LevelNF true s2_T 3 1 s2_st3 := levelStepF s2_B s2_W s2_I2 s2_C3
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchF s2_B s2_I3 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe888e080e888e080
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xff00ff00ff00ff00,5,[2, 0, 1, 4]) := mkSlice (w:=8) s1_B s9_B s9_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (0xffff0000ffff,5,[2, 0, 1, 3]) := mkSlice (w:=0) s1_B s11_B s11_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s1_B s12_B s12_L (by decide +kernel)
theorem s1_S3 : SliceN true s1_R s1_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) s1_B s2_B s2_L (by decide +kernel)
theorem s1_S4 : SliceN true s1_R s1_T (0xcccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) s1_B s2_B s2_L (by decide +kernel)
theorem s1_S5 : SliceN true s1_R s1_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s1_B s10_B s10_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,5,[2,0,1,4])
  | 1 => (0xffff0000ffff,5,[2,0,1,3])
  | 2 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 3 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4])
  | 4 => (0xcccccccccccccccc,4,[0,2,3,4])
  | 5 => (0xf0f00000f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 6, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
  · exact s1_S3
  · exact s1_S4
  · exact s1_S5
def s1_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | _ => (0,[])
def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s1_t : FTabs := ⟨6, s1_cutAt, [7,13,14,19,27,29,30], 0, s1_kwAt, 1, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s1_st3 (_ : Nat) : List Nat := []
theorem s1_I3 : LevelNF true s1_T 3 0 s1_st3 := by intro j hj; omega
noncomputable def s1_st4 : Nat → List Nat
  | 0 => [sw4,sw0,sw1,sw2,sw5]
  | _ => []
noncomputable def s1_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s1_chk4 (j : Nat) : Bool := stOKF true s1_T s1_t 3 0 s1_st3 (s1_st4 j) (s1_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C4 : ∀ j, 0 ≤ j → j < 1 → s1_chk4 j = true := span_ok (by decide +kernel : span s1_chk4 1 0 = true)
theorem s1_I4 : LevelNF true s1_T 4 1 s1_st4 := levelStepF s1_B s1_W s1_I3 s1_C4
noncomputable def s1_st5 : Nat → List Nat
  | 0 => [sw6,sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s1_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[0,10000],[1,2],[3],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 1 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5 : ∀ j, 0 ≤ j → j < 1 → s1_chk5 j = true := span_ok (by decide +kernel : span s1_chk5 1 0 = true)
theorem s1_I5 : LevelNF true s1_T 5 1 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
noncomputable def s1_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s1_h6 : Nat → List (List Nat)
  | 0 => [[10000,3,4],[5],[0],[1,2],[5],[0],[1,2],[0,5],[1,2],[0]]
  | _ => []
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 1 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C6 : ∀ j, 0 ≤ j → j < 1 → s1_chk6 j = true := span_ok (by decide +kernel : span s1_chk6 1 0 = true)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

def s18_T : Nat := 0xfeeafeeafeeafeea
def s18_R : List Nat := [0, 1, 2, 3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_S0 : SliceN true s18_R s18_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s18_B s10_B s10_L (by decide +kernel)
def s18_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 1, SliceN true s18_R s18_T (s18_zAt i) := by
  intro i hi; interval_cases i
  · exact s18_S0
def s18_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s18_permAt (_ : Nat) : List Nat := []
def s18_t : FTabs := ⟨1, s18_cutAt, [1,3,5,6,9,10,12], 0, s18_kwAt, 0, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s18_st3 (_ : Nat) : List Nat := []
theorem s18_I3 : LevelNF true s18_T 3 0 s18_st3 := by intro j hj; omega
noncomputable def s18_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s18_h4 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[],[],[]]
  | _ => []
noncomputable def s18_chk4 (j : Nat) : Bool := stOKF true s18_T s18_t 3 0 s18_st3 (s18_st4 j) (s18_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C4 : ∀ j, 0 ≤ j → j < 1 → s18_chk4 j = true := span_ok (by decide +kernel : span s18_chk4 1 0 = true)
theorem s18_I4 : LevelNF true s18_T 4 1 s18_st4 := levelStepF s18_B s18_W s18_I3 s18_C4
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchF s18_B s18_I4 (by omega) (by decide +kernel)

def s13_T : Nat := 0xfeeafcc8feeafcc8
def s13_R : List Nat := [0, 1, 2, 3, 4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0x555500005555,4,[1, 2, 3]) := mkSlice (w:=0) s13_B s10_B s10_L (by decide +kernel)
theorem s13_S1 : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) s13_B s2_B s2_L (by decide +kernel)
theorem s13_S2 : SliceN true s13_R s13_T (0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s13_B s2_B s2_L (by decide +kernel)
theorem s13_S3 : SliceN true s13_R s13_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s13_B s18_B s18_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0x555500005555,4,[1,2,3])
  | 1 => (0xf0f0f0f0f0f0f0f,4,[0,1,3,4])
  | 2 => (0xff00ff00ff00ff,4,[0,1,2,4])
  | 3 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 4, SliceN true s13_R s13_T (s13_zAt i) := by
  intro i hi; interval_cases i
  · exact s13_S0
  · exact s13_S1
  · exact s13_S2
  · exact s13_S3
def s13_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | _ => (0,[])
def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
def s13_t : FTabs := ⟨4, s13_cutAt, [3,6,7,10,11,12,13,17,21,22,25,26], 0, s13_kwAt, 2, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s13_st3 (_ : Nat) : List Nat := []
theorem s13_I3 : LevelNF true s13_T 3 0 s13_st3 := by intro j hj; omega
noncomputable def s13_st4 : Nat → List Nat
  | 0 => [sw7,sw0,sw1,sw2,sw5]
  | _ => []
noncomputable def s13_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s13_chk4 (j : Nat) : Bool := stOKF true s13_T s13_t 3 0 s13_st3 (s13_st4 j) (s13_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C4 : ∀ j, 0 ≤ j → j < 1 → s13_chk4 j = true := span_ok (by decide +kernel : span s13_chk4 1 0 = true)
theorem s13_I4 : LevelNF true s13_T 4 1 s13_st4 := levelStepF s13_B s13_W s13_I3 s13_C4
noncomputable def s13_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw8,sw3,sw5]
  | 1 => [sw9,sw0,sw1,sw2,sw3,sw5]
  | 2 => [sw0,sw1,sw2,sw3,sw10,sw5]
  | _ => []
noncomputable def s13_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[],[],[],[2,10000],[],[]]
  | 1 => [[],[],[],[],[3,0],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[1],[],[],[],[],[]]
  | _ => []
noncomputable def s13_chk5 (j : Nat) : Bool := stOKF true s13_T s13_t 4 1 s13_st4 (s13_st5 j) (s13_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C5 : ∀ j, 0 ≤ j → j < 3 → s13_chk5 j = true := span_ok (by decide +kernel : span s13_chk5 3 0 = true)
theorem s13_I5 : LevelNF true s13_T 5 3 s13_st5 := levelStepF s13_B s13_W s13_I4 s13_C5
noncomputable def s13_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s13_h6 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[1,10000,10065],[2,10001,10064],[0,3],[1,10128,2],[0],[0]]
  | _ => []
noncomputable def s13_chk6 (j : Nat) : Bool := stOKF true s13_T s13_t 5 3 s13_st5 (s13_st6 j) (s13_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C6 : ∀ j, 0 ≤ j → j < 1 → s13_chk6 j = true := span_ok (by decide +kernel : span s13_chk6 1 0 = true)
theorem s13_I6 : LevelNF true s13_T 6 1 s13_st6 := levelStepF s13_B s13_W s13_I5 s13_C6
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchF s13_B s13_I6 (by omega) (by decide +kernel)

def s19_T : Nat := 0xe8a8c800e8a8c800
def s19_R : List Nat := [0, 1, 2, 3, 4]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (0xff00ff00ff00ff00,5,[1, 0, 2, 4]) := mkSlice (w:=8) s19_B s9_B s9_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,5,[1,0,2,4])
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 1, SliceN true s19_R s19_T (s19_zAt i) := by
  intro i hi; interval_cases i
  · exact s19_S0
def s19_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_permAt (_ : Nat) : List Nat := []
def s19_t : FTabs := ⟨1, s19_cutAt, [11,14,19,21,29,30], 0, s19_kwAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st4 (_ : Nat) : List Nat := []
theorem s19_I4 : LevelNF true s19_T 4 0 s19_st4 := by intro j hj; omega
noncomputable def s19_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s19_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[0],[],[0],[],[],[],[]]
  | _ => []
noncomputable def s19_chk5 (j : Nat) : Bool := stOKF true s19_T s19_t 4 0 s19_st4 (s19_st5 j) (s19_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C5 : ∀ j, 0 ≤ j → j < 1 → s19_chk5 j = true := span_ok (by decide +kernel : span s19_chk5 1 0 = true)
theorem s19_I5 : LevelNF true s19_T 5 1 s19_st5 := levelStepF s19_B s19_W s19_I4 s19_C5
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchF s19_B s19_I5 (by omega) (by decide +kernel)

def s23_T : Nat := 0xeaa8eaa8eaa8eaa8
def s23_R : List Nat := [0, 1, 2, 3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 0, SliceN true s23_R s23_T (s23_zAt i) := by omega
def s23_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s23_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
def s23_t : FTabs := ⟨0, s23_cutAt, [3,5,7,9,11,13,14], 0, s23_kwAt, 6, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s23_st2 (_ : Nat) : List Nat := []
theorem s23_I2 : LevelNF true s23_T 2 0 s23_st2 := by intro j hj; omega
noncomputable def s23_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw11]
  | 1 => [sw12,sw0,sw2,sw3]
  | 2 => [sw0,sw13,sw2,sw3]
  | 3 => [sw14,sw0,sw1,sw2]
  | 4 => [sw0,sw15,sw8,sw3]
  | 5 => [sw0,sw1,sw2,sw16]
  | 6 => [sw0,sw17,sw2,sw3]
  | _ => []
noncomputable def s23_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s23_chk3 (j : Nat) : Bool := stOKF true s23_T s23_t 2 0 s23_st2 (s23_st3 j) (s23_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C3 : ∀ j, 0 ≤ j → j < 7 → s23_chk3 j = true := span_ok (by decide +kernel : span s23_chk3 7 0 = true)
theorem s23_I3 : LevelNF true s23_T 3 7 s23_st3 := levelStepF s23_B s23_W s23_I2 s23_C3
noncomputable def s23_st4 : Nat → List Nat
  | 0 => [sw6,sw0,sw1,sw2,sw3]
  | 1 => [sw0,sw1,sw18,sw2,sw3]
  | 2 => [sw19,sw0,sw1,sw2,sw3]
  | 3 => [sw20,sw0,sw1,sw2,sw3]
  | 4 => [sw0,sw15,sw1,sw2,sw3]
  | 5 => [sw0,sw1,sw2,sw8,sw3]
  | 6 => [sw9,sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s23_h4 : Nat → List (List Nat)
  | 0 => [[],[],[10001,10068],[10000,10069],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[10130,10193],[10131,10192],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[10256],[],[]]
  | 5 => [[],[],[],[],[10256],[],[],[],[],[]]
  | 6 => [[],[],[10321,10388],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s23_chk4 (j : Nat) : Bool := stOKF true s23_T s23_t 3 7 s23_st3 (s23_st4 j) (s23_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C4 : ∀ j, 0 ≤ j → j < 7 → s23_chk4 j = true := span_ok (by decide +kernel : span s23_chk4 7 0 = true)
theorem s23_I4 : LevelNF true s23_T 4 7 s23_st4 := levelStepF s23_B s23_W s23_I3 s23_C4
noncomputable def s23_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s23_h5 : Nat → List (List Nat)
  | 0 => [[10000,10064,10132,10192],[10002,10066,10129,10194],[10003,10067,10128,10195],[10256,10320,10385,10388],[10257,10321,10384,10389],[10260,10324,10386,10387]]
  | _ => []
noncomputable def s23_chk5 (j : Nat) : Bool := stOKF true s23_T s23_t 4 7 s23_st4 (s23_st5 j) (s23_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C5 : ∀ j, 0 ≤ j → j < 1 → s23_chk5 j = true := span_ok (by decide +kernel : span s23_chk5 1 0 = true)
theorem s23_I5 : LevelNF true s23_T 5 1 s23_st5 := levelStepF s23_B s23_W s23_I4 s23_C5
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchF s23_B s23_I5 (by omega) (by decide +kernel)

def s22_T : Nat := 0xfeeaeac8feeaeac8
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s22_B s12_B s12_L (by decide +kernel)
theorem s22_S1 : SliceN true s22_R s22_T (0x3333333333333333,5,[0, 3, 4, 2]) := mkSlice (w:=0) s22_B s9_B s9_L (by decide +kernel)
theorem s22_S2 : SliceN true s22_R s22_T (0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s22_B s18_B s18_L (by decide +kernel)
theorem s22_S3 : SliceN true s22_R s22_T (0x5500550055005500,4,[1, 2, 4]) := mkSlice (w:=8) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S4 : SliceN true s22_R s22_T (0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s22_B s23_B s23_L (by decide +kernel)
theorem s22_S5 : SliceN true s22_R s22_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s22_B s18_B s18_L (by decide +kernel)
theorem s22_S6 : SliceN true s22_R s22_T (0x3030303030303030,4,[0, 3, 4]) := mkSlice (w:=4) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S7 : SliceN true s22_R s22_T (0x5555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S8 : SliceN true s22_R s22_T (0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s22_B s2_B s2_L (by decide +kernel)
theorem s22_S9 : SliceN true s22_R s22_T (0xffff0000ffff,4,[0, 1, 2, 3]) := mkSlice (w:=0) s22_B s2_B s2_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,5,[1,2,3,4])
  | 1 => (0x3333333333333333,5,[0,3,4,2])
  | 2 => (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 3 => (0x5500550055005500,4,[1,2,4])
  | 4 => (0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | 5 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 6 => (0x3030303030303030,4,[0,3,4])
  | 7 => (0x5555000055550000,4,[1,2,3])
  | 8 => (0xff00ff00ff00ff,4,[0,1,2,4])
  | 9 => (0xffff0000ffff,4,[0,1,2,3])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 10, SliceN true s22_R s22_T (s22_zAt i) := by
  intro i hi; interval_cases i
  · exact s22_S0
  · exact s22_S1
  · exact s22_S2
  · exact s22_S3
  · exact s22_S4
  · exact s22_S5
  · exact s22_S6
  · exact s22_S7
  · exact s22_S8
  · exact s22_S9
def s22_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (6,[])
  | 7 => (7,[])
  | 8 => (4,[(1,0,1)])
  | 9 => (8,[])
  | 10 => (9,[])
  | 11 => (4,[(3,0,1)])
  | 12 => (4,[(0,2,3)])
  | 13 => (4,[(0,1,2)])
  | 14 => (4,[(3,1,2)])
  | 15 => (4,[(0,0,2),(1,4,1)])
  | 16 => (4,[(0,0,2),(1,4,3)])
  | 17 => (4,[(0,0,3),(3,4,2)])
  | 18 => (4,[(0,0,2)])
  | 19 => (4,[(1,0,2)])
  | 20 => (4,[(1,0,2),(2,4,1)])
  | 21 => (4,[(1,0,3),(0,4,2)])
  | 22 => (4,[(1,0,2),(2,4,3)])
  | 23 => (4,[(2,0,3)])
  | 24 => (4,[(3,0,2)])
  | 25 => (4,[(1,1,3)])
  | 26 => (4,[(1,1,2)])
  | 27 => (4,[(3,1,3),(3,4,2)])
  | 28 => (4,[(2,2,3)])
  | 29 => (4,[(0,2,3),(1,2,3)])
  | 30 => (4,[(1,2,3)])
  | 31 => (4,[(2,2,3),(1,4,1)])
  | _ => (0,[])
def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s22_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | _ => []
def s22_t : FTabs := ⟨32, s22_cutAt, [3,6,7,9,11,13,14,15,17,19,21,22,25,26,28], 0, s22_kwAt, 2, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s22_st3 (_ : Nat) : List Nat := []
theorem s22_I3 : LevelNF true s22_T 3 0 s22_st3 := by intro j hj; omega
noncomputable def s22_st4 : Nat → List Nat
  | 0 => [sw18,sw21,sw3,sw22,sw5]
  | 1 => [sw1,sw21,sw3,sw23,sw5]
  | 2 => [sw24,sw1,sw21,sw3,sw5]
  | 3 => [sw25,sw1,sw21,sw3,sw5]
  | 4 => [sw26,sw1,sw21,sw27,sw5]
  | 5 => [sw0,sw21,sw28,sw3,sw5]
  | 6 => [sw1,sw29,sw21,sw27,sw5]
  | 7 => [sw30,sw1,sw21,sw3,sw5]
  | 8 => [sw0,sw1,sw31,sw3,sw5]
  | 9 => [sw0,sw32,sw1,sw3,sw5]
  | 10 => [sw0,sw1,sw2,sw33,sw34]
  | 11 => [sw26,sw0,sw2,sw34,sw35]
  | 12 => [sw36,sw26,sw0,sw2,sw34]
  | 13 => [sw37,sw0,sw1,sw38,sw5]
  | 14 => [sw39,sw0,sw1,sw2,sw40]
  | 15 => [sw0,sw1,sw2,sw41,sw42]
  | 16 => [sw43,sw0,sw1,sw42,sw40]
  | 17 => [sw44,sw0,sw2,sw42,sw22]
  | 18 => [sw45,sw0,sw1,sw2,sw42]
  | 19 => [sw1,sw46,sw3,sw22,sw5]
  | 20 => [sw0,sw1,sw2,sw42,sw47]
  | 21 => [sw48,sw44,sw0,sw2,sw42]
  | 22 => [sw0,sw1,sw49,sw2,sw42]
  | _ => []
noncomputable def s22_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[4],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[7],[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[],[7],[],[],[]]
  | 7 => [[],[],[],[],[],[],[],[],[],[]]
  | 8 => [[],[4],[],[],[],[],[],[],[],[]]
  | 9 => [[],[],[],[],[],[],[],[],[],[]]
  | 10 => [[],[],[],[],[],[],[],[],[],[]]
  | 11 => [[],[],[],[],[],[],[],[],[],[]]
  | 12 => [[],[],[],[],[],[],[],[],[],[]]
  | 13 => [[],[],[],[],[],[],[],[],[],[]]
  | 14 => [[],[],[],[],[],[],[],[],[],[]]
  | 15 => [[],[],[],[],[],[],[],[],[],[]]
  | 16 => [[],[],[],[],[],[],[],[],[],[]]
  | 17 => [[],[],[],[],[],[],[],[],[],[]]
  | 18 => [[],[],[],[],[],[],[],[],[],[]]
  | 19 => [[],[],[],[],[],[],[],[],[],[]]
  | 20 => [[],[],[],[],[],[],[],[],[],[]]
  | 21 => [[],[],[],[],[],[],[],[],[],[]]
  | 22 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s22_chk4 (j : Nat) : Bool := stOKF true s22_T s22_t 3 0 s22_st3 (s22_st4 j) (s22_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C4 : ∀ j, 0 ≤ j → j < 23 → s22_chk4 j = true := span_ok (by decide +kernel : span s22_chk4 23 0 = true)
theorem s22_I4 : LevelNF true s22_T 4 23 s22_st4 := levelStepF s22_B s22_W s22_I3 s22_C4
noncomputable def s22_st5_0 : Nat → List Nat
  | 0 => [sw1,sw50,sw18,sw21,sw3,sw5]
  | 1 => [sw51,sw1,sw18,sw21,sw3,sw5]
  | 2 => [sw1,sw18,sw21,sw42,sw3,sw5]
  | 3 => [sw52,sw1,sw18,sw2,sw3,sw5]
  | 4 => [sw1,sw18,sw2,sw3,sw27,sw5]
  | 5 => [sw0,sw18,sw2,sw3,sw22,sw5]
  | 6 => [sw0,sw1,sw2,sw3,sw23,sw5]
  | 7 => [sw24,sw0,sw1,sw2,sw3,sw5]
  | 8 => [sw0,sw1,sw2,sw3,sw53,sw5]
  | 9 => [sw20,sw0,sw2,sw3,sw22,sw5]
  | 10 => [sw1,sw2,sw21,sw3,sw27,sw5]
  | 11 => [sw54,sw0,sw1,sw2,sw3,sw5]
  | 12 => [sw55,sw0,sw1,sw21,sw3,sw5]
  | 13 => [sw0,sw56,sw1,sw21,sw3,sw5]
  | 14 => [sw26,sw0,sw1,sw21,sw42,sw5]
  | 15 => [sw0,sw1,sw57,sw21,sw3,sw5]
  | 16 => [sw58,sw0,sw1,sw21,sw3,sw5]
  | 17 => [sw0,sw1,sw29,sw21,sw42,sw5]
  | 18 => [sw1,sw21,sw42,sw3,sw27,sw5]
  | 19 => [sw1,sw21,sw3,sw27,sw5]
  | 20 => [sw0,sw1,sw21,sw3,sw22,sw5]
  | 21 => [sw54,sw0,sw1,sw21,sw3,sw5]
  | 22 => [sw59,sw60,sw0,sw1,sw3,sw5]
  | 23 => [sw55,sw60,sw0,sw1,sw3,sw5]
  | 24 => [sw60,sw0,sw56,sw1,sw3,sw5]
  | 25 => [sw26,sw60,sw0,sw1,sw42,sw5]
  | 26 => [sw60,sw0,sw1,sw3,sw22,sw5]
  | 27 => [sw0,sw61,sw2,sw8,sw3,sw5]
  | 28 => [sw62,sw0,sw61,sw2,sw3,sw5]
  | 29 => [sw0,sw61,sw2,sw63,sw3,sw5]
  | 30 => [sw64,sw0,sw61,sw2,sw3,sw5]
  | 31 => [sw0,sw1,sw2,sw8,sw3,sw65]
  | 32 => [sw62,sw0,sw1,sw2,sw3,sw65]
  | 33 => [sw66,sw0,sw1,sw2,sw8,sw5]
  | 34 => [sw62,sw66,sw0,sw1,sw2,sw5]
  | 35 => [sw67,sw0,sw1,sw2,sw3,sw5]
  | 36 => [sw0,sw68,sw1,sw2,sw3,sw5]
  | 37 => [sw0,sw1,sw2,sw69,sw3,sw5]
  | 38 => [sw0,sw1,sw2,sw8,sw38,sw5]
  | 39 => [sw70,sw0,sw1,sw2,sw8,sw3]
  | 40 => [sw0,sw1,sw2,sw33,sw71,sw5]
  | 41 => [sw0,sw1,sw2,sw72,sw3,sw5]
  | 42 => [sw62,sw0,sw1,sw2,sw38,sw5]
  | 43 => [sw70,sw62,sw0,sw1,sw2,sw3]
  | 44 => [sw26,sw0,sw73,sw1,sw2,sw5]
  | 45 => [sw26,sw0,sw1,sw2,sw34,sw5]
  | 46 => [sw26,sw0,sw1,sw2,sw34]
  | 47 => [sw1,sw74,sw2,sw3,sw5,sw75]
  | 48 => [sw59,sw0,sw1,sw2,sw71,sw5]
  | 49 => [sw76,sw0,sw1,sw2,sw3,sw5]
  | 50 => [sw0,sw56,sw1,sw2,sw71,sw5]
  | 51 => [sw0,sw77,sw1,sw2,sw3,sw5]
  | 52 => [sw0,sw1,sw78,sw2,sw71,sw5]
  | 53 => [sw0,sw1,sw79,sw2,sw3,sw5]
  | 54 => [sw0,sw1,sw2,sw3,sw80,sw5]
  | 55 => [sw0,sw1,sw2,sw38,sw80,sw5]
  | 56 => [sw36,sw0,sw1,sw2,sw3,sw34]
  | 57 => [sw0,sw1,sw2,sw38,sw81,sw5]
  | 58 => [sw0,sw1,sw2,sw82,sw3,sw5]
  | 59 => [sw83,sw0,sw1,sw2,sw84,sw3]
  | 60 => [sw85,sw0,sw1,sw2,sw3,sw5]
  | 61 => [sw0,sw1,sw86,sw2,sw3,sw5]
  | 62 => [sw0,sw1,sw2,sw87,sw3,sw5]
  | 63 => [sw0,sw1,sw2,sw88,sw5,sw40]
  | _ => []
noncomputable def s22_st5_1 : Nat → List Nat
  | 0 => [sw0,sw2,sw8,sw3,sw22,sw5]
  | 1 => [sw39,sw0,sw1,sw2,sw3,sw5]
  | 2 => [sw0,sw1,sw2,sw8,sw42,sw40]
  | 3 => [sw0,sw1,sw2,sw89,sw3,sw5]
  | 4 => [sw0,sw1,sw2,sw90,sw3,sw5]
  | 5 => [sw0,sw1,sw2,sw91,sw3,sw5]
  | 6 => [sw92,sw0,sw1,sw2,sw93,sw3]
  | 7 => [sw0,sw1,sw2,sw3,sw94,sw5]
  | 8 => [sw62,sw0,sw2,sw3,sw22,sw5]
  | 9 => [sw62,sw0,sw1,sw2,sw42,sw40]
  | 10 => [sw0,sw1,sw2,sw41,sw3,sw5]
  | 11 => [sw95,sw0,sw1,sw2,sw3,sw5]
  | 12 => [sw0,sw96,sw1,sw2,sw3,sw5]
  | 13 => [sw0,sw1,sw2,sw42,sw97,sw98]
  | 14 => [sw0,sw1,sw2,sw99,sw97,sw5]
  | 15 => [sw0,sw1,sw2,sw3,sw22,sw5]
  | 16 => [sw0,sw56,sw1,sw2,sw97,sw5]
  | 17 => [sw26,sw0,sw1,sw2,sw42,sw98]
  | 18 => [sw100,sw0,sw1,sw2,sw42,sw5]
  | 19 => [sw0,sw25,sw1,sw2,sw3,sw5]
  | 20 => [sw0,sw1,sw101,sw2,sw3,sw5]
  | 21 => [sw26,sw102,sw0,sw1,sw2,sw42]
  | 22 => [sw26,sw0,sw1,sw2,sw27,sw5]
  | 23 => [sw26,sw103,sw0,sw1,sw2,sw5]
  | 24 => [sw0,sw1,sw2,sw104,sw3,sw5]
  | 25 => [sw30,sw0,sw1,sw2,sw3,sw5]
  | 26 => [sw43,sw0,sw1,sw42,sw3,sw5]
  | 27 => [sw0,sw1,sw2,sw42,sw22,sw40]
  | 28 => [sw105,sw0,sw1,sw2,sw3,sw5]
  | 29 => [sw0,sw1,sw106,sw3,sw22,sw5]
  | 30 => [sw43,sw0,sw1,sw3,sw22,sw5]
  | 31 => [sw48,sw0,sw1,sw2,sw42,sw40]
  | 32 => [sw0,sw1,sw2,sw42,sw107,sw40]
  | 33 => [sw44,sw0,sw1,sw2,sw42]
  | 34 => [sw108,sw0,sw1,sw2,sw42]
  | _ => []
noncomputable def s22_st5 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s22_st5_0 (i % 64)
  | 1 => s22_st5_1 (i % 64)
  | _ => []
noncomputable def s22_h5_0 : Nat → List (List Nat)
  | 0 => [[0,3],[],[],[3],[],[],[],[],[],[],[3],[],[],[],[]]
  | 1 => [[3],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[10000,6],[3],[7],[],[10064,10128],[],[],[],[],[],[],[],[3]]
  | 3 => [[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[3],[],[7],[],[],[1],[],[],[],[],[],[3],[]]
  | 5 => [[],[10000],[],[],[],[],[9],[0],[10],[],[],[],[],[],[]]
  | 6 => [[],[10064],[],[],[],[],[],[],[],[],[4,2],[],[5],[],[3]]
  | 7 => [[],[],[],[],[],[],[10128],[],[],[],[],[],[],[],[]]
  | 8 => [[],[],[],[],[],[],[],[],[],[],[4,2],[],[],[],[]]
  | 9 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 10 => [[],[],[],[],[],[],[],[4],[],[],[4],[],[],[3],[]]
  | 11 => [[],[],[0],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 12 => [[10192,0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 13 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 14 => [[],[],[],[6],[7],[],[],[10256],[],[],[],[],[],[],[]]
  | 15 => [[],[4,0],[],[],[],[10320,6],[],[],[],[],[],[],[],[],[]]
  | 16 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 17 => [[],[],[],[10384],[],[],[],[],[],[],[2],[7],[2],[],[]]
  | 18 => [[],[],[],[],[],[],[],[],[],[7],[0],[3],[],[3],[]]
  | 19 => [[],[3,10256],[10064,10448],[7,10257],[10384,3],[4],[10385,7],[7],[3,7],[3]]
  | 20 => [[10000],[],[],[10064,0],[],[],[],[],[],[],[10512,2],[],[],[],[]]
  | 21 => [[0,4],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 22 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 23 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 24 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 25 => [[],[],[],[6],[7],[],[],[],[],[],[],[],[],[],[]]
  | 26 => [[],[],[],[4,10576],[],[],[],[],[],[],[],[],[],[],[]]
  | 27 => [[],[],[],[],[],[],[0],[],[],[],[],[],[9,3],[],[]]
  | 28 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 29 => [[],[],[],[],[],[],[],[],[],[],[],[],[9,3],[],[]]
  | 30 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 31 => [[],[],[],[],[],[],[],[],[],[],[],[],[9,3],[],[]]
  | 32 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 33 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 34 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 35 => [[],[0],[0],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 36 => [[],[],[],[],[],[0],[0],[],[],[],[],[],[],[],[]]
  | 37 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 38 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 39 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 40 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10640]]
  | 41 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 42 => [[],[],[],[],[5,10641],[],[],[],[],[],[],[],[],[],[]]
  | 43 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 44 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 45 => [[],[],[],[7],[7],[],[],[],[],[],[],[],[],[],[]]
  | 46 => [[3],[3],[],[7],[],[3],[],[],[10704,10768],[]]
  | 47 => [[],[],[],[],[],[],[],[],[1],[],[],[],[],[],[]]
  | 48 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10]]
  | 49 => [[],[],[],[],[3],[],[],[],[],[],[],[],[],[],[]]
  | 50 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10]]
  | 51 => [[],[],[],[],[],[],[],[],[3],[],[],[],[],[],[]]
  | 52 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10]]
  | 53 => [[],[],[],[],[],[],[],[],[],[],[],[3],[],[],[]]
  | 54 => [[],[],[],[],[],[],[9],[],[],[],[4,2],[],[5],[],[]]
  | 55 => [[],[],[],[],[],[],[9],[],[10705],[],[21,10832],[],[],[],[5,3]]
  | 56 => [[],[],[],[3,7],[],[],[],[],[],[],[10768],[],[],[],[]]
  | 57 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 58 => [[],[],[],[],[],[],[],[],[],[0],[],[],[],[],[]]
  | 59 => [[],[],[2],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 60 => [[],[],[0],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 61 => [[],[],[],[],[],[],[],[],[],[4,2],[],[],[],[],[]]
  | 62 => [[],[],[],[],[],[],[],[],[],[],[],[],[2],[10,5],[]]
  | 63 => [[],[],[],[],[],[],[],[],[],[],[],[],[9],[],[]]
  | _ => []
noncomputable def s22_h5_1 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[],[4],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10896]]
  | 2 => [[],[],[],[],[],[],[],[],[],[],[],[],[9,10896],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 7 => [[],[],[],[],[],[],[],[],[],[],[2],[],[],[],[]]
  | 8 => [[],[],[],[],[],[],[],[],[],[],[4],[],[],[],[]]
  | 9 => [[],[],[],[],[3,10960],[],[],[],[],[],[],[],[],[],[]]
  | 10 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10960]]
  | 11 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 12 => [[],[],[],[],[],[],[],[],[3],[],[],[],[],[],[]]
  | 13 => [[],[],[],[],[],[],[1],[],[],[],[],[],[],[],[3]]
  | 14 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 15 => [[],[],[],[],[],[],[],[],[],[],[4,2],[],[],[],[]]
  | 16 => [[],[],[],[],[],[],[],[],[],[],[],[],[27],[],[]]
  | 17 => [[],[],[],[1],[3],[],[],[],[],[],[],[],[],[],[]]
  | 18 => [[],[],[],[],[3],[],[],[],[],[],[],[],[],[],[]]
  | 19 => [[],[],[10192],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 20 => [[],[],[],[],[],[],[],[],[],[],[],[3],[],[],[]]
  | 21 => [[3],[],[],[],[1],[],[],[],[1],[],[],[],[],[],[]]
  | 22 => [[],[],[],[],[7],[],[10256],[],[],[],[],[],[],[],[3]]
  | 23 => [[],[],[3],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 24 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[3],[]]
  | 25 => [[],[],[],[],[],[],[10448],[],[],[],[],[],[],[],[]]
  | 26 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[11024]]
  | 27 => [[],[],[],[],[],[],[9],[],[11088],[],[29,11024],[],[],[],[3,11152]]
  | 28 => [[],[],[4,2],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 29 => [[],[11216],[],[],[],[],[],[],[],[],[2],[],[],[],[]]
  | 30 => [[],[],[],[4],[],[],[],[],[],[],[],[],[],[],[]]
  | 31 => [[],[],[],[],[3,11280],[],[],[],[],[],[],[11344],[],[],[]]
  | 32 => [[],[],[],[],[],[],[],[],[],[9],[],[],[],[],[]]
  | 33 => [[3],[3],[],[11280,11152],[],[3],[3],[],[11088,11344],[]]
  | 34 => [[3],[11408,11152],[],[3],[],[3],[],[],[],[]]
  | _ => []
noncomputable def s22_h5 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s22_h5_0 (i % 64)
  | 1 => s22_h5_1 (i % 64)
  | _ => []
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 23 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_0 : ∀ j, 0 ≤ j → j < 32 → s22_chk5 j = true := span_ok (by decide +kernel : span s22_chk5 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_1 : ∀ j, 32 ≤ j → j < 64 → s22_chk5 j = true := span_ok (by decide +kernel : span s22_chk5 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_2 : ∀ j, 64 ≤ j → j < 96 → s22_chk5 j = true := span_ok (by decide +kernel : span s22_chk5 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_3 : ∀ j, 96 ≤ j → j < 99 → s22_chk5 j = true := span_ok (by decide +kernel : span s22_chk5 3 96 = true)
private theorem s22_C5 : ∀ j, 0 ≤ j → j < 99 → s22_chk5 j = true := (range_split s22_C5_0 (range_split s22_C5_1 (range_split s22_C5_2 s22_C5_3)))
theorem s22_I5 : LevelNF true s22_T 5 99 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
noncomputable def s22_st6_0 : Nat → List Nat
  | 0 => [sw0,sw1,sw109,sw3,sw5]
  | 1 => [sw0,sw1,sw2,sw3,sw110]
  | 2 => [sw4,sw0,sw1,sw2,sw5]
  | 3 => [sw0,sw1,sw18,sw21,sw3,sw5]
  | 4 => [sw1,sw18,sw21,sw3,sw5]
  | 5 => [sw60,sw0,sw1,sw18,sw3,sw5]
  | 6 => [sw26,sw0,sw1,sw18,sw2,sw3,sw5]
  | 7 => [sw0,sw1,sw50,sw18,sw2,sw3,sw5]
  | 8 => [sw0,sw1,sw50,sw2,sw3,sw5]
  | 9 => [sw51,sw0,sw1,sw18,sw2,sw3,sw5]
  | 10 => [sw51,sw0,sw1,sw2,sw3,sw5]
  | 11 => [sw0,sw1,sw18,sw2,sw42,sw3,sw5]
  | 12 => [sw0,sw1,sw18,sw2,sw3,sw5]
  | 13 => [sw0,sw1,sw111,sw3,sw5]
  | 14 => [sw112,sw1,sw21,sw3,sw5]
  | 15 => [sw0,sw113,sw1,sw2,sw3,sw5]
  | 16 => [sw20,sw60,sw0,sw1,sw3,sw5]
  | 17 => [sw20,sw0,sw1,sw2,sw42,sw3,sw5]
  | 18 => [sw0,sw1,sw2,sw29,sw3,sw5]
  | 19 => [sw0,sw1,sw2,sw21,sw42,sw3,sw5]
  | 20 => [sw26,sw0,sw1,sw21,sw3,sw5]
  | 21 => [sw0,sw1,sw29,sw21,sw3,sw5]
  | 22 => [sw0,sw1,sw21,sw42,sw3,sw5]
  | 23 => [sw0,sw1,sw21,sw3,sw5]
  | 24 => [sw60,sw0,sw114,sw1,sw3,sw5]
  | 25 => [sw26,sw60,sw0,sw1,sw3,sw5]
  | 26 => [sw60,sw0,sw1,sw42,sw3,sw5]
  | 27 => [sw0,sw1,sw61,sw2,sw3,sw5]
  | 28 => [sw0,sw61,sw2,sw3,sw5]
  | 29 => [sw115,sw0,sw2,sw3,sw5]
  | 30 => [sw0,sw1,sw116,sw3,sw5]
  | 31 => [sw0,sw1,sw2,sw3,sw65]
  | 32 => [sw66,sw0,sw1,sw2,sw5]
  | 33 => [sw117,sw0,sw1,sw2,sw8,sw3,sw5]
  | 34 => [sw62,sw117,sw0,sw1,sw2,sw3,sw5]
  | 35 => [sw0,sw1,sw2,sw8,sw3,sw71,sw5]
  | 36 => [sw62,sw0,sw1,sw2,sw3,sw71,sw5]
  | 37 => [sw26,sw0,sw1,sw2,sw71,sw5]
  | 38 => [sw118,sw0,sw1,sw2,sw3,sw5]
  | 39 => [sw0,sw114,sw1,sw2,sw3,sw5,sw75]
  | 40 => [sw26,sw0,sw1,sw2,sw3,sw5,sw75]
  | 41 => [sw119,sw0,sw1,sw2,sw3,sw5,sw75]
  | 42 => [sw0,sw1,sw2,sw38,sw3,sw5]
  | 43 => [sw0,sw1,sw2,sw38,sw5]
  | 44 => [sw70,sw0,sw1,sw2,sw3]
  | 45 => [sw0,sw1,sw120,sw2,sw3,sw5]
  | 46 => [sw0,sw1,sw121,sw3,sw5]
  | 47 => [sw83,sw0,sw1,sw2,sw8,sw3,sw5]
  | 48 => [sw83,sw62,sw0,sw1,sw2,sw3,sw5]
  | 49 => [sw122,sw0,sw1,sw2,sw3,sw5]
  | 50 => [sw123,sw0,sw1,sw2,sw8,sw3,sw5]
  | 51 => [sw62,sw123,sw0,sw1,sw2,sw3,sw5]
  | 52 => [sw26,sw123,sw0,sw1,sw2,sw5]
  | 53 => [sw123,sw0,sw124,sw1,sw2,sw3,sw5]
  | 54 => [sw26,sw125,sw0,sw1,sw2,sw3,sw5]
  | 55 => [sw119,sw125,sw0,sw1,sw2,sw3,sw5]
  | 56 => [sw126,sw0,sw1,sw2,sw3,sw5]
  | 57 => [sw0,sw1,sw2,sw88,sw3,sw5]
  | 58 => [sw0,sw1,sw2,sw8,sw42,sw3,sw5]
  | 59 => [sw0,sw1,sw2,sw8,sw3,sw5,sw40]
  | 60 => [sw92,sw0,sw1,sw2,sw8,sw3,sw5]
  | 61 => [sw0,sw127,sw1,sw2,sw3,sw5]
  | 62 => [sw0,sw1,sw2,sw33,sw3,sw5]
  | 63 => [sw62,sw0,sw1,sw2,sw42,sw3,sw5]
  | _ => []
noncomputable def s22_st6_1 : Nat → List Nat
  | 0 => [sw62,sw0,sw1,sw2,sw3,sw5,sw40]
  | 1 => [sw92,sw62,sw0,sw1,sw2,sw3,sw5]
  | 2 => [sw0,sw1,sw74,sw2,sw3,sw5]
  | 3 => [sw26,sw0,sw1,sw2,sw3,sw5]
  | 4 => [sw59,sw0,sw1,sw2,sw3,sw5]
  | 5 => [sw0,sw1,sw2,sw3,sw97,sw5,sw98]
  | 6 => [sw26,sw0,sw1,sw2,sw3,sw5,sw98]
  | 7 => [sw128,sw0,sw1,sw3,sw5]
  | 8 => [sw0,sw1,sw2,sw42,sw3,sw98]
  | 9 => [sw0,sw1,sw2,sw99,sw3,sw5]
  | 10 => [sw0,sw1,sw2,sw3,sw129]
  | 11 => [sw0,sw1,sw2,sw130,sw3,sw5]
  | 12 => [sw0,sw1,sw2,sw130,sw5]
  | 13 => [sw26,sw0,sw52,sw1,sw2,sw3,sw5]
  | 14 => [sw0,sw52,sw1,sw2,sw3,sw5]
  | 15 => [sw55,sw0,sw1,sw2,sw3,sw5]
  | 16 => [sw26,sw0,sw1,sw2,sw3,sw5,sw131]
  | 17 => [sw26,sw0,sw1,sw132,sw2,sw3,sw5]
  | 18 => [sw0,sw56,sw1,sw2,sw3,sw5]
  | 19 => [sw26,sw102,sw0,sw1,sw2,sw3,sw5]
  | 20 => [sw26,sw0,sw1,sw2,sw42,sw5]
  | 21 => [sw92,sw102,sw0,sw1,sw2,sw3]
  | 22 => [sw0,sw1,sw2,sw133,sw3,sw5]
  | 23 => [sw0,sw134,sw1,sw2,sw3,sw5]
  | 24 => [sw0,sw1,sw78,sw2,sw3,sw5]
  | 25 => [sw0,sw1,sw2,sw42,sw3,sw27,sw5]
  | 26 => [sw0,sw1,sw2,sw3,sw27,sw5]
  | 27 => [sw0,sw1,sw2,sw42,sw3,sw22,sw5]
  | 28 => [sw0,sw1,sw2,sw3,sw22,sw5]
  | 29 => [sw48,sw0,sw1,sw2,sw42,sw3,sw5]
  | 30 => [sw0,sw1,sw2,sw42,sw3,sw107,sw5]
  | 31 => [sw0,sw1,sw2,sw42,sw40]
  | 32 => [sw44,sw0,sw1,sw2,sw3,sw5]
  | 33 => [sw0,sw1,sw135,sw2,sw3,sw5]
  | 34 => [sw0,sw1,sw2,sw42,sw3,sw5]
  | _ => []
noncomputable def s22_st6 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s22_st6_0 (i % 64)
  | 1 => s22_st6_1 (i % 64)
  | _ => []
noncomputable def s22_h6_0 : Nat → List (List Nat)
  | 0 => [[0,1],[0],[0],[0],[1],[1],[1],[2],[2],[3]]
  | 1 => [[0],[0],[0],[0],[1],[1],[1],[3],[5],[3]]
  | 2 => [[0],[1],[3],[3],[0],[0],[0],[1],[1],[6]]
  | 3 => [[0,6],[0,6],[0,6],[0,3],[0,7],[0],[6],[3],[7],[4,2],[3],[7],[],[],[]]
  | 4 => [[0],[6],[6,3],[6,7],[6],[10000,3,10064],[10001,7,10065],[6],[6],[10128,3,7]]
  | 5 => [[6],[8],[4,2,8],[],[],[0,6],[0,6],[],[],[0],[3],[7],[3],[7],[]]
  | 6 => [[10192,0],[3],[0,3],[],[],[],[],[],[6],[],[],[],[],[],[],[],[9,3],[],[],[],[]]
  | 7 => [[],[],[],[10000],[],[],[0,1],[],[],[3],[],[3],[],[],[],[],[3,9],[],[],[],[]]
  | 8 => [[],[0,1],[3],[3],[],[1,0,3],[],[3,9],[],[4,2],[9],[9,5,10],[9,3],[],[9,3]]
  | 9 => [[10192],[3],[3],[],[],[],[],[],[10064],[],[],[],[],[],[],[],[9,3],[],[],[],[]]
  | 10 => [[9,3],[3],[4,2],[9],[9,5,10],[],[3],[],[],[],[3],[],[],[],[]]
  | 11 => [[],[],[10128],[10256,0],[],[],[],[],[10320,1],[3],[7],[],[9,10384,10448],[9,3],[10,5],[],[],[],[],[],[3]]
  | 12 => [[0,1],[0,1],[0,6],[],[],[0],[],[3],[7],[4,2],[3],[7],[],[],[]]
  | 13 => [[0],[0],[0],[0],[2],[3],[6],[2],[2],[3]]
  | 14 => [[0,6],[0,6],[0],[0],[6],[3],[6],[3],[6],[3]]
  | 15 => [[0,3],[],[3],[3],[],[0,3],[4,2],[1],[9,5,10],[],[1,3],[],[3,6],[],[9,3]]
  | 16 => [[4,11],[6,0],[0],[3],[6,7],[6],[11],[],[],[0,6],[],[],[3],[7],[]]
  | 17 => [[],[],[],[1,10512,9],[3,9],[5,10],[],[],[],[],[],[],[10576,1],[3],[7],[],[],[],[],[],[3]]
  | 18 => [[],[2,3],[0,3],[3],[],[6],[1,6],[6],[],[2,3],[2,3],[],[2],[9,5,10],[9,3]]
  | 19 => [[],[12],[],[10640,0],[],[],[],[],[],[],[],[],[4,2],[],[],[9,2,10704],[9,3],[10,5],[],[],[3]]
  | 20 => [[0,3],[3],[6],[6],[10768,7,10833],[6],[3,6],[3],[],[6],[6,3],[],[3,6],[],[10896,3]]
  | 21 => [[6],[0,3],[3,2],[3],[],[6],[6],[6],[],[3],[2],[10960,7,11025],[2,3],[],[11088,3]]
  | 22 => [[10128,3],[3,12],[0,3,11152,11216],[3],[3],[],[6,11280,10768],[3,10896],[7,10897],[10960,2,11344],[11088,3],[11089,7],[7],[3],[3,7]]
  | 23 => [[0,6],[0,2],[0],[0],[2],[3],[6],[2],[2],[3]]
  | 24 => [[6],[4,13],[],[],[],[0,3],[],[],[],[3],[6,3],[6,7,11409],[3,6],[],[]]
  | 25 => [[4,14],[0,3],[3],[6],[11472,7,11537],[6],[],[3,14],[],[],[3],[],[6,3],[],[11600,3]]
  | 26 => [[12,3],[],[4,12],[3,12],[7,12],[],[0,3],[3],[3],[6,11664,11472],[3,11600],[7,11601],[7],[3],[3,7]]
  | 27 => [[0],[0],[0],[0],[],[0],[15,11728,11792],[3],[7],[4,2],[3],[7],[],[],[7]]
  | 28 => [[0],[0],[0],[0],[15,11856,11920],[3],[7],[3],[7],[3,7]]
  | 29 => [[0],[1],[1],[1],[0],[0],[0],[3],[6],[3]]
  | 30 => [[0],[0],[0],[0],[2],[3],[6],[2],[2],[3]]
  | 31 => [[0],[0],[0],[0],[16,11984,12048],[3],[5],[3],[5],[3,5]]
  | 32 => [[0],[3],[3],[3],[0],[0],[0],[17,12112,12176],[7],[7]]
  | 33 => [[],[11728,1],[2,4],[0,2,12241],[],[11984,12113],[],[],[],[],[],[],[],[],[],[],[],[],[9,3],[],[]]
  | 34 => [[0,12304,1],[],[],[],[],[],[],[11792,1],[2,4],[],[12048,12177],[],[],[],[],[],[],[],[],[],[]]
  | 35 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[12368,2,3],[],[],[],[12433,12496]]
  | 36 => [[],[],[],[3,12560],[1,3,12624],[],[],[],[],[],[],[],[],[],[],[],[4,2],[],[],[],[12689,12752]]
  | 37 => [[0],[3],[],[12816,3],[7],[],[3],[3],[],[],[1],[],[3,6],[],[3,12880,12944]]
  | 38 => [[0,3],[3],[4,2],[1,0],[10,5],[3],[3],[],[],[20],[3],[],[],[],[]]
  | 39 => [[13008,0],[],[],[],[],[],[],[],[],[5,13073],[1,5,13137],[],[],[],[],[],[],[],[],[9,3],[]]
  | 40 => [[],[],[],[],[5,13201],[9,5,13265],[],[],[],[],[],[],[],[],[],[],[],[],[3],[9,3],[]]
  | 41 => [[],[],[],[],[5,13329],[2,5,13393],[],[],[],[],[],[],[],[],[],[],[],[],[],[9,3],[]]
  | 42 => [[],[3],[0,3],[3],[3],[],[1,13456,9],[9,3],[5,12881],[4,2],[9,3],[],[5],[3],[5,3]]
  | 43 => [[3,7],[3,7],[3,7],[3,5],[21,12432,12688],[9,13520,13585],[5,12945],[9,13648,21],[5],[5,3]]
  | 44 => [[3],[5],[5],[3],[3],[3],[3],[22,12496,12752],[3],[3]]
  | 45 => [[0],[0],[0],[],[0],[0],[],[3],[5],[4,2],[3],[1,5],[],[],[3]]
  | 46 => [[0],[0],[0],[0],[2],[3],[5],[2],[2],[3]]
  | 47 => [[],[],[2,4],[0,2,13713],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[13776,5],[]]
  | 48 => [[0,13840,1],[],[],[2,4],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 49 => [[9,3],[1,13904,9],[4,2],[7],[3],[],[3],[3],[3],[],[3,9],[7,10],[],[],[3,7]]
  | 50 => [[],[],[],[9,2,3],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 51 => [[1,3,9],[],[],[],[3,9],[],[],[],[4,2],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 52 => [[1,0],[0,9],[3],[],[7],[3],[1,3],[3,6],[9,3],[],[3],[],[],[],[]]
  | 53 => [[],[1,3,9],[],[],[],[],[],[],[],[],[],[],[],[3,9],[],[],[],[],[],[],[]]
  | 54 => [[9,7,10],[],[],[],[],[5,10],[],[],[],[9,3],[],[],[],[],[],[],[],[],[],[],[3]]
  | 55 => [[2,7,10],[],[],[],[],[5,10],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 56 => [[2],[0,4],[11,2],[9,3],[10,5],[6],[2,11],[],[],[6],[],[],[],[],[]]
  | 57 => [[],[2,13],[0,13968,9],[9,13777],[],[6],[1,4],[6],[],[2],[2],[],[2],[9,5,10],[14032,9]]
  | 58 => [[],[],[],[],[],[],[],[],[14096,1],[],[],[],[2,4],[],[],[9,2,14160],[],[],[],[],[14224]]
  | 59 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[14032,3],[14033,5],[14288,2,3],[14224],[],[]]
  | 60 => [[],[],[],[5,2,14353],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[9,3],[],[]]
  | 61 => [[1],[1],[2,8],[],[],[1],[0,2,8],[9,3],[10,5],[1],[],[],[8,2],[8,2],[]]
  | 62 => [[],[2,14],[0,14416,9],[12560,9],[],[],[1],[1],[],[2],[2],[],[1],[9,5,10],[9,14481]]
  | 63 => [[],[],[],[1,14544,9],[3,9],[5,10],[],[],[],[],[],[],[14608,1],[],[],[4,2],[],[],[],[],[14672]]
  | _ => []
noncomputable def s22_h6_1 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[1,3,14736],[],[],[],[],[],[],[],[],[],[],[],[4,2],[14672],[],[]]
  | 1 => [[1,14800,5],[],[],[2,4],[],[],[],[],[],[],[5,14480],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[1],[1],[3,6],[3],[13008,3],[1],[],[1,3],[],[4,2],[3],[10,5],[],[],[]]
  | 3 => [[0,3],[3],[4,2],[1],[9,5,10],[],[3],[3],[],[],[1,3],[],[3,6],[],[9,3]]
  | 4 => [[0,14864,9],[1],[4,2],[1],[9,3,10],[],[6,11408],[13072,9],[],[],[1],[1],[6],[],[9,10]]
  | 5 => [[],[],[],[],[],[],[],[1],[],[1],[],[],[25,6],[],[26,6],[],[14928],[14992,3],[14993,5],[15056,3,5],[]]
  | 6 => [[],[],[],[],[5,15121],[9,3],[],[],[],[],[],[],[],[],[],[],[],[14,6],[15184],[9,3],[]]
  | 7 => [[2,3],[2],[2],[2],[3],[3],[3],[3],[6],[3]]
  | 8 => [[7],[7],[7],[7],[3],[],[1],[14928,15184],[10],[6],[],[5],[5],[15249,5],[3,5]]
  | 9 => [[],[7],[0,7],[7],[],[],[1,15056,9],[14992,9],[],[4,2],[],[],[5],[3,1],[5]]
  | 10 => [[1,3],[3],[3],[3],[1],[1],[1],[3],[5],[3]]
  | 11 => [[],[6,7],[0,7],[7],[],[],[1],[1],[1],[4,2],[6],[],[1],[3,5],[5]]
  | 12 => [[1],[6,7],[7],[5],[1],[1],[1],[6],[5],[5]]
  | 13 => [[3,9],[0],[3],[],[],[],[],[],[],[9],[],[],[],[3,1],[],[],[],[],[],[],[]]
  | 14 => [[3,9],[10192,3],[3],[3],[],[0,3],[4,2],[1,0],[10,5],[],[3],[],[],[],[]]
  | 15 => [[0,15312,9],[9,15056],[4,2],[9],[9,10],[],[10768,11472],[],[],[],[],[],[],[],[]]
  | 16 => [[],[],[],[],[9],[10],[],[],[],[],[],[],[],[],[],[],[],[],[9],[1,3],[]]
  | 17 => [[],[],[5],[],[],[9],[],[],[],[],[],[],[],[],[],[],[1,3],[],[],[],[9]]
  | 18 => [[0,15376,9],[],[10832,11536],[13200,9],[],[1,5],[4,2],[9],[1,3],[],[15120,9],[],[9,27],[],[9,10]]
  | 19 => [[9,3],[],[],[],[],[5,10],[],[],[],[3,9],[],[],[],[],[],[],[],[],[],[],[15440]]
  | 20 => [[3],[3],[],[1,5],[9,5],[],[10896,11600],[15504,9],[3],[],[1,9],[15184,15440],[6],[],[3]]
  | 21 => [[5,15569],[7],[1],[6],[5,10],[3],[5],[],[3],[],[7],[7],[],[],[]]
  | 22 => [[],[2,7],[0,7],[7],[],[],[1,6],[6],[5,6],[2],[2],[],[2],[3,4],[5]]
  | 23 => [[2],[],[2,3],[3],[],[1,6],[0,2,3],[3],[10,5],[6],[3,6],[],[2,3],[],[]]
  | 24 => [[],[0,15632,9],[2,28],[13328,9],[],[1,6],[6],[6],[6],[2],[2],[4,3],[2],[],[9,10]]
  | 25 => [[],[11152],[3,9],[7],[],[3],[],[],[],[],[],[],[],[],[],[7],[0],[3],[5,3],[3],[3]]
  | 26 => [[10256,3],[3,10640,11216],[3],[3,9],[3,7],[],[3,15504],[1,10384,15696],[7,15505],[],[4,2],[],[3,7],[3,7],[3]]
  | 27 => [[],[],[],[],[],[],[],[9],[9],[],[10],[],[],[12,15760],[],[],[1],[],[3,5],[15824],[5,3]]
  | 28 => [[10320,10576],[11280,11664],[],[0,10384,15888],[],[14096,14608],[9],[9],[10],[],[4,15952,2,16016],[],[5,1],[],[3,1]]
  | 29 => [[],[],[],[15056],[3,5],[5,3],[],[],[],[],[],[],[1,9],[9],[10],[],[],[],[],[],[16080]]
  | 30 => [[],[],[],[],[],[],[],[],[],[],[],[9],[],[],[],[],[4],[],[],[16144],[]]
  | 31 => [[3],[3],[3],[3],[29,14224,14672],[9,15824,16080],[3,16208],[9,16144,29],[3],[3,16272]]
  | 32 => [[0,3],[3],[4,2],[1,3],[1,5],[],[3],[3],[3],[],[3],[5],[],[],[3,5,16208]]
  | 33 => [[7],[0,7],[7],[7],[],[5],[31],[9],[5],[4,2],[9,1],[1,3],[],[],[5]]
  | 34 => [[],[3],[0,3],[3],[3],[],[1,15056,9],[3,9],[5,10],[4,2],[],[],[5],[3],[3,5]]
  | _ => []
noncomputable def s22_h6 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s22_h6_0 (i % 64)
  | 1 => s22_h6_1 (i % 64)
  | _ => []
noncomputable def s22_chk6 (j : Nat) : Bool := stOKF true s22_T s22_t 5 99 s22_st5 (s22_st6 j) (s22_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_0 : ∀ j, 0 ≤ j → j < 32 → s22_chk6 j = true := span_ok (by decide +kernel : span s22_chk6 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_1 : ∀ j, 32 ≤ j → j < 64 → s22_chk6 j = true := span_ok (by decide +kernel : span s22_chk6 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_2 : ∀ j, 64 ≤ j → j < 96 → s22_chk6 j = true := span_ok (by decide +kernel : span s22_chk6 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_3 : ∀ j, 96 ≤ j → j < 99 → s22_chk6 j = true := span_ok (by decide +kernel : span s22_chk6 3 96 = true)
private theorem s22_C6 : ∀ j, 0 ≤ j → j < 99 → s22_chk6 j = true := (range_split s22_C6_0 (range_split s22_C6_1 (range_split s22_C6_2 s22_C6_3)))
theorem s22_I6 : LevelNF true s22_T 6 99 s22_st6 := levelStepF s22_B s22_W s22_I5 s22_C6
noncomputable def s22_st7 : Nat → List Nat
  | 0 => [sw6,sw0,sw1,sw2,sw3,sw5]
  | 1 => [sw0,sw1,sw18,sw2,sw3,sw5]
  | 2 => [sw112,sw0,sw1,sw2,sw3,sw5]
  | 3 => [sw20,sw0,sw1,sw2,sw3,sw5]
  | 4 => [sw0,sw1,sw2,sw21,sw3,sw5]
  | 5 => [sw0,sw1,sw21,sw3,sw5]
  | 6 => [sw136,sw0,sw1,sw2,sw3,sw5]
  | 7 => [sw60,sw0,sw1,sw3,sw5]
  | 8 => [sw117,sw0,sw1,sw2,sw3,sw5]
  | 9 => [sw0,sw1,sw2,sw3,sw71,sw5]
  | 10 => [sw83,sw0,sw1,sw2,sw3,sw5]
  | 11 => [sw123,sw0,sw1,sw2,sw3,sw5]
  | 12 => [sw0,sw1,sw2,sw8,sw3,sw5]
  | 13 => [sw62,sw0,sw1,sw2,sw3,sw5]
  | 14 => [sw0,sw114,sw1,sw2,sw3,sw5]
  | 15 => [sw0,sw1,sw2,sw3,sw97,sw5]
  | 16 => [sw137,sw0,sw1,sw2,sw3,sw5]
  | 17 => [sw26,sw0,sw1,sw2,sw3,sw5]
  | 18 => [sw0,sw1,sw2,sw3,sw10,sw5]
  | 19 => [sw119,sw0,sw1,sw2,sw3,sw5]
  | 20 => [sw0,sw1,sw2,sw42,sw3,sw5]
  | 21 => [sw0,sw1,sw2,sw3,sw5,sw40]
  | 22 => [sw92,sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s22_h7 : Nat → List (List Nat)
  | 0 => [[0],[0,1],[0,2,10000,4],[0,3,10065,10128],[0,5,10064,7,10129],[0,1],[0],[0],[0],[1],[1],[1],[3],[6],[3]]
  | 1 => [[0,1],[1],[0,6,10192,10256,8,10320],[0,3],[0,7],[0],[1,6],[1,3,10384],[1,7,10385],[8,6],[10448,10512,3,10576,10640],[10449,10513,7,10577,10641],[8,3,6],[8,6],[10704,3,7]]
  | 2 => [[0],[0,10768],[0,2,10832,4],[0,3],[0,5,7],[0,1],[0,6,10896],[0],[0],[1,6],[1,3],[1,7],[3],[7],[3]]
  | 3 => [[1,10768],[0],[1,2,4],[1,3,10960],[1,5,10961],[0,1],[0,6,11024],[0,3],[0,7],[1],[1,3],[1,7],[6],[6],[11088,3,7]]
  | 4 => [[0,6],[0,2,4],[2,4],[0,3],[0,7],[2,4],[2,1,6],[6],[6],[0],[2,4],[2,4],[2,11152,3],[2,11153,5],[11216,3,7]]
  | 5 => [[0,10192,10256,10896,6],[4],[0,3],[0,7],[6],[6,3,11280],[6,7,11281],[11344,2,3],[11345,2,7],[11408,3,7]]
  | 6 => [[0],[0,6],[0,2,11472],[0,3],[0,5,7],[0,6],[0,2],[0],[0],[2],[3],[6],[2],[2],[3]]
  | 7 => [[4,11472],[4],[4],[4],[0,10320,11024],[0,3],[0,7],[11536,3,11600],[11537,7,11601],[11664,3,7]]
  | 8 => [[0],[0,11728,11792,1,11857],[0,2,11920,4],[0,3],[0,5,11984,7,12049],[0],[0],[0,3],[0],[18,12112,12176],[3],[7],[3],[7],[3,7]]
  | 9 => [[0,3],[0,3],[0,3],[3],[0,3],[19,12240,12304],[3,12368],[3,1,12432],[12497,7,12561],[3],[3,4,2],[19,7,12625],[0],[3,7],[3,12689,12753,5,12816]]
  | 10 => [[0],[0,12880,1],[0,2,12944,4],[0,3],[0,5],[0],[0],[0],[0,5],[23,13008,13072],[3],[5],[3],[5],[3]]
  | 11 => [[3],[3,1,10640],[3,4,2],[0],[3,13136,5],[0,3],[0,3],[0,3],[0,3],[24,13200,13264],[3,13328],[13392,7,13457],[3],[24,7,13521],[3,7]]
  | 12 => [[1,6],[2,4],[2,0,13584],[12112,12240,13009,13200],[12113,12241,13008,13201],[1,2],[2,4],[1,6],[1,6],[1],[2],[2],[2,13648,3],[2,13649,5],[13712,13776,13840,13841]]
  | 13 => [[1,13904,0],[1],[1,2],[1,3,13968],[1,5,13969],[1],[2,4],[12176,12304,13073,13264],[12177,12305,13072,13265],[1,2],[1],[1],[2,4],[2,4],[14032,14096,14160,14161]]
  | 14 => [[1,14224,0],[1],[3,6,11536],[3],[3,12496,13393],[1],[1,2,4],[1,14288],[1,5,14353],[1],[1,3],[1],[6],[6],[9,3]]
  | 15 => [[1,3],[3],[3],[3],[3],[1,6],[1,3],[3,14288],[1,14416,14481],[3,6],[3,4,2,14544],[26,6],[1],[3,14609],[3,14673,5]]
  | 16 => [[1,7],[1],[1,2,4],[1,3,14737,14800,14864],[1,5],[1,7],[6,7],[7],[5],[1],[1],[1,5],[6],[5],[5]]
  | 17 => [[3,14928,14992,9,10640],[3],[9,4,6,14],[1],[9,15056,15120,5,15184,15249],[1,10384,3],[3,6,11280,14,11600],[3,12368,13328],[3,12560,13456],[1,6],[1,3],[1,14480,15312],[9,3,6],[14,6],[9,15376,3,15441]]
  | 18 => [[3],[2,3],[3],[2,0,3],[3],[2],[3,6],[2,1,6],[6],[2,3],[2],[2],[2,3],[3],[2,15505,5]]
  | 19 => [[2,15568,0],[2,6],[2],[2,4],[2,5,15633],[3,6],[2,4],[3],[3,12624,13520],[2,4],[6],[6],[2,3],[2],[9,3]]
  | 20 => [[3,10704,11088],[3,11216,11408,12,11664],[3,15696,15760,9,13136],[3,7],[3,5,7],[12,13712,14032],[9,1,15824,15888,15952,15056],[9,3,14609,15376],[10,5,14608,15377],[9,4,16016,2,12],[9,3],[10,5],[5],[3],[3,5,16080]]
  | 21 => [[3],[3],[3],[3],[3],[30,13776,14096],[3],[5],[3,1,16144],[3],[5],[3,4,2],[3,5,16080],[3],[3,5]]
  | 22 => [[3,5,7],[5,16208,1],[5,2,4],[5,16272],[3],[3,7],[3,7],[3,7],[3,5],[28,13840,14160],[9,3],[5,15440],[9,3],[5],[5,3]]
  | _ => []
noncomputable def s22_chk7 (j : Nat) : Bool := stOKF true s22_T s22_t 6 99 s22_st6 (s22_st7 j) (s22_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C7 : ∀ j, 0 ≤ j → j < 23 → s22_chk7 j = true := span_ok (by decide +kernel : span s22_chk7 23 0 = true)
theorem s22_I7 : LevelNF true s22_T 7 23 s22_st7 := levelStepF s22_B s22_W s22_I6 s22_C7
noncomputable def s22_st8 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s22_h8 : Nat → List (List Nat)
  | 0 => [[10000,10064,10128,10192],[4,10256,10320,10384,10448],[10512,10576,10641,10704],[10513,10577,10640,10705],[4,10768,10832],[10896,10960,11025,11088],[10897,10961,11024,11089],[4,11152,11216],[4,11153,11217],[11280,11344,11408,11409]]
  | _ => []
noncomputable def s22_chk8 (j : Nat) : Bool := stOKF true s22_T s22_t 7 23 s22_st7 (s22_st8 j) (s22_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C8 : ∀ j, 0 ≤ j → j < 1 → s22_chk8 j = true := span_ok (by decide +kernel : span s22_chk8 1 0 = true)
theorem s22_I8 : LevelNF true s22_T 8 1 s22_st8 := levelStepF s22_B s22_W s22_I7 s22_C8
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchF s22_B s22_I8 (by omega) (by decide +kernel)

def s21_T : Nat := 0xe880e880e880e880
def s21_R : List Nat := [0, 1, 2, 3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S1 : SliceN true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S2 : SliceN true s21_R s21_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S3 : SliceN true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s21_B s10_B s10_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xff00ff00ff00ff00,4,[0,1,2])
  | 3 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 4, SliceN true s21_R s21_T (s21_zAt i) := by
  intro i hi; interval_cases i
  · exact s21_S0
  · exact s21_S1
  · exact s21_S2
  · exact s21_S3
def s21_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | _ => (0,[])
def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
def s21_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s21_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [0]
  | 5 => [0,2]
  | 6 => [2,1,0]
  | 7 => [0,1]
  | 8 => [0,2,1]
  | 9 => [1,2,0,1]
  | 10 => [1,2,0,1,0]
  | _ => []
def s21_t : FTabs := ⟨4, s21_cutAt, [7,11,13,14], 0, s21_kwAt, 11, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s21_st2 (_ : Nat) : List Nat := []
theorem s21_I2 : LevelNF true s21_T 2 0 s21_st2 := by intro j hj; omega
noncomputable def s21_st3 : Nat → List Nat
  | 0 => [sw138,sw1,sw2,sw3]
  | 1 => [sw6,sw139,sw15,sw3]
  | _ => []
noncomputable def s21_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | 1 => [[0],[1],[],[0],[],[]]
  | _ => []
noncomputable def s21_chk3 (j : Nat) : Bool := stOKF true s21_T s21_t 2 0 s21_st2 (s21_st3 j) (s21_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C3 : ∀ j, 0 ≤ j → j < 2 → s21_chk3 j = true := span_ok (by decide +kernel : span s21_chk3 2 0 = true)
theorem s21_I3 : LevelNF true s21_T 3 2 s21_st3 := levelStepF s21_B s21_W s21_I2 s21_C3
noncomputable def s21_st4 : Nat → List Nat
  | 0 => [sw140,sw0,sw1,sw2,sw3]
  | 1 => [sw141,sw0,sw1,sw2,sw3]
  | 2 => [sw6,sw139,sw1,sw2,sw3]
  | _ => []
noncomputable def s21_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[2,10006],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[0],[],[3],[],[0],[],[],[10064],[],[]]
  | _ => []
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 2 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C4 : ∀ j, 0 ≤ j → j < 3 → s21_chk4 j = true := span_ok (by decide +kernel : span s21_chk4 3 0 = true)
theorem s21_I4 : LevelNF true s21_T 4 3 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
noncomputable def s21_st5 : Nat → List Nat
  | 0 => [sw6,sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s21_h5 : Nat → List (List Nat)
  | 0 => [[0],[1],[10000,3,10073],[10001,2,10074],[0,1],[10128,1],[10129,1],[10132,0],[10133,0],[]]
  | _ => []
noncomputable def s21_chk5 (j : Nat) : Bool := stOKF true s21_T s21_t 4 3 s21_st4 (s21_st5 j) (s21_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C5 : ∀ j, 0 ≤ j → j < 1 → s21_chk5 j = true := span_ok (by decide +kernel : span s21_chk5 1 0 = true)
theorem s21_I5 : LevelNF true s21_T 5 1 s21_st5 := levelStepF s21_B s21_W s21_I4 s21_C5
noncomputable def s21_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s21_h6 : Nat → List (List Nat)
  | 0 => [[10000,0,1],[10002,1,3],[10003,1,2],[10007,0,3],[10008,0,2],[10009,2,3]]
  | _ => []
noncomputable def s21_chk6 (j : Nat) : Bool := stOKF true s21_T s21_t 5 1 s21_st5 (s21_st6 j) (s21_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C6 : ∀ j, 0 ≤ j → j < 1 → s21_chk6 j = true := span_ok (by decide +kernel : span s21_chk6 1 0 = true)
theorem s21_I6 : LevelNF true s21_T 6 1 s21_st6 := levelStepF s21_B s21_W s21_I5 s21_C6
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchF s21_B s21_I6 (by omega) (by decide +kernel)

def s20_T : Nat := 0xe888e880e888e880
def s20_R : List Nat := [0, 1, 2, 3, 4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s20_B s21_B s21_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 1, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
def s20_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s20_permAt (_ : Nat) : List Nat := []
def s20_t : FTabs := ⟨1, s20_cutAt, [7,11,13,14,19,29], 0, s20_kwAt, 0, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s20_st6 (_ : Nat) : List Nat := []
theorem s20_I6 : LevelNF true s20_T 6 0 s20_st6 := by intro j hj; omega
noncomputable def s20_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s20_h7 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s20_chk7 (j : Nat) : Bool := stOKF true s20_T s20_t 6 0 s20_st6 (s20_st7 j) (s20_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C7 : ∀ j, 0 ≤ j → j < 1 → s20_chk7 j = true := span_ok (by decide +kernel : span s20_chk7 1 0 = true)
theorem s20_I7 : LevelNF true s20_T 7 1 s20_st7 := levelStepF s20_B s20_W s20_I6 s20_C7
theorem s20_L : LowN true s20_R s20_T 8 := lowSearchF s20_B s20_I7 (by omega) (by decide +kernel)

def s25_T : Nat := 0xfee8fee8fee8fee8
def s25_R : List Nat := [0, 1, 2, 3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S1 : SliceN true s25_R s25_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S2 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S3 : SliceN true s25_R s25_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 4, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
  · exact s25_S3
def s25_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | _ => (0,[])
def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | 6 => [1,0]
  | 7 => [0,1]
  | 8 => [0,2,1]
  | 9 => [1,2,0,1]
  | 10 => [0,1,2]
  | 11 => [0,1,2,1]
  | _ => []
def s25_t : FTabs := ⟨4, s25_cutAt, [3,5,6,7,9,10,12], 0, s25_kwAt, 12, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 12 0 = true) i (Nat.zero_le i) hi⟩
def s25_st2 (_ : Nat) : List Nat := []
theorem s25_I2 : LevelNF true s25_T 2 0 s25_st2 := by intro j hj; omega
noncomputable def s25_st3 : Nat → List Nat
  | 0 => [sw0,sw8,sw97,sw10]
  | 1 => [sw142,sw0,sw1,sw2]
  | _ => []
noncomputable def s25_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[2],[1],[1]]
  | 1 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s25_chk3 (j : Nat) : Bool := stOKF true s25_T s25_t 2 0 s25_st2 (s25_st3 j) (s25_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C3 : ∀ j, 0 ≤ j → j < 2 → s25_chk3 j = true := span_ok (by decide +kernel : span s25_chk3 2 0 = true)
theorem s25_I3 : LevelNF true s25_T 3 2 s25_st3 := levelStepF s25_B s25_W s25_I2 s25_C3
noncomputable def s25_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw71,sw97]
  | 1 => [sw0,sw1,sw2,sw143,sw3]
  | 2 => [sw14,sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s25_h4 : Nat → List (List Nat)
  | 0 => [[10006],[],[],[0],[],[1],[],[],[],[0]]
  | 1 => [[],[],[],[],[],[],[],[],[],[3,10064]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s25_chk4 (j : Nat) : Bool := stOKF true s25_T s25_t 3 2 s25_st3 (s25_st4 j) (s25_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C4 : ∀ j, 0 ≤ j → j < 3 → s25_chk4 j = true := span_ok (by decide +kernel : span s25_chk4 3 0 = true)
theorem s25_I4 : LevelNF true s25_T 4 3 s25_st4 := levelStepF s25_B s25_W s25_I3 s25_C4
noncomputable def s25_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw18,sw2,sw3]
  | _ => []
noncomputable def s25_h5 : Nat → List (List Nat)
  | 0 => [[0,1],[0,1],[10010,0],[10011,0],[0],[10004,1],[10005,1],[2,10064,10129],[3,10065,10128],[]]
  | _ => []
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 3 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5 : ∀ j, 0 ≤ j → j < 1 → s25_chk5 j = true := span_ok (by decide +kernel : span s25_chk5 1 0 = true)
theorem s25_I5 : LevelNF true s25_T 5 1 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s25_h6 : Nat → List (List Nat)
  | 0 => [[0,10000,1],[0,10002,2],[0,10003,3],[1,10007,2],[1,10008,3],[2,10009,3]]
  | _ => []
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF true s25_T s25_t 5 1 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6 : ∀ j, 0 ≤ j → j < 1 → s25_chk6 j = true := span_ok (by decide +kernel : span s25_chk6 1 0 = true)
theorem s25_I6 : LevelNF true s25_T 6 1 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchF s25_B s25_I6 (by omega) (by decide +kernel)

def s24_T : Nat := 0xfee8eae8fee8eae8
def s24_R : List Nat := [0, 1, 2, 3, 4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0xffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s24_B s25_B s25_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 1, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
def s24_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s24_permAt (_ : Nat) : List Nat := []
def s24_t : FTabs := ⟨1, s24_cutAt, [3,5,6,9,14,19,21,25,26,28], 0, s24_kwAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st6 (_ : Nat) : List Nat := []
theorem s24_I6 : LevelNF true s24_T 6 0 s24_st6 := by intro j hj; omega
noncomputable def s24_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s24_h7 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s24_chk7 (j : Nat) : Bool := stOKF true s24_T s24_t 6 0 s24_st6 (s24_st7 j) (s24_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7 : ∀ j, 0 ≤ j → j < 1 → s24_chk7 j = true := span_ok (by decide +kernel : span s24_chk7 1 0 = true)
theorem s24_I7 : LevelNF true s24_T 7 1 s24_st7 := levelStepF s24_B s24_W s24_I6 s24_C7
theorem s24_L : LowN true s24_R s24_T 8 := lowSearchF s24_B s24_I7 (by omega) (by decide +kernel)

def s26_T : Nat := 0xeaa8c080eaa8c080
def s26_R : List Nat := [0, 1, 2, 3, 4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN true s26_R s26_T (0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s26_B s23_B s23_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 1, SliceN true s26_R s26_T (s26_zAt i) := by
  intro i hi; interval_cases i
  · exact s26_S0
def s26_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s26_cutAt (i : Nat) : CutV := mkCutF true s26_zAt (s26_cAt i)
def s26_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s26_permAt (_ : Nat) : List Nat := []
def s26_t : FTabs := ⟨1, s26_cutAt, [7,14,19,21,25], 0, s26_kwAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st5 (_ : Nat) : List Nat := []
theorem s26_I5 : LevelNF true s26_T 5 0 s26_st5 := by intro j hj; omega
noncomputable def s26_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s26_h6 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s26_chk6 (j : Nat) : Bool := stOKF true s26_T s26_t 5 0 s26_st5 (s26_st6 j) (s26_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C6 : ∀ j, 0 ≤ j → j < 1 → s26_chk6 j = true := span_ok (by decide +kernel : span s26_chk6 1 0 = true)
theorem s26_I6 : LevelNF true s26_T 6 1 s26_st6 := levelStepF s26_B s26_W s26_I5 s26_C6
theorem s26_L : LowN true s26_R s26_T 7 := lowSearchF s26_B s26_I6 (by omega) (by decide +kernel)

def s17_T : Nat := 0xeae8eae8eae8eae8
def s17_R : List Nat := [0, 1, 2, 3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s17_B s10_B s10_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 1, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
def s17_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s17_permAt (_ : Nat) : List Nat := []
def s17_t : FTabs := ⟨1, s17_cutAt, [3,5,6,9,14], 0, s17_kwAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st3 (_ : Nat) : List Nat := []
theorem s17_I3 : LevelNF true s17_T 3 0 s17_st3 := by intro j hj; omega
noncomputable def s17_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s17_h4 : Nat → List (List Nat)
  | 0 => [[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 0 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C4 : ∀ j, 0 ≤ j → j < 1 → s17_chk4 j = true := span_ok (by decide +kernel : span s17_chk4 1 0 = true)
theorem s17_I4 : LevelNF true s17_T 4 1 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchF s17_B s17_I4 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfee8eae8fec08080
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,17,25),(4,6,22),(5,3,35)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,7,[3, 5, 1, 2, 4]) := mkSlice (w:=1) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,7,[4, 1, 0, 5, 3]) := mkSlice (w:=4) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0x3333333333333333,6,[0, 3, 2, 4, 5]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,9,[4, 0, 5, 1, 2]) := mkSlice (w:=8) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xff00ff00ff00ff,8,[1, 2, 0, 5, 4]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0xffff0000ffff0000,8,[3, 1, 2, 0, 5]) := mkSlice (w:=16) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xffff0000ffff,8,[0, 5, 1, 2, 3]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xffffffff,7,[4, 1, 2, 0, 3]) := mkSlice (w:=0) s0_B s26_B s26_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,6,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0x5500550055005500,5,[4, 1, 2, 5]) := mkSlice (w:=8) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0x3333000033330000,5,[3, 0, 2, 5]) := mkSlice (w:=16) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0x55555555,5,[4, 1, 2, 3]) := mkSlice (w:=0) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0xcccccccccccccccc,7,[4, 2, 0, 5, 3]) := mkSlice (w:=2) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xf000f000f000f0,5,[1, 0, 5, 4]) := mkSlice (w:=4) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xf000f000f000f000,5,[4, 0, 1, 5]) := mkSlice (w:=12) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0xff00ff00,6,[4, 0, 1, 2]) := mkSlice (w:=8) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xaaaa0000aaaa,5,[5, 1, 2, 3]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0xaaaa0000aaaa0000,5,[3, 1, 2, 5]) := mkSlice (w:=17) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0xcc00cc00cc00cc,5,[2, 0, 5, 4]) := mkSlice (w:=2) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0xcc00cc00cc00cc00,5,[4, 0, 2, 5]) := mkSlice (w:=10) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (0x2222222222222222,4,[3, 5, 2, 4]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0xa0a0a0a0a0a0a0a,4,[3, 5, 1, 4]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (0xcccccccc,4,[2, 4, 3, 0]) := mkSlice (w:=2) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S30 : SliceN true s0_R s0_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S31 : SliceN true s0_R s0_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S32 : SliceN true s0_R s0_T (0x5050505050505050,4,[1, 4, 3, 5]) := mkSlice (w:=4) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S33 : SliceN true s0_R s0_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S34 : SliceN true s0_R s0_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S35 : SliceN true s0_R s0_T (0x3300330033003300,4,[0, 4, 2, 5]) := mkSlice (w:=8) s0_B s2_B s2_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,4,3,5])
  | 1 => (0xaaaaaaaaaaaaaaaa,7,[3,5,1,2,4])
  | 2 => (0xf0f0f0f0f0f0f0f0,7,[4,1,0,5,3])
  | 3 => (0x3333333333333333,6,[0,3,2,4,5])
  | 4 => (0xff00ff00ff00ff00,9,[4,0,5,1,2])
  | 5 => (0xff00ff00ff00ff,8,[1,2,0,5,4])
  | 6 => (0xffff0000ffff0000,8,[3,1,2,0,5])
  | 7 => (0xffff0000ffff,8,[0,5,1,2,3])
  | 8 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 9 => (0xffffffff,7,[4,1,2,0,3])
  | 10 => (0xf0f0f0f0f0f0f0f,6,[0,3,1,4,5])
  | 11 => (0x5555555500000000,5,[1,2,3,4])
  | 12 => (0x5500550055005500,5,[4,1,2,5])
  | 13 => (0x3333000033330000,5,[3,0,2,5])
  | 14 => (0x55555555,5,[4,1,2,3])
  | 15 => (0xcccccccccccccccc,7,[4,2,0,5,3])
  | 16 => (0xf000f000f000f0,5,[1,0,5,4])
  | 17 => (0xf000f000f000f000,5,[4,0,1,5])
  | 18 => (0xff00ff00,6,[4,0,1,2])
  | 19 => (0xaaaa0000aaaa,5,[5,1,2,3])
  | 20 => (0xaaaa0000aaaa0000,5,[3,1,2,5])
  | 21 => (0xcc00cc00cc00cc,5,[2,0,5,4])
  | 22 => (0xcc00cc00cc00cc00,5,[4,0,2,5])
  | 23 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 24 => (0x3333333300000000,5,[0,2,3,4])
  | 25 => (0x2222222222222222,4,[3,5,2,4])
  | 26 => (0xa0a0a0a0a0a0a0a,4,[3,5,1,4])
  | 27 => (0xffff00000000,5,[0,1,2,3])
  | 28 => (0xcccccccc,4,[2,4,3,0])
  | 29 => (0xffff000000000000,7,[0,1,2,3])
  | 30 => (0xf0000000f0,4,[0,1,5])
  | 31 => (0x55550000,4,[1,2,3])
  | 32 => (0x5050505050505050,4,[1,4,3,5])
  | 33 => (0xaa000000aa,4,[1,2,5])
  | 34 => (0x3333000000000000,4,[0,2,3])
  | 35 => (0x3300330033003300,4,[0,4,2,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 36, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
  · exact s0_S1
  · exact s0_S2
  · exact s0_S3
  · exact s0_S4
  · exact s0_S5
  · exact s0_S6
  · exact s0_S7
  · exact s0_S8
  · exact s0_S9
  · exact s0_S10
  · exact s0_S11
  · exact s0_S12
  · exact s0_S13
  · exact s0_S14
  · exact s0_S15
  · exact s0_S16
  · exact s0_S17
  · exact s0_S18
  · exact s0_S19
  · exact s0_S20
  · exact s0_S21
  · exact s0_S22
  · exact s0_S23
  · exact s0_S24
  · exact s0_S25
  · exact s0_S26
  · exact s0_S27
  · exact s0_S28
  · exact s0_S29
  · exact s0_S30
  · exact s0_S31
  · exact s0_S32
  · exact s0_S33
  · exact s0_S34
  · exact s0_S35
def s0_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (6,[])
  | 7 => (7,[])
  | 8 => (8,[])
  | 9 => (9,[])
  | 10 => (10,[])
  | 11 => (11,[])
  | 12 => (12,[])
  | 13 => (2,[(2,1,2)])
  | 14 => (13,[])
  | 15 => (14,[])
  | 16 => (15,[])
  | 17 => (4,[(0,1,3)])
  | 18 => (7,[(0,0,2)])
  | 19 => (16,[])
  | 20 => (17,[])
  | 21 => (18,[])
  | 22 => (19,[])
  | 23 => (20,[])
  | 24 => (21,[])
  | 25 => (22,[])
  | 26 => (23,[])
  | 27 => (24,[])
  | 28 => (25,[])
  | 29 => (26,[])
  | 30 => (27,[])
  | 31 => (8,[(1,0,1)])
  | 32 => (28,[])
  | 33 => (29,[])
  | 34 => (30,[])
  | 35 => (31,[])
  | 36 => (32,[])
  | 37 => (33,[])
  | 38 => (4,[(3,1,3)])
  | 39 => (0,[(0,0,1)])
  | 40 => (9,[(0,1,2)])
  | 41 => (7,[(0,2,3)])
  | 42 => (5,[(0,2,3)])
  | 43 => (8,[(1,1,2),(2,5,0)])
  | 44 => (6,[(1,1,2)])
  | 45 => (8,[(1,1,2)])
  | 46 => (34,[])
  | 47 => (4,[(0,3,4),(1,5,1)])
  | 48 => (15,[(1,1,2)])
  | 49 => (4,[(0,3,4),(2,1,5)])
  | 50 => (35,[])
  | 51 => (4,[(0,3,4)])
  | 52 => (4,[(1,3,4),(0,3,4)])
  | _ => (0,[])
def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | _ => []
def s0_t : FTabs := ⟨53, s0_cutAt, [7,15,22,23,25,26,27,28,35,37,38,41,43,45,46,51,53,54,58,60], 0, s0_kwAt, 2, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s0_st5 (_ : Nat) : List Nat := []
theorem s0_I5 : LevelNF true s0_T 5 0 s0_st5 := by intro j hj; omega
noncomputable def s0_st6 : Nat → List Nat
  | 0 => [sw0,sw144,sw8,sw3,sw5,sw145]
  | 1 => [sw0,sw15,sw146,sw8,sw3,sw5]
  | 2 => [sw147,sw148,sw0,sw15,sw3,sw5,sw145]
  | 3 => [sw148,sw149,sw0,sw15,sw3,sw5,sw145]
  | _ => []
noncomputable def s0_h6 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[26,28],[32],[],[],[32,26],[],[],[32],[],[],[26,32]]
  | 1 => [[],[26],[],[],[],[32],[26,32],[26],[],[],[],[32],[],[],[]]
  | 2 => [[],[],[48],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s0_chk6 (j : Nat) : Bool := stOKF true s0_T s0_t 5 0 s0_st5 (s0_st6 j) (s0_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C6 : ∀ j, 0 ≤ j → j < 4 → s0_chk6 j = true := span_ok (by decide +kernel : span s0_chk6 4 0 = true)
theorem s0_I6 : LevelNF true s0_T 6 4 s0_st6 := levelStepF s0_B s0_W s0_I5 s0_C6
noncomputable def s0_st7 : Nat → List Nat
  | 0 => [sw150,sw0,sw18,sw2,sw3,sw5,sw145]
  | 1 => [sw151,sw0,sw1,sw2,sw3,sw5,sw145]
  | 2 => [sw0,sw1,sw152,sw2,sw3,sw5,sw145]
  | 3 => [sw153,sw0,sw2,sw8,sw3,sw5,sw145]
  | 4 => [sw0,sw1,sw144,sw2,sw3,sw5,sw145]
  | 5 => [sw154,sw0,sw15,sw8,sw3,sw5,sw145]
  | 6 => [sw155,sw0,sw1,sw2,sw3,sw5,sw145]
  | 7 => [sw0,sw156,sw1,sw2,sw3,sw5,sw145]
  | 8 => [sw157,sw0,sw15,sw8,sw3,sw5,sw145]
  | 9 => [sw0,sw15,sw158,sw8,sw3,sw5,sw145]
  | 10 => [sw0,sw15,sw1,sw146,sw2,sw3,sw5]
  | 11 => [sw159,sw160,sw0,sw1,sw2,sw5,sw145]
  | 12 => [sw159,sw0,sw15,sw8,sw3,sw5,sw145]
  | 13 => [sw160,sw0,sw15,sw8,sw5,sw145]
  | 14 => [sw148,sw0,sw15,sw3,sw5,sw145]
  | _ => []
noncomputable def s0_h7 : Nat → List (List Nat)
  | 0 => [[3,0],[3,15],[],[],[],[],[3],[],[],[],[15],[10],[],[],[15,27],[],[],[],[],[],[]]
  | 1 => [[0,1],[3,0],[8,1],[5,4],[7,6],[15,29,1],[],[],[],[],[15],[],[],[],[],[],[],[29],[],[],[]]
  | 2 => [[],[0,1],[26],[],[],[],[3,1],[],[],[],[],[0,2],[5,4],[7,6],[9,1],[],[],[],[],[],[]]
  | 3 => [[],[3,10],[3,32],[],[],[],[],[0],[],[],[],[3],[],[],[],[12],[],[9],[],[],[]]
  | 4 => [[],[0,1],[],[],[],[26,28],[2,0],[27,26,10000],[],[],[27],[10,0],[5,4],[7,6],[40,26],[],[],[26],[],[],[26,40]]
  | 5 => [[26],[3,32,26,10000],[32],[19,20],[32,14,34],[28],[],[],[],[],[26,28],[26,32],[26],[],[26],[],[],[32],[],[],[26,32]]
  | 6 => [[0,1],[0,10],[0,2],[5,4],[7,6],[1,2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[43,32]]
  | 7 => [[0,1],[],[],[],[],[],[3,0],[0,2],[5,4],[7,6],[1,2],[27],[],[],[27],[],[],[],[],[],[]]
  | 8 => [[26],[3,26],[28,2,32],[19,20],[28,14,34],[28,26],[],[],[],[],[28,26],[26,32],[26],[],[26],[],[],[],[],[],[]]
  | 9 => [[3,28],[3],[48],[],[14],[26],[3,28],[3,48],[3],[],[26],[48],[19,20],[14],[28,26,10064],[],[],[],[],[],[]]
  | 10 => [[15,1],[],[26],[],[],[],[26,27],[9,40],[26],[26,21,37],[22,23],[],[27,26,10064],[],[],[],[],[40],[],[],[]]
  | 11 => [[5,28,20],[3],[3],[10],[14],[26],[28,50],[],[],[],[],[3],[10],[14],[26],[],[],[],[],[],[]]
  | 12 => [[3],[28],[36],[19,20],[14],[26],[3,28],[36],[],[14],[26],[3,36],[3],[],[],[],[],[],[],[],[]]
  | 13 => [[19],[3,19],[19],[14],[19],[3],[19],[14],[26],[3,19],[3],[3],[14],[19],[14]]
  | 14 => [[10128,28,10192],[2],[19,20],[14],[26],[3],[19,20],[14],[26],[3],[3],[3],[14],[19,20],[14]]
  | _ => []
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 4 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7 : ∀ j, 0 ≤ j → j < 15 → s0_chk7 j = true := span_ok (by decide +kernel : span s0_chk7 15 0 = true)
theorem s0_I7 : LevelNF true s0_T 7 15 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_st8 : Nat → List Nat
  | 0 => [sw161,sw0,sw1,sw2,sw3,sw5,sw145]
  | 1 => [sw0,sw13,sw1,sw2,sw3,sw5,sw145]
  | 2 => [sw0,sw1,sw162,sw2,sw3,sw5]
  | 3 => [sw0,sw163,sw1,sw2,sw21,sw3,sw5,sw145]
  | 4 => [sw164,sw0,sw1,sw18,sw2,sw3,sw5,sw145]
  | 5 => [sw0,sw165,sw1,sw2,sw3,sw5,sw145]
  | 6 => [sw166,sw0,sw1,sw2,sw3,sw5,sw145]
  | 7 => [sw20,sw0,sw1,sw167,sw2,sw3,sw5,sw145]
  | 8 => [sw164,sw20,sw0,sw1,sw2,sw3,sw5,sw145]
  | 9 => [sw153,sw0,sw1,sw2,sw3,sw5,sw145]
  | 10 => [sw154,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 11 => [sw154,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 12 => [sw62,sw154,sw0,sw1,sw2,sw3,sw5,sw145]
  | 13 => [sw168,sw0,sw1,sw2,sw3,sw5,sw145]
  | 14 => [sw157,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 15 => [sw157,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 16 => [sw62,sw157,sw0,sw1,sw2,sw3,sw5,sw145]
  | 17 => [sw0,sw15,sw1,sw158,sw2,sw3,sw5,sw145]
  | 18 => [sw159,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 19 => [sw160,sw0,sw15,sw1,sw2,sw5,sw145]
  | 20 => [sw0,sw15,sw8,sw3,sw5,sw145]
  | 21 => [sw150,sw0,sw1,sw2,sw3,sw5,sw145]
  | 22 => [sw0,sw169,sw1,sw2,sw3,sw5,sw145]
  | _ => []
noncomputable def s0_h8 : Nat → List (List Nat)
  | 0 => [[0],[0],[3,2,1],[3,4,5],[3,6,7],[3,8,9],[0],[0],[0],[0],[0],[3,10],[3],[3],[3,11],[10,12,13],[10,13],[10,11,13],[14],[15,11],[14]]
  | 1 => [[1],[1],[1],[1],[1],[1],[1],[2],[3,4,5],[3,6,7],[3,8,9],[2],[3,19],[3,14],[3],[2],[2],[2],[14],[19,20],[14]]
  | 2 => [[1],[1],[1],[1],[1],[9],[16],[16],[16],[9],[9],[9],[21],[22,23],[21]]
  | 3 => [[0,1,15],[],[11,15,26],[15,26],[],[],[15],[11],[10,15,2,10001],[3,15,1,28,10065],[15,12,19],[15,23,22],[15],[],[3,16],[],[],[28,11],[11],[],[],[],[24,21],[30,14],[15,28,8],[],[],[]]
  | 4 => [[0,1],[3,16],[2,15,1,32,26],[11],[15,12,24],[15,14,22],[15],[11,15,27],[13,27],[],[],[],[],[11],[],[],[],[],[10,2],[19,20],[30,32,33],[15,31],[],[],[15,29],[],[],[]]
  | 5 => [[0],[0],[0],[0],[0],[0],[0],[2],[3,4,5],[3,6,7],[3,8,9],[2],[3,12],[3],[3,15],[2],[2],[2],[14],[15,11],[14]]
  | 6 => [[1],[1],[3,2,0],[3,4,5],[3,6,7],[3,8,9],[1],[1],[1],[1],[1],[3,10],[3],[3],[3],[10,36],[10,14],[10,26],[14],[27],[14]]
  | 7 => [[27,15],[11],[1,9,27,15,10129],[10,2],[19,20],[27,33,30],[9,27,8],[11,27],[0,1],[],[],[],[15],[3,16,15],[],[],[],[],[11],[15,12,24],[15,14,22],[13],[],[],[13,11],[],[],[]]
  | 8 => [[2,1,13,27,26],[0,1],[3,16],[11],[13,12,24],[13,14,22],[13,15],[27,15],[11],[10,2],[19,20],[27,33,30],[9,8],[11,27],[],[],[],[],[],[],[],[],[],[],[13,11],[],[],[]]
  | 9 => [[0],[0],[3,2,10],[3,4,5],[3,6,7],[3,8,1],[0],[0],[0],[0],[0],[3,10192],[3,12],[3],[3,9],[21],[14],[9],[14],[9],[9]]
  | 10 => [[26],[0,3,39,26,10256],[3,16],[10,2],[19,20],[34,39,14,41],[28],[0,1],[],[],[],[],[26,28],[26,27],[26],[26,12,37,42],[22,23],[26,9,8],[27,26,10320],[],[],[27],[],[],[26],[],[],[26,40]]
  | 11 => [[26],[3,32,16,10192],[10,32,2,10193],[0,32,2,10384],[19,20],[32,14,44,34],[32],[],[],[0,1],[],[],[36,26],[27,26,10320],[26],[],[],[32],[27],[],[],[32,36],[37,12],[22,23],[32,9,8],[],[],[45,32]]
  | 12 => [[2,0,27,36,10448],[0,27,1],[26],[27,32],[27,12,37],[22,23],[9,27,8],[26],[3,36,16],[10,2],[19,20],[34,36,14],[28],[],[],[],[],[27,28],[26,27],[],[],[27],[],[],[36],[],[],[27,46]]
  | 13 => [[1],[1],[3,2,10],[3,4,5],[3,6,7],[3,8,0],[1],[1],[1],[1],[1],[3],[3],[3],[3,9],[21],[14],[9],[14],[9],[9]]
  | 14 => [[26],[1,3,11,26],[3,16],[10,2],[19,20],[28,14,34],[28,26],[0,1],[],[],[],[],[28,26],[26,27],[26],[26,12,21,37],[22,23],[9,26,8],[27,26,10512],[],[],[],[],[],[],[],[],[]]
  | 15 => [[26],[3,16],[10,2],[1,32,2,11],[19,20],[32,14,34],[32],[],[],[0,1],[],[],[32,36],[27,26,10512],[26],[],[],[],[27],[],[],[],[37,12],[22,23],[9,8],[],[],[]]
  | 16 => [[2,1,27,11],[0,27,1],[26],[27,32],[27,12,37],[22,23],[9,8],[26],[3,16],[10,2],[19,20],[28,14,34],[28,27],[],[],[],[],[28,26],[26,27],[],[],[],[],[],[],[],[],[]]
  | 17 => [[3,28],[3],[3],[10],[],[14],[26],[3],[3,28,0],[3,10],[3,47,37],[3,14],[3,26],[2,3],[3,10,10576],[],[],[],[10],[19,20],[14],[28,26,10640],[],[],[],[],[],[]]
  | 18 => [[3],[28,1],[2,3],[10],[19,20],[14],[26],[0,3,28],[3],[10],[],[14],[26],[3],[3,10],[3,12,49,10704],[3,14],[3,11,15],[3,10,10768],[],[],[],[],[],[],[],[],[]]
  | 19 => [[19,28,50],[3,47],[3],[10],[14],[19,26],[3,37,10704],[3],[10],[14],[26],[3],[3,10],[3,14],[3,26],[3,10,10832],[3],[3],[10],[10],[14]]
  | 20 => [[3,10576,10768],[2],[19,20],[34,14],[10320,26,10512],[2,10896],[3,20,52,10832],[3,14],[3,26],[2],[2],[2],[19,14,20],[19,20],[34,14]]
  | 21 => [[3,1,0],[3],[3,2,8],[3,4,5],[3,6,7],[3,8,2],[3,10000],[10,28,15],[15,21],[14],[9,27],[3,10],[3],[3],[3,9],[10,21],[10,14],[9],[14],[9],[9]]
  | 22 => [[3,1,0],[3],[2],[15,20,19],[14],[9],[2],[2],[3,4,5],[3,6,7],[3,8,9],[2],[3],[3],[3,9],[2],[2],[2],[14],[9],[9]]
  | _ => []
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 15 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8 : ∀ j, 0 ≤ j → j < 23 → s0_chk8 j = true := span_ok (by decide +kernel : span s0_chk8 23 0 = true)
theorem s0_I8 : LevelNF true s0_T 8 23 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_st9 : Nat → List Nat
  | 0 => [sw6,sw0,sw1,sw2,sw3,sw5,sw145]
  | 1 => [sw0,sw1,sw18,sw2,sw3,sw5,sw145]
  | 2 => [sw136,sw0,sw1,sw2,sw3,sw5,sw145]
  | 3 => [sw20,sw0,sw1,sw2,sw3,sw5,sw145]
  | 4 => [sw154,sw0,sw1,sw2,sw3,sw5,sw145]
  | 5 => [sw157,sw0,sw1,sw2,sw3,sw5,sw145]
  | 6 => [sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 7 => [sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 8 => [sw62,sw0,sw1,sw2,sw3,sw5,sw145]
  | 9 => [sw0,sw163,sw1,sw2,sw3,sw5,sw145]
  | 10 => [sw164,sw0,sw1,sw2,sw3,sw5,sw145]
  | _ => []
noncomputable def s0_h9 : Nat → List (List Nat)
  | 0 => [[0],[0,1],[0,2,10001],[0,4,5],[0,6,7],[0,8,9],[0,16],[0],[0],[0],[0],[3,16],[3,12,16],[3,14],[3,11,15],[17],[18,14],[15,11],[17],[15,11],[15,11]]
  | 1 => [[0,16],[1],[0,1],[0,1],[0,1],[0,1],[0],[16],[16],[16],[16],[1,10065,2],[1,5,4],[1,7,6],[1,9,10128,8],[24,25],[22,23],[10193,31,10256],[22,23],[24,25],[22,23]]
  | 2 => [[0],[0,16,10320],[0,1],[0,4,5],[0,6,7],[0,8,9],[0],[0,2],[0],[0],[0],[2],[19,12],[34,35],[15,11],[2],[2],[2],[19,12],[15,11],[15,11]]
  | 3 => [[1],[0],[1,2,10385],[1,4,5],[1,6,7],[1,8,9],[0,1,16],[0,1],[0,1],[0,1],[0,1],[3,16],[3,16],[3,14],[3,16],[37,38],[22,14],[10448,27,10512],[22,14],[37,27,38],[22,14]]
  | 4 => [[0],[0,16,10576],[0,2,10577],[0,4,5],[0,6,7],[0,1],[0],[0],[0],[0],[0,8],[10640,10704,10768,10769],[21],[33],[8,9],[21],[33],[8,9],[21],[8],[8,9]]
  | 5 => [[1],[1,16,10832],[1,2,10833],[1,4,5],[1,6,7],[0],[0,1],[0,1],[0,1],[0,1],[0,1,8],[10896,10960,11024,11025],[21],[22,23],[8],[21],[22,23],[8],[21],[8],[8]]
  | 6 => [[3,0,11088,1,11152],[3,16],[10,2],[51],[41,14],[10640,26,10896],[2],[10,16],[3,5,47,51,11216],[3,7,14,6],[3,9,26,8],[2,16,11280],[3,16],[3,14],[3,16],[10,2],[10,2],[10,2],[41,14],[51],[41,14]]
  | 7 => [[16],[2],[2,0,1],[19,20],[34,44],[10704,45,10960],[2,16,11280],[2,16],[16],[16],[16],[2],[2],[2],[2],[2,5,4],[2,7,6],[2,9,8],[19,20],[19,20],[34,44]]
  | 8 => [[2,1,0],[2,51],[2],[2,4,5],[2,6,7],[2,8,9],[3,16],[2],[19,20],[34,14],[10768,27,11024],[2,16],[3,16],[3,14],[3,16],[2],[2],[2],[19,14,20],[19,20],[34,14]]
  | 9 => [[3,0,9,1],[3,16],[15,10192,10449],[15,21],[15,14,33],[8,9],[3,8],[3,9,2,11345],[3,5,9,4],[3,7,9,6],[8,9],[3,16],[3,16],[3,14],[8,9],[21],[33],[8],[21],[8],[8]]
  | 10 => [[2,1,0],[2,16,11408],[2],[2,4,5],[2,6,7],[2,8],[15,10256,10512],[2],[15,20,19],[15,33],[8],[2],[19,20],[33],[8],[2],[2],[2,8],[19,20],[8],[8]]
  | _ => []
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 23 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : ∀ j, 0 ≤ j → j < 11 → s0_chk9 j = true := span_ok (by decide +kernel : span s0_chk9 11 0 = true)
theorem s0_I9 : LevelNF true s0_T 9 11 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_st10 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5,sw145]
  | _ => []
noncomputable def s0_h10 : Nat → List (List Nat)
  | 0 => [[10000,10064,10129,10192],[10001,10065,10128,10193],[4],[7,6],[10256,8,10320],[10384,10448,10512,10513],[4],[7,6],[10576,8,10641],[4],[7,6],[10577,8,10640],[4],[4],[7,6]]
  | _ => []
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 11 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10 : ∀ j, 0 ≤ j → j < 1 → s0_chk10 j = true := span_ok (by decide +kernel : span s0_chk10 1 0 = true)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s28_T : Nat := 0xe888e080e888e080
def s28_R : List Nat := [0, 1, 2, 3, 4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_L : LowN false s28_R s28_T 7 := lower_down s1_L

def s49_T : Nat := 0xfeeaeac8feeaeac8
def s49_R : List Nat := [0, 1, 2, 3, 4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_L : LowN false s49_R s49_T 9 := lower_down s22_L

def s51_T : Nat := 0xfee8eae8fee8eae8
def s51_R : List Nat := [0, 1, 2, 3, 4]
def s51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_L : LowN false s51_R s51_T 8 := lower_down s24_L

def s46_T : Nat := 0xe8a8c800e8a8c800
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 6 := lower_down s19_L

def s45_T : Nat := 0xfeeafeeafeeafeea
def s45_R : List Nat := [0, 1, 2, 3]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_L : LowN false s45_R s45_T 5 := lower_down s18_L

def s36_T : Nat := 0xe8a8e8a8e8a8e8a8
def s36_R : List Nat := [0, 1, 2, 3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_L : LowN false s36_R s36_T 5 := lower_down s9_L

def s29_T : Nat := 0xeac8eac8eac8eac8
def s29_R : List Nat := [0, 1, 2, 3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_L : LowN false s29_R s29_T 4 := lower_down s2_L

def s47_T : Nat := 0xe888e880e888e880
def s47_R : List Nat := [0, 1, 2, 3, 4]
def s47_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_L : LowN false s47_R s47_T 8 := lower_down s20_L

def s53_T : Nat := 0xeaa8c080eaa8c080
def s53_R : List Nat := [0, 1, 2, 3, 4]
def s53_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_L : LowN false s53_R s53_T 7 := lower_down s26_L

def s37_T : Nat := 0xe8e8e8e8e8e8e8e8
def s37_R : List Nat := [0, 1, 2]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_L : LowN false s37_R s37_T 4 := lower_down s10_L

def s52_T : Nat := 0xfee8fee8fee8fee8
def s52_R : List Nat := [0, 1, 2, 3]
def s52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_L : LowN false s52_R s52_T 7 := lower_down s25_L

def s38_T : Nat := 0xa880a880a880a880
def s38_R : List Nat := [0, 1, 2, 3]
def s38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 5 := lower_down s11_L

def s44_T : Nat := 0xeae8eae8eae8eae8
def s44_R : List Nat := [0, 1, 2, 3]
def s44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_L : LowN false s44_R s44_T 5 := lower_down s17_L

def s39_T : Nat := 0xe888e888e888e888
def s39_R : List Nat := [0, 1, 2, 3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
theorem s39_L : LowN false s39_R s39_T 5 := lower_down s12_L

def s40_T : Nat := 0xfeeafcc8feeafcc8
def s40_R : List Nat := [0, 1, 2, 3, 4]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_L : LowN false s40_R s40_T 7 := lower_down s13_L

def s50_T : Nat := 0xeaa8eaa8eaa8eaa8
def s50_R : List Nat := [0, 1, 2, 3]
def s50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_L : LowN false s50_R s50_T 6 := lower_down s23_L

def s48_T : Nat := 0xe880e880e880e880
def s48_R : List Nat := [0, 1, 2, 3]
def s48_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_L : LowN false s48_R s48_T 7 := lower_down s21_L

def s27_T : Nat := 0xfee8eae8fec08080
def s27_R : List Nat := [0, 1, 2, 3, 4, 5]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,17,25),(4,6,22),(5,3,35)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN false s27_R s27_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s27_B s28_B s28_L (by decide +kernel)
theorem s27_S1 : SliceN false s27_R s27_T (0xff00ff00ff00ff00,9,[4, 0, 5, 1, 2]) := mkSlice (w:=8) s27_B s49_B s49_L (by decide +kernel)
theorem s27_S2 : SliceN false s27_R s27_T (0xffff0000ffff0000,8,[3, 1, 2, 0, 5]) := mkSlice (w:=16) s27_B s51_B s51_L (by decide +kernel)
theorem s27_S3 : SliceN false s27_R s27_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s27_B s51_B s51_L (by decide +kernel)
theorem s27_S4 : SliceN false s27_R s27_T (0x3333333333333333,6,[0, 3, 2, 4, 5]) := mkSlice (w:=0) s27_B s46_B s46_L (by decide +kernel)
theorem s27_S5 : SliceN false s27_R s27_T (0xcc00cc00cc00cc00,5,[4, 0, 2, 5]) := mkSlice (w:=10) s27_B s45_B s45_L (by decide +kernel)
theorem s27_S6 : SliceN false s27_R s27_T (0x3333000033330000,5,[3, 0, 2, 5]) := mkSlice (w:=16) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S7 : SliceN false s27_R s27_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S8 : SliceN false s27_R s27_T (0x2222222222222222,4,[3, 5, 2, 4]) := mkSlice (w:=1) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S9 : SliceN false s27_R s27_T (0xff00ff00ff00ff,8,[1, 2, 0, 5, 4]) := mkSlice (w:=0) s27_B s47_B s47_L (by decide +kernel)
theorem s27_S10 : SliceN false s27_R s27_T (0x5500550055005500,5,[4, 1, 2, 5]) := mkSlice (w:=8) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S11 : SliceN false s27_R s27_T (0xf0f0f0f0f0f0f0f,6,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s27_B s46_B s46_L (by decide +kernel)
theorem s27_S12 : SliceN false s27_R s27_T (0xf0f00000f0f0000,5,[3, 0, 1, 5]) := mkSlice (w:=16) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S13 : SliceN false s27_R s27_T (0xffffffff,7,[4, 1, 2, 0, 3]) := mkSlice (w:=0) s27_B s53_B s53_L (by decide +kernel)
theorem s27_S14 : SliceN false s27_R s27_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S15 : SliceN false s27_R s27_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s27_B s52_B s52_L (by decide +kernel)
theorem s27_S16 : SliceN false s27_R s27_T (0x55555555,5,[4, 1, 2, 3]) := mkSlice (w:=0) s27_B s38_B s38_L (by decide +kernel)
theorem s27_S17 : SliceN false s27_R s27_T (0xf000f000f000f000,5,[4, 0, 1, 5]) := mkSlice (w:=12) s27_B s45_B s45_L (by decide +kernel)
theorem s27_S18 : SliceN false s27_R s27_T (0xffff0000,5,[3, 1, 2, 0]) := mkSlice (w:=16) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S19 : SliceN false s27_R s27_T (0xff000000ff0000,5,[1, 2, 0, 5]) := mkSlice (w:=16) s27_B s39_B s39_L (by decide +kernel)
theorem s27_S20 : SliceN false s27_R s27_T (0xffff0000ffff,8,[0, 5, 1, 2, 3]) := mkSlice (w:=0) s27_B s47_B s47_L (by decide +kernel)
theorem s27_S21 : SliceN false s27_R s27_T (0xcc00cc00cc00cc,5,[2, 0, 5, 4]) := mkSlice (w:=2) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S22 : SliceN false s27_R s27_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S23 : SliceN false s27_R s27_T (0x5050505050505050,4,[1, 4, 3, 5]) := mkSlice (w:=4) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S24 : SliceN false s27_R s27_T (0xcccccccccccccccc,7,[4, 2, 0, 5, 3]) := mkSlice (w:=2) s27_B s40_B s40_L (by decide +kernel)
theorem s27_S25 : SliceN false s27_R s27_T (0xaaaaaaaaaaaaaaaa,7,[3, 5, 1, 2, 4]) := mkSlice (w:=1) s27_B s40_B s40_L (by decide +kernel)
theorem s27_S26 : SliceN false s27_R s27_T (0xf000f000f000f0,5,[1, 0, 5, 4]) := mkSlice (w:=4) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S27 : SliceN false s27_R s27_T (0xaaaa0000aaaa,5,[5, 1, 2, 3]) := mkSlice (w:=1) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S28 : SliceN false s27_R s27_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S29 : SliceN false s27_R s27_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S30 : SliceN false s27_R s27_T (0xf0f0f0f0f0f0f0f0,7,[4, 1, 0, 5, 3]) := mkSlice (w:=4) s27_B s40_B s40_L (by decide +kernel)
theorem s27_S31 : SliceN false s27_R s27_T (0xaa000000aa0000,4,[1, 2, 5]) := mkSlice (w:=17) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S32 : SliceN false s27_R s27_T (0xf000f000f000f00,4,[0, 4, 1, 5]) := mkSlice (w:=8) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S33 : SliceN false s27_R s27_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S34 : SliceN false s27_R s27_T (0xff00ff00,6,[4, 0, 1, 2]) := mkSlice (w:=8) s27_B s50_B s50_L (by decide +kernel)
theorem s27_S35 : SliceN false s27_R s27_T (0xff000000ff00,5,[0, 5, 1, 2]) := mkSlice (w:=8) s27_B s39_B s39_L (by decide +kernel)
theorem s27_S36 : SliceN false s27_R s27_T (0xa0a0a0a0a0a0a0a,4,[3, 5, 1, 4]) := mkSlice (w:=1) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S37 : SliceN false s27_R s27_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S38 : SliceN false s27_R s27_T (0x3300330033003300,4,[0, 4, 2, 5]) := mkSlice (w:=8) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S39 : SliceN false s27_R s27_T (0xcc000000cc00,4,[0, 2, 5]) := mkSlice (w:=10) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S40 : SliceN false s27_R s27_T (0xf0000000f000,4,[0, 1, 5]) := mkSlice (w:=12) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S41 : SliceN false s27_R s27_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S42 : SliceN false s27_R s27_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S43 : SliceN false s27_R s27_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S44 : SliceN false s27_R s27_T (0xf0f0f0f0,4,[1, 4, 3, 0]) := mkSlice (w:=4) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S45 : SliceN false s27_R s27_T (0xf0f000000000000,4,[0, 1, 3]) := mkSlice (w:=48) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S46 : SliceN false s27_R s27_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s27_B s48_B s48_L (by decide +kernel)
theorem s27_S47 : SliceN false s27_R s27_T (0xcccccccc,4,[2, 4, 3, 0]) := mkSlice (w:=2) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S48 : SliceN false s27_R s27_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S49 : SliceN false s27_R s27_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s27_B s37_B s37_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,4,3,5])
  | 1 => (0xff00ff00ff00ff00,9,[4,0,5,1,2])
  | 2 => (0xffff0000ffff0000,8,[3,1,2,0,5])
  | 3 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 4 => (0x3333333333333333,6,[0,3,2,4,5])
  | 5 => (0xcc00cc00cc00cc00,5,[4,0,2,5])
  | 6 => (0x3333000033330000,5,[3,0,2,5])
  | 7 => (0x3333333300000000,5,[0,2,3,4])
  | 8 => (0x2222222222222222,4,[3,5,2,4])
  | 9 => (0xff00ff00ff00ff,8,[1,2,0,5,4])
  | 10 => (0x5500550055005500,5,[4,1,2,5])
  | 11 => (0xf0f0f0f0f0f0f0f,6,[0,3,1,4,5])
  | 12 => (0xf0f00000f0f0000,5,[3,0,1,5])
  | 13 => (0xffffffff,7,[4,1,2,0,3])
  | 14 => (0x5500550000000000,4,[1,2,4])
  | 15 => (0xffff000000000000,7,[0,1,2,3])
  | 16 => (0x55555555,5,[4,1,2,3])
  | 17 => (0xf000f000f000f000,5,[4,0,1,5])
  | 18 => (0xffff0000,5,[3,1,2,0])
  | 19 => (0xff000000ff0000,5,[1,2,0,5])
  | 20 => (0xffff0000ffff,8,[0,5,1,2,3])
  | 21 => (0xcc00cc00cc00cc,5,[2,0,5,4])
  | 22 => (0xffff00000000,5,[0,1,2,3])
  | 23 => (0x5050505050505050,4,[1,4,3,5])
  | 24 => (0xcccccccccccccccc,7,[4,2,0,5,3])
  | 25 => (0xaaaaaaaaaaaaaaaa,7,[3,5,1,2,4])
  | 26 => (0xf000f000f000f0,5,[1,0,5,4])
  | 27 => (0xaaaa0000aaaa,5,[5,1,2,3])
  | 28 => (0xcc000000cc,4,[0,2,5])
  | 29 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 30 => (0xf0f0f0f0f0f0f0f0,7,[4,1,0,5,3])
  | 31 => (0xaa000000aa0000,4,[1,2,5])
  | 32 => (0xf000f000f000f00,4,[0,4,1,5])
  | 33 => (0x55550000,4,[1,2,3])
  | 34 => (0xff00ff00,6,[4,0,1,2])
  | 35 => (0xff000000ff00,5,[0,5,1,2])
  | 36 => (0xa0a0a0a0a0a0a0a,4,[3,5,1,4])
  | 37 => (0xf0000000f0,4,[0,1,5])
  | 38 => (0x3300330033003300,4,[0,4,2,5])
  | 39 => (0xcc000000cc00,4,[0,2,5])
  | 40 => (0xf0000000f000,4,[0,1,5])
  | 41 => (0x5555000000000000,4,[1,2,3])
  | 42 => (0x4444444444444444,4,[2,4,3,5])
  | 43 => (0x3333000000000000,4,[0,2,3])
  | 44 => (0xf0f0f0f0,4,[1,4,3,0])
  | 45 => (0xf0f000000000000,4,[0,1,3])
  | 46 => (0xff000000ff,7,[0,1,2,5])
  | 47 => (0xcccccccc,4,[2,4,3,0])
  | 48 => (0xaa000000aa,4,[1,2,5])
  | 49 => (0xff00000000,4,[0,1,2])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 50, SliceN false s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
  · exact s27_S1
  · exact s27_S2
  · exact s27_S3
  · exact s27_S4
  · exact s27_S5
  · exact s27_S6
  · exact s27_S7
  · exact s27_S8
  · exact s27_S9
  · exact s27_S10
  · exact s27_S11
  · exact s27_S12
  · exact s27_S13
  · exact s27_S14
  · exact s27_S15
  · exact s27_S16
  · exact s27_S17
  · exact s27_S18
  · exact s27_S19
  · exact s27_S20
  · exact s27_S21
  · exact s27_S22
  · exact s27_S23
  · exact s27_S24
  · exact s27_S25
  · exact s27_S26
  · exact s27_S27
  · exact s27_S28
  · exact s27_S29
  · exact s27_S30
  · exact s27_S31
  · exact s27_S32
  · exact s27_S33
  · exact s27_S34
  · exact s27_S35
  · exact s27_S36
  · exact s27_S37
  · exact s27_S38
  · exact s27_S39
  · exact s27_S40
  · exact s27_S41
  · exact s27_S42
  · exact s27_S43
  · exact s27_S44
  · exact s27_S45
  · exact s27_S46
  · exact s27_S47
  · exact s27_S48
  · exact s27_S49
def s27_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (6,[])
  | 7 => (2,[(1,1,2)])
  | 8 => (7,[])
  | 9 => (3,[(1,1,2)])
  | 10 => (8,[])
  | 11 => (9,[(0,0,1),(0,5,2)])
  | 12 => (10,[])
  | 13 => (11,[])
  | 14 => (12,[])
  | 15 => (13,[])
  | 16 => (14,[])
  | 17 => (15,[])
  | 18 => (16,[])
  | 19 => (17,[])
  | 20 => (18,[])
  | 21 => (19,[])
  | 22 => (20,[(0,0,3)])
  | 23 => (21,[])
  | 24 => (22,[])
  | 25 => (23,[])
  | 26 => (24,[])
  | 27 => (9,[(0,0,2)])
  | 28 => (20,[(0,0,2)])
  | 29 => (24,[(1,1,2)])
  | 30 => (25,[(1,2,3)])
  | 31 => (26,[])
  | 32 => (27,[])
  | 33 => (28,[])
  | 34 => (29,[])
  | 35 => (30,[])
  | 36 => (24,[(1,1,3)])
  | 37 => (9,[])
  | 38 => (1,[(0,1,3)])
  | 39 => (20,[])
  | 40 => (1,[(0,1,3),(1,5,0)])
  | 41 => (31,[])
  | 42 => (32,[])
  | 43 => (33,[])
  | 44 => (34,[(1,2,3)])
  | 45 => (34,[])
  | 46 => (20,[(0,0,1),(0,5,2)])
  | 47 => (34,[(0,0,2)])
  | 48 => (35,[])
  | 49 => (3,[(1,0,1)])
  | 50 => (25,[])
  | 51 => (36,[])
  | 52 => (9,[(0,0,2),(0,0,1)])
  | 53 => (0,[(0,0,1)])
  | 54 => (30,[(1,1,2)])
  | 55 => (3,[(1,0,2)])
  | 56 => (1,[(1,0,1)])
  | 57 => (37,[])
  | 58 => (1,[(0,3,4)])
  | 59 => (38,[])
  | 60 => (30,[(1,1,3)])
  | 61 => (39,[])
  | 62 => (40,[])
  | 63 => (41,[])
  | _ => (0,[])
def s27_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (2,[(1,0,2)])
  | 1 => (1,[(0,1,3),(1,0,4)])
  | 2 => (1,[(1,0,2)])
  | 3 => (1,[(0,3,4),(1,5,1)])
  | 4 => (25,[(1,1,2)])
  | 5 => (42,[])
  | 6 => (34,[(1,1,2)])
  | 7 => (9,[(0,2,3)])
  | 8 => (20,[(0,0,1)])
  | 9 => (34,[(1,1,3)])
  | 10 => (34,[(0,2,3)])
  | 11 => (1,[(1,1,3)])
  | 12 => (9,[(0,0,1),(0,0,3)])
  | 13 => (9,[(0,0,1)])
  | 14 => (20,[(0,2,3)])
  | 15 => (43,[])
  | 16 => (44,[])
  | 17 => (9,[(0,0,3)])
  | 18 => (20,[(0,1,2)])
  | 19 => (1,[(1,1,4),(0,5,3)])
  | 20 => (15,[(1,0,1)])
  | 21 => (15,[(1,0,2)])
  | 22 => (45,[])
  | 23 => (46,[])
  | 24 => (24,[(1,2,3)])
  | 25 => (46,[(0,1,2)])
  | 26 => (1,[(1,1,4),(0,3,4)])
  | 27 => (1,[(1,3,4),(0,3,4),(1,1,6)])
  | 28 => (1,[(0,3,4),(1,1,5),(0,6,2)])
  | 29 => (1,[(1,3,4),(0,3,4)])
  | 30 => (1,[(0,0,1)])
  | 31 => (15,[(1,1,2)])
  | 32 => (46,[(0,0,1),(0,4,2)])
  | 33 => (46,[(0,1,2),(0,0,1)])
  | 34 => (46,[(0,0,1)])
  | 35 => (1,[(1,0,1),(0,5,3)])
  | 36 => (15,[(1,0,2),(1,1,2)])
  | 37 => (15,[(1,0,1),(1,4,2)])
  | 38 => (34,[(0,2,3),(1,2,3)])
  | 39 => (47,[])
  | 40 => (20,[(0,0,1),(0,1,2)])
  | 41 => (48,[])
  | 42 => (46,[(0,0,3)])
  | 43 => (20,[(0,0,1),(0,1,3)])
  | 44 => (15,[(1,0,3)])
  | 45 => (2,[(1,0,1)])
  | 46 => (34,[(1,0,2)])
  | 47 => (1,[(1,1,2)])
  | 48 => (30,[(1,2,3)])
  | 49 => (1,[(1,1,2),(0,5,3)])
  | 50 => (49,[])
  | 51 => (9,[(0,0,1),(0,5,3)])
  | 52 => (1,[(0,3,4),(1,5,0)])
  | 53 => (1,[(0,3,4),(1,2,5)])
  | 54 => (1,[(1,3,4)])
  | 55 => (1,[(0,0,3),(1,5,1)])
  | 56 => (1,[(0,0,3)])
  | 57 => (1,[(0,0,3),(1,5,4)])
  | 58 => (1,[(1,0,3)])
  | 59 => (1,[(1,2,3)])
  | 60 => (46,[(0,1,2),(0,4,3)])
  | 61 => (46,[(0,1,2),(0,1,3)])
  | 62 => (1,[(0,3,4),(1,0,2)])
  | 63 => (25,[(1,1,3)])
  | _ => (0,[])
def s27_cAt_2 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (9,[(0,1,3)])
  | 1 => (20,[(0,1,3)])
  | 2 => (1,[(1,0,4),(0,5,3)])
  | 3 => (15,[(1,1,3)])
  | 4 => (34,[(1,0,3)])
  | 5 => (1,[(1,2,4),(0,5,3)])
  | 6 => (46,[(0,1,3)])
  | 7 => (1,[(1,0,2),(0,5,3)])
  | _ => (0,[])
def s27_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) :=
  match i / 64 with
  | 0 => s27_cAt_0 (i % 64)
  | 1 => s27_cAt_1 (i % 64)
  | 2 => s27_cAt_2 (i % 64)
  | _ => (0,[])
def s27_cutAt (i : Nat) : CutV := mkCutF false s27_zAt (s27_cAt i)
def s27_kwAt : Nat → KwD
  | 0 => (25,44,24,41,9,28)
  | 1 => (38,19,34,7,6,35)
  | 2 => (25,42,24,41,9,26)
  | 3 => (38,21,36,22,6,37)
  | 4 => (22,11,19,7,6,25)
  | 5 => (28,33,24,37,20,41)
  | 6 => (7,24,6,25,5,26)
  | 7 => (25,14,24,7,9,28)
  | 8 => (7,50,6,35,3,22)
  | 9 => (22,13,21,7,6,25)
  | 10 => (22,33,21,35,50,37)
  | 11 => (7,52,6,37,5,22)
  | 12 => (22,24,52,26,50,28)
  | 13 => (7,24,13,26,11,28)
  | 14 => (22,42,50,38,6,26)
  | 15 => (35,24,34,25,33,22)
  | 16 => (35,24,34,25,33,26)
  | 17 => (25,14,24,7,9,26)
  | 18 => (38,33,20,7,6,37)
  | 19 => (26,33,24,35,18,41)
  | 20 => (7,40,6,41,1,38)
  | 21 => (7,42,6,41,3,38)
  | 22 => (7,42,3,38,6,25)
  | 23 => (7,24,6,25,33,26)
  | 24 => (41,18,9,22,33,26)
  | 25 => (38,33,34,7,6,35)
  | 26 => (41,19,9,35,33,25)
  | 27 => (41,50,9,35,33,25)
  | 28 => (7,24,6,25,3,28)
  | 29 => (22,24,21,26,19,28)
  | 30 => (41,6,24,7,9,38)
  | 31 => (26,49,24,35,18,25)
  | 32 => (41,6,56,7,9,38)
  | 33 => (26,33,24,35,19,25)
  | 34 => (35,56,34,41,33,26)
  | 35 => (26,13,24,7,10,25)
  | _ => (0,0,0,0,0,0)
def s27_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | _ => []
def s27_t : FTabs := ⟨136, s27_cutAt, [7,22,25,26,28,35,37,38,41], 36, s27_kwAt, 2, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP false s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 36 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s27_st4 (_ : Nat) : List Nat := []
theorem s27_I4 : LevelNF false s27_T 4 0 s27_st4 := by intro j hj; omega
noncomputable def s27_st5 : Nat → List Nat
  | 0 => [sw170,sw144,sw8,sw3,sw5]
  | 1 => [sw0,sw144,sw8,sw3,sw171]
  | 2 => [sw144,sw172,sw8,sw3,sw5]
  | 3 => [sw0,sw144,sw8,sw3,sw173]
  | 4 => [sw144,sw8,sw174,sw3,sw5,sw145]
  | 5 => [sw144,sw8,sw175,sw3,sw5]
  | 6 => [sw0,sw1,sw2,sw3,sw176,sw177]
  | 7 => [sw0,sw15,sw8,sw3,sw178,sw177]
  | 8 => [sw154,sw0,sw8,sw3,sw179,sw177]
  | 9 => [sw0,sw1,sw2,sw180,sw3,sw178]
  | 10 => [sw0,sw146,sw8,sw3,sw179,sw5]
  | 11 => [sw181,sw15,sw174,sw3,sw145,sw177]
  | 12 => [sw0,sw15,sw182,sw174,sw3,sw177]
  | 13 => [sw0,sw180,sw3,sw179,sw145]
  | _ => []
noncomputable def s27_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[80],[],[],[],[],[79]]
  | 4 => [[2020],[],[],[],[],[],[],[],[],[],[],[],[],[],[2022]]
  | 5 => [[],[],[],[],[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[2023],[],[],[],[],[],[],[],[],[32]]
  | 7 => [[],[],[],[],[],[],[],[2023],[],[],[2004],[2018],[],[],[]]
  | 8 => [[],[],[],[2023],[],[],[],[],[],[],[],[2018],[],[],[]]
  | 9 => [[],[],[32],[],[],[2018],[],[],[],[],[],[],[],[],[]]
  | 10 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 11 => [[],[],[],[2020],[],[],[],[],[],[33],[],[25],[],[33],[]]
  | 12 => [[],[2020],[],[],[],[],[],[],[],[],[],[],[33],[25],[33]]
  | 13 => [[],[33],[],[2018],[61],[],[],[6],[33],[79]]
  | _ => []
noncomputable def s27_chk5 (j : Nat) : Bool := stOKF false s27_T s27_t 4 0 s27_st4 (s27_st5 j) (s27_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C5 : ∀ j, 0 ≤ j → j < 14 → s27_chk5 j = true := span_ok (by decide +kernel : span s27_chk5 14 0 = true)
theorem s27_I5 : LevelNF false s27_T 5 14 s27_st5 := levelStepF s27_B s27_W s27_I4 s27_C5
noncomputable def s27_st6 : Nat → List Nat
  | 0 => [sw0,sw15,sw1,sw146,sw116,sw3,sw5]
  | 1 => [sw15,sw1,sw170,sw116,sw3,sw5,sw145]
  | 2 => [sw0,sw15,sw1,sw116,sw3,sw171,sw145]
  | 3 => [sw0,sw15,sw183,sw42,sw3,sw145]
  | 4 => [sw0,sw8,sw3,sw179,sw75,sw145]
  | 5 => [sw0,sw144,sw8,sw3,sw5,sw145]
  | 6 => [sw0,sw184,sw185,sw8,sw3,sw5,sw177]
  | 7 => [sw0,sw144,sw8,sw3,sw186,sw145]
  | 8 => [sw0,sw15,sw182,sw8,sw3,sw186]
  | 9 => [sw0,sw144,sw8,sw3,sw5,sw187]
  | 10 => [sw0,sw144,sw8,sw188,sw5,sw145]
  | 11 => [sw1,sw170,sw144,sw2,sw3,sw5]
  | 12 => [sw0,sw1,sw144,sw2,sw3,sw171]
  | 13 => [sw0,sw189,sw144,sw8,sw3,sw5]
  | 14 => [sw0,sw15,sw146,sw8,sw3,sw5]
  | 15 => [sw0,sw163,sw144,sw8,sw3,sw5]
  | 16 => [sw0,sw190,sw8,sw3,sw5,sw145]
  | 17 => [sw0,sw146,sw144,sw8,sw3,sw5]
  | 18 => [sw0,sw144,sw84,sw8,sw3,sw5,sw145]
  | 19 => [sw0,sw144,sw182,sw8,sw3,sw5]
  | 20 => [sw0,sw144,sw8,sw3,sw5,sw177]
  | 21 => [sw1,sw144,sw172,sw2,sw3,sw5]
  | 22 => [sw0,sw1,sw144,sw2,sw3,sw173]
  | 23 => [sw0,sw1,sw2,sw3,sw176,sw5,sw145]
  | 24 => [sw0,sw1,sw144,sw2,sw42,sw3,sw177]
  | 25 => [sw0,sw191,sw144,sw2,sw3,sw5]
  | 26 => [sw154,sw15,sw170,sw8,sw3,sw5]
  | 27 => [sw154,sw0,sw15,sw8,sw3,sw171]
  | 28 => [sw154,sw15,sw172,sw8,sw3,sw5]
  | 29 => [sw154,sw15,sw8,sw174,sw3,sw5,sw145]
  | 30 => [sw154,sw15,sw8,sw175,sw3,sw5]
  | 31 => [sw0,sw15,sw8,sw3,sw178,sw5,sw145]
  | 32 => [sw154,sw0,sw8,sw3,sw179,sw5,sw145]
  | 33 => [sw154,sw0,sw15,sw8,sw42,sw3,sw177]
  | 34 => [sw154,sw0,sw15,sw180,sw3,sw5]
  | 35 => [sw0,sw15,sw1,sw2,sw3,sw178,sw177]
  | 36 => [sw154,sw0,sw1,sw2,sw3,sw179,sw177]
  | 37 => [sw0,sw1,sw2,sw8,sw3,sw178,sw177]
  | 38 => [sw154,sw0,sw1,sw2,sw180,sw42,sw3]
  | 39 => [sw0,sw191,sw1,sw2,sw3,sw178]
  | 40 => [sw1,sw192,sw158,sw2,sw3,sw5]
  | 41 => [sw0,sw15,sw146,sw8,sw188,sw5]
  | 42 => [sw15,sw146,sw170,sw8,sw3,sw5]
  | 43 => [sw0,sw15,sw146,sw8,sw3,sw173]
  | 44 => [sw0,sw15,sw146,sw8,sw42,sw3,sw5]
  | 45 => [sw0,sw158,sw8,sw3,sw179,sw5,sw145]
  | 46 => [sw0,sw1,sw146,sw2,sw3,sw179,sw5]
  | 47 => [sw181,sw15,sw174,sw3,sw5,sw145]
  | 48 => [sw181,sw0,sw15,sw84,sw3,sw145,sw177]
  | 49 => [sw0,sw15,sw182,sw174,sw3,sw5,sw145]
  | 50 => [sw0,sw15,sw8,sw174,sw3,sw145,sw177]
  | 51 => [sw0,sw15,sw84,sw182,sw3,sw177]
  | 52 => [sw0,sw15,sw193,sw3,sw5,sw145]
  | 53 => [sw0,sw8,sw3,sw179,sw145,sw177]
  | 54 => [sw0,sw15,sw180,sw42,sw3,sw145]
  | 55 => [sw181,sw1,sw2,sw174,sw3,sw145,sw177]
  | 56 => [sw0,sw1,sw2,sw182,sw174,sw3,sw177]
  | _ => []
noncomputable def s27_h6 : Nat → List (List Nat)
  | 0 => [[18],[],[],[],[],[],[],[],[],[],[],[],[80],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[2012],[],[80],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[],[63],[80],[],[],[],[],[],[],[],[],[]]
  | 3 => [[6],[],[],[33],[],[],[6],[6],[],[],[61],[],[],[33,79],[33]]
  | 4 => [[],[33],[],[],[],[33],[],[33],[],[6],[6],[33],[2015],[],[6]]
  | 5 => [[],[],[],[],[8],[25],[],[],[80],[],[],[25],[],[],[8]]
  | 6 => [[],[],[],[],[],[],[8],[15],[],[],[],[8],[],[],[],[],[],[],[],[],[]]
  | 7 => [[],[],[],[],[25],[25],[],[],[80],[],[],[25],[79],[],[79]]
  | 8 => [[],[],[25],[],[],[],[],[79],[],[],[],[],[102],[79],[79]]
  | 9 => [[8],[10],[25],[25],[],[],[],[],[2005],[],[],[25],[],[],[8]]
  | 10 => [[],[],[102],[],[8],[102],[23],[6],[102],[],[],[102],[102],[102],[8]]
  | 11 => [[],[],[8,34,10000],[],[],[8],[],[],[],[],[],[],[],[],[]]
  | 12 => [[],[8],[],[],[],[],[8,34,10064],[],[],[],[],[],[],[],[]]
  | 13 => [[10,10000],[],[],[],[],[],[],[8],[8,79,10064],[],[],[],[],[],[]]
  | 14 => [[],[8],[],[],[],[80],[],[8],[],[],[],[79],[],[],[]]
  | 15 => [[10,10128],[],[],[],[],[8],[],[],[79],[],[],[],[],[],[]]
  | 16 => [[],[25],[],[],[],[],[102],[],[],[102],[2020],[],[],[],[2021]]
  | 17 => [[10,80,10000],[],[],[],[],[],[80],[],[80,79,10192],[80],[],[],[],[],[]]
  | 18 => [[],[10256],[],[],[],[],[],[2020],[],[],[],[],[],[],[8],[],[],[],[],[],[2022]]
  | 19 => [[],[10,80,10320],[],[],[],[80],[],[],[],[],[],[79],[],[],[]]
  | 20 => [[],[],[],[79],[8],[2021],[],[79],[2005],[],[2022],[2024],[2023],[8],[]]
  | 21 => [[],[],[8,51,10128],[],[],[8],[],[],[],[],[],[],[],[],[]]
  | 22 => [[],[17],[],[],[],[],[79,80,10192],[],[79],[],[44],[32],[],[79],[79]]
  | 23 => [[],[],[],[0],[],[],[2023],[],[4],[],[],[],[5],[],[],[2],[],[],[1],[10],[10384]]
  | 24 => [[],[],[],[],[],[],[],[2023],[],[],[2007],[],[10384],[],[32],[],[],[2017],[],[],[]]
  | 25 => [[8],[3],[],[],[],[],[8],[],[],[],[],[],[],[],[2007]]
  | 26 => [[80,8,10000],[],[],[],[79],[],[],[8],[],[],[],[],[],[],[]]
  | 27 => [[],[80,8,10064],[],[],[79],[],[],[],[],[],[8],[],[],[],[]]
  | 28 => [[69,8,10128],[],[],[],[69],[],[],[8],[],[],[],[],[],[],[]]
  | 29 => [[10256],[2020],[],[],[],[],[],[],[],[],[],[],[],[],[2025],[],[],[],[],[],[2022]]
  | 30 => [[25,10,10320],[],[],[],[25],[],[],[10],[],[],[],[],[],[],[]]
  | 31 => [[],[],[],[],[],[],[],[],[2023],[],[],[],[2004],[],[],[6],[],[],[6],[8],[10448]]
  | 32 => [[],[],[23],[2023],[6],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10512]]
  | 33 => [[],[2023],[],[10448],[],[],[],[],[],[],[],[],[10512],[],[],[],[],[2018],[],[],[]]
  | 34 => [[],[8],[],[],[79],[],[2026],[],[],[],[8],[8],[],[],[2018]]
  | 35 => [[],[],[],[],[],[],[],[],[16],[10384],[2006],[10448],[],[],[2007],[],[],[2017],[],[],[]]
  | 36 => [[],[],[],[],[10384],[],[],[],[],[],[],[10512],[],[],[],[],[],[],[],[],[44]]
  | 37 => [[],[],[],[],[],[],[10448],[],[],[],[],[],[],[],[],[16],[2004],[10576],[],[],[]]
  | 38 => [[],[],[],[],[10576],[],[],[],[32],[],[],[2018],[],[],[],[],[],[],[],[],[]]
  | 39 => [[16,41],[16],[],[16],[],[],[2006],[16],[32],[2007],[16],[2025],[16],[],[41]]
  | 40 => [[],[8],[],[],[],[],[],[],[79],[10],[2010],[79],[],[],[]]
  | 41 => [[8],[8],[],[102],[],[102],[],[],[79],[],[],[79],[],[],[102]]
  | 42 => [[8,80,10000],[],[],[8],[],[],[],[],[79],[],[],[],[],[],[]]
  | 43 => [[],[79],[],[],[],[79,80,10192],[],[79],[],[80],[102],[],[],[79],[79]]
  | 44 => [[],[],[],[],[],[],[],[],[10640],[],[],[],[2030],[],[],[],[],[],[],[],[]]
  | 45 => [[],[],[],[],[6],[],[],[23],[23],[],[10640],[],[],[],[],[],[],[],[],[],[]]
  | 46 => [[],[],[],[],[18],[],[],[10640],[],[],[],[],[],[],[],[],[],[],[8],[],[32]]
  | 47 => [[10],[],[33],[],[2020],[10],[10],[10],[],[10,23],[10],[],[33],[],[10704]]
  | 48 => [[],[],[6],[],[2020],[],[],[10704],[],[],[25],[],[],[],[],[],[],[],[],[23],[]]
  | 49 => [[],[2020],[],[],[],[2025],[],[],[],[],[],[],[],[],[],[23],[5],[],[],[],[10768]]
  | 50 => [[],[10704],[],[],[2022],[],[],[],[],[],[],[6],[],[10768],[],[33],[],[25],[],[33],[]]
  | 51 => [[],[10768],[2020],[],[25],[79],[79],[61],[79],[],[33],[],[33],[],[23,33]]
  | 52 => [[10],[10],[23],[],[],[10],[10],[],[],[],[],[],[],[],[2004]]
  | 53 => [[],[33],[],[10512],[6],[33],[33],[33],[33,6,10832],[6],[33],[6],[79],[2015],[]]
  | 54 => [[],[],[],[33],[2018],[],[6,33,10832],[6],[6],[],[61],[],[],[33],[33]]
  | 55 => [[],[],[],[],[2021],[],[10704],[],[],[],[],[],[],[],[],[33],[],[25],[],[33],[]]
  | 56 => [[],[],[2021],[],[],[],[10768],[],[],[],[],[],[],[],[],[],[],[],[33],[25],[33]]
  | _ => []
noncomputable def s27_chk6 (j : Nat) : Bool := stOKF false s27_T s27_t 5 14 s27_st5 (s27_st6 j) (s27_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C6_0 : ∀ j, 0 ≤ j → j < 32 → s27_chk6 j = true := span_ok (by decide +kernel : span s27_chk6 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C6_1 : ∀ j, 32 ≤ j → j < 57 → s27_chk6 j = true := span_ok (by decide +kernel : span s27_chk6 25 32 = true)
private theorem s27_C6 : ∀ j, 0 ≤ j → j < 57 → s27_chk6 j = true := (range_split s27_C6_0 s27_C6_1)
theorem s27_I6 : LevelNF false s27_T 6 57 s27_st6 := levelStepF s27_B s27_W s27_I5 s27_C6
noncomputable def s27_st7_0 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw194,sw5,sw145]
  | 1 => [sw0,sw195,sw196,sw2,sw3,sw5,sw145]
  | 2 => [sw0,sw15,sw196,sw21,sw3,sw5,sw145]
  | 3 => [sw0,sw13,sw196,sw2,sw3,sw5,sw145]
  | 4 => [sw0,sw1,sw197,sw2,sw3,sw5,sw145]
  | 5 => [sw0,sw1,sw196,sw2,sw198,sw3,sw5]
  | 6 => [sw0,sw199,sw196,sw2,sw3,sw5,sw145]
  | 7 => [sw0,sw1,sw200,sw2,sw3,sw5,sw145]
  | 8 => [sw0,sw201,sw196,sw2,sw3,sw5,sw145]
  | 9 => [sw0,sw1,sw202,sw2,sw3,sw5,sw145]
  | 10 => [sw0,sw203,sw196,sw2,sw3,sw5,sw145]
  | 11 => [sw0,sw1,sw204,sw2,sw3,sw5,sw145]
  | 12 => [sw0,sw1,sw205,sw2,sw3,sw5,sw145]
  | 13 => [sw0,sw1,sw206,sw2,sw3,sw5,sw145]
  | 14 => [sw0,sw1,sw207,sw2,sw3,sw5,sw145]
  | 15 => [sw0,sw13,sw61,sw2,sw3,sw5,sw145]
  | 16 => [sw0,sw1,sw61,sw2,sw198,sw3,sw5]
  | 17 => [sw0,sw13,sw184,sw2,sw3,sw5,sw145]
  | 18 => [sw0,sw208,sw18,sw2,sw3,sw5,sw145]
  | 19 => [sw0,sw1,sw209,sw2,sw3,sw5,sw145]
  | 20 => [sw0,sw15,sw1,sw162,sw2,sw188,sw5]
  | 21 => [sw0,sw15,sw18,sw210,sw3,sw5,sw145]
  | 22 => [sw0,sw1,sw162,sw211,sw2,sw3,sw5]
  | 23 => [sw0,sw13,sw2,sw212,sw3,sw5,sw145]
  | 24 => [sw0,sw1,sw162,sw2,sw213,sw3,sw5]
  | 25 => [sw0,sw1,sw162,sw214,sw2,sw3,sw5]
  | 26 => [sw0,sw124,sw1,sw162,sw2,sw3,sw215]
  | 27 => [sw0,sw13,sw2,sw216,sw3,sw5,sw145]
  | 28 => [sw0,sw13,sw2,sw217,sw3,sw5,sw145]
  | 29 => [sw0,sw1,sw162,sw218,sw2,sw3,sw5]
  | 30 => [sw0,sw13,sw2,sw198,sw217,sw3,sw5]
  | 31 => [sw0,sw1,sw2,sw3,sw219,sw5,sw145]
  | 32 => [sw220,sw1,sw2,sw198,sw21,sw3,sw5]
  | 33 => [sw0,sw203,sw162,sw18,sw2,sw3,sw5]
  | 34 => [sw0,sw1,sw2,sw221,sw3,sw5,sw145]
  | 35 => [sw0,sw203,sw1,sw162,sw2,sw3,sw5]
  | 36 => [sw0,sw191,sw1,sw162,sw2,sw3,sw5]
  | 37 => [sw0,sw191,sw1,sw2,sw198,sw3,sw5]
  | 38 => [sw0,sw1,sw162,sw2,sw222,sw5]
  | 39 => [sw0,sw223,sw1,sw2,sw198,sw3,sw5]
  | 40 => [sw0,sw1,sw162,sw2,sw224,sw5]
  | 41 => [sw0,sw1,sw162,sw2,sw221,sw3,sw5]
  | 42 => [sw0,sw201,sw1,sw162,sw2,sw3,sw5]
  | 43 => [sw0,sw1,sw2,sw3,sw225,sw5]
  | 44 => [sw0,sw1,sw162,sw2,sw3,sw107,sw5]
  | 45 => [sw1,sw172,sw21,sw210,sw3,sw5,sw145]
  | 46 => [sw0,sw1,sw226,sw2,sw3,sw5,sw145]
  | 47 => [sw0,sw1,sw227,sw2,sw3,sw5]
  | 48 => [sw0,sw1,sw228,sw2,sw3,sw5,sw145]
  | 49 => [sw0,sw15,sw1,sw116,sw3,sw5,sw145,sw187]
  | 50 => [sw0,sw15,sw1,sw158,sw116,sw3,sw5,sw145]
  | 51 => [sw0,sw189,sw15,sw1,sw116,sw3,sw5,sw145]
  | 52 => [sw0,sw15,sw1,sw116,sw3,sw5,sw145,sw229]
  | 53 => [sw0,sw15,sw163,sw1,sw116,sw3,sw5,sw145]
  | 54 => [sw0,sw203,sw61,sw2,sw3,sw5,sw145]
  | 55 => [sw0,sw1,sw230,sw2,sw3,sw5,sw145]
  | 56 => [sw0,sw1,sw231,sw2,sw3,sw5,sw145,sw229]
  | 57 => [sw0,sw15,sw231,sw8,sw3,sw5,sw145]
  | 58 => [sw117,sw0,sw15,sw1,sw146,sw2,sw3,sw5]
  | 59 => [sw0,sw15,sw1,sw232,sw2,sw3,sw5,sw145]
  | 60 => [sw117,sw15,sw1,sw170,sw2,sw3,sw5,sw145]
  | 61 => [sw117,sw0,sw15,sw1,sw2,sw3,sw171,sw145]
  | 62 => [sw0,sw15,sw1,sw233,sw2,sw3,sw5,sw145]
  | 63 => [sw0,sw1,sw234,sw2,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st7_1 : Nat → List Nat
  | 0 => [sw0,sw1,sw235,sw2,sw188,sw5,sw145]
  | 1 => [sw0,sw15,sw235,sw8,sw3,sw5,sw145]
  | 2 => [sw0,sw236,sw1,sw2,sw42,sw3,sw145]
  | 3 => [sw0,sw15,sw183,sw8,sw3,sw5,sw145]
  | 4 => [sw0,sw15,sw183,sw3,sw5,sw145]
  | 5 => [sw0,sw15,sw8,sw42,sw3,sw75,sw145]
  | 6 => [sw0,sw15,sw8,sw38,sw5,sw145]
  | 7 => [sw0,sw15,sw199,sw2,sw42,sw3,sw145]
  | 8 => [sw0,sw1,sw2,sw3,sw179,sw75,sw145]
  | 9 => [sw0,sw1,sw2,sw237,sw5,sw145]
  | 10 => [sw0,sw1,sw2,sw183,sw42,sw3,sw145]
  | 11 => [sw0,sw184,sw185,sw8,sw3,sw5,sw145]
  | 12 => [sw0,sw208,sw184,sw2,sw3,sw5,sw145]
  | 13 => [sw0,sw1,sw144,sw2,sw3,sw5,sw145]
  | 14 => [sw0,sw1,sw184,sw2,sw185,sw3,sw5,sw177]
  | 15 => [sw0,sw1,sw185,sw8,sw3,sw186,sw145]
  | 16 => [sw0,sw1,sw2,sw238,sw3,sw186,sw145]
  | 17 => [sw154,sw0,sw208,sw8,sw3,sw5,sw145]
  | 18 => [sw154,sw0,sw1,sw185,sw8,sw3,sw5,sw177]
  | 19 => [sw154,sw0,sw191,sw184,sw2,sw3,sw5]
  | 20 => [sw154,sw0,sw1,sw214,sw2,sw3,sw5]
  | 21 => [sw0,sw1,sw144,sw2,sw3,sw186,sw145]
  | 22 => [sw154,sw0,sw15,sw8,sw3,sw186,sw145]
  | 23 => [sw0,sw15,sw8,sw3,sw186,sw145]
  | 24 => [sw0,sw1,sw2,sw182,sw8,sw3,sw186]
  | 25 => [sw0,sw1,sw2,sw239,sw3,sw186,sw145]
  | 26 => [sw0,sw1,sw144,sw2,sw3,sw5,sw187]
  | 27 => [sw154,sw0,sw15,sw8,sw3,sw5,sw187]
  | 28 => [sw154,sw0,sw144,sw8,sw3,sw5,sw145]
  | 29 => [sw0,sw1,sw144,sw2,sw188,sw5,sw145]
  | 30 => [sw0,sw189,sw1,sw144,sw2,sw3,sw5]
  | 31 => [sw0,sw15,sw144,sw8,sw3,sw5,sw145]
  | 32 => [sw0,sw15,sw1,sw146,sw2,sw3,sw5]
  | 33 => [sw0,sw1,sw144,sw8,sw3,sw5,sw145]
  | 34 => [sw0,sw144,sw8,sw3,sw5,sw145]
  | 35 => [sw0,sw163,sw1,sw144,sw2,sw3,sw5]
  | 36 => [sw0,sw1,sw146,sw144,sw2,sw3,sw5]
  | 37 => [sw0,sw1,sw144,sw2,sw42,sw3,sw5,sw145]
  | 38 => [sw0,sw1,sw144,sw2,sw3,sw5,sw177]
  | 39 => [sw154,sw0,sw15,sw8,sw188,sw5,sw145]
  | 40 => [sw154,sw15,sw1,sw170,sw2,sw3,sw5]
  | 41 => [sw154,sw0,sw15,sw1,sw2,sw3,sw171]
  | 42 => [sw154,sw0,sw189,sw15,sw8,sw3,sw5]
  | 43 => [sw154,sw0,sw15,sw163,sw8,sw3,sw5]
  | 44 => [sw240,sw0,sw15,sw8,sw3,sw5,sw145]
  | 45 => [sw154,sw0,sw15,sw84,sw8,sw3,sw5,sw145]
  | 46 => [sw154,sw0,sw15,sw182,sw8,sw3,sw5]
  | 47 => [sw154,sw0,sw15,sw8,sw42,sw3,sw5,sw145]
  | 48 => [sw154,sw0,sw15,sw8,sw3,sw5,sw177]
  | 49 => [sw154,sw15,sw1,sw172,sw2,sw3,sw5]
  | 50 => [sw0,sw15,sw1,sw2,sw3,sw178,sw5,sw145]
  | 51 => [sw154,sw0,sw1,sw2,sw3,sw179,sw5,sw145]
  | 52 => [sw154,sw0,sw15,sw1,sw2,sw42,sw3,sw177]
  | 53 => [sw154,sw0,sw241,sw1,sw2,sw3,sw5]
  | 54 => [sw154,sw0,sw15,sw191,sw2,sw3,sw5]
  | 55 => [sw154,sw1,sw172,sw2,sw8,sw3,sw5]
  | 56 => [sw154,sw1,sw2,sw8,sw174,sw3,sw5,sw145]
  | 57 => [sw154,sw0,sw1,sw2,sw84,sw182,sw3,sw5]
  | 58 => [sw154,sw1,sw2,sw8,sw175,sw3,sw5]
  | 59 => [sw0,sw1,sw2,sw8,sw3,sw178,sw5,sw145]
  | 60 => [sw154,sw0,sw1,sw2,sw8,sw42,sw3,sw177]
  | 61 => [sw154,sw0,sw1,sw2,sw180,sw3,sw5]
  | 62 => [sw0,sw163,sw1,sw242,sw2,sw3,sw5]
  | 63 => [sw154,sw163,sw1,sw243,sw2,sw3,sw5]
  | _ => []
noncomputable def s27_st7_2 : Nat → List Nat
  | 0 => [sw154,sw163,sw1,sw2,sw244,sw3,sw5]
  | 1 => [sw154,sw0,sw1,sw2,sw245,sw3,sw5]
  | 2 => [sw0,sw1,sw2,sw3,sw178,sw177]
  | 3 => [sw154,sw0,sw191,sw1,sw2,sw42,sw3]
  | 4 => [sw154,sw191,sw1,sw246,sw2,sw3,sw5]
  | 5 => [sw0,sw15,sw247,sw8,sw3,sw5,sw145]
  | 6 => [sw0,sw248,sw2,sw239,sw3,sw5,sw145]
  | 7 => [sw1,sw158,sw2,sw3,sw249,sw145]
  | 8 => [sw0,sw1,sw2,sw188,sw249,sw145]
  | 9 => [sw0,sw15,sw8,sw3,sw249,sw145]
  | 10 => [sw0,sw1,sw158,sw2,sw3,sw5,sw250]
  | 11 => [sw1,sw158,sw2,sw3,sw5,sw250]
  | 12 => [sw0,sw1,sw2,sw188,sw5,sw250]
  | 13 => [sw0,sw15,sw8,sw3,sw5,sw250]
  | 14 => [sw140,sw1,sw146,sw158,sw2,sw3,sw5]
  | 15 => [sw0,sw15,sw158,sw8,sw188,sw5,sw145]
  | 16 => [sw0,sw15,sw1,sw146,sw2,sw188,sw5]
  | 17 => [sw0,sw1,sw146,sw158,sw2,sw188,sw5]
  | 18 => [sw251,sw1,sw158,sw2,sw3,sw5,sw145]
  | 19 => [sw0,sw158,sw8,sw3,sw5,sw145,sw229]
  | 20 => [sw0,sw1,sw146,sw2,sw3,sw5,sw229]
  | 21 => [sw0,sw15,sw1,sw146,sw8,sw3,sw5]
  | 22 => [sw181,sw15,sw158,sw8,sw3,sw5,sw145]
  | 23 => [sw0,sw15,sw197,sw8,sw3,sw5,sw145]
  | 24 => [sw0,sw15,sw146,sw158,sw8,sw3,sw5]
  | 25 => [sw0,sw15,sw146,sw8,sw3,sw5,sw145]
  | 26 => [sw0,sw15,sw146,sw8,sw3,sw5]
  | 27 => [sw0,sw15,sw158,sw8,sw42,sw3,sw5,sw145]
  | 28 => [sw0,sw15,sw1,sw252,sw146,sw2,sw3,sw5]
  | 29 => [sw15,sw1,sw146,sw170,sw2,sw3,sw5]
  | 30 => [sw0,sw15,sw1,sw146,sw2,sw3,sw173]
  | 31 => [sw0,sw15,sw1,sw146,sw2,sw42,sw3,sw5]
  | 32 => [sw0,sw1,sw158,sw2,sw3,sw179,sw5,sw145]
  | 33 => [sw0,sw15,sw158,sw8,sw3,sw5,sw145]
  | 34 => [sw181,sw1,sw158,sw2,sw3,sw5,sw145]
  | 35 => [sw0,sw1,sw146,sw2,sw8,sw3,sw5]
  | 36 => [sw0,sw1,sw158,sw210,sw3,sw5,sw145]
  | 37 => [sw220,sw1,sw158,sw2,sw3,sw5,sw145]
  | 38 => [sw0,sw15,sw253,sw8,sw3,sw5,sw145]
  | 39 => [sw0,sw1,sw254,sw2,sw188,sw5,sw145]
  | 40 => [sw1,sw254,sw2,sw188,sw5,sw145]
  | 41 => [sw0,sw1,sw2,sw188,sw5,sw255]
  | 42 => [sw0,sw8,sw188,sw5,sw256,sw145]
  | 43 => [sw181,sw0,sw15,sw8,sw188,sw5,sw145]
  | 44 => [sw0,sw15,sw182,sw8,sw188,sw5,sw145]
  | 45 => [sw0,sw15,sw254,sw8,sw3,sw5,sw145]
  | 46 => [sw15,sw254,sw8,sw3,sw5,sw145]
  | 47 => [sw0,sw15,sw8,sw3,sw5,sw255]
  | 48 => [sw257,sw0,sw15,sw8,sw3,sw5,sw145]
  | 49 => [sw0,sw15,sw84,sw8,sw3,sw256,sw145]
  | 50 => [sw0,sw15,sw258,sw8,sw3,sw5,sw145]
  | 51 => [sw0,sw1,sw170,sw2,sw3,sw5,sw229]
  | 52 => [sw0,sw15,sw170,sw8,sw3,sw5,sw145]
  | 53 => [sw1,sw170,sw2,sw3,sw5,sw229]
  | 54 => [sw15,sw170,sw8,sw3,sw5,sw145]
  | 55 => [sw15,sw1,sw259,sw170,sw2,sw3,sw5,sw145]
  | 56 => [sw0,sw15,sw8,sw3,sw171,sw145]
  | 57 => [sw1,sw170,sw2,sw8,sw3,sw5,sw145]
  | 58 => [sw251,sw0,sw15,sw8,sw3,sw5,sw145]
  | 59 => [sw0,sw15,sw182,sw8,sw3,sw5,sw229]
  | 60 => [sw0,sw15,sw260,sw8,sw3,sw5,sw145]
  | 61 => [sw0,sw15,sw243,sw8,sw3,sw5,sw145]
  | 62 => [sw0,sw15,sw172,sw8,sw3,sw5,sw145]
  | 63 => [sw181,sw0,sw15,sw88,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st7_3 : Nat → List Nat
  | 0 => [sw181,sw0,sw15,sw84,sw3,sw5,sw145]
  | 1 => [sw181,sw0,sw15,sw8,sw3,sw5,sw145,sw177]
  | 2 => [sw0,sw15,sw88,sw182,sw3,sw5,sw145]
  | 3 => [sw0,sw15,sw8,sw174,sw3,sw5,sw145]
  | 4 => [sw0,sw15,sw84,sw182,sw3,sw5,sw145]
  | 5 => [sw0,sw15,sw84,sw8,sw3,sw145,sw177]
  | 6 => [sw0,sw15,sw8,sw175,sw3,sw5,sw145]
  | 7 => [sw0,sw15,sw182,sw8,sw3,sw5,sw177]
  | 8 => [sw0,sw15,sw8,sw3,sw27,sw5,sw145]
  | 9 => [sw0,sw15,sw8,sw3,sw179,sw5,sw145]
  | 10 => [sw0,sw8,sw3,sw179,sw5,sw145]
  | 11 => [sw0,sw15,sw8,sw3,sw5,sw261]
  | 12 => [sw0,sw15,sw8,sw42,sw3,sw145,sw177]
  | 13 => [sw0,sw15,sw8,sw3,sw262,sw5,sw145]
  | 14 => [sw0,sw15,sw8,sw3,sw263,sw5,sw145]
  | 15 => [sw264,sw0,sw15,sw8,sw3,sw5,sw145]
  | 16 => [sw0,sw15,sw180,sw8,sw3,sw5,sw145]
  | 17 => [sw0,sw15,sw180,sw3,sw5,sw145]
  | 18 => [sw0,sw15,sw8,sw222,sw5,sw145]
  | 19 => [sw0,sw1,sw2,sw3,sw179,sw145,sw177]
  | 20 => [sw0,sw241,sw1,sw2,sw42,sw3,sw145]
  | 21 => [sw0,sw15,sw191,sw2,sw42,sw3,sw145]
  | 22 => [sw0,sw1,sw2,sw265,sw5,sw145]
  | 23 => [sw181,sw1,sw2,sw174,sw3,sw5,sw145]
  | 24 => [sw181,sw0,sw1,sw2,sw84,sw3,sw145,sw177]
  | 25 => [sw181,sw1,sw243,sw2,sw3,sw5,sw145]
  | 26 => [sw0,sw1,sw2,sw3,sw266,sw5,sw145]
  | 27 => [sw0,sw1,sw2,sw182,sw174,sw3,sw5,sw145]
  | 28 => [sw0,sw1,sw2,sw8,sw174,sw3,sw145,sw177]
  | 29 => [sw0,sw1,sw2,sw84,sw182,sw3,sw177]
  | 30 => [sw0,sw1,sw2,sw182,sw222,sw5]
  | 31 => [sw0,sw1,sw2,sw193,sw3,sw5,sw145]
  | 32 => [sw0,sw1,sw2,sw180,sw42,sw3,sw145]
  | 33 => [sw220,sw1,sw2,sw267,sw3,sw5,sw145]
  | 34 => [sw0,sw203,sw74,sw2,sw3,sw5,sw145]
  | 35 => [sw0,sw1,sw268,sw2,sw3,sw5,sw145]
  | 36 => [sw0,sw201,sw1,sw269,sw2,sw3,sw5]
  | _ => []
noncomputable def s27_st7 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s27_st7_0 (i % 64)
  | 1 => s27_st7_1 (i % 64)
  | 2 => s27_st7_2 (i % 64)
  | 3 => s27_st7_3 (i % 64)
  | _ => []
noncomputable def s27_h7_0 : Nat → List (List Nat)
  | 0 => [[],[],[11],[0,10],[6],[],[],[6],[4,5],[6],[],[12],[11],[14],[],[2,0,6],[],[11],[1,6],[15,16],[6]]
  | 1 => [[],[],[],[],[],[],[],[13],[],[14],[16],[],[],[],[20],[],[],[],[2000],[],[]]
  | 2 => [[],[],[],[],[10],[],[],[],[10],[],[16],[5],[],[],[],[23],[14],[10],[],[],[]]
  | 3 => [[],[4],[],[],[],[],[],[5],[],[],[16],[4],[31],[32],[],[],[],[],[],[],[]]
  | 4 => [[],[0,4],[],[],[],[],[4,0],[],[],[],[],[5,0],[11,1],[22,2],[15,3],[],[],[],[],[],[]]
  | 5 => [[],[16,10],[],[],[],[],[],[34],[18],[],[],[30],[15,18],[31,16],[32,20],[18],[],[],[],[],[]]
  | 6 => [[],[4],[],[],[],[],[],[13],[],[],[16],[14],[],[],[20],[],[],[],[33],[],[]]
  | 7 => [[],[0,4],[],[],[],[],[2,0],[14],[],[],[],[13,4],[11,1],[5,0],[15,3],[],[],[],[33],[],[]]
  | 8 => [[],[19],[],[],[],[],[],[5],[],[],[16],[4],[19],[],[20],[],[],[],[],[],[]]
  | 9 => [[],[0,4],[],[],[],[],[2,0],[],[],[],[],[5,4],[11,1],[5,2],[15,3],[],[],[],[],[],[]]
  | 10 => [[],[4],[10],[],[],[],[],[5],[],[],[13],[4],[16],[24],[],[],[],[],[],[],[]]
  | 11 => [[],[0,4],[10],[],[],[],[3,0],[],[],[],[],[5,4],[11,1],[22,2],[5,3],[],[],[],[],[],[]]
  | 12 => [[],[0,4],[],[],[],[16],[2,0],[14],[],[],[16],[13,4],[11,1],[5,2],[5,3],[],[],[],[16],[],[]]
  | 13 => [[],[0,4],[],[],[],[],[2,0,14],[],[],[],[],[13,4],[11,1],[5,14],[15,3],[],[],[],[47],[],[]]
  | 14 => [[],[0,4],[],[],[],[16],[2,14],[14],[],[],[16],[13,4],[11,1],[5,2],[5,3],[],[],[],[16],[],[]]
  | 15 => [[0],[4],[],[],[],[],[],[5],[],[21],[16],[19],[30],[32],[],[],[],[],[31],[],[]]
  | 16 => [[16],[16,10],[18],[],[],[],[],[31],[18],[],[41],[31],[15,18],[30,16],[32,20],[],[],[],[],[],[31]]
  | 17 => [[0],[4],[],[],[],[],[],[0],[5],[],[8],[19],[31],[32],[29],[],[],[],[],[],[]]
  | 18 => [[],[],[],[],[6],[],[],[4],[4],[],[],[10],[31],[6],[10],[],[],[],[],[],[]]
  | 19 => [[],[0,4],[],[],[],[],[4,0],[25],[],[],[],[5,0],[11,1],[22,2],[68],[],[],[],[],[],[]]
  | 20 => [[8,10],[],[],[],[],[],[],[8,74],[],[],[8,61],[],[5],[],[],[],[],[],[],[],[5]]
  | 21 => [[],[],[],[],[],[],[],[],[4],[],[],[10],[31],[6],[10],[],[],[],[],[],[]]
  | 22 => [[],[10],[16,10],[],[],[],[8],[8,5],[36],[],[],[],[51],[],[63],[5,15],[23,5],[32,20],[],[],[]]
  | 23 => [[],[],[10],[],[],[],[5],[],[5],[],[],[4],[],[],[],[31],[6],[],[],[],[]]
  | 24 => [[],[],[],[16,10],[],[],[],[8],[8,5],[],[],[],[15,80],[],[80],[],[33],[],[23,5],[5,20],[]]
  | 25 => [[16],[16],[16,10],[],[],[],[8],[8,5],[],[],[],[],[2002],[16],[],[51,80],[23,5],[5,15],[],[],[32]]
  | 26 => [[32],[32],[17],[],[],[],[],[],[80],[32],[],[],[],[],[],[],[33],[],[],[],[23,20]]
  | 27 => [[13],[],[10],[],[],[],[5],[],[],[],[],[4],[],[],[],[31],[32],[],[],[],[]]
  | 28 => [[],[],[10],[],[],[],[],[],[],[],[],[19],[],[],[],[31],[32],[29],[],[],[]]
  | 29 => [[],[],[16,10],[],[],[],[],[8,5],[],[],[],[],[],[],[],[5,15],[23,5],[32,20],[],[],[]]
  | 30 => [[],[],[],[10],[],[],[],[],[],[],[],[],[19],[],[],[],[],[],[31],[32],[]]
  | 31 => [[32],[],[],[0,10],[],[],[31],[6],[4,6],[6],[],[31],[5,19],[],[],[2,1],[],[],[32],[15,3],[6]]
  | 32 => [[],[],[],[],[],[],[],[],[25],[],[],[],[],[],[],[],[],[],[2004],[43],[]]
  | 33 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10],[2009],[84],[],[],[]]
  | 34 => [[],[],[0,10],[],[],[20],[],[3,5],[],[],[33],[2,15],[],[],[20],[11,1],[19,2],[20],[32],[33],[]]
  | 35 => [[8,10],[10],[],[],[],[],[],[5,36],[5,15],[8,5],[8,20],[36],[36],[8],[8],[],[],[],[],[],[]]
  | 36 => [[8,10],[8],[3],[],[],[],[],[5,20],[8,80],[8,5],[5,15],[20],[8],[],[],[],[],[],[],[],[33]]
  | 37 => [[10,30],[10],[],[3],[],[],[],[10,19],[10,20],[10,16],[10,15],[10],[20],[],[],[],[],[],[],[],[41]]
  | 38 => [[8,23],[16,20],[16,41],[16],[16,20],[8,20],[8,23],[8,16],[8,20],[20],[20,16],[20],[23],[20],[20]]
  | 39 => [[10,30],[10],[],[8],[],[],[],[10,19],[10,20],[10,16],[10,15],[10],[20],[],[],[],[],[],[],[],[41]]
  | 40 => [[23],[20],[41],[23],[20],[20],[23],[23],[20,23],[20],[20,23],[20],[23],[20],[20]]
  | 41 => [[],[20],[],[16,10],[],[],[33],[],[8,5],[],[],[20],[],[33],[],[20],[],[],[23,5],[20],[32]]
  | 42 => [[8,10],[8],[],[],[],[],[],[8,20],[5,32],[8,5],[5,20],[8],[33],[33],[],[],[],[20],[],[],[]]
  | 43 => [[23],[32],[23],[32],[32],[23],[23],[23],[23],[23,45],[2006],[32],[23],[23],[32]]
  | 44 => [[],[],[32],[],[16,10],[],[],[23],[23],[8,5],[],[80],[],[15,80],[41],[23],[],[32],[20,5],[],[32]]
  | 45 => [[],[],[],[],[],[],[10],[],[],[],[10],[10],[],[],[10],[],[],[],[],[],[]]
  | 46 => [[],[0,4],[32],[],[],[],[4,0],[23],[23],[],[],[5,23],[11,1],[5,2],[15,3],[23],[32],[],[],[],[]]
  | 47 => [[8,23],[16,32],[16,32],[16],[16,32],[8,23],[8,23],[8,16],[8,23],[2008,2010],[23],[32],[23],[32],[23]]
  | 48 => [[],[0,4],[16],[],[],[],[4,0],[],[],[],[],[5,11],[11,1],[22,2],[5,3],[],[],[],[23],[],[]]
  | 49 => [[],[],[],[],[],[53],[],[],[],[],[],[16],[18],[88],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 50 => [[53],[],[],[],[],[],[],[],[],[],[],[],[],[],[29],[],[],[],[],[],[],[10000],[],[],[],[],[],[]]
  | 51 => [[10064],[],[],[],[],[],[],[],[],[],[19],[10128],[],[],[],[],[],[2012],[80],[],[],[],[],[],[],[],[],[]]
  | 52 => [[],[],[],[],[],[],[53],[],[],[16],[],[2012],[],[36],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 53 => [[],[],[],[],[],[],[],[16],[],[],[],[],[16],[],[19],[],[],[],[5],[],[],[],[],[],[],[],[],[]]
  | 54 => [[0],[4],[],[],[],[],[],[5],[],[21],[16],[19],[16],[24],[],[],[],[],[31],[],[]]
  | 55 => [[],[0,4],[],[],[],[],[3,0],[],[],[],[],[5,15],[11,1],[22,2],[5,3],[],[],[],[31],[],[]]
  | 56 => [[],[],[],[],[],[],[53],[16],[2014],[],[],[],[],[16],[4],[],[74],[11,3],[],[],[],[],[],[],[],[],[],[]]
  | 57 => [[25],[5,4],[23],[],[],[],[],[],[91],[33],[2014],[23],[23,91],[33],[80,8],[23],[],[],[23],[],[]]
  | 58 => [[],[8,92],[10001],[],[10000],[],[],[18],[],[],[],[],[],[],[],[],[44],[],[],[2004],[],[],[],[],[],[],[],[]]
  | 59 => [[],[],[4],[],[],[],[],[],[4,11],[],[44],[],[2012],[5],[2004],[],[],[],[11],[4],[],[],[],[],[],[],[],[]]
  | 60 => [[4,2013],[10065],[],[10064],[],[],[],[],[],[],[44],[],[2012],[],[2004],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 61 => [[],[4,2013],[10129],[10128],[],[],[],[],[],[],[],[],[],[],[],[44],[],[63],[2004],[],[],[],[],[],[],[],[],[]]
  | 62 => [[],[],[],[],[],[],[],[],[4,16],[],[16],[],[16],[5],[23],[],[],[],[19],[],[],[],[],[],[],[],[],[]]
  | 63 => [[],[0,4],[],[],[],[],[3,0],[],[],[],[],[5,18],[11,1],[22,2],[5,3],[],[],[],[31],[],[]]
  | _ => []
noncomputable def s27_h7_1 : Nat → List (List Nat)
  | 0 => [[],[6],[],[],[],[],[4,5],[6,14,61],[],[],[],[5,12],[61],[6],[44,8],[],[],[],[61],[],[]]
  | 1 => [[],[6],[],[],[],[],[],[],[6,33,61],[],[79],[33],[23,5],[6],[79],[],[33],[],[],[],[]]
  | 2 => [[22,6],[],[],[],[96],[],[],[],[6,12],[6],[6,16],[],[],[6],[],[],[14],[],[],[79],[79]]
  | 3 => [[6],[5,10],[2001],[],[],[],[4,6],[],[6],[6],[],[],[23,5],[5,6],[79],[33],[6],[79],[33],[],[6]]
  | 4 => [[6],[2001],[33,10],[6],[79],[6],[6],[6],[6],[33,61],[6],[79],[6,10192],[33,61],[6]]
  | 5 => [[6],[],[],[33],[],[],[],[6,33,10256],[6],[6],[],[],[33],[33,6,10192],[],[],[],[33,79],[6],[33],[6]]
  | 6 => [[6],[23],[23],[6],[79],[],[6],[6],[6],[23],[6],[23],[6],[23],[6]]
  | 7 => [[32,6],[],[],[],[97],[],[2],[],[97],[6],[6],[6],[],[6],[],[],[14],[],[],[79],[79]]
  | 8 => [[],[],[89],[],[],[],[6,14,10256],[6],[],[6],[],[14],[],[6],[],[2,6],[6],[79],[2016,6,12],[16],[6]]
  | 9 => [[6],[14],[2013],[6],[79],[6],[6],[6],[6],[14],[6],[14],[6,89],[79],[6]]
  | 10 => [[],[],[22],[],[33],[],[6,14,10192],[2],[33],[33],[],[2],[33],[57],[],[12],[61],[16],[],[33,79,95],[33]]
  | 11 => [[],[],[],[],[],[25],[69,25,10320],[0,25],[],[],[44],[0,25],[],[],[25],[12],[],[25],[],[],[10384]]
  | 12 => [[0],[4],[],[],[],[],[],[8,0],[8,5],[],[8],[19],[31],[57],[74],[],[],[],[],[],[8]]
  | 13 => [[],[0,4],[],[],[],[8],[4,0],[8,25,10320],[],[],[8],[5,0],[11,1],[22,2],[74],[],[],[34],[],[],[8]]
  | 14 => [[],[],[],[],[],[],[],[],[10384],[8],[],[],[2007],[34],[8],[],[],[2007],[],[],[],[2017],[],[],[2017],[],[],[]]
  | 15 => [[],[],[0],[],[],[],[6,25],[],[],[],[],[0,6],[],[],[25],[12],[100],[25,15],[100],[],[]]
  | 16 => [[],[],[0,25],[],[],[],[],[],[],[],[],[],[],[],[],[21,12],[72,2],[25,15],[101],[],[]]
  | 17 => [[],[4,25,8,10320],[25],[25,19],[25,6],[],[],[],[],[],[8],[],[8],[],[8],[],[],[25],[],[],[8]]
  | 18 => [[],[10384],[],[15],[],[],[],[],[],[],[],[],[],[8],[],[],[],[],[8],[],[],[],[],[],[2018],[],[],[]]
  | 19 => [[],[],[],[2007],[],[16],[49],[3],[],[],[],[],[],[],[],[34],[],[],[],[],[16]]
  | 20 => [[],[8],[],[2007],[16],[16],[16],[10,32],[],[],[],[3],[],[],[],[34],[],[15],[],[],[16]]
  | 21 => [[],[0,6],[],[],[],[53],[6,0],[69,25,10448],[],[79],[74],[14,0],[21,12],[72,2],[74],[],[79],[74],[79],[],[79]]
  | 22 => [[],[6,25,79,10448],[25],[25,102],[],[],[],[],[],[],[25],[],[79],[],[79],[],[79],[25],[79],[],[79]]
  | 23 => [[6],[25],[25,102],[6],[25,79],[],[6],[6],[6],[2001],[6],[79,10512],[6],[79],[6]]
  | 24 => [[],[],[],[18,25],[],[],[69,25,10512],[],[],[],[],[],[],[],[],[],[],[],[44],[95],[95]]
  | 25 => [[],[],[0,32],[],[],[],[14],[],[],[14],[],[12,6],[],[],[],[21],[14],[15,16],[14],[],[]]
  | 26 => [[8],[0,8],[10],[53],[53],[],[],[8,25,10576],[],[],[8],[],[],[],[2005,18],[],[],[34],[],[],[8]]
  | 27 => [[],[25,8,10576],[],[],[25],[],[8],[10],[25],[25],[],[],[8],[],[8],[],[],[25],[],[],[8]]
  | 28 => [[],[],[25],[25,102],[25,79,10448],[],[],[],[],[],[25],[25],[],[],[80],[],[],[25],[],[],[2005]]
  | 29 => [[],[8],[],[74],[],[8],[4,5],[8,34,10640],[],[],[8],[5,12],[74],[33,6],[74],[],[],[34],[74],[74],[8]]
  | 30 => [[10,10704],[],[8],[],[],[],[],[],[],[8],[8,79,10768],[],[8,34,10832],[],[],[],[],[],[],[],[]]
  | 31 => [[8,2004],[8],[],[],[],[8],[],[],[8,102,10640],[8,79],[8,10832],[2000],[23,5],[33,6],[2005,10896],[],[],[2007],[],[],[8]]
  | 32 => [[8,10],[],[8],[],[],[],[],[8,74],[],[8,44],[8,20],[],[8,34,10896],[],[],[],[],[74],[],[],[]]
  | 33 => [[8,69],[],[],[],[],[8],[4,8,69],[],[8,69],[8,69],[8,10960],[69],[],[],[103],[],[],[69],[],[],[8]]
  | 34 => [[25,2004],[25],[25,102],[25,79],[25,8,10576],[2007,11024],[2004,102],[2005],[80,11088,8],[2004],[11152,25],[80,11216],[2023],[80,8],[79,11280]]
  | 35 => [[10,11344],[10],[3],[],[],[],[],[8],[8],[],[79],[74],[8,80,10960],[8],[8],[],[],[],[],[],[]]
  | 36 => [[],[10,74,10704],[18,10],[],[],[],[8],[8,15],[103,80,11088],[],[],[],[34],[],[74,79,11408],[34,15],[41,44],[32,20],[],[],[]]
  | 37 => [[],[],[],[],[],[],[],[],[2023],[],[],[],[],[],[11,11472],[11],[22],[20],[],[],[],[],[],[],[8],[],[],[11536]]
  | 38 => [[],[3],[],[],[79],[8],[],[8,34,11280],[],[],[8,11600],[],[16],[79],[2005,32],[],[],[34,11601],[11536],[8],[]]
  | 39 => [[],[4,102,8,10640],[102,5],[102],[33,79],[],[],[],[102],[],[8],[],[],[79],[8],[],[],[102],[102],[102],[8]]
  | 40 => [[8,74,10704],[],[],[],[],[74],[],[8,10],[],[8,44],[8,20],[],[8,34,11664],[],[],[],[],[],[],[],[]]
  | 41 => [[],[8,74,10768],[],[],[],[74],[8,10],[],[],[],[],[],[],[8,44],[8,17],[8,34,11728],[],[],[],[],[]]
  | 42 => [[],[80,10896],[80,8,10832],[],[],[79],[10,11664],[],[],[],[],[],[],[8],[8,79,11728],[],[8],[],[],[],[]]
  | 43 => [[],[69,8,10960],[69,5],[],[],[69],[],[10,11792],[],[],[],[8],[],[8],[],[],[],[79],[],[],[]]
  | 44 => [[],[4,25,2000,11024],[],[23,25,5],[25,6],[],[],[25],[],[],[],[],[102],[],[],[102],[2020],[],[],[],[2021]]
  | 45 => [[],[11152],[25,2001],[2020],[],[6],[],[],[11856],[],[],[],[],[],[],[],[],[],[],[],[],[8],[],[],[2025],[],[],[2022]]
  | 46 => [[],[25,2007,11216],[25,5],[25],[23],[25,79,10512],[],[10,80,11920],[25],[],[],[8],[],[102],[],[],[],[79],[102],[2025],[]]
  | 47 => [[],[2023],[],[23,11984],[23],[6],[],[],[],[],[],[],[],[],[12048],[],[],[],[],[],[],[],[],[],[8],[],[],[12112]]
  | 48 => [[],[2005,11280],[2021],[61],[79],[],[],[],[],[79],[8],[],[8],[8],[8],[],[2022],[2026,8,12176],[12112],[8],[]]
  | 49 => [[8,74,11344],[],[],[],[],[74],[],[8,10],[],[8,16,44],[8,20],[],[8,51,11792],[],[],[],[],[],[],[],[]]
  | 50 => [[],[],[],[],[],[],[],[],[],[12],[4,11472],[24],[20],[11984],[],[4],[],[],[],[13],[],[],[6],[],[],[6],[8],[12240]]
  | 51 => [[],[],[],[11],[0,11472],[6],[],[],[],[],[0],[],[],[12048],[],[],[],[],[],[],[],[],[8],[],[],[12],[15],[12304]]
  | 52 => [[],[11536],[],[],[12240],[],[],[],[],[],[],[],[],[],[],[12304],[16],[2006],[12112],[],[],[2007],[],[],[2017],[],[],[]]
  | 53 => [[],[32,8],[],[],[],[79],[10,30],[],[],[],[],[],[],[8],[8,15],[],[],[],[],[],[2006]]
  | 54 => [[],[2005,11600],[],[],[],[79],[8],[8],[],[],[],[3],[],[8],[],[8],[],[],[],[],[2007]]
  | 55 => [[44],[],[44],[15,44],[],[44],[],[8,51,11792],[],[],[],[],[18,10],[],[],[],[],[],[41,16],[32,20],[]]
  | 56 => [[],[],[2021],[],[],[],[],[11856],[],[],[],[],[],[],[],[],[],[],[],[],[],[2027],[],[],[],[],[],[2022]]
  | 57 => [[],[],[],[2001],[5],[],[95],[],[],[2027],[32],[],[],[2025],[],[],[],[],[],[],[],[],[9],[],[],[],[95],[]]
  | 58 => [[25],[25],[15,25],[],[],[25],[10,25,11920],[],[],[],[],[],[],[],[],[18,10],[41,25],[32,20],[],[],[]]
  | 59 => [[],[],[],[],[],[],[],[11984],[],[],[5],[],[],[],[],[19],[],[],[12],[2004],[24],[20],[6],[],[],[6],[8],[12368]]
  | 60 => [[],[],[],[16],[12368],[],[],[],[],[],[],[],[],[12112],[],[],[],[],[],[],[],[],[24],[16],[12432],[],[],[]]
  | 61 => [[],[2025],[2018],[32],[],[95],[],[],[10,2026,30],[],[],[8,34,12176],[3],[],[],[3],[],[],[],[15],[12432]]
  | 62 => [[],[8],[3],[],[],[],[],[8],[],[],[8],[20],[8],[],[],[],[],[20],[],[],[47]]
  | 63 => [[30],[43],[],[],[],[43],[],[8,10,30],[8],[],[8,41],[8],[8],[],[],[],[],[],[],[],[104]]
  | _ => []
noncomputable def s27_h7_2 : Nat → List (List Nat)
  | 0 => [[30,10],[43],[],[],[],[43],[],[10],[10,30],[],[41],[],[],[],[],[],[],[],[],[],[104]]
  | 1 => [[],[20],[],[20],[],[20],[],[],[10,2006,30],[],[],[],[3],[],[],[17],[],[],[],[15],[104]]
  | 2 => [[16],[16],[16],[16],[16],[12240,12368],[16],[2028],[16,12496],[16],[2006],[16,12497],[16,41],[16],[]]
  | 3 => [[],[16],[16],[],[16,41,12496],[16],[16,41],[16],[],[],[16],[],[2006],[41],[16],[2007],[41],[16],[],[16],[]]
  | 4 => [[8,32],[49],[],[],[],[41],[],[],[8,2007],[8,16],[8,41],[8],[8],[],[],[],[],[],[],[],[41]]
  | 5 => [[8],[5,10],[10],[],[],[25],[4,8],[],[8],[],[8],[],[23,5],[33,6],[5,8],[2000],[79],[],[],[],[]]
  | 6 => [[],[],[],[],[],[41],[13],[],[],[14],[],[],[],[],[],[],[24],[],[],[],[]]
  | 7 => [[4],[4],[4],[4],[4],[13],[41],[6],[8,41],[13],[6],[8],[6],[8],[6]]
  | 8 => [[4],[12],[12],[6],[8],[4],[4],[4],[4],[12],[6],[8],[6,12],[8],[6]]
  | 9 => [[4],[25],[25,10],[6],[8],[],[4],[4],[4],[2000],[6],[8],[6],[8],[6]]
  | 10 => [[4],[],[13],[53,10],[6],[8],[4],[],[],[],[],[13],[114,10],[6],[10,8,18],[],[],[],[],[],[]]
  | 11 => [[4],[4],[4],[4],[4],[13],[2029],[6],[8,12560],[13],[6],[8],[6],[8],[6]]
  | 12 => [[4],[12],[12],[6],[8],[4],[4],[4],[4],[12],[6],[8],[6,12],[8],[6]]
  | 13 => [[4],[25],[25,10],[6],[8],[],[4],[4],[4],[2000],[6],[8],[6],[8],[6]]
  | 14 => [[],[8,2005,12560],[],[],[8],[8,41],[],[8],[],[],[],[],[],[],[79],[10],[2010],[79],[],[],[]]
  | 15 => [[4],[],[2000],[91],[6],[8],[],[],[],[6],[8],[2000,5],[91],[6],[10,8,12624],[],[],[],[91],[],[]]
  | 16 => [[8,10],[],[8],[],[74],[],[],[8,74],[],[],[8,79],[],[8,34,12624],[],[],[],[],[74],[],[],[74]]
  | 17 => [[8],[10],[],[34],[92],[10],[],[8,10],[],[],[],[],[],[],[2005],[34,10],[92],[2005],[],[],[92]]
  | 18 => [[4],[],[13],[],[53,6],[8],[0],[],[],[],[8],[0],[114],[24],[2005],[],[],[34],[],[],[8]]
  | 19 => [[],[2000],[],[6],[8],[8],[2000],[],[],[2004],[2004,8,10320],[],[],[2004],[2004],[],[],[],[6],[],[]]
  | 20 => [[],[4,8],[],[],[],[18,8],[4],[],[],[],[8],[13],[],[74,6],[],[],[],[34],[],[41,8],[32,8]]
  | 21 => [[],[8,10],[8],[],[],[],[],[103],[],[8],[],[8,103],[],[8,102],[8,79],[],[],[79],[],[],[]]
  | 22 => [[4],[],[],[],[6],[8],[],[],[2000],[],[2000],[10],[23],[],[2004],[2000],[2026],[],[],[],[]]
  | 23 => [[],[5,4],[10],[],[],[],[],[],[2000],[],[2000],[],[23,5],[33,6],[80,8],[2000],[2026],[],[],[],[]]
  | 24 => [[8],[10],[],[2004],[],[10],[2004],[],[],[10],[],[],[],[],[2004],[2004],[2004],[2005],[],[],[]]
  | 25 => [[],[8],[],[],[],[80,8],[4,8,80,10320],[],[8],[],[8],[80],[23,5],[33,79],[],[],[],[80],[],[80,8],[79]]
  | 26 => [[8,10],[80,10,12688],[2004],[2004],[2005],[8,2005,11088],[],[8,102,12624],[8,79],[80],[80,102],[80,79,12752],[2004],[2026],[12816,79]]
  | 27 => [[],[],[],[10],[],[6],[],[],[],[12880],[],[],[],[],[23,10],[23],[33],[12816],[],[],[],[],[],[],[8],[],[],[]]
  | 28 => [[2010],[],[],[],[],[],[],[],[8,92],[],[],[92],[],[10001],[],[2004],[],[],[],[10000],[],[],[],[],[],[],[],[]]
  | 29 => [[],[8,74,10704],[8,10],[],[8,44],[8,20],[],[],[8,34,12688],[],[],[],[],[],[74],[],[],[],[],[],[]]
  | 30 => [[18,32],[],[74],[],[],[],[],[15,79,74,11408],[],[41,74],[79],[],[79,80,12752],[],[79],[],[74],[],[],[79],[79]]
  | 31 => [[],[],[],[],[],[],[],[],[],[],[8,12944],[44],[32],[],[12816],[],[],[],[],[2030],[],[],[],[],[],[],[],[]]
  | 32 => [[],[],[],[],[53],[6],[],[],[12880],[],[],[],[],[],[11],[11,10],[],[12944],[],[],[],[],[4],[],[],[32],[],[]]
  | 33 => [[4],[],[29],[],[6],[8],[],[],[4],[],[8],[29],[23,5],[6],[10,8,10896],[],[],[],[],[],[]]
  | 34 => [[4],[],[13],[],[6],[8],[],[],[],[],[],[],[23],[],[30],[],[],[],[],[],[]]
  | 35 => [[],[30],[],[18,10],[],[],[44],[8,34,10896],[],[],[],[44],[15,44],[],[44],[],[],[],[41,44],[32,20],[]]
  | 36 => [[4],[],[54],[],[6],[8],[4],[],[],[],[],[54],[],[],[10],[],[],[],[],[],[]]
  | 37 => [[4],[],[13],[],[6],[4],[0],[],[],[],[],[0],[23],[24],[68],[],[],[],[],[],[]]
  | 38 => [[4],[],[23],[],[6],[8],[4],[],[4],[],[],[23],[23],[6],[8],[],[],[],[],[],[]]
  | 39 => [[4],[],[13],[48],[6],[8],[4],[],[],[],[],[13],[48],[6],[8],[],[],[],[48],[],[]]
  | 40 => [[4],[4],[4],[4],[4],[13],[48],[6],[8],[13],[6],[8],[6,48],[8],[6]]
  | 41 => [[4],[13],[16],[6],[8],[4],[4],[4],[4],[13],[6],[8],[6,16],[8],[6]]
  | 42 => [[61],[61],[6],[6],[79],[61],[6,61],[6,61],[61],[6,61],[6,61],[61],[],[6],[6]]
  | 43 => [[],[4,2000],[],[5],[33,6],[102,8],[2000],[5],[5],[],[],[],[],[61],[],[5],[61],[],[5],[],[]]
  | 44 => [[],[102,10],[5],[],[],[102],[4,8],[],[],[61],[8],[],[5],[33,6],[],[5],[61],[],[5],[5],[8]]
  | 45 => [[4],[],[33],[33],[6],[8],[4],[],[4],[],[],[33],[23,5],[6],[8],[],[],[],[33],[],[]]
  | 46 => [[4],[],[4],[4],[4],[33],[33],[6],[8],[33],[6],[8],[6,33],[8],[6]]
  | 47 => [[4],[33],[33],[6],[8],[],[4],[4],[4],[33],[6],[8],[6,33],[8],[6]]
  | 48 => [[],[4,6],[25],[23,5],[6],[25,8],[6],[],[],[],[25],[],[6],[],[],[],[25],[],[],[],[]]
  | 49 => [[],[10],[2026],[],[25],[],[],[],[6,33,61],[],[],[],[],[],[8],[33],[],[79],[23],[],[6]]
  | 50 => [[],[25,10],[2026],[],[],[],[],[],[6,33,61],[],[],[],[23,5],[5,4],[79],[33],[],[79],[],[],[6]]
  | 51 => [[4],[],[13],[2012],[6],[10,8,18],[4],[],[],[],[],[13],[],[6],[10,8,18],[],[],[],[],[],[]]
  | 52 => [[4],[],[2000,10],[2004],[6],[10,8,11664],[4],[],[4],[],[4],[2000,5],[23,5],[6],[10,8,10896],[],[],[],[],[],[]]
  | 53 => [[4],[4],[4],[4],[4],[13],[2012],[6],[8,18],[13],[6],[8],[6],[8],[6]]
  | 54 => [[4],[],[4],[4],[4],[2000,10],[2004],[6],[8,12688],[2000],[6],[8],[6],[8],[6]]
  | 55 => [[],[4,2013],[],[],[44],[],[2012],[10065],[],[2004],[],[],[],[],[10064],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 56 => [[4],[2000,10],[2004],[6],[8,11728],[],[4],[4],[4],[2000],[6],[8],[6],[8],[6]]
  | 57 => [[],[4],[],[],[],[],[],[18,10],[],[],[30],[],[],[],[],[41,42],[6],[8],[],[],[]]
  | 58 => [[],[4,25,8,10320],[25],[23,5],[25,6],[8],[8],[25],[25],[25],[8],[],[8],[],[8],[],[],[25],[],[],[8]]
  | 59 => [[2004],[10],[36],[],[],[25],[4],[],[8],[],[],[],[],[6],[],[2000],[79],[],[],[23],[8]]
  | 60 => [[2004],[25,10],[36],[],[],[],[],[],[8],[],[],[],[23,5],[33,6],[5,4],[2000],[79],[],[],[],[8]]
  | 61 => [[4],[],[33],[10],[],[8],[4],[],[4],[],[],[14,5],[23,5],[5,6],[8],[],[],[],[33],[],[]]
  | 62 => [[4],[],[],[],[],[10,8,11792],[4],[],[4],[],[4],[34,5],[23,5],[6],[10,5],[],[],[],[],[],[]]
  | 63 => [[],[2000],[5],[5],[],[102],[2000],[5],[23],[],[],[5],[5],[],[],[],[23],[],[],[],[]]
  | _ => []
noncomputable def s27_h7_3 : Nat → List (List Nat)
  | 0 => [[],[2026],[2001,6],[5],[],[2020],[2026],[10,33,13008],[23],[25],[],[2026],[61],[2026],[],[23],[],[],[23],[],[13072]]
  | 1 => [[],[],[],[],[6],[2021],[25,6],[],[],[],[],[],[25],[],[],[],[],[],[],[13072],[],[2000],[],[],[23],[],[],[]]
  | 2 => [[],[5],[102],[23],[],[102],[5],[2000],[5],[],[2000],[5],[],[23],[],[5],[],[],[],[5],[33]]
  | 3 => [[10],[10,33,13008],[],[10],[],[11856],[],[4,10],[10],[10],[],[6,10],[33],[],[13136],[10,23],[10,5],[80,8],[33],[],[13200]]
  | 4 => [[],[13136],[2020],[],[33],[2025],[79],[79],[61],[79],[79],[6,8],[23],[],[33],[5],[79],[],[23],[23],[33,79,13264]]
  | 5 => [[],[13200],[13072],[],[2022],[25],[6],[],[6],[6],[6],[],[33],[],[],[33],[33,79,13264],[6],[33],[23,6],[]]
  | 6 => [[10],[],[],[],[],[10,80,11920],[],[4,10],[10],[],[10],[8,5],[],[],[],[23,5],[33,6],[10,5],[],[],[]]
  | 7 => [[],[2021],[33],[],[79],[25],[8],[],[8],[8],[8],[],[33],[],[],[33],[33,13264],[8],[33],[23,8],[]]
  | 8 => [[10],[10],[23],[],[],[],[],[10],[4,10],[],[],[],[23,10,13328],[],[],[6,10],[],[],[5,6],[80,8],[2004]]
  | 9 => [[6,12880],[],[23],[25,10],[6],[],[],[6,23,61],[],[6],[6,79],[23],[23],[23],[],[6],[],[23],[33],[79],[6]]
  | 10 => [[23],[23],[2003,2032],[33,10256],[12048,79],[23],[23],[23],[23],[23,61],[23],[23],[33],[2008,79],[33,13392]]
  | 11 => [[8],[23],[23],[33,79],[8],[],[8],[8],[8],[23],[23],[8],[23],[8],[8]]
  | 12 => [[],[],[2004],[33],[12112],[6],[],[6,33,13392],[6],[6],[6],[33],[33],[33],[33,6,13456],[],[33],[],[33],[6],[]]
  | 13 => [[10],[],[],[],[],[],[],[10],[4,10],[],[],[],[23],[],[],[8,5],[],[],[33],[5,8],[]]
  | 14 => [[2004],[],[],[25,10],[],[],[],[8],[],[33],[8],[],[23],[],[23],[8],[23],[],[33],[5,4],[]]
  | 15 => [[],[4,6],[25],[23,5],[6],[8],[6],[25],[],[6],[8],[],[6],[],[],[],[25],[25],[],[],[]]
  | 16 => [[],[25,10],[2000,33],[],[],[2026],[4,6],[],[6],[6],[6],[],[23,5],[5,6],[5,8],[33],[6],[8],[33],[],[]]
  | 17 => [[6],[2000,2026],[33,61],[6],[8,12176],[6],[6],[6],[6],[33,61],[6],[8],[6,13456],[8],[6]]
  | 18 => [[6],[23],[23],[6],[8],[],[6],[6],[6],[23],[6,23],[8,23],[6],[8],[6]]
  | 19 => [[],[],[89],[32],[12304],[6],[6,14,13392],[6],[],[],[6],[14],[],[],[6],[2,6],[79],[6],[79],[2016,44],[]]
  | 20 => [[32,6],[],[],[],[124],[2006],[],[],[6,44],[6],[6,16],[],[],[6],[],[],[14],[],[],[79],[79]]
  | 21 => [[6],[],[],[],[125],[2007],[2],[],[125],[6],[6,16],[6],[],[6],[],[],[14],[],[],[79],[79]]
  | 22 => [[6],[14],[16],[6],[8],[6],[6],[6],[6],[14],[6],[8],[6,16],[8],[6]]
  | 23 => [[],[],[],[33],[],[2021],[10,51,13008],[],[],[],[],[],[],[],[],[30,23],[30],[],[33],[],[13520]]
  | 24 => [[],[],[],[6],[],[2021],[],[],[],[13520],[],[],[25],[13072],[],[],[],[],[],[],[],[],[],[],[],[],[23],[]]
  | 25 => [[4],[],[4],[33],[],[43],[],[51],[],[],[],[],[23],[],[],[],[],[],[33],[],[]]
  | 26 => [[],[],[12],[0,10],[],[],[],[],[4,5],[],[],[],[13,19],[],[],[2,0],[],[],[1,0],[15,3],[16]]
  | 27 => [[],[],[2021],[],[],[],[2027],[13136],[],[],[],[],[],[],[],[],[],[],[15,10],[],[41],[],[23],[5],[15],[],[],[13584]]
  | 28 => [[],[],[13520],[],[],[2022],[],[13200],[],[],[],[],[],[],[],[],[],[],[6],[],[13584],[],[33],[],[25],[],[33],[]]
  | 29 => [[],[],[13584],[2021],[],[25],[33,57,13264],[],[],[],[],[],[],[],[],[],[33],[],[33],[],[23,33]]
  | 30 => [[8,23],[31],[20],[23],[20],[8,9],[8,9],[8,23],[8,20],[9],[23],[20],[20,16],[20],[20]]
  | 31 => [[],[],[0,10,23],[23],[],[],[10,31,13328],[4,5],[],[],[],[13,4],[],[],[],[11,0],[5,0],[15,3],[],[],[2004]]
  | 32 => [[],[],[32],[],[33],[12432],[6,14,13456],[2],[33],[33],[],[2],[33],[57],[],[33],[61],[16],[],[33],[33]]
  | 33 => [[],[],[],[],[14],[],[],[5],[],[],[],[0],[],[],[],[12],[24],[],[],[],[]]
  | 34 => [[],[],[],[],[6],[],[4],[],[4],[],[],[10],[16],[6],[],[],[],[],[],[],[]]
  | 35 => [[],[0,4],[],[],[],[],[4,0],[],[],[],[],[5,15],[11,0],[22,2],[5,3],[],[],[],[],[],[]]
  | 36 => [[8,10],[8],[],[],[],[],[],[8,20],[8,32],[8,41],[8,20],[8],[80],[41],[],[],[],[20],[],[],[]]
  | _ => []
noncomputable def s27_h7 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s27_h7_0 (i % 64)
  | 1 => s27_h7_1 (i % 64)
  | 2 => s27_h7_2 (i % 64)
  | 3 => s27_h7_3 (i % 64)
  | _ => []
noncomputable def s27_chk7 (j : Nat) : Bool := stOKF false s27_T s27_t 6 57 s27_st6 (s27_st7 j) (s27_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7_0 : ∀ j, 0 ≤ j → j < 32 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7_1 : ∀ j, 32 ≤ j → j < 64 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7_2 : ∀ j, 64 ≤ j → j < 96 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7_3 : ∀ j, 96 ≤ j → j < 128 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 32 96 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7_4 : ∀ j, 128 ≤ j → j < 160 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 32 128 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7_5 : ∀ j, 160 ≤ j → j < 192 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 32 160 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7_6 : ∀ j, 192 ≤ j → j < 224 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 32 192 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7_7 : ∀ j, 224 ≤ j → j < 229 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 5 224 = true)
private theorem s27_C7 : ∀ j, 0 ≤ j → j < 229 → s27_chk7 j = true := (range_split s27_C7_0 (range_split s27_C7_1 (range_split s27_C7_2 (range_split s27_C7_3 (range_split s27_C7_4 (range_split s27_C7_5 (range_split s27_C7_6 s27_C7_7)))))))
theorem s27_I7 : LevelNF false s27_T 7 229 s27_st7 := levelStepF s27_B s27_W s27_I6 s27_C7
noncomputable def s27_st8_0 : Nat → List Nat
  | 0 => [sw140,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 1 => [sw140,sw0,sw1,sw2,sw42,sw3,sw5,sw145]
  | 2 => [sw0,sw1,sw196,sw2,sw3,sw5,sw270,sw145]
  | 3 => [sw0,sw1,sw196,sw2,sw3,sw5,sw145,sw271]
  | 4 => [sw0,sw1,sw196,sw2,sw21,sw3,sw5,sw145]
  | 5 => [sw0,sw1,sw196,sw2,sw3,sw5,sw75,sw145]
  | 6 => [sw0,sw1,sw196,sw2,sw3,sw5,sw145,sw187]
  | 7 => [sw0,sw15,sw1,sw109,sw3,sw5,sw145]
  | 8 => [sw0,sw13,sw1,sw2,sw3,sw5,sw145]
  | 9 => [sw0,sw1,sw196,sw2,sw3,sw5,sw272,sw145]
  | 10 => [sw0,sw163,sw1,sw2,sw109,sw3,sw5,sw145]
  | 11 => [sw0,sw1,sw196,sw2,sw3,sw5,sw145,sw273]
  | 12 => [sw0,sw1,sw196,sw2,sw3,sw5,sw145,sw177]
  | 13 => [sw6,sw0,sw1,sw274,sw2,sw3,sw5,sw145]
  | 14 => [sw6,sw0,sw1,sw2,sw42,sw3,sw110,sw145]
  | 15 => [sw0,sw1,sw275,sw3,sw5,sw145]
  | 16 => [sw276,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 17 => [sw276,sw0,sw1,sw277,sw2,sw3,sw5,sw145]
  | 18 => [sw6,sw0,sw15,sw18,sw2,sw3,sw5,sw145]
  | 19 => [sw6,sw0,sw1,sw278,sw2,sw3,sw5,sw145]
  | 20 => [sw6,sw0,sw1,sw162,sw2,sw3,sw5]
  | 21 => [sw6,sw0,sw1,sw2,sw198,sw3,sw5]
  | 22 => [sw6,sw0,sw1,sw279,sw2,sw3,sw5,sw145]
  | 23 => [sw6,sw0,sw1,sw2,sw42,sw3,sw75,sw145]
  | 24 => [sw6,sw0,sw1,sw2,sw38,sw5,sw145]
  | 25 => [sw6,sw1,sw158,sw2,sw3,sw5,sw145]
  | 26 => [sw6,sw0,sw15,sw2,sw8,sw3,sw5,sw145]
  | 27 => [sw6,sw0,sw15,sw8,sw3,sw5,sw145]
  | 28 => [sw6,sw0,sw1,sw2,sw280,sw3,sw5,sw145]
  | 29 => [sw6,sw1,sw243,sw2,sw3,sw5,sw145]
  | 30 => [sw6,sw0,sw1,sw2,sw213,sw3,sw5,sw145]
  | 31 => [sw6,sw0,sw1,sw281,sw2,sw3,sw5,sw145]
  | 32 => [sw6,sw0,sw1,sw2,sw210,sw3,sw5,sw145]
  | 33 => [sw6,sw0,sw1,sw282,sw2,sw3,sw5,sw145]
  | 34 => [sw6,sw0,sw1,sw2,sw283,sw3,sw5,sw145]
  | 35 => [sw0,sw1,sw284,sw2,sw3,sw5,sw145]
  | 36 => [sw6,sw0,sw1,sw2,sw285,sw3,sw5,sw145]
  | 37 => [sw0,sw1,sw286,sw2,sw3,sw5,sw145]
  | 38 => [sw6,sw0,sw201,sw2,sw3,sw5,sw145]
  | 39 => [sw0,sw1,sw287,sw2,sw3,sw5,sw145]
  | 40 => [sw6,sw0,sw1,sw2,sw3,sw288,sw5,sw145]
  | 41 => [sw0,sw1,sw2,sw3,sw288,sw5,sw145]
  | 42 => [sw6,sw0,sw1,sw2,sw3,sw107,sw5,sw145]
  | 43 => [sw6,sw0,sw1,sw2,sw3,sw5,sw261]
  | 44 => [sw0,sw1,sw2,sw3,sw289,sw5,sw145]
  | 45 => [sw6,sw0,sw191,sw2,sw3,sw5,sw145]
  | 46 => [sw6,sw0,sw1,sw290,sw2,sw3,sw5,sw145]
  | 47 => [sw6,sw0,sw1,sw2,sw222,sw5,sw145]
  | 48 => [sw0,sw1,sw61,sw2,sw21,sw3,sw5,sw145]
  | 49 => [sw117,sw0,sw13,sw1,sw2,sw3,sw5,sw145]
  | 50 => [sw117,sw0,sw1,sw162,sw2,sw3,sw5]
  | 51 => [sw291,sw0,sw13,sw1,sw2,sw3,sw5,sw145]
  | 52 => [sw291,sw0,sw1,sw162,sw2,sw3,sw5]
  | 53 => [sw0,sw1,sw184,sw2,sw21,sw3,sw5,sw145]
  | 54 => [sw0,sw1,sw18,sw2,sw3,sw186,sw145]
  | 55 => [sw154,sw0,sw163,sw1,sw18,sw2,sw3,sw5]
  | 56 => [sw154,sw0,sw13,sw1,sw2,sw3,sw5,sw145]
  | 57 => [sw154,sw0,sw163,sw1,sw2,sw21,sw3,sw5]
  | 58 => [sw0,sw15,sw1,sw18,sw2,sw188,sw5,sw145]
  | 59 => [sw0,sw189,sw1,sw18,sw2,sw3,sw5,sw145]
  | 60 => [sw0,sw15,sw163,sw18,sw2,sw3,sw5,sw145]
  | 61 => [sw0,sw15,sw1,sw162,sw2,sw3,sw5,sw145]
  | 62 => [sw0,sw15,sw1,sw162,sw2,sw3,sw5]
  | 63 => [sw0,sw13,sw1,sw292,sw2,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st8_1 : Nat → List Nat
  | 0 => [sw0,sw114,sw1,sw162,sw2,sw3,sw5]
  | 1 => [sw0,sw1,sw18,sw2,sw213,sw3,sw5,sw145]
  | 2 => [sw0,sw13,sw1,sw277,sw2,sw3,sw5,sw145]
  | 3 => [sw0,sw124,sw1,sw162,sw2,sw3,sw5,sw145]
  | 4 => [sw0,sw124,sw1,sw162,sw2,sw3,sw5]
  | 5 => [sw0,sw1,sw18,sw2,sw210,sw3,sw5,sw145]
  | 6 => [sw0,sw13,sw1,sw167,sw2,sw3,sw5,sw145]
  | 7 => [sw0,sw293,sw1,sw2,sw21,sw3,sw5,sw145]
  | 8 => [sw0,sw13,sw1,sw2,sw29,sw3,sw5,sw145]
  | 9 => [sw0,sw13,sw1,sw2,sw294,sw3,sw5,sw145]
  | 10 => [sw0,sw13,sw1,sw2,sw198,sw3,sw5,sw145]
  | 11 => [sw0,sw13,sw1,sw2,sw198,sw3,sw5]
  | 12 => [sw0,sw13,sw114,sw2,sw3,sw5,sw145]
  | 13 => [sw0,sw13,sw124,sw2,sw3,sw5,sw145]
  | 14 => [sw0,sw13,sw1,sw2,sw42,sw3,sw5,sw145]
  | 15 => [sw0,sw13,sw1,sw2,sw295,sw3,sw5,sw145]
  | 16 => [sw0,sw1,sw2,sw296,sw3,sw5]
  | 17 => [sw0,sw1,sw50,sw162,sw2,sw3,sw5,sw145]
  | 18 => [sw0,sw1,sw50,sw162,sw2,sw3,sw5]
  | 19 => [sw0,sw1,sw297,sw162,sw2,sw3,sw5,sw145]
  | 20 => [sw0,sw1,sw297,sw162,sw2,sw3,sw5]
  | 21 => [sw0,sw1,sw18,sw2,sw298,sw3,sw5,sw145]
  | 22 => [sw0,sw163,sw1,sw2,sw198,sw21,sw3,sw5]
  | 23 => [sw0,sw1,sw162,sw18,sw2,sw3,sw5,sw273]
  | 24 => [sw0,sw293,sw1,sw2,sw198,sw21,sw3,sw5]
  | 25 => [sw0,sw1,sw162,sw18,sw2,sw298,sw3,sw5]
  | 26 => [sw0,sw124,sw1,sw2,sw198,sw3,sw5,sw145]
  | 27 => [sw0,sw1,sw162,sw2,sw3,sw5,sw273]
  | 28 => [sw0,sw1,sw162,sw2,sw3,sw5,sw177]
  | 29 => [sw0,sw1,sw162,sw2,sw298,sw3,sw5]
  | 30 => [sw0,sw1,sw162,sw2,sw3,sw5,sw215]
  | 31 => [sw0,sw114,sw1,sw2,sw198,sw3,sw5]
  | 32 => [sw0,sw124,sw1,sw2,sw198,sw3,sw5]
  | 33 => [sw0,sw1,sw162,sw2,sw3,sw5,sw272]
  | 34 => [sw0,sw1,sw162,sw2,sw42,sw3,sw5]
  | 35 => [sw0,sw201,sw1,sw18,sw2,sw3,sw5,sw145]
  | 36 => [sw0,sw1,sw299,sw2,sw3,sw5,sw145]
  | 37 => [sw163,sw1,sw172,sw2,sw21,sw3,sw5,sw145]
  | 38 => [sw0,sw163,sw1,sw21,sw210,sw3,sw5,sw145]
  | 39 => [sw0,sw163,sw1,sw2,sw300,sw3,sw5,sw145]
  | 40 => [sw220,sw1,sw2,sw21,sw3,sw5,sw145]
  | 41 => [sw0,sw203,sw1,sw18,sw2,sw3,sw5,sw145]
  | 42 => [sw0,sw203,sw18,sw2,sw3,sw5,sw145]
  | 43 => [sw0,sw1,sw218,sw18,sw2,sw3,sw5,sw145]
  | 44 => [sw0,sw1,sw218,sw2,sw3,sw5,sw145]
  | 45 => [sw0,sw1,sw18,sw2,sw3,sw107,sw5,sw145]
  | 46 => [sw0,sw1,sw18,sw2,sw3,sw5,sw261]
  | 47 => [sw0,sw1,sw18,sw2,sw3,sw301,sw5,sw145]
  | 48 => [sw0,sw191,sw1,sw18,sw2,sw3,sw5,sw145]
  | 49 => [sw0,sw1,sw302,sw2,sw3,sw5,sw145]
  | 50 => [sw0,sw191,sw1,sw2,sw21,sw3,sw5,sw145]
  | 51 => [sw0,sw1,sw18,sw2,sw222,sw5,sw145]
  | 52 => [sw0,sw1,sw61,sw2,sw3,sw5,sw145,sw187]
  | 53 => [sw0,sw15,sw1,sw116,sw3,sw5,sw145]
  | 54 => [sw0,sw303,sw1,sw2,sw3,sw5,sw145]
  | 55 => [sw0,sw163,sw1,sw2,sw116,sw3,sw5,sw145]
  | 56 => [sw0,sw1,sw61,sw2,sw3,sw5,sw145,sw273]
  | 57 => [sw117,sw0,sw15,sw1,sw2,sw3,sw5,sw145,sw187]
  | 58 => [sw0,sw15,sw1,sw231,sw2,sw3,sw5,sw145]
  | 59 => [sw0,sw1,sw231,sw2,sw3,sw5,sw145]
  | 60 => [sw117,sw0,sw15,sw1,sw158,sw2,sw3,sw5,sw145]
  | 61 => [sw117,sw0,sw189,sw15,sw1,sw2,sw3,sw5,sw145]
  | 62 => [sw117,sw0,sw15,sw1,sw2,sw3,sw5,sw145,sw229]
  | 63 => [sw117,sw0,sw15,sw8,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st8_2 : Nat → List Nat
  | 0 => [sw117,sw0,sw15,sw163,sw1,sw2,sw3,sw5,sw145]
  | 1 => [sw0,sw1,sw233,sw2,sw3,sw5,sw145]
  | 2 => [sw117,sw0,sw203,sw1,sw2,sw3,sw5,sw145]
  | 3 => [sw0,sw304,sw1,sw2,sw3,sw5,sw145]
  | 4 => [sw0,sw163,sw1,sw2,sw305,sw3,sw5,sw145]
  | 5 => [sw0,sw15,sw1,sw235,sw2,sw3,sw5,sw145]
  | 6 => [sw0,sw1,sw235,sw2,sw3,sw5,sw145]
  | 7 => [sw291,sw0,sw15,sw1,sw2,sw188,sw5,sw145]
  | 8 => [sw291,sw0,sw15,sw8,sw3,sw5,sw145]
  | 9 => [sw0,sw1,sw306,sw2,sw3,sw5,sw145]
  | 10 => [sw0,sw236,sw1,sw2,sw3,sw5,sw145]
  | 11 => [sw0,sw15,sw8,sw3,sw5,sw75,sw145]
  | 12 => [sw0,sw15,sw199,sw2,sw3,sw5,sw145]
  | 13 => [sw0,sw15,sw1,sw2,sw42,sw3,sw75,sw145]
  | 14 => [sw0,sw15,sw1,sw2,sw38,sw5,sw145]
  | 15 => [sw0,sw199,sw1,sw2,sw8,sw3,sw5,sw145]
  | 16 => [sw0,sw1,sw2,sw183,sw8,sw3,sw5,sw145]
  | 17 => [sw0,sw1,sw2,sw183,sw3,sw5,sw145]
  | 18 => [sw0,sw1,sw2,sw8,sw42,sw3,sw75,sw145]
  | 19 => [sw0,sw1,sw2,sw8,sw38,sw5,sw145]
  | 20 => [sw0,sw199,sw1,sw2,sw307,sw3,sw5,sw145]
  | 21 => [sw0,sw199,sw1,sw2,sw42,sw3,sw145]
  | 22 => [sw0,sw1,sw184,sw2,sw185,sw3,sw5,sw145]
  | 23 => [sw0,sw1,sw184,sw2,sw3,sw186,sw145]
  | 24 => [sw154,sw0,sw1,sw185,sw8,sw3,sw5,sw145]
  | 25 => [sw154,sw0,sw208,sw1,sw2,sw3,sw5,sw145]
  | 26 => [sw154,sw0,sw1,sw2,sw238,sw3,sw5,sw145]
  | 27 => [sw154,sw0,sw1,sw184,sw2,sw3,sw5,sw177]
  | 28 => [sw0,sw208,sw1,sw2,sw3,sw5,sw145]
  | 29 => [sw0,sw1,sw162,sw2,sw3,sw5]
  | 30 => [sw154,sw0,sw15,sw1,sw2,sw3,sw186,sw145]
  | 31 => [sw154,sw0,sw1,sw2,sw8,sw3,sw186,sw145]
  | 32 => [sw0,sw15,sw1,sw2,sw3,sw186,sw145]
  | 33 => [sw0,sw1,sw2,sw8,sw3,sw186,sw145]
  | 34 => [sw0,sw114,sw1,sw2,sw3,sw186,sw145]
  | 35 => [sw154,sw0,sw15,sw1,sw2,sw3,sw5,sw187]
  | 36 => [sw154,sw0,sw1,sw2,sw8,sw3,sw5,sw187]
  | 37 => [sw154,sw0,sw248,sw1,sw2,sw3,sw5]
  | 38 => [sw154,sw0,sw1,sw144,sw2,sw3,sw5,sw145]
  | 39 => [sw0,sw15,sw1,sw144,sw2,sw3,sw5,sw145]
  | 40 => [sw0,sw1,sw144,sw2,sw3,sw5,sw145]
  | 41 => [sw154,sw0,sw15,sw1,sw2,sw188,sw5,sw145]
  | 42 => [sw154,sw0,sw189,sw15,sw1,sw2,sw3,sw5]
  | 43 => [sw154,sw0,sw15,sw1,sw8,sw3,sw5,sw145]
  | 44 => [sw154,sw0,sw15,sw8,sw3,sw5,sw145]
  | 45 => [sw154,sw0,sw15,sw163,sw1,sw2,sw3,sw5]
  | 46 => [sw154,sw0,sw15,sw1,sw2,sw42,sw3,sw5,sw145]
  | 47 => [sw154,sw0,sw15,sw1,sw2,sw3,sw5,sw177]
  | 48 => [sw240,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 49 => [sw154,sw0,sw163,sw1,sw2,sw8,sw3,sw5]
  | 50 => [sw154,sw0,sw1,sw2,sw84,sw8,sw3,sw5,sw145]
  | 51 => [sw154,sw0,sw1,sw2,sw182,sw8,sw3,sw5]
  | 52 => [sw154,sw0,sw1,sw2,sw8,sw42,sw3,sw5,sw145]
  | 53 => [sw154,sw0,sw1,sw2,sw8,sw3,sw5,sw177]
  | 54 => [sw0,sw1,sw308,sw2,sw3,sw5,sw145]
  | 55 => [sw154,sw0,sw1,sw2,sw239,sw3,sw5,sw145]
  | 56 => [sw154,sw0,sw1,sw242,sw2,sw3,sw5,sw145]
  | 57 => [sw0,sw1,sw242,sw2,sw3,sw5,sw145]
  | 58 => [sw154,sw1,sw243,sw2,sw3,sw5,sw145]
  | 59 => [sw154,sw0,sw1,sw2,sw212,sw3,sw5,sw145]
  | 60 => [sw154,sw0,sw124,sw163,sw1,sw2,sw3,sw5]
  | 61 => [sw154,sw0,sw124,sw1,sw167,sw2,sw3,sw5]
  | 62 => [sw154,sw1,sw172,sw2,sw3,sw5]
  | 63 => [sw0,sw1,sw2,sw3,sw178,sw5,sw145]
  | _ => []
noncomputable def s27_st8_3 : Nat → List Nat
  | 0 => [sw154,sw0,sw1,sw2,sw3,sw22,sw5,sw145]
  | 1 => [sw154,sw0,sw1,sw2,sw42,sw3,sw177]
  | 2 => [sw154,sw0,sw191,sw1,sw2,sw3,sw5]
  | 3 => [sw0,sw309,sw1,sw2,sw3,sw5,sw145]
  | 4 => [sw0,sw15,sw8,sw3,sw5,sw145,sw187]
  | 5 => [sw0,sw248,sw1,sw2,sw8,sw3,sw5,sw145]
  | 6 => [sw0,sw1,sw2,sw247,sw8,sw3,sw5,sw145]
  | 7 => [sw0,sw1,sw2,sw247,sw3,sw5,sw145]
  | 8 => [sw0,sw1,sw2,sw239,sw3,sw5,sw145,sw187]
  | 9 => [sw0,sw114,sw1,sw310,sw2,sw3,sw5,sw145]
  | 10 => [sw0,sw248,sw1,sw2,sw311,sw3,sw5,sw145]
  | 11 => [sw0,sw15,sw1,sw2,sw3,sw249,sw145]
  | 12 => [sw0,sw15,sw1,sw2,sw3,sw5,sw250]
  | 13 => [sw140,sw0,sw1,sw158,sw2,sw3,sw5,sw145]
  | 14 => [sw140,sw1,sw158,sw2,sw3,sw5,sw145]
  | 15 => [sw140,sw0,sw1,sw2,sw188,sw5,sw145]
  | 16 => [sw140,sw0,sw15,sw8,sw3,sw5,sw145]
  | 17 => [sw0,sw15,sw1,sw158,sw2,sw188,sw5,sw145]
  | 18 => [sw0,sw1,sw158,sw2,sw188,sw5,sw145]
  | 19 => [sw0,sw189,sw1,sw158,sw2,sw3,sw5,sw145]
  | 20 => [sw0,sw1,sw158,sw2,sw3,sw5,sw145,sw229]
  | 21 => [sw0,sw15,sw1,sw158,sw8,sw3,sw5,sw145]
  | 22 => [sw0,sw15,sw158,sw8,sw3,sw5,sw145]
  | 23 => [sw0,sw15,sw1,sw252,sw158,sw2,sw3,sw5,sw145]
  | 24 => [sw0,sw15,sw1,sw146,sw158,sw2,sw3,sw5]
  | 25 => [sw0,sw15,sw1,sw146,sw2,sw3,sw5,sw145]
  | 26 => [sw0,sw15,sw1,sw146,sw2,sw3,sw5]
  | 27 => [sw0,sw15,sw1,sw158,sw2,sw42,sw3,sw5,sw145]
  | 28 => [sw0,sw15,sw1,sw158,sw2,sw3,sw5,sw145]
  | 29 => [sw0,sw1,sw158,sw2,sw8,sw3,sw5,sw145]
  | 30 => [sw0,sw163,sw1,sw158,sw2,sw3,sw5,sw145]
  | 31 => [sw0,sw1,sw158,sw2,sw3,sw5,sw145,sw312]
  | 32 => [sw0,sw1,sw146,sw2,sw3,sw5]
  | 33 => [sw0,sw15,sw1,sw253,sw2,sw3,sw5,sw145]
  | 34 => [sw0,sw313,sw15,sw8,sw3,sw5,sw145]
  | 35 => [sw0,sw314,sw1,sw2,sw188,sw5,sw145]
  | 36 => [sw0,sw1,sw2,sw188,sw5,sw256,sw145]
  | 37 => [sw0,sw1,sw2,sw188,sw5,sw145,sw229]
  | 38 => [sw0,sw15,sw1,sw2,sw8,sw188,sw5,sw145]
  | 39 => [sw0,sw15,sw1,sw8,sw188,sw5,sw145]
  | 40 => [sw0,sw15,sw8,sw188,sw5,sw145]
  | 41 => [sw0,sw15,sw1,sw254,sw2,sw3,sw5,sw145]
  | 42 => [sw15,sw1,sw254,sw2,sw3,sw5,sw145]
  | 43 => [sw0,sw15,sw1,sw2,sw3,sw5,sw255]
  | 44 => [sw0,sw314,sw15,sw8,sw3,sw5,sw145]
  | 45 => [sw257,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 46 => [sw0,sw15,sw8,sw3,sw5,sw256,sw145]
  | 47 => [sw0,sw15,sw1,sw170,sw2,sw3,sw5,sw145]
  | 48 => [sw15,sw1,sw170,sw2,sw3,sw5,sw145]
  | 49 => [sw0,sw15,sw1,sw2,sw3,sw171,sw145]
  | 50 => [sw0,sw189,sw1,sw2,sw3,sw5,sw229]
  | 51 => [sw0,sw189,sw15,sw8,sw3,sw5,sw145]
  | 52 => [sw1,sw170,sw2,sw3,sw5,sw145]
  | 53 => [sw0,sw189,sw1,sw2,sw8,sw3,sw5,sw145]
  | 54 => [sw251,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 55 => [sw0,sw15,sw8,sw3,sw5,sw145,sw229]
  | 56 => [sw181,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 57 => [sw0,sw15,sw163,sw2,sw8,sw3,sw5,sw145]
  | 58 => [sw0,sw15,sw1,sw2,sw182,sw3,sw5,sw145]
  | 59 => [sw0,sw15,sw114,sw8,sw3,sw5,sw145]
  | 60 => [sw0,sw15,sw124,sw8,sw3,sw5,sw145]
  | 61 => [sw0,sw15,sw163,sw8,sw3,sw5,sw145]
  | 62 => [sw181,sw0,sw15,sw8,sw3,sw5,sw145]
  | 63 => [sw0,sw15,sw88,sw8,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st8_4 : Nat → List Nat
  | 0 => [sw0,sw15,sw84,sw8,sw3,sw5,sw145]
  | 1 => [sw0,sw15,sw182,sw8,sw3,sw5,sw145]
  | 2 => [sw0,sw15,sw8,sw42,sw3,sw5,sw145]
  | 3 => [sw0,sw15,sw8,sw295,sw3,sw5,sw145]
  | 4 => [sw0,sw15,sw8,sw3,sw315,sw5,sw145]
  | 5 => [sw0,sw15,sw8,sw3,sw5,sw145,sw177]
  | 6 => [sw0,sw15,sw1,sw74,sw2,sw3,sw5,sw145]
  | 7 => [sw0,sw15,sw1,sw280,sw3,sw5,sw145]
  | 8 => [sw0,sw15,sw1,sw243,sw2,sw3,sw5,sw145]
  | 9 => [sw0,sw15,sw1,sw213,sw3,sw5,sw145]
  | 10 => [sw316,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 11 => [sw0,sw15,sw1,sw172,sw2,sw3,sw5,sw145]
  | 12 => [sw0,sw15,sw1,sw210,sw3,sw5,sw145]
  | 13 => [sw220,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 14 => [sw0,sw15,sw1,sw2,sw3,sw27,sw5,sw145]
  | 15 => [sw0,sw15,sw1,sw2,sw3,sw179,sw5,sw145]
  | 16 => [sw0,sw1,sw2,sw3,sw179,sw5,sw145]
  | 17 => [sw0,sw15,sw1,sw2,sw3,sw5,sw261]
  | 18 => [sw0,sw15,sw1,sw2,sw42,sw3,sw145,sw177]
  | 19 => [sw0,sw15,sw1,sw2,sw3,sw262,sw5,sw145]
  | 20 => [sw0,sw15,sw1,sw2,sw3,sw263,sw5,sw145]
  | 21 => [sw0,sw1,sw2,sw3,sw263,sw5,sw145]
  | 22 => [sw264,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 23 => [sw0,sw241,sw1,sw2,sw3,sw5,sw145]
  | 24 => [sw0,sw15,sw191,sw2,sw3,sw5,sw145]
  | 25 => [sw0,sw15,sw1,sw2,sw222,sw5,sw145]
  | 26 => [sw181,sw0,sw1,sw2,sw88,sw3,sw5,sw145]
  | 27 => [sw181,sw0,sw1,sw2,sw84,sw3,sw5,sw145]
  | 28 => [sw181,sw0,sw1,sw2,sw8,sw3,sw5,sw145,sw177]
  | 29 => [sw181,sw0,sw114,sw1,sw2,sw3,sw5,sw145]
  | 30 => [sw181,sw0,sw124,sw1,sw2,sw3,sw5,sw145]
  | 31 => [sw181,sw0,sw1,sw2,sw42,sw3,sw5,sw145]
  | 32 => [sw0,sw1,sw243,sw2,sw8,sw3,sw5,sw145]
  | 33 => [sw0,sw124,sw1,sw2,sw182,sw3,sw5,sw145]
  | 34 => [sw0,sw1,sw172,sw2,sw8,sw3,sw5,sw145]
  | 35 => [sw0,sw1,sw2,sw88,sw182,sw3,sw5,sw145]
  | 36 => [sw0,sw1,sw2,sw8,sw174,sw3,sw5,sw145]
  | 37 => [sw0,sw1,sw2,sw84,sw182,sw3,sw5,sw145]
  | 38 => [sw0,sw1,sw2,sw84,sw8,sw3,sw145,sw177]
  | 39 => [sw0,sw1,sw2,sw8,sw175,sw3,sw5,sw145]
  | 40 => [sw0,sw1,sw2,sw182,sw8,sw3,sw5,sw177]
  | 41 => [sw0,sw1,sw2,sw182,sw3,sw5,sw177]
  | 42 => [sw0,sw1,sw2,sw8,sw3,sw27,sw5,sw145]
  | 43 => [sw0,sw1,sw2,sw8,sw3,sw5,sw261]
  | 44 => [sw0,sw1,sw2,sw8,sw42,sw3,sw145,sw177]
  | 45 => [sw0,sw1,sw2,sw8,sw3,sw262,sw5,sw145]
  | 46 => [sw264,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 47 => [sw0,sw191,sw1,sw2,sw8,sw3,sw5,sw145]
  | 48 => [sw0,sw1,sw2,sw180,sw8,sw3,sw5,sw145]
  | 49 => [sw0,sw1,sw2,sw180,sw3,sw5,sw145]
  | 50 => [sw0,sw1,sw2,sw8,sw222,sw5,sw145]
  | 51 => [sw0,sw163,sw1,sw74,sw2,sw3,sw5,sw145]
  | 52 => [sw0,sw317,sw1,sw2,sw3,sw5,sw145]
  | 53 => [sw0,sw163,sw1,sw2,sw267,sw3,sw5,sw145]
  | 54 => [sw0,sw1,sw74,sw2,sw3,sw5,sw145,sw273]
  | 55 => [sw0,sw163,sw1,sw2,sw280,sw3,sw5,sw145]
  | 56 => [sw220,sw0,sw114,sw1,sw2,sw3,sw5,sw145]
  | 57 => [sw0,sw114,sw1,sw282,sw2,sw3,sw5,sw145]
  | 58 => [sw0,sw1,sw2,sw318,sw3,sw5,sw145]
  | 59 => [sw220,sw0,sw1,sw292,sw2,sw3,sw5,sw145]
  | 60 => [sw0,sw114,sw203,sw2,sw3,sw5,sw145]
  | 61 => [sw0,sw163,sw1,sw243,sw2,sw3,sw5,sw145]
  | 62 => [sw0,sw319,sw1,sw2,sw3,sw5,sw145]
  | 63 => [sw0,sw163,sw1,sw2,sw244,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st8_5 : Nat → List Nat
  | 0 => [sw0,sw163,sw1,sw2,sw213,sw3,sw5,sw145]
  | 1 => [sw0,sw163,sw1,sw2,sw245,sw3,sw5,sw145]
  | 2 => [sw0,sw1,sw2,sw245,sw3,sw5,sw145]
  | 3 => [sw0,sw201,sw1,sw320,sw2,sw3,sw5,sw145]
  | 4 => [sw0,sw1,sw172,sw2,sw210,sw3,sw5,sw145]
  | 5 => [sw0,sw321,sw1,sw2,sw3,sw5,sw145]
  | 6 => [sw0,sw163,sw1,sw2,sw3,sw27,sw5,sw145]
  | 7 => [sw0,sw1,sw2,sw3,sw322,sw5,sw145]
  | 8 => [sw0,sw163,sw1,sw2,sw3,sw107,sw5,sw145]
  | 9 => [sw0,sw203,sw1,sw323,sw2,sw3,sw5,sw145]
  | 10 => [sw0,sw324,sw1,sw2,sw3,sw5,sw145]
  | 11 => [sw0,sw1,sw2,sw3,sw27,sw145,sw177]
  | 12 => [sw0,sw325,sw1,sw2,sw3,sw5,sw145]
  | 13 => [sw0,sw191,sw1,sw2,sw42,sw3,sw145]
  | 14 => [sw0,sw326,sw1,sw2,sw3,sw5,sw145]
  | 15 => [sw0,sw327,sw1,sw2,sw3,sw5,sw145]
  | 16 => [sw0,sw191,sw1,sw246,sw2,sw3,sw5,sw145]
  | 17 => [sw0,sw191,sw1,sw2,sw328,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st8 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s27_st8_0 (i % 64)
  | 1 => s27_st8_1 (i % 64)
  | 2 => s27_st8_2 (i % 64)
  | 3 => s27_st8_3 (i % 64)
  | 4 => s27_st8_4 (i % 64)
  | 5 => s27_st8_5 (i % 64)
  | _ => []
noncomputable def s27_h8_0 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[4,5],[4,6,7],[4,8,9],[],[],[0,10],[],[],[],[4],[],[],[],[],[],[],[],[],[11,12],[6],[8],[],[],[]]
  | 1 => [[],[],[],[0,6,11,10000],[6,1],[6,2],[6,16,17],[],[],[0,10],[11],[6],[],[],[4,6],[6],[6],[],[11,14],[12],[14],[],[],[],[11,8],[],[11],[6]]
  | 2 => [[],[0],[],[],[],[0],[],[],[13],[],[14],[2000,14,10064],[16],[13,6],[21,12],[14],[2000,14,22],[18,16],[],[],[13,14],[],[2001],[23,5],[],[],[14],[18,14]]
  | 3 => [[],[0],[],[],[],[0],[0],[],[13],[],[],[16],[18,5],[13,8],[16],[24,14],[16],[18,5],[],[],[],[13,16],[],[],[16],[],[18,14],[]]
  | 4 => [[],[0],[],[],[],[14],[],[],[10,13,10128],[29,30,10192],[],[],[16],[29,13,30],[29,30,10256],[31,12],[32,14],[18,16],[],[],[],[16],[23,5],[33,14],[30,18,10320],[],[],[]]
  | 5 => [[],[0],[14],[],[],[],[],[],[14],[],[],[33,14,10384],[16],[14],[21,12],[14],[33,14,10448],[18,16],[],[],[13,14],[],[33],[23,14],[],[],[14],[18,14]]
  | 6 => [[],[0],[],[],[],[0],[],[],[34],[],[],[16],[18,5],[30],[16],[24,17],[15,3],[18,5],[],[],[],[13,16],[],[],[16],[],[18,14],[]]
  | 7 => [[4],[4,10129],[35],[31,10],[6],[8],[],[],[4],[4],[4,8],[4,19,26],[4],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 8 => [[4,30],[4,30],[35],[31,10],[6],[8],[],[4,0],[4,1],[4,2],[4,3],[4,19],[4],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 9 => [[],[19,6],[],[],[],[0,14],[],[],[13],[],[],[33,14,10512],[33],[13,6],[21,19],[14],[33,14,10576],[20,17],[],[],[],[],[],[23,5],[],[],[],[18,14]]
  | 10 => [[0,18],[],[],[16,10],[],[],[18],[],[4,19],[4,19],[4,12],[4,6],[],[4],[4],[],[],[],[],[],[],[8],[23,5],[6],[8],[],[],[]]
  | 11 => [[],[16],[16],[],[],[],[0,16],[],[13],[],[],[16],[36,16,10640],[13,8],[16],[24,14],[15,3],[36,16,10704],[],[],[],[],[],[],[16],[],[33,14],[]]
  | 12 => [[],[16],[],[],[14],[16],[0,14],[],[14],[],[],[16],[33],[14],[16],[14],[33,15],[33,14,10768],[],[],[],[13,14],[16],[16],[16,23],[],[],[]]
  | 13 => [[],[],[0,6,2002,28],[6,2002,10065],[6,42],[6],[6,17],[],[0,10],[],[],[],[],[4,5],[],[],[],[],[],[23,5],[6],[18,8],[],[],[43],[2002],[],[]]
  | 14 => [[],[],[6,2003],[6,28],[6,12,40],[],[6,16],[],[],[],[12],[6],[],[],[],[6],[6],[],[25],[12],[2002],[],[],[],[16],[],[16],[6]]
  | 15 => [[0],[0],[0],[0],[0],[4,19],[4,12],[4,6],[4,8],[19],[35],[15],[31,6],[15],[15]]
  | 16 => [[],[],[4,19],[],[4,5],[4,6,7],[],[],[],[0,10],[],[],[],[4],[],[],[],[],[],[],[],[],[44],[6],[8],[],[],[]]
  | 17 => [[],[],[0,6,46,10833],[6,19,35],[6,19,48],[6,2],[],[],[0,10],[],[],[],[],[4,6],[],[],[],[],[],[46,12],[],[15,8],[],[],[],[46],[],[]]
  | 18 => [[],[4,30],[],[4,51,10129],[5],[],[4],[4],[],[10],[23],[6],[8],[],[],[4,5,12],[4],[8],[10],[52],[6],[10],[],[],[],[],[],[]]
  | 19 => [[],[],[0,13,53,2000,10256],[13,53,54,10193],[23,5],[32,14],[53,34],[],[0,4,50],[10],[23],[],[],[4,0],[5],[],[32],[],[],[23,5],[28,6],[18,8],[23],[32],[],[],[],[]]
  | 20 => [[],[],[8,15,18],[8,18,10321],[8,18,5],[8,18,20],[5],[16,10],[16,10,50],[16,18],[16,10],[8,5,18],[8,5],[5],[8,32,5],[18],[18],[18],[23,5],[32,41],[23,5]]
  | 21 => [[],[],[10,18,19],[10,15,18],[10,18,19],[10,18,20],[10,50],[16,10],[16,10],[16],[16,10],[10,25],[10,18],[10,16],[10,41],[18],[41,16],[32,25],[18],[18],[32,16]]
  | 22 => [[],[],[0,6,2002,10449],[6,57,10385],[6,42],[6],[6,17],[],[0,10],[10],[],[],[],[4,5],[6],[],[],[],[],[23,5],[6],[18,8],[],[],[43],[2002],[],[]]
  | 23 => [[],[],[6,57],[6,28],[6,12,56],[],[6,16],[6],[],[],[12],[],[],[],[],[6],[6],[],[],[12],[2002],[],[],[],[16],[6],[16],[6]]
  | 24 => [[],[],[6,31],[6,27],[6],[6,17],[6],[12,10],[12,10],[6],[12,10],[6],[6],[6],[6],[23,27],[6],[43],[6],[23,16],[6]]
  | 25 => [[],[],[4],[4],[4,6],[4,8],[4],[4],[4],[4],[4],[50],[41],[6],[8,50],[41,59],[6],[8],[6],[8],[6]]
  | 26 => [[],[4,19],[4,19],[],[4,5],[4,6],[4,8],[4],[25],[10],[],[],[],[],[],[4],[],[],[],[23,5],[6],[8],[52],[6],[],[],[],[]]
  | 27 => [[],[4],[],[4,5],[4,6],[4,8],[4],[25],[23,5],[6],[8],[],[4],[4],[4],[5],[6],[8],[6],[8],[6]]
  | 28 => [[],[],[4,19],[0,4,5],[4,5],[4,6],[4,8],[],[],[0,5],[],[],[],[4],[4],[],[],[],[],[],[6],[],[5],[6],[8],[],[],[]]
  | 29 => [[],[],[4,57],[4,48],[4],[4],[4],[4],[4],[4],[4],[50],[33,10],[6],[8],[33,59],[6],[8],[6,28],[8],[6]]
  | 30 => [[],[],[4,19],[0,4,7],[4,19],[4,6],[4,8],[],[],[0,10],[],[],[],[4],[4],[],[],[],[],[25],[],[],[23,5],[6],[8],[],[],[]]
  | 31 => [[],[],[0,6,2002,10577],[6,57,10513],[6,5],[6],[6,17],[],[0,10],[43],[],[],[],[4,5],[5],[],[],[],[],[23,5],[6],[18,8],[5],[],[43],[],[],[]]
  | 32 => [[],[],[4,19],[0,4,9],[4,19],[4,6],[4,8],[],[10],[0,10],[],[],[],[4],[4],[],[],[],[],[],[],[],[23,5],[6],[8],[],[],[]]
  | 33 => [[],[],[0,8,2000,10705],[8,60,10641],[8,5],[8,14],[8],[16],[0,10],[16],[],[],[],[4,5],[5],[],[],[],[],[16],[28,6],[8],[16],[33],[],[],[],[]]
  | 34 => [[],[],[12,19],[],[12],[12,41],[12,16],[],[],[0,10],[],[],[],[],[4,5],[],[],[],[12],[],[],[],[12],[28,6],[16],[],[],[]]
  | 35 => [[5],[5,0],[12,31],[5],[12,41],[12,16],[5],[5],[5],[5],[5],[5,13],[5],[5,22],[5,15],[5],[57],[2000],[5],[5],[57,16]]
  | 36 => [[],[],[6,2002],[],[6,61],[6],[6,43],[],[],[0,10],[],[],[],[],[4,5],[],[],[],[6],[],[],[],[23,5],[6],[18,8],[28],[],[]]
  | 37 => [[43,32],[22],[14,32],[43,32],[22],[43],[2000,2,0],[14,57],[57,62],[22],[43,63],[14,22],[57,62],[22],[43,63],[14,57],[14],[14,57],[22],[43,62],[22]]
  | 38 => [[],[4,2],[4,19],[4,19],[4],[4],[4],[25],[25,10],[6],[8],[4],[4],[4],[4],[41,25],[6],[8],[6],[8],[6]]
  | 39 => [[16,18],[16,18],[16,18],[16],[16,18],[16,18],[18,0],[34,2000],[2000],[43],[18],[18,9],[18,1],[18,2],[18],[34,16],[34,43],[18],[43],[16],[18]]
  | 40 => [[],[],[6,2003],[6,12],[],[6],[6,16],[],[],[],[0,10],[],[],[],[],[4,5],[],[],[12],[2002,25],[],[],[6],[],[],[6],[16],[6]]
  | 41 => [[6,23],[12,32],[12],[12,27],[12,6],[12,16],[6,23],[6,12],[6,23],[6],[6,16],[23,12,40],[2003,13,19],[28],[43,16],[23,12],[23,6],[16],[28],[43,16],[28,16]]
  | 42 => [[],[],[14,25,19],[11,25,19],[0,25,19],[22,25,14,64],[25,24],[],[25],[],[0,10],[],[],[23],[65],[4,25],[],[],[23],[],[28],[],[6,5],[],[],[25,12],[18,8],[]]
  | 43 => [[],[],[8,31],[8,16,66],[8,17],[8],[8],[16],[16],[16],[8],[8],[8],[8],[8],[16],[28],[8],[16],[8],[8]]
  | 44 => [[8,16],[12,16],[12],[12,16],[12,16],[12,8],[8,23],[8,12],[8,16],[8,23],[8],[16],[16,13],[33,41],[16],[16],[16,27],[16],[16,18],[16],[16]]
  | 45 => [[],[4,2],[4],[4],[4],[4,3],[4],[16],[16],[6],[8,16],[4],[4],[4],[4],[16],[6],[8],[6,16],[8],[6]]
  | 46 => [[],[],[0,6,2000,10897],[6,57],[6,16],[6],[6,3],[],[0,10],[16],[],[],[16],[4,5],[6],[],[],[],[],[16],[6],[8],[],[],[8],[16],[],[]]
  | 47 => [[],[],[6,31],[6,16],[6,2],[6,3],[6],[16],[16],[6],[8],[6],[6],[6],[6],[16],[6],[8],[6],[8],[6]]
  | 48 => [[0],[0],[0],[],[],[],[],[],[31],[29,31,10960],[],[29],[16],[13,19],[29,31,67],[30,12],[32,14],[18,16],[],[],[],[],[11,5],[33,21],[31,18,11024],[31],[],[]]
  | 49 => [[],[0,4,31,2004,67],[4,31,29,10960],[31],[],[31,6],[31,8],[0,30],[30],[31],[],[],[],[],[11,0],[11,1],[32,21],[18,16],[19],[31],[32],[],[],[],[],[31],[],[]]
  | 50 => [[],[16,18,5],[16,15,18],[16,18,11025],[],[16,18,20],[16,18],[16,18],[16,18],[5],[16,18],[18],[23],[5],[23],[18],[18],[18],[23],[32,33],[23]]
  | 51 => [[],[0,4,32,6,41],[4,32,6,41],[32,19],[31,19],[],[32,8],[0,30],[30],[],[],[],[],[],[6,0],[6,12],[6],[6,16],[25],[6],[6],[],[],[],[],[],[],[]]
  | 52 => [[],[16,18,5],[16,15,18],[16,18,41],[16,18,5],[],[16,18],[16,18],[16,18],[16],[18],[18],[33],[33],[32],[18],[18],[18],[33],[32],[32]]
  | 53 => [[0],[0],[0],[],[],[68],[68],[],[25],[8,68,11088],[12],[],[18],[29,13,11153],[29,68,11216],[31,12],[32,14],[29,18,30],[],[],[],[],[23,5],[33,20],[68,15],[],[],[]]
  | 54 => [[0],[],[0],[0],[0],[0],[],[6,69],[6,12],[6],[6,16],[41,14],[41],[41],[18,41,15],[41],[41],[18,16],[41],[16],[18,6]]
  | 55 => [[],[18,5],[18],[],[],[],[18],[10,30],[8],[],[18],[],[10],[],[],[10],[],[41],[],[10],[],[],[2006,10],[70],[43],[],[],[]]
  | 56 => [[],[0,4,53,8,11216],[4,53,8,11088],[53,19],[31,19],[32,53,6],[],[0,30],[30],[],[],[],[8],[],[8,0],[8,12],[8,17],[8,15],[25],[8],[8],[8],[],[],[2004],[],[],[8]]
  | 57 => [[],[18,30],[18],[],[],[],[18],[10,30],[10],[18],[],[],[10],[],[10],[8,10,15],[],[41],[],[8,10],[],[],[],[],[],[73],[43],[]]
  | 58 => [[4,10],[4],[],[],[],[],[],[],[],[],[],[4,6],[4,8],[],[4,5],[5],[],[4],[13,5],[5],[6],[5,8,11280],[],[],[],[5],[],[]]
  | 59 => [[0,10,30],[],[],[],[],[],[10],[],[],[],[4,5],[4,6,41],[],[],[],[],[],[],[13,10],[70],[6],[10,8,15],[],[],[],[],[],[]]
  | 60 => [[],[4],[],[],[],[],[10],[4,49],[],[],[4],[],[4,8,49],[],[4,54,11344],[5],[],[],[10],[76],[6],[10],[],[],[],[],[],[]]
  | 61 => [[8,30],[],[8],[],[],[],[74,8],[],[4,8,49],[],[8,5,44],[8,20],[8,15,49],[4,5],[5,26],[],[],[8],[13,19],[11,5],[33,6],[],[],[],[51,8],[],[23,5],[33,8]]
  | 62 => [[8,18,10,30],[8,5],[74,10],[51],[23,5],[33,10],[],[8,15,2002,11408],[],[8,23,5,11280,45],[8,32,79,20],[8,5],[5,26],[5],[8,5],[51,2002],[23,5],[33,79],[23,5],[33,79],[23,5]]
  | 63 => [[12,13],[41],[31,10],[],[],[],[],[],[4,11,19],[11,19],[11,1],[33,14],[44,16],[4,19],[19],[19],[41],[],[],[],[31,6],[31,8],[],[],[],[],[],[]]
  | _ => []
noncomputable def s27_h8_1 : Nat → List (List Nat)
  | 0 => [[5,18],[5],[41],[41],[5],[33],[],[5,15],[5,23],[],[5,23],[5],[5],[5],[5],[44,45],[5],[33],[5],[33],[5]]
  | 1 => [[],[],[],[0,10],[],[],[],[],[4],[4,5],[],[],[],[32,14,11473],[32,54,10576],[31,19],[22,6],[32,80,11536],[],[33],[],[],[23,5],[5,6],[18,8],[],[],[]]
  | 2 => [[6,13],[32],[32],[32],[],[],[],[],[4,6,32,10577],[6,19],[6,19],[6],[6,17],[4,6,32,11472],[19],[6],[6],[],[],[31,19],[],[32,8],[],[],[],[31],[],[]]
  | 3 => [[8,30],[8],[8],[],[],[],[20,8],[],[4,8,20,49],[8,80],[8,5],[],[8,15,49],[4,5],[],[],[],[8],[14,57],[20,5],[20,2],[],[],[],[20,8],[23],[20,5],[20]]
  | 4 => [[8,18,10,30],[8,32],[20,10],[32],[23,5],[32],[],[8,15,32,11600],[8,32,11536],[8,23,5],[],[8,5],[8,5],[5],[5],[20,2007],[20,5],[20,11664],[23,5],[32],[23,5]]
  | 5 => [[],[],[10],[0,10],[],[],[],[],[4,54,11344],[4,54,49],[],[],[36],[36,34,11729],[36,54,10704],[31,19],[57,6],[36,15],[],[],[],[],[23,5],[32,6],[5,8],[],[],[]]
  | 6 => [[8,13],[51],[53,10],[],[],[],[2004],[],[4,8,2000,10705],[8,18],[8,16],[8,14],[8],[4,8,2000,11728],[19],[8],[8],[],[],[31,19],[32,6],[],[],[],[],[],[],[]]
  | 7 => [[0,10,30],[],[],[],[],[],[10],[],[10,0],[],[10,12,19],[10,14,41],[],[],[4,10],[],[],[],[],[],[],[],[73],[43],[10,15],[],[],[]]
  | 8 => [[12,30],[30],[],[31,10],[],[],[],[],[11,19],[4,11,19],[11,12],[32,21],[73,16],[19],[4,19],[10,19,31],[32],[],[19],[19],[],[],[],[31,6],[31,8],[31],[],[]]
  | 9 => [[28,30],[30],[],[6,10],[],[],[],[],[14,19],[4,22,41],[31,19],[22,14],[43,24],[19],[4,29,32,41],[31],[10,32],[],[6,19],[],[],[],[31,19],[],[32,8],[31],[],[]]
  | 10 => [[16,30],[30],[],[8,10],[],[],[50],[],[34,18],[4,15,2000,55],[31,16],[32,20],[10,15,2000,55],[19],[4,29,2000,11792],[31],[32],[10,2000],[8,19],[],[],[35],[31,19],[32,6],[],[],[31,19],[32,41]]
  | 11 => [[10,18,30],[10,30],[35],[50],[31,10],[32],[],[10,35],[10,15,2000,11857],[10,31,19],[10,32,41],[10,19],[10,2000,11920],[10,31,19],[10,32,41],[35],[19],[32,19],[31,19],[32,41],[31,19]]
  | 12 => [[4],[4,30],[31],[31],[6],[8],[4,1],[4],[4],[4],[4],[4,19],[],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 13 => [[4],[4,30,50],[32],[32],[6],[8],[4,2],[4],[4],[4],[4],[4,19],[4],[],[4],[41,57],[6],[8],[6,32],[8],[6]]
  | 14 => [[6,32],[32],[],[31,10],[31],[6],[],[],[6,19],[4,6,31,11984],[6,1],[6,22],[6,16],[19],[4,6],[6],[6,32],[],[31],[31],[31],[],[],[],[31,8],[],[31],[6]]
  | 15 => [[8,41],[41],[],[31,10],[],[],[],[],[8,16],[4,8,16],[8,1],[8,17],[8],[19],[4,8],[8],[8],[],[31],[],[],[],[],[31,6],[],[31],[],[]]
  | 16 => [[18,5],[18,19],[15],[18,5],[18,20],[26],[15],[5],[26],[15],[19],[32,19],[15],[15],[23,5]]
  | 17 => [[],[16,5],[12,30],[],[],[],[41],[5],[5],[],[5],[],[5],[5,15],[23,5],[],[23,5],[5,15],[70,31],[5],[32,21],[],[23],[],[70,2009],[23],[5],[32,33]]
  | 18 => [[5],[5,18],[41],[41],[5],[32],[5],[5],[5],[5],[5],[5,15],[5,23],[],[5,23],[70,2009],[5],[32,33],[5,23],[32,33],[5,23]]
  | 19 => [[],[16,30],[24,30],[],[],[],[32],[8,5],[6,5],[],[],[],[26],[22,15,32,41],[32,41],[23,5],[],[32,8,41],[43,57],[23,5],[22,41],[],[],[32],[43,84],[23],[23,5],[32]]
  | 20 => [[26],[32],[32],[32],[23,5],[32],[26],[26],[26],[5],[26],[32,41],[32,41],[23,5],[],[43,2010],[23,5],[32,41],[23,5],[32],[23,5]]
  | 21 => [[],[],[],[0,54],[],[],[],[],[],[4,54,49],[],[],[],[36,54,11793],[36,54,49],[31,19],[57,20],[36,15],[],[],[],[],[23,5],[32,6],[36],[],[],[]]
  | 22 => [[10,30],[],[],[10],[],[],[],[],[10,19],[10,18,19],[10,15,19],[10,19],[10,41],[],[],[10],[],[],[],[],[],[],[],[],[],[73],[43],[]]
  | 23 => [[],[],[],[],[],[],[18,49,12049],[],[],[],[],[],[10,49,12112],[],[],[],[],[],[2002,36],[2009],[84],[36,49,11856],[],[],[],[],[23,5],[32,41]]
  | 24 => [[10,30],[],[],[10],[],[],[],[],[10,19],[],[],[10,19],[10,41],[],[],[10],[],[],[],[],[],[],[],[],[],[73],[43],[]]
  | 25 => [[],[],[],[],[18,2009,12049],[],[],[],[],[],[10,2009,12112],[],[],[],[],[],[],[],[36,2002,11921],[36,2002,11856],[2009],[2010],[],[],[],[23,5],[32,41],[]]
  | 26 => [[16,30,32,50],[],[],[8,10],[],[],[20,10],[],[32,19],[4,15,32,20,12177],[31,16],[],[10,15,32,16,55],[],[4,5],[],[],[10,85],[8,57],[],[],[20,57],[20,5],[20],[],[32],[20,47],[20]]
  | 27 => [[8,36],[15],[16,80],[16],[16,20],[16,18,30],[8,15],[8,36],[8,16],[8,20],[8,12240,5],[15],[15],[15],[],[45],[84],[],[45],[16,23,5],[49,32]]
  | 28 => [[8,32],[15],[16,32],[16],[16,20],[16,18,20],[8,15],[8,33],[8,16],[8,20],[8,12304,5],[15],[15,16],[15],[],[33,16],[20],[20,12369],[20,41],[16,23,20,12432],[]]
  | 29 => [[18,36],[15],[18,80],[18,80,30],[18,44],[18,20],[15],[2002],[2002,12240,5],[45],[2007,20],[15],[],[15],[15],[],[45],[2002,20],[45],[2002,32,20],[45]]
  | 30 => [[18,32],[15],[18,32],[18,32],[18,20],[18,20],[15],[79,33],[33],[20,11664],[20,12304],[15],[15,41],[15],[],[33,41],[20],[20,12497],[20,41],[20,23,12560],[]]
  | 31 => [[10,18,30],[10],[31],[41],[31],[41],[],[10,31],[10,15,31,45],[],[10,31,20],[10,19],[10,45],[19],[10,41],[31],[19],[31],[31],[41],[31]]
  | 32 => [[10,18,30,32,50],[10],[32],[20,10],[32],[32],[],[10,32,19],[10,15,32,12625],[10,31,32,19],[],[10,57],[10,2000],[10,47],[20],[20,57],[41,47],[32],[20,47],[20],[32]]
  | 33 => [[41],[20],[41],[33,32],[20],[20,18],[20],[79,33],[33],[20],[20,12688],[20],[20],[20],[20],[33,41],[20],[],[20],[20,23],[]]
  | 34 => [[23],[20,32],[32],[23,30],[23],[32],[20,5],[23],[23],[5,23],[23],[20,45],[20,23,45,12752],[20,5],[20,41],[23,12816],[23,45],[32],[],[],[5]]
  | 35 => [[0,10],[4],[],[],[],[],[],[],[],[4,32],[4,5],[4,6],[4,8],[],[33],[33],[],[4],[14,10],[21,10],[6],[10,8,12688],[],[],[],[],[],[]]
  | 36 => [[6,32],[41],[41],[33,32],[32],[41],[6,33],[6,33],[6,33],[6],[6,33],[41,13],[33,41],[32,6],[41,15],[33,41],[32,6],[43,54],[32,6],[33,41],[32,6]]
  | 37 => [[],[],[10,80,12880],[10],[10,73],[10,41],[],[],[],[],[],[],[],[],[4,10],[],[],[10],[],[],[],[],[],[],[10,15],[],[],[]]
  | 38 => [[10,12880],[],[],[],[],[],[10],[],[10],[],[10,19],[10,43],[],[4],[],[],[],[],[10,4],[],[],[10],[],[],[],[],[],[]]
  | 39 => [[10],[],[],[],[],[],[10],[],[10,19],[],[10,19],[10,41],[],[],[3,5],[],[],[],[],[],[],[],[23,5],[24,6],[10,15],[],[],[]]
  | 40 => [[0],[0],[],[0],[0],[0],[34,25],[2004,5],[2004],[85],[18,16],[],[34,12],[34,25],[18,16],[2004,23],[85],[18,12048,16],[85],[16],[18,16]]
  | 41 => [[0,10],[4],[],[],[],[],[],[],[],[4,36],[4,5],[4,6],[4,8],[],[4,36],[4,16],[4,6],[4,8],[34,10],[31,10],[6],[10,8,12240],[],[],[],[],[],[]]
  | 42 => [[4,10],[],[16,10],[16],[16,6],[16],[],[4,54],[4,16],[4,6],[4,8],[2009,19],[2009,31],[84],[49,12112],[2009],[84],[49],[84],[16],[49]]
  | 43 => [[],[0,49],[],[],[],[],[],[4,49],[],[],[],[],[],[],[5,36],[23,5],[32,6],[36],[2002,36],[2009],[84],[36,49,11856],[],[],[],[],[],[]]
  | 44 => [[8,36],[16,49],[16,54],[16],[16,63],[16],[8,36],[8,36],[8,16],[8,36],[8],[2002,13,15],[2002,11,1],[84],[49,11856,15],[2002],[84],[49],[84],[16],[49]]
  | 45 => [[],[],[32],[],[0,10],[],[],[],[23],[23],[4,5],[],[],[14,23],[11,19],[23,54,12944],[22,14],[23,80,12816],[23],[],[32],[],[23],[],[],[32],[18,8],[]]
  | 46 => [[8],[],[16,32],[16],[16,32],[16],[],[8,23],[8,16],[8,23],[8],[23,34],[23],[23,22],[23,49,13008],[23],[32],[49],[23],[16,23],[32]]
  | 47 => [[],[],[16],[],[0,10],[],[],[],[],[],[4,5],[],[],[34,19],[11,16],[23,16,13072],[33],[23,15],[],[],[],[],[16],[23],[],[32,6],[5,8],[]]
  | 48 => [[0,10],[4],[],[],[],[],[10],[],[],[4,54],[4,5],[4,6],[4,8],[],[4],[],[],[8],[14,10],[21,10],[6],[10,8,12304],[],[],[],[33],[],[]]
  | 49 => [[6,32],[16,32],[16,32],[16],[16,6],[16,41],[6,33],[6,33],[6,16],[6],[6,8],[41,13],[33,16],[32,6],[41,15],[33,16],[32,6],[43,8],[32,41],[16,41],[32,6]]
  | 50 => [[0,10,30],[10],[],[],[],[],[10],[],[10,19],[4,10,19],[10,12],[10,14],[10,16],[10],[4,10],[],[],[16],[],[],[],[],[21,10],[24,2],[10,20,12368],[41],[],[]]
  | 51 => [[6],[],[16,41],[16],[16,6,41],[16],[],[6,23],[6,16],[6],[6,8],[23,14],[23],[23,24],[23,20,12432],[23],[33],[43,8],[23],[16,23],[33]]
  | 52 => [[0],[0],[],[],[],[0],[],[],[13137],[],[41],[16],[18,5],[34,88],[16],[24,17],[15,3],[18,5],[],[],[],[18,16],[41],[],[11,5],[],[18,16],[]]
  | 53 => [[53,13200],[53,23],[35],[11,19],[33,89],[53,13136],[],[],[11,19,90],[33,89],[13264,13328,16],[35],[11,19],[33],[13392,23],[11,19],[33,19],[35],[11,77],[11,19],[33,89]]
  | 54 => [[4,30],[4],[35],[11,10],[6],[8],[],[4,0],[4,1],[4,2],[4,3],[4,19],[4],[4],[4],[11,19],[6],[8],[6],[8],[6]]
  | 55 => [[0,18],[],[16],[16,10],[],[],[18],[],[18,19],[4,18,19],[11,12],[18,21],[],[13392],[4,5],[],[],[],[],[],[43],[16],[23,5],[24,6],[18],[43],[],[]]
  | 56 => [[16],[16],[],[],[],[],[0,16],[],[31],[],[36],[16],[36,16,13456],[13,19],[16],[24,14],[15,3],[36,16,13520],[],[],[],[],[31],[],[11,5],[],[33,16],[]]
  | 57 => [[],[0,2013],[13137],[13136],[],[],[],[],[30],[],[],[],[],[53],[],[],[],[12],[],[16],[18,16],[2004],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 58 => [[53,67],[],[53,4],[],[],[],[],[],[],[],[11,67],[33,89],[2013,13584],[4,5,77],[23,31,13648],[],[],[],[13,77],[11,67],[33,6],[74,8],[],[],[],[77],[],[]]
  | 59 => [[53,23],[53,67],[53,31],[11,67],[33,89],[53,2013],[77],[67,23],[11,23],[33],[2013,23],[77],[11,67],[33,89],[2013,15,3],[11,31],[33,31],[2013,31],[11,77],[11,67],[33,89]]
  | 60 => [[],[4,67],[13201],[],[13200],[],[],[],[53],[],[],[],[],[],[],[],[],[],[67],[],[],[],[2004],[],[],[],[],[],[],[13712],[],[],[],[],[],[]]
  | 61 => [[],[4,13776],[4,2013],[13265],[13264],[],[],[],[13840],[],[],[],[],[],[],[],[],[],[58],[13904],[],[],[],[44],[],[2012],[2004],[],[],[],[],[],[],[],[],[]]
  | 62 => [[],[4,13584],[13329],[13328],[],[],[8],[11,8],[],[],[],[],[],[],[53],[],[],[16],[],[2012],[],[2014],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 63 => [[],[23,13648],[23,26],[],[23,6],[23,8],[25,2004],[23],[5],[25,33],[25,2004],[],[23,93],[33],[2004,2014],[5,23],[23],[23],[23],[23],[33]]
  | _ => []
noncomputable def s27_h8_2 : Nat → List (List Nat)
  | 0 => [[],[4,2013],[4,13968],[26],[13392],[],[],[],[],[],[],[],[],[],[],[18,16],[],[],[16],[],[16],[],[31],[],[],[],[23],[],[],[],[],[],[],[],[],[]]
  | 1 => [[16,18],[16,18],[16,18],[16],[16,18],[16,18],[18,0],[13968,23],[23],[33],[18],[18,19],[18,1],[18,2],[18],[23,16],[33,43],[18],[23,43],[16],[18]]
  | 2 => [[],[0,4,16,2014,14032],[4,16,36,13456],[16,19,35],[],[16,6],[16],[0,16],[16],[],[],[],[],[],[11,18],[11,1],[32,21],[16],[19],[16],[57],[],[],[],[],[31],[],[]]
  | 3 => [[4,30],[4],[35],[31,10],[6],[8],[],[4,0],[4,1],[4,2],[4,3],[4,19],[4],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 4 => [[0,18],[],[],[6,10],[],[],[18],[],[14,18,19],[4,18,19],[18,12],[18,14],[],[],[4,5],[],[],[],[],[16],[],[],[23,5],[24,6],[15,3],[],[],[]]
  | 5 => [[6,41],[],[6],[],[],[],[],[],[],[],[6,61,14096],[6],[6,79],[4,5],[6,14,14160],[],[],[],[13,14],[11,5],[6],[74,8],[],[],[],[],[],[]]
  | 6 => [[6,33],[41],[14,41],[33,41],[33,6],[41],[6,33],[6,33],[6,33],[6],[6,33],[14,41],[33,41],[33,6],[41,15],[14,41],[14],[14,57],[33],[33,41],[33,6]]
  | 7 => [[],[6,61,14096],[4,5],[13,14],[61],[],[61,8],[6,2005],[],[],[],[],[],[],[],[],[6],[6,16],[6,14,61],[],[],[],[],[],[],[61],[],[]]
  | 8 => [[],[6,33,14160],[25,33],[25,23,33],[],[25,33,8],[6,2005],[25],[25,33],[6],[25,79],[],[6,33,61],[6],[6,79],[33],[33],[33],[33],[33],[33]]
  | 9 => [[6,18],[16,18],[16,18],[16],[16,6],[16,18],[6,18,0],[6,33],[6,16],[6],[6,16],[18,19],[18,1],[18,2],[18],[33,16],[24,6],[18],[24,6],[16],[18]]
  | 10 => [[4,22],[4],[13],[96,10],[6],[8],[],[],[4,1],[4,0],[4,3],[4],[4],[4],[4],[13],[6],[8],[6,14224],[8],[6]]
  | 11 => [[6],[2001],[33,10],[6],[],[79],[],[6],[6],[6],[6],[33],[6],[6,14288,14352],[79],[6,14416],[6,23,14480],[33,61],[],[6],[6,79]]
  | 12 => [[4,30,50],[4],[14],[97,10],[6],[8],[4,2],[],[4],[4],[4],[4,14,35],[4],[4],[4],[14],[6],[8],[6,14544],[8],[6]]
  | 13 => [[6,32],[],[],[],[89],[],[],[],[],[6,78,14608],[6,12,56],[6,14224],[6,16],[6,14,14416],[],[6],[6,14544],[],[],[14],[14,14545],[],[],[],[78,79],[6],[79],[6]]
  | 14 => [[6,30],[6],[14],[11,10],[6],[79],[],[],[6,77,14672],[6],[6,17],[6,14,14480],[6],[6],[6],[11,14],[6],[14],[6],[11,77],[6]]
  | 15 => [[4,30],[30],[],[43,10],[],[],[],[],[4,7],[],[4,5],[4,6],[4,8],[4],[],[],[],[4],[],[],[],[],[21,33],[6],[8],[33],[],[]]
  | 16 => [[],[],[5,30],[2001],[],[],[],[6,14,14288],[4,5],[],[],[],[],[7],[],[],[],[],[],[23,5],[5,6],[44,8],[33],[7],[95],[33],[],[7]]
  | 17 => [[6,30],[14,30],[2001,0,22],[33,30],[7],[95],[6,14,14352,7],[6,7],[6,33],[6],[6,33],[7],[14,57],[7],[14,57],[33,61],[7],[95],[7,14736],[33,61],[7]]
  | 18 => [[],[],[12,32],[],[33],[],[],[6,14,14416],[],[33],[33],[33],[],[],[33],[57],[57],[],[21,33],[21,33,56],[33,7,14736],[20,16],[],[],[33,79,95],[7],[33],[7]]
  | 19 => [[6,23],[14,30],[23,43],[23],[7],[95],[6,14,14480],[],[6,23],[6],[6,23],[],[14,23],[7],[14,31],[23],[7],[23,20],[7],[23],[7]]
  | 20 => [[4,30],[30],[],[43,10],[],[],[],[],[4],[],[4,19],[4,6],[4,8],[4],[2,4],[],[],[4],[],[],[],[],[21,59],[6],[8],[2000],[],[]]
  | 21 => [[6,28],[6,32],[2000,32],[21,28],[21,98],[17],[],[6,14224,2000],[6,28],[6,59,99],[6,17],[6,14544,33],[6,28],[6,33,99],[6,17],[21,28],[21,59,99],[17],[],[17],[17]]
  | 22 => [[0],[0],[0],[0],[],[],[0],[],[69,25,14800],[8,2007,14864],[12],[],[15],[2007,14865],[2005,2007,14928,5],[31,12],[57,20],[15],[],[12],[],[15],[23,5],[33,20],[15],[],[],[14992]]
  | 23 => [[0],[0],[0],[0],[0],[0],[],[79,69,15057],[45],[79,84],[15],[2007,14,15120],[45],[84],[15],[45],[84],[15],[45,84],[15],[15]]
  | 24 => [[],[25,69,14800],[],[0,25],[25,19],[25,100,15056],[],[],[],[0],[],[],[25],[8,25,15184],[],[],[],[44],[0,25],[],[],[25],[12],[],[25,15],[],[],[15248]]
  | 25 => [[],[0,4,53,8,14928],[4,53,8,14864],[53,19],[31,19],[53,6],[],[0,30],[53],[],[],[],[8],[],[8,0],[8,12],[8,17],[8,15],[8,25,15184],[8],[8],[8],[],[],[74],[],[],[8]]
  | 26 => [[],[25,5],[25],[],[23,5],[25,101,15120],[],[],[],[0,25],[],[],[25],[],[],[],[],[44],[],[],[],[25],[41,12],[24,17],[25,15],[],[],[2010]]
  | 27 => [[],[15],[],[14992],[16],[15],[],[16],[3,16],[],[],[16],[16],[],[15249],[16],[],[2005,15312],[34,2010],[16],[20],[2005,15376],[],[],[2017],[16],[16],[]]
  | 28 => [[4,30],[4,11152],[35],[31,10],[6],[8],[],[4,0],[4,1],[4,2],[4,3],[4,19,35],[4],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 29 => [[18,5],[15],[18,30],[18,5],[18,20],[15],[26],[5],[26],[15],[15],[15],[23,5],[32,20],[23,5]]
  | 30 => [[],[0,6,53,79,15440],[6,79],[14,86],[53,74],[],[],[0,41],[],[],[],[],[53],[],[],[41,74],[79],[74],[69,25,15504],[],[79],[74],[],[79],[74],[79],[],[79]]
  | 31 => [[],[6,25,69,15057],[14,25,15056],[0,25,15120],[25,44],[],[],[],[],[0,25],[],[],[25],[69,25,15504],[],[],[],[44],[],[],[],[25],[41,12],[95],[25,15],[95],[],[95]]
  | 32 => [[6,41],[6],[14],[53,74],[6],[53,79],[],[],[6,12,45],[6],[6,16],[6,14,15568],[6],[6],[6],[14],[6],[14],[6],[74],[6]]
  | 33 => [[6,69],[14,25],[25,0,41],[25,44],[7],[25,79],[6,14,15568],[],[6,44],[6],[6,69],[],[14,25],[7],[14,25],[2001,21,12],[7],[44,15632,15,25,16],[7],[44],[7]]
  | 34 => [[6,41],[6],[12,41],[12],[6],[12,16],[],[6,15697],[],[6],[6,16],[6],[6],[6],[6],[21],[6],[44,16],[6],[16],[6]]
  | 35 => [[],[0,53,8,15760],[],[],[],[53],[],[0,10,30],[8],[10],[53],[53],[],[],[],[8,12],[8,17],[8,18],[8,25,15824],[],[],[8],[],[],[34],[],[],[8]]
  | 36 => [[],[25],[25],[0,25],[],[25],[],[30],[25],[0,10,25,30],[25],[25],[],[8,25,15824],[],[],[],[69],[],[],[],[25],[41,12],[24,17],[25,9,18],[],[],[9]]
  | 37 => [[],[8,18],[8,18],[16,18],[16],[16,17],[8,10,15,18],[8,10,50],[16,10,50],[16,18],[16,17],[],[8,18],[8,16],[8,17],[8,69],[8,16],[8,17],[41,16],[17],[17]]
  | 38 => [[],[8,2005],[],[34,2007],[53,74],[53,79,15440],[],[],[0,30],[],[],[],[53],[8,0],[69,25,15888],[],[],[74],[34,0],[41,12],[24,17],[74],[],[],[74],[],[],[2005]]
  | 39 => [[8,2005],[],[8],[],[],[],[8],[],[],[],[8,74,15952],[8,79],[8,16016],[4,5],[8,34,16080],[],[],[8],[13,19],[11,5],[33,6],[2005,16144],[],[],[34],[],[],[8]]
  | 40 => [[8,2005],[53,2005,30],[34,2019],[53,74],[53,79],[53,8,15760],[8,2005,0],[8,2007,16208,16209,16272],[8,74],[8,79],[8,16336],[34,2007,0],[2007,11,1],[2005,22,2],[74,16400,15,8],[34,74],[34,79],[34,16337],[16464,74],[74],[74,8,16528]]
  | 41 => [[],[8,74,15952],[4,5],[13,19],[74],[61,74,6],[],[8,2005],[],[],[74],[],[8],[],[],[],[8,79],[8,44],[8,34,16592],[],[],[8],[],[],[34],[74],[74],[8]]
  | 42 => [[],[74,16144],[8,74,16016],[],[],[],[74],[10,16656],[8,10],[],[],[],[],[],[],[],[8],[8,79,16720],[],[],[8,44],[8,20],[8,34,16784],[],[],[],[],[]]
  | 43 => [[],[4,69,8,16208],[8,69,5],[69],[23,5],[33,69,6],[],[],[8,69],[],[],[],[8],[],[],[8],[],[8],[],[8,69],[8,69],[8,16848],[],[],[69],[],[],[8]]
  | 44 => [[],[8,2005,15888,16080,16272],[25,16912,5],[25,23,102,5],[25,33,79,15504,15568],[],[8,2004],[25],[25,102],[25,79],[8,15824],[],[8,102,16592],[8,79],[8,16784],[2004],[16976,25],[80,17040],[17104,79],[80,8],[79,17168]]
  | 45 => [[],[8,74,16336],[74,26],[74],[],[],[74],[8,10],[10,17232],[10],[],[],[],[8,15],[],[],[8,16,44],[8,17],[],[8],[],[79],[8,80,16848],[8],[8],[],[],[]]
  | 46 => [[],[6,16464],[],[],[11,17296],[11],[6],[],[],[],[],[],[],[],[],[],[],[8,17360],[12],[24],[20],[17104],[],[],[],[],[],[],[],[],[],[],[8],[],[],[17424]]
  | 47 => [[],[8,2005,16528],[],[],[61],[79],[],[8,32],[],[],[],[79],[8],[],[],[8,16],[8,17],[8,17488],[8,34,17168],[],[],[8,17552],[],[],[34,17553],[17424],[8],[]]
  | 48 => [[],[4,25,5],[13,25,19],[],[23,25,5],[25,6,7],[],[],[],[0,25],[],[],[],[69,25,16912],[],[],[],[],[],[],[],[],[44],[2021],[15,16],[],[],[2021]]
  | 49 => [[],[44,5],[44],[44],[15,44],[],[44],[30,44,17616],[],[],[16,10],[],[],[],[44],[],[],[95],[8,80,16848],[],[],[],[],[],[],[44],[104,17],[]]
  | 50 => [[],[5],[19],[25,2001],[2021],[],[7],[],[],[],[17680],[],[],[],[],[16976],[],[],[],[],[],[],[],[],[],[],[],[],[],[9],[],[],[17744],[],[],[2022]]
  | 51 => [[],[25],[25],[25,5],[15,25],[23],[25,95,15632],[],[],[25,44,17808],[18,25],[],[],[69,25,17040],[44],[],[],[],[25],[],[],[],[],[],[95],[44],[17744,20],[]]
  | 52 => [[],[5],[19],[12,5],[23,17872],[23],[7],[],[],[],[],[],[],[],[],[17104],[],[69],[],[],[],[],[25],[],[],[],[24,25],[12],[24],[20],[],[],[9],[],[],[17936]]
  | 53 => [[],[15249],[15248],[15,2021,2010],[61],[95],[],[],[],[16,32],[],[95],[9],[8,34,17168],[],[],[],[2007],[],[],[],[2017],[41,16],[2022,24,72,17],[2026,9,18000],[17936],[9],[]]
  | 54 => [[5],[5,0],[12,41],[5],[12,41],[12,8],[5],[5],[5],[5],[5],[5,13],[5],[5,22],[5,15],[5],[61],[44,8],[5],[5],[44,8,41]]
  | 55 => [[],[44,5],[13,19],[0,44,5],[11,5],[33,44,14,15696],[],[],[],[0,30],[],[],[41],[34],[],[],[41],[44],[12,9],[],[],[44],[41,12],[24,17],[44],[],[],[41]]
  | 56 => [[],[8,84],[],[20,2007],[20,47],[20,84],[],[],[0,30,72],[],[],[],[32],[8,0],[],[],[],[20],[34,25],[41,12],[20],[15,63],[],[],[20],[47],[],[20]]
  | 57 => [[8,32],[43,32],[43,32],[43,32],[24,20],[20,8],[8,84],[8,2001],[8,47],[8,20],[8,18064],[2001,13,2007,19],[105,47],[24,20,84],[20,8],[105,47],[24,20],[20,8],[24,72],[20,8],[20]]
  | 58 => [[8,84],[],[43,2007,57],[41,106],[24,41,84],[],[8,30],[8,2007],[8,106],[8,41],[8,18128],[50],[41],[24,30],[43,8,30],[41,106],[24,41],[43,18193,8],[24,72],[41,8],[24,41]]
  | 59 => [[],[6,69,5],[13,57],[0,69,5],[23,5],[22,69,6,7],[],[],[],[0,30],[],[],[32],[34],[],[69],[],[69],[17,9],[],[],[103],[41,12],[24,17],[69,15],[],[],[72]]
  | 60 => [[],[8,20,18064],[20,26],[20],[],[],[17],[8,10,18128],[10,32],[8],[],[],[],[8,3],[],[8,80],[8,16],[],[],[8],[],[8,17],[8],[],[],[],[],[47]]
  | 61 => [[],[15,20],[],[20,32],[20],[],[17],[16,43,107,18193],[],[10,20,32],[],[],[],[],[15,107,20,18257],[34,25],[47],[],[8],[],[],[],[],[],[17],[],[],[47]]
  | 62 => [[15],[],[15],[15],[15],[18,30],[17232,17616],[41,44],[32,20],[18,30],[18,30],[18,20],[41,44],[32,20],[32,20]]
  | 63 => [[12,32],[12,32],[12,43],[12,32],[12,20,108],[12,16,32],[17296,17872],[41,12,45],[2028,4,5],[24,72],[20,45],[41,12,45],[2006,13,19],[24,72],[20,45],[41,71],[24,12],[16],[24,20,45],[20,16,71],[20,41,16,18320]]
  | _ => []
noncomputable def s27_h8_3 : Nat → List (List Nat)
  | 0 => [[],[6,69,5],[69,31],[11,5],[0,69,5],[22,69,6,109],[],[32],[],[],[0,69],[],[32],[69],[41],[],[24],[69],[110],[34,25],[],[103],[17,12],[],[],[69,12],[69,15],[41]]
  | 1 => [[],[16],[16],[16,41,18320],[16],[],[16],[16],[16],[16],[16],[17424,17936],[24,41],[16],[16,18384],[24,41],[16],[16,18385],[],[],[16]]
  | 2 => [[],[8,2005,15376],[8,2005,15312],[16,2007],[16],[16,17],[8,10,30,18448,50],[8,16,10],[16,10],[16],[16,10],[],[8,17488,2007],[8,16],[8,17],[8,17552,2007],[8,16],[8,17],[41,16],[17],[17,18384]]
  | 3 => [[4,15],[4],[13],[18],[6],[8,18],[],[],[4,1],[4,2],[4,0],[4],[4],[4],[4],[13],[6],[8],[6],[8],[6]]
  | 4 => [[8],[2004],[2004],[79],[8,15824],[],[],[8],[8],[8],[8],[2004],[79],[8],[8,18512],[79],[8],[8,23],[8],[8,33],[]]
  | 5 => [[4,30],[],[],[16,10],[],[],[69],[],[4,9],[],[4,5],[4,6],[4,8],[4],[],[88],[4],[],[],[],[],[],[41,16],[6],[8],[],[],[]]
  | 6 => [[],[],[5,30],[18,30],[],[],[25],[8,34,18512],[4,5],[],[],[],[],[9],[],[],[],[],[],[23,5],[33,6],[5,8],[2000],[95],[9],[],[],[]]
  | 7 => [[8,18],[18],[18],[18],[18],[9,18],[8,9],[8,9],[8,88],[8,43],[8],[9],[34,112],[34,43],[9],[18,1],[18,2],[9],[43],[9],[9]]
  | 8 => [[],[],[0,10],[],[],[41],[],[34],[],[],[41],[],[88,34,18576],[16,8],[],[],[],[13,19],[41],[24,17],[15,3],[88,18],[],[],[11,5],[],[33,14],[]]
  | 9 => [[8,30],[],[12,10],[],[],[],[41],[],[4,8,2000,5],[8,112,18577],[],[8,14],[8],[4,5],[],[],[],[],[],[11,1],[33,6],[8],[],[41],[],[],[],[]]
  | 10 => [[4,18],[],[],[16,10],[],[],[18],[],[4],[],[4,19],[4,6],[4,8],[4],[3,4],[],[4],[],[],[],[],[],[41,16],[6],[8],[],[],[]]
  | 11 => [[4,41,18640],[4],[13],[53,10],[6],[8],[],[],[4,12,18704],[4,2],[4,8],[4,13,18768],[4],[4],[4],[13],[6],[8],[6],[8],[6]]
  | 12 => [[4,18832,18896],[4],[13],[53,10],[6],[8],[],[],[4,12,18960],[4,6],[4,3],[4,13,19024],[4],[4],[4],[13],[6],[8],[6],[8],[6]]
  | 13 => [[],[],[],[],[4,67],[4,6,41],[4,8,18832],[4],[],[13],[53,10],[6],[8],[4],[],[],[],[],[13],[11,10],[6],[10,8,18],[],[],[],[],[],[]]
  | 14 => [[],[],[],[4],[4,6,18640],[4,8,18896],[4],[4],[4],[4],[4],[13],[2029],[6],[8,19088],[13],[6],[8],[6],[8],[6]]
  | 15 => [[],[],[],[],[4,6,18704],[4,8,18960],[4],[12],[12],[6],[8],[4],[4],[4],[4],[12],[6],[8],[6,12],[8],[6]]
  | 16 => [[],[],[],[4,5,93],[4,6,18768],[4,8,19024],[4],[25],[25,10],[6],[8],[],[4],[4],[4],[2000],[6],[8],[6],[8],[6]]
  | 17 => [[4],[4],[],[13],[67],[6],[8],[],[],[],[],[4,6],[4,8],[4],[4,13,19152],[],[],[],[13],[67],[6],[10,8,19216],[],[],[],[67],[],[]]
  | 18 => [[4,10],[],[13,10],[67],[2005,6],[2005,8],[4,10,5],[4,2026],[4,67],[4,6],[4,8],[13,10,19],[67],[2005,48,6],[2005,19280,44,45,8],[13,67],[13,6],[13,8],[67],[67],[79]]
  | 19 => [[4,10,30],[4],[],[13],[],[6],[10],[],[],[],[4,67],[4,6,41],[],[4],[],[],[],[],[13],[115,10],[6],[10,8,15],[],[],[],[],[],[]]
  | 20 => [[4],[],[13],[],[6],[8],[53,8,19344],[4,8],[8,34,19408],[],[],[4],[4,8],[13,16],[114,16],[24,6],[2005,19472],[2005,14928,3],[],[],[13],[13,8],[],[],[41,8],[6],[32,6],[]]
  | 21 => [[4],[4,10],[],[29],[],[6],[8],[],[],[],[4],[],[8],[4,10,5],[],[4,29],[4,6],[4,8],[29],[23,5],[6],[10,8,19536],[],[],[],[],[],[]]
  | 22 => [[4],[],[2004,19600],[2004],[2005,6],[2004,8],[],[],[4,91,19152],[4,6],[4,8,19408],[2004,19664,5],[2004,23,5],[2005,33,6],[2004,19728,19792,19856,8],[2004],[2026],[2004],[19920,6],[2004],[79]]
  | 23 => [[2029],[],[],[],[],[],[],[],[],[4,67],[],[],[67],[],[],[13201],[],[2004],[],[],[],[],[13200],[],[],[],[],[],[],[19984],[],[],[],[],[],[]]
  | 24 => [[10,19088],[8],[10],[],[34],[],[10],[],[10,2005],[],[],[10,92,19280],[10,41],[],[8,10],[10,51,19728],[],[],[],[],[],[2005],[34,10],[19984,10],[2005],[],[],[]]
  | 25 => [[8,30],[],[8],[],[],[],[74,8],[],[4,8,74,14928],[],[8,44],[8,20],[8,15,19472],[4,5],[8,34,19792],[],[],[8],[13,19],[11,5],[33,74,6],[],[],[],[34],[],[74],[74,8]]
  | 26 => [[8,18,10,30],[8,10],[74,10,20048],[34,10],[13712,10],[2005],[],[8,15,2005,16400],[],[8,41,74,19216,45],[8,32,79,20],[8,2005],[2007,19536,19537,19856],[8,74],[8,79],[34,2007],[74],[74,79,20112],[34,74],[34,79],[20176,74]]
  | 27 => [[6],[],[],[],[10],[],[6],[],[],[],[],[4,20240],[67],[32],[],[],[19920],[],[],[],[],[],[11,10],[11],[33],[20176],[],[],[],[],[],[],[8],[],[],[]]
  | 28 => [[4],[4],[],[13],[],[6],[8],[],[],[],[4,67],[4,6],[4,8],[4],[4,13,20304],[],[],[],[13],[11,5],[6],[10,8,16144],[],[],[],[],[],[]]
  | 29 => [[4],[],[13],[30,29,20368],[],[6],[8],[4,30,19],[4,13,20304],[],[],[],[29],[29],[30,29,10256],[23,5],[33,6],[30,44,20432],[],[],[],[8],[41,29],[32,6],[2004],[],[],[]]
  | 30 => [[4,10,30],[4],[],[34],[],[6],[10],[],[4,10,30],[4,54,20496],[4,67],[4,6],[],[4],[],[],[],[],[26,10],[23,5],[6],[10,8,15],[],[],[],[],[],[]]
  | 31 => [[4],[],[34],[],[6],[8],[53,8,20560],[4,5],[29],[],[],[],[],[5,16],[23,5],[24,6],[68,8,15],[68,8,11216],[],[],[],[13,8],[],[],[41,8],[],[32,6],[]]
  | 32 => [[18,30],[15],[18,30],[18,30],[18,20],[15],[16144,20432],[41,44],[32,20],[15],[15],[15],[41,44],[32,20],[32,20]]
  | 33 => [[4,10],[4],[],[13],[],[6],[8],[],[4,10,30],[],[4,67],[4,6],[4,8],[4],[4,13,20624],[],[],[],[13],[11,5],[6],[8],[],[],[],[],[],[]]
  | 34 => [[4,20624],[4],[23],[23],[6],[8],[],[],[],[4,6],[4,8],[],[4],[4],[4],[5],[6],[8],[6],[8],[6]]
  | 35 => [[4,20688,20752],[4],[13],[48],[6],[8],[],[],[],[],[4,8,20816],[4],[4],[4],[4],[13],[6],[8],[6,48],[8],[6]]
  | 36 => [[4,6],[13,14],[116],[6],[6,12],[79],[4,6,14,20880],[4,6],[4,6],[4,6],[4,6],[13,14],[6],[6,13],[13,8],[6,116],[6,116],[79],[],[6],[6,44]]
  | 37 => [[4,8],[13,16],[16],[16],[8],[8,12],[4,8],[4,8],[4,6],[4,8],[4,8],[13,16],[13,6],[8,13],[8,13],[16],[8,16],[8,16],[8],[8,48],[]]
  | 38 => [[4,2026],[4,5],[13,10],[2000,5],[],[],[],[],[],[],[],[4,6],[4,8],[],[],[4,5],[4,5],[4,5],[],[5],[6],[8],[5],[6],[8],[5],[],[]]
  | 39 => [[4],[4,5],[5],[5],[6],[8],[],[],[],[4,6],[4],[],[4,5],[4,5],[4,5],[5],[5],[5],[5],[5],[6]]
  | 40 => [[4,19152],[20944,5],[93],[61,6],[16592,8],[],[],[4,6,20880],[4,8],[5],[61],[21008,5],[61,93],[93],[61,6]]
  | 41 => [[4,10,30],[4],[],[13],[33,10],[6],[8],[],[4,10,30],[],[4,48,20688],[4,6],[4,8],[4],[4,13,21072],[],[],[],[13],[11,5],[6],[8],[],[],[],[78],[],[]]
  | 42 => [[],[4,30],[],[4,48,20752],[4,6],[4,8],[4],[4,13,21136],[4],[4],[4],[13],[33,10],[6],[8],[13],[6],[8],[6,78],[8],[6]]
  | 43 => [[4,32],[4],[13],[33,10],[6],[8],[],[],[4,16,20816],[4,6],[4,3],[4,13,21200],[4],[4],[4],[13],[6],[8],[6,78],[8],[6]]
  | 44 => [[4,21072,21136],[4],[33],[33],[6],[8],[],[],[4,5,93],[],[4,8,21200],[],[4],[4],[4],[33],[6],[8],[6,33],[8],[6]]
  | 45 => [[],[0,4,41,6],[4,5],[13,14],[11,5],[6],[53,8],[0,41,6],[],[],[],[],[53],[],[],[6,12],[6],[6,16],[6,14,21264],[],[],[],[],[],[],[],[],[]]
  | 46 => [[4,6],[2026],[33,61],[6],[6,21264],[79],[],[4,6,61,20880],[4],[],[4,6],[33],[6,21328],[6,21392],[79],[6],[6,23],[33,8],[],[6],[6,79]]
  | 47 => [[4,10,30],[4],[],[13],[13840,10],[6],[10,8,16656],[],[4,10,30],[],[4,44,45],[4,6],[4,8,21456],[4],[4,13,21520],[],[],[],[13],[11,5],[6],[10,8,16144],[],[],[],[],[],[]]
  | 48 => [[],[4,30],[],[4,44,45],[4,6],[4,8,21584],[4],[4,13,21648],[4],[4],[4],[13],[21712,10],[6],[8,20048],[13],[6],[8],[6],[8],[6]]
  | 49 => [[4,41],[4],[13],[13904,10],[6],[8,16720],[],[],[4,44,45],[4,2],[4,8,17],[4,13,21776],[4],[4],[4],[13],[6],[8],[6],[8],[6]]
  | 50 => [[4,21456,21584],[4],[13],[2012],[6],[8,18],[],[],[4],[4,6,17],[],[4],[4],[4],[4],[13],[6],[8],[6],[8],[6]]
  | 51 => [[4,21520,21648],[4],[2000,10],[2004],[6],[8,16784],[],[],[4,5,93],[4,6,21776],[],[],[4],[4],[4],[2000],[6],[8],[6],[8],[6]]
  | 52 => [[4,30],[4,21840],[4,44],[4,6],[4,8],[13,30],[18,30],[18,6],[15],[13,44],[13,6],[13,8],[32,6],[15],[15]]
  | 53 => [[4,30,21840],[],[],[18,10],[],[],[44],[],[],[],[4,5],[4,6,7],[],[4],[],[],[],[],[],[],[],[],[44],[6],[8],[],[],[]]
  | 54 => [[],[0,4,53,8,14928],[4,5],[13,19],[11,5],[33,53,6],[8],[0,53,8,19344],[8],[34],[53],[53],[8],[],[],[8,12],[8,17],[8,18],[8,25,21904],[],[],[8],[],[],[34],[],[],[8]]
  | 55 => [[4,8,19408],[2000,36],[2014],[79],[8],[8,21904],[],[4,8],[4,6],[4],[],[2000],[79],[8,21968],[8,22032],[79],[8],[8,23],[8],[8,33],[]]
  | 56 => [[],[0,4,53,2000,10256],[4,26],[13,35],[11,5],[33,6],[53,8],[0,30,2000,20368],[26],[10],[23],[],[],[],[],[23,2000,12],[33,43],[18,16],[5,19,26],[31],[57],[],[23],[33],[],[],[],[]]
  | 57 => [[],[4,51],[34,10],[10],[],[],[80],[4,9],[],[],[4],[],[4],[4,19],[],[4,5],[4,6],[],[],[23,5],[6],[8],[76],[6],[],[],[],[]]
  | 58 => [[8,2004],[26],[35],[53,10],[],[],[74],[],[],[4,8,9],[8,5,44],[8,20],[8,9],[5,19,26],[4,5,26],[8],[8],[],[8],[23],[33],[],[11,5],[33,6],[],[],[23],[8]]
  | 59 => [[4],[4,5],[5],[5],[6],[8],[4],[],[4],[4],[4],[],[],[4,5],[4,5],[5],[5],[5],[5],[5],[6]]
  | 60 => [[4],[4,22096],[26],[23,5],[6],[8],[4],[],[4],[4],[4],[],[4,5],[],[4,8],[5],[6],[8],[6,23],[8],[6]]
  | 61 => [[4],[4,22160],[26],[23,5],[6],[8,16848],[4],[],[4],[4],[4],[],[4,5],[4,6],[],[5],[6],[8],[6],[8],[6]]
  | 62 => [[],[25,4,2000,19664],[],[23,5],[25,33,2001,6],[25,16912,2000,8],[25,2004,19600],[5,26],[23,5],[25,2001],[25,2004],[],[23,5,20944],[33,2026],[2000],[5,22224],[26,22288],[26],[23,5],[23,5],[33,22352]]
  | 63 => [[2000,2004],[5,23],[5,22224],[5,23],[33],[2004],[5,4],[],[5],[33],[2000],[],[],[5,23],[5,23],[5],[5],[5,22416],[5],[5],[33]]
  | _ => []
noncomputable def s27_h8_4 : Nat → List (List Nat)
  | 0 => [[6,2026],[33,22480],[26,22288],[23,5],[33],[16976,79],[6,33,21392],[],[6,5,61],[6,21328],[6,79],[],[23,5],[],[33,8],[5,26],[5],[26,22544],[23,5],[23,5],[33,22608]]
  | 1 => [[8,2004],[80,16912,2004,22672],[26],[23,5],[33,79],[80,17040,8],[8,2000,22032],[],[8,5,21008],[8,79],[8,21968],[],[23,5],[33,79],[],[5,22416],[26,22544],[5],[23,5],[23,5],[33,8,22736]]
  | 2 => [[6,19920],[23],[23,22800],[23],[33,14416],[17104,79],[],[6,23,22864,22928],[6,5,61],[6,33],[6,79],[23],[5,23],[23],[23],[],[],[23,8,22992],[5],[23],[33,23056]]
  | 3 => [[8,2004],[23],[23,23120],[23],[33],[80,8],[],[8,23,23184],[8,5,93],[8,33],[8],[23],[5],[23],[23],[],[23,6],[],[23],[5],[33]]
  | 4 => [[6,79],[33],[33],[33,79],[33],[79],[],[6,33,61],[6,33,79],[6],[6,8],[33],[33],[33],[33],[33],[33],[33],[],[],[6]]
  | 5 => [[6],[22352,33],[33,61],[6],[8,17168],[6,23248],[],[6],[6],[6],[6],[33],[6,22608],[8,22736],[6,23312,23376],[6,23056],[8],[6,23,23440],[6],[],[]]
  | 6 => [[4,10],[4],[],[],[],[6],[],[],[4,5],[],[4,5],[4,6],[4,8],[4],[4,5],[5],[],[4],[13,5],[5],[6],[8],[],[],[],[],[],[]]
  | 7 => [[4],[4],[5],[5],[6],[8],[],[],[4],[4,6],[4],[4,5,26],[4,5],[4],[4],[5],[5],[5],[5],[5],[6]]
  | 8 => [[4,10,30],[4],[],[10],[10],[],[8],[],[4,10,30],[],[4,48,119],[4,6],[4,8],[4],[4,51,22096],[62],[],[4],[13,10],[11,5],[6],[8],[],[],[],[78],[],[]]
  | 9 => [[4],[4],[35],[31,10],[6],[8],[],[],[4,19,121],[4],[4],[4,19,26],[4,19],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 10 => [[],[0,4,41,6],[4,5],[13,14],[11,5],[6],[53,8],[0,32,6,41],[],[],[],[],[53],[],[],[6,5,12],[6],[6,16],[5,14,26],[],[],[],[],[],[],[],[],[]]
  | 11 => [[4,10,30],[],[],[10],[],[],[10,8,17232],[],[4,10,30],[],[4,16,45],[4,6],[4,8,49],[4],[4,51,22160],[],[],[],[13,10],[11,5],[6],[10,8,26],[],[],[],[],[],[]]
  | 12 => [[4,20496],[4,11344],[35],[31,10],[6],[8],[],[],[4],[4],[4],[4,19,26],[4],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 13 => [[],[0,4,53,8,11216],[4,5],[13,19],[11,5],[33,6],[8],[0,53,8,20560],[5],[34],[23],[33],[],[],[],[8,5,12],[8,17],[8],[5,25,26],[],[],[],[],[],[],[],[],[]]
  | 14 => [[10,30],[10],[10],[11],[],[],[],[],[],[10,12,56],[4,10,30],[10,21],[10,16],[10,31,22800],[],[4,10],[],[],[],[13,10],[],[],[6,10],[],[],[33,6],[74,8],[2033]]
  | 15 => [[6,20240],[],[],[77],[53,10],[6],[],[],[],[6,61,116],[],[6],[6,79],[6,14,22864],[6],[4,5],[],[],[14],[13,14],[],[],[6],[],[77],[78],[74,8],[6]]
  | 16 => [[6,23],[14,31],[11,77],[2034,0,2032,30],[33,6,14608],[17360,79],[6,23,31,22928],[6,23,116],[6,23],[6],[6,23],[11,31,116],[14,31],[14],[14,31],[11,61,116],[11,6],[11,77],[33,78],[2016,15,3],[33,6,23504]]
  | 17 => [[8,32],[8],[34],[11,61],[33,78,79],[8],[],[],[8,16,66],[8,17],[8],[8,31,22992],[8],[8],[8],[11,31],[33,31],[8],[11,33],[8],[8]]
  | 18 => [[6,32],[],[],[2033],[89],[17424],[6],[],[],[6,78,23504],[6,16],[6,16],[6,23568],[6,14,23056],[],[6],[],[6,23632],[],[14],[],[14,23633],[],[78],[],[79],[6],[]]
  | 19 => [[10,30],[],[],[],[],[],[],[],[],[10,12,16],[4,10,16],[10,20],[10,16],[10,31,23120],[],[4,5],[],[],[],[13,10],[],[],[8,5],[],[],[33,6],[58,8],[]]
  | 20 => [[8,2031],[],[],[],[53,10],[],[],[],[],[8,16],[],[8,79],[8],[8,31,23184],[],[4,5],[],[],[],[13,19],[],[],[8],[77],[],[33,6],[8],[]]
  | 21 => [[8,16],[16],[11,16],[16],[16],[16],[8,23],[8,16],[8,16],[8,23],[8],[11,16],[16,13],[33,31],[16],[11,16,1],[11,77],[11,8],[16,22],[16],[16]]
  | 22 => [[],[0,4,41,6],[4,5],[13,14],[11,5],[6],[8],[0,6,32],[6],[14],[],[6],[8],[],[],[6,12],[6],[6,3],[6,14,23248],[],[],[],[],[],[],[],[],[]]
  | 23 => [[4,30,50],[4],[13],[124,10],[6],[8,17488],[],[],[4,1],[4,2],[4,3],[4],[4],[4],[4],[13],[6],[8],[6,23568],[8],[6]]
  | 24 => [[4],[4],[14],[125,10],[6],[8,17552],[4,2],[],[4],[4],[4,3],[4,14,35],[4],[4],[4],[14],[6],[8],[6,23632],[8],[6]]
  | 25 => [[6,41],[6],[14],[11,77],[6],[8],[],[],[6,16,23696],[6],[6,3],[6,14,23440],[6],[6],[6],[11,14],[6],[8],[6],[8],[6]]
  | 26 => [[],[5],[19],[0,5],[5],[33],[44,114],[],[],[0,5],[23],[],[],[5,19,22224],[5],[],[],[],[12,5],[],[],[],[],[23,5],[18,5],[],[],[]]
  | 27 => [[],[6,5],[14,19],[0,22,2001,7],[23,5],[22,6],[2021,24],[],[],[0,30,33,23760],[23],[25],[],[26,35,22288],[26],[],[],[],[33,19],[],[],[],[23,5],[],[18,16],[23],[],[23824]]
  | 28 => [[],[],[],[],[],[6],[2021],[25,6],[],[],[],[],[],[],[25],[22352],[],[],[],[],[],[],[],[],[],[],[],[23824],[18],[2000,5],[],[],[23],[],[],[]]
  | 29 => [[],[0,4,5],[4,5],[12,4],[5],[12,6],[12,8],[0,5],[],[],[5],[],[],[],[23,5],[],[23,5],[16],[31],[],[],[],[],[],[],[],[],[]]
  | 30 => [[],[0,4,43,33,10448],[4,5],[14,4],[21,5],[22,2],[20,8],[0,30,33,23888],[],[],[23],[],[],[],[33,19],[23,5],[],[18,16],[57],[],[],[],[],[],[],[23],[],[]]
  | 31 => [[],[6,5],[12,19],[0,11,12,23,23952],[11,12,1],[12,2],[12,16],[],[],[0,12],[12,23],[12],[],[],[23],[12],[23],[],[23,19],[12],[31],[],[],[],[16],[],[16],[16]]
  | 32 => [[4],[],[30],[30,33,23888],[30],[],[2007],[4,5],[4,51,22096],[],[],[],[],[13,19],[30,33,10448],[23,5],[5,6],[44,8],[],[],[],[],[33],[22,6],[43,8],[33],[],[]]
  | 33 => [[8,43],[],[],[20,10],[],[],[20],[],[8,19],[4,8,9],[8,5],[],[8,9],[8],[4,5],[],[],[],[8],[],[],[],[20,5],[20],[],[23],[20],[8]]
  | 34 => [[],[],[30],[16,10],[],[],[30,44,17616],[4,5],[4,51,22160],[],[],[],[],[13,19],[18,88],[23,5],[33,6],[30,5],[],[],[],[],[41,16],[32,6],[15,8],[],[],[]]
  | 35 => [[],[],[18,5],[44,41],[23],[],[44],[5,19,22416],[5],[5],[],[],[],[19],[19],[],[],[],[5,15],[],[23,5],[15,5],[5],[33],[],[],[5],[33]]
  | 36 => [[],[],[30,33,23760],[],[30],[],[17680],[10,51,22480],[],[4,5],[],[],[],[],[7,19],[],[],[],[7,30],[33],[22,33],[24016,24],[30,23],[30,5],[44,8],[33],[],[24080]]
  | 37 => [[],[],[18,24016],[2021,32],[],[33],[17744],[26,35,22544],[8,5],[6,5],[],[],[],[20,19],[14,19],[],[],[],[22,15,7,9],[23,5],[],[15,33,8,9],[23,5],[22,95],[],[23],[23],[33,95,24144]]
  | 38 => [[],[],[24080],[23824,32],[],[2022],[25],[6,14,22608],[],[],[],[],[],[],[],[],[],[],[],[33],[],[],[33],[33,95,24144],[7],[33],[23,7],[]]
  | 39 => [[],[],[18,10],[],[],[],[25,44,17808],[10,51,22672],[],[4,5],[],[],[],[],[9,19],[],[],[],[9,18,5,10],[41,44],[32,20],[15,88],[23,5],[33,6],[30,5],[],[],[]]
  | 40 => [[],[],[2021],[18,33],[],[95],[25],[8,34,22736],[],[],[],[],[],[],[],[],[],[],[],[33],[],[],[33],[33,24144],[9],[33],[23,9],[]]
  | 41 => [[8,33],[18,43],[15],[18,43],[18,20],[9,18],[8,9],[8,9],[8,33],[8,20],[8],[9],[33,44],[20],[9],[15,16],[15],[],[20,45],[9,23,24208],[]]
  | 42 => [[23],[30],[12,10,23],[23],[],[],[],[10,31,22800],[],[],[4,5],[],[],[],[],[13,19],[],[],[11,12],[23,30,24272],[22,21],[43,16],[7,23],[],[],[5,6],[44,8],[2004]]
  | 43 => [[8,23],[31],[23,16],[23],[33,95],[9],[8,31,22992],[],[8,23],[8,23],[8],[],[23],[31],[9],[23],[23,22],[9],[23],[9],[9]]
  | 44 => [[],[],[16,32],[2004],[33],[17936],[7],[6,14,23056],[],[33],[33],[],[33],[],[33],[57],[],[57],[33,21],[21,33,16],[33,20,45],[33,7,24336],[],[33],[],[33],[7],[]]
  | 45 => [[],[],[12,10],[],[],[],[],[10,31,23120],[],[],[4,5],[],[],[],[],[13,19],[],[],[11,12],[23,18],[32,20],[15,16],[9,5],[],[],[33],[5,8],[]]
  | 46 => [[],[4,5],[13,19],[0,25,5],[23,5],[7],[9],[6],[14],[0,25],[],[6],[8],[6,14,23248],[],[],[],[],[],[],[],[],[21,12],[25,7,72],[25,9,18],[],[],[]]
  | 47 => [[4,30],[4],[],[16,10],[],[],[2007],[],[4,7],[],[4,5],[4,6],[4,8],[4],[],[],[],[8],[],[],[],[],[21,16],[6],[8],[33],[],[]]
  | 48 => [[],[],[25,30],[2000,33],[],[],[2026],[6,14,23312],[4,5],[],[],[],[],[7],[],[],[],[],[],[23,5],[5,6],[5,8],[33],[7],[9],[33],[],[]]
  | 49 => [[6,33],[14,57],[2000,0,2026,30],[33,61],[7],[9,18000],[6,14,23376,7],[6,7],[6,33],[6],[6,8],[7],[14,57],[7],[9],[33,61],[7],[9],[7,24336],[9],[7]]
  | 50 => [[6,23],[14,31],[23,16],[23],[7],[9],[6,14,23440],[],[6,23],[6],[6,8],[],[14,23],[7],[9],[23],[7,23,87],[9,23,24208],[7],[9],[7]]
  | 51 => [[4,10],[],[],[],[],[6],[10],[],[4,5],[4,31],[4,5],[4,6],[],[4],[4],[],[],[],[34,5],[5],[6],[5,8,15],[],[],[],[],[],[]]
  | 52 => [[4,27],[4],[50],[23,10],[6],[8],[],[4,0],[4,0],[4,2],[4,3],[4],[4],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 53 => [[10,30],[],[],[],[],[10],[10],[],[10,19],[4,10,19],[10,12],[10,14],[],[],[4,5],[],[],[],[34,10],[],[],[],[23,5],[24,6],[10,15],[],[],[]]
  | 54 => [[],[],[],[],[57],[],[12,8,24401],[8],[],[],[],[],[4,8,24464],[13,19],[16],[24,14],[8],[127,8,24528],[],[],[],[],[],[],[11,5],[],[32,6],[]]
  | 55 => [[4,41],[],[],[16,5],[],[],[44],[],[4,19],[4,5],[4,5],[4,6],[],[4],[4],[],[],[],[],[],[6],[],[5],[6],[8],[],[],[]]
  | 56 => [[],[0,4,5],[4,5],[12,19],[5],[12,6],[8],[0,5],[5],[2004],[5],[12],[],[],[8,5],[],[8,5],[8],[],[],[],[],[],[],[],[],[],[]]
  | 57 => [[8,5],[],[12,10],[2004],[],[],[],[],[4,8,5],[8,5],[],[8,5],[8],[4,5],[5],[],[],[],[],[5],[33],[8],[5],[33],[],[],[],[]]
  | 58 => [[2000,23],[19],[19,0],[19],[33,62],[44,34],[19],[19,3],[19],[33],[44,23],[19],[19],[19],[19],[19],[19,22],[19,15],[19],[19],[33,34]]
  | 59 => [[],[12,5],[0,11,12,19],[12,19],[11,1],[12,14],[12,16],[5],[0,12,23,24400],[34],[12],[12],[],[8,5],[],[],[],[],[],[],[23,17],[16],[],[],[],[],[],[]]
  | 60 => [[4,24464],[4],[16,10],[16],[6],[8],[4,1],[4,19],[],[4],[4],[4],[4],[4],[4],[19],[6],[8],[6],[8],[6]]
  | 61 => [[4,10],[4],[],[10],[10],[],[10,8,18128],[],[4,10,30],[4,57],[4,48],[4,6,41],[],[4],[4],[],[],[8],[34,10],[23,5],[6],[10,8,15],[],[],[],[82],[],[]]
  | 62 => [[4,22],[4,30],[50],[33,10],[6],[8],[],[4,0],[4,1],[4,0],[4,3],[4],[4],[4],[4],[33,59],[6],[8],[6,28],[8],[6]]
  | 63 => [[10,30],[10],[34],[],[10],[],[10,43,18192],[],[10,57],[4,10,30],[10,48],[10,14],[],[],[4,5],[],[],[],[6,10],[],[],[],[23,5],[24,6],[10,15],[82],[],[]]
  | _ => []
noncomputable def s27_h8_5 : Nat → List (List Nat)
  | 0 => [[4,32],[],[],[16,10],[],[],[80],[],[4,19],[4,7],[4,19],[4,6,7],[],[4],[4],[],[],[],[],[59],[],[],[23,5],[6],[8],[],[],[]]
  | 1 => [[6,43],[],[],[16,10],[],[],[20],[],[6,95],[],[6,61],[6],[],[],[3,5],[],[],[],[6],[],[],[],[23,5],[6],[15,3],[82],[],[]]
  | 2 => [[6,33],[34,2011],[43,2035,30],[33,61],[24,6],[20,18256,24],[6,33],[6,33],[6,33],[6],[6,24],[34,95],[33,61],[24,6],[20,24],[33,61],[24,6],[20,24],[24,82],[20,24],[20]]
  | 3 => [[4],[4],[],[],[],[],[],[],[],[4,32],[4,41],[4,6],[4,8],[2,4],[54],[41],[],[4],[14,10],[21,10],[6],[10,8,24592],[],[],[],[],[],[]]
  | 4 => [[],[],[10,80,12880],[16,10],[],[],[15],[4,36],[4],[4,30],[],[],[],[18,19],[18,19],[18,19],[18,6],[15],[],[],[],[],[41,16],[32,6],[15],[],[],[]]
  | 5 => [[4,15],[4],[18],[18],[6],[8,18],[],[4,0],[4,1],[4,2],[4,0],[4],[4],[4],[4],[41,59],[6],[8],[6],[8],[6]]
  | 6 => [[10,30],[10],[10],[23],[],[],[10],[],[10,31],[10,12,56],[4,10,30],[10,21,41],[],[],[],[4,5],[],[],[],[34,10],[],[],[6,10],[],[],[24,6],[10,15],[16]]
  | 7 => [[6,23],[43,2011],[23,44],[43,2012,30],[24,6,131],[20,45],[6,23],[6,23],[6,23],[6,82],[6,23],[23,44,45],[2006,13,19],[24,6],[20,24],[23,44],[23,6],[20,24],[24,6],[20,24,81],[20]]
  | 8 => [[25,32],[],[80],[],[16,10],[],[80],[],[14,80,19],[11,80,19],[4,80,19],[22,80,14,64],[],[23],[132],[4,80],[],[],[23],[],[24],[],[6,5],[],[],[80,24,44],[15,3],[]]
  | 9 => [[4],[10],[],[],[],[],[],[],[],[4,54],[4,16],[4,6],[4,8],[3,4,10,49],[54],[4],[4],[],[34,10],[31,10],[6],[10,8,12240],[],[],[],[],[],[]]
  | 10 => [[4,22],[4],[50],[23,10],[6],[8],[],[4,19],[4,0],[4,0],[4,3],[4],[4],[4],[4],[23,27],[6],[8],[6],[8],[6]]
  | 11 => [[16,41],[16,41],[16],[],[16],[16],[2033,2004],[16],[41],[16],[16],[16],[41],[16],[16],[16,41,2],[16],[16],[16,41],[16],[]]
  | 12 => [[4,30],[4],[35],[11,10],[6],[8],[],[4,19,22],[4,1],[4,2],[4,3],[4,19,35],[4,19],[4],[4],[11,19],[6],[8],[6],[8],[6]]
  | 13 => [[6,41],[6,16,33],[16,41],[16,41],[16,134],[16,18384],[],[6,23568,2000],[6,82],[6,16,135],[6,16],[6,23632,33],[6,33,82],[6,16,135],[6,16],[21,82],[21,16,135],[17],[],[17],[16,17]]
  | 14 => [[4,15],[4],[16,10],[16],[6],[8],[],[4,19],[4,0],[4,2],[4,0],[4],[4],[4],[4],[23,16],[6],[8],[6],[8],[6]]
  | 15 => [[4,30],[4],[16,10],[11,10],[6],[8],[],[4,15],[4,1],[4,2],[4,3],[4,19],[4],[4],[4],[11,16],[6],[8],[6],[8],[6]]
  | 16 => [[4],[4],[],[10],[],[],[10,8,18448],[],[],[4,2026],[4,16],[4,6],[4,8],[2,4],[4],[],[],[8],[14,10],[21,10],[6],[10,8,12304],[],[],[],[41],[],[]]
  | 17 => [[4,2026],[4],[],[16,10],[],[],[2007],[],[4],[],[4,19],[4,6],[4,8],[4],[2,4],[],[],[8],[],[],[],[],[21,16],[6],[8],[2000],[],[]]
  | _ => []
noncomputable def s27_h8 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s27_h8_0 (i % 64)
  | 1 => s27_h8_1 (i % 64)
  | 2 => s27_h8_2 (i % 64)
  | 3 => s27_h8_3 (i % 64)
  | 4 => s27_h8_4 (i % 64)
  | 5 => s27_h8_5 (i % 64)
  | _ => []
noncomputable def s27_chk8 (j : Nat) : Bool := stOKF false s27_T s27_t 7 229 s27_st7 (s27_st8 j) (s27_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_0 : ∀ j, 0 ≤ j → j < 32 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_1 : ∀ j, 32 ≤ j → j < 64 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_2 : ∀ j, 64 ≤ j → j < 96 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_3 : ∀ j, 96 ≤ j → j < 128 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 96 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_4 : ∀ j, 128 ≤ j → j < 160 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 128 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_5 : ∀ j, 160 ≤ j → j < 192 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 160 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_6 : ∀ j, 192 ≤ j → j < 224 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 192 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_7 : ∀ j, 224 ≤ j → j < 256 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 224 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_8 : ∀ j, 256 ≤ j → j < 288 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 256 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_9 : ∀ j, 288 ≤ j → j < 320 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 32 288 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C8_10 : ∀ j, 320 ≤ j → j < 338 → s27_chk8 j = true := span_ok (by decide +kernel : span s27_chk8 18 320 = true)
private theorem s27_C8 : ∀ j, 0 ≤ j → j < 338 → s27_chk8 j = true := (range_split s27_C8_0 (range_split s27_C8_1 (range_split s27_C8_2 (range_split s27_C8_3 (range_split s27_C8_4 (range_split s27_C8_5 (range_split s27_C8_6 (range_split s27_C8_7 (range_split s27_C8_8 (range_split s27_C8_9 s27_C8_10))))))))))
theorem s27_I8 : LevelNF false s27_T 8 338 s27_st8 := levelStepF s27_B s27_W s27_I7 s27_C8
noncomputable def s27_st9_0 : Nat → List Nat
  | 0 => [sw140,sw0,sw1,sw2,sw3,sw5,sw145]
  | 1 => [sw6,sw0,sw1,sw2,sw109,sw3,sw5,sw145]
  | 2 => [sw0,sw1,sw196,sw2,sw3,sw5,sw145]
  | 3 => [sw6,sw0,sw1,sw2,sw3,sw5,sw110,sw145]
  | 4 => [sw276,sw0,sw1,sw2,sw3,sw5,sw145]
  | 5 => [sw6,sw0,sw1,sw2,sw3,sw5,sw145,sw329]
  | 6 => [sw6,sw0,sw1,sw18,sw2,sw3,sw5,sw145]
  | 7 => [sw6,sw0,sw1,sw2,sw21,sw3,sw5,sw145]
  | 8 => [sw6,sw0,sw1,sw2,sw3,sw5,sw75,sw145]
  | 9 => [sw6,sw0,sw1,sw2,sw3,sw5,sw145,sw187]
  | 10 => [sw6,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 11 => [sw6,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 12 => [sw6,sw0,sw114,sw1,sw2,sw3,sw5,sw145]
  | 13 => [sw6,sw0,sw124,sw1,sw2,sw3,sw5,sw145]
  | 14 => [sw6,sw0,sw1,sw2,sw3,sw5,sw98,sw145]
  | 15 => [sw6,sw0,sw163,sw1,sw2,sw3,sw5,sw145]
  | 16 => [sw6,sw0,sw1,sw2,sw3,sw5,sw145,sw312]
  | 17 => [sw6,sw0,sw1,sw292,sw2,sw3,sw5,sw145]
  | 18 => [sw6,sw0,sw1,sw277,sw2,sw3,sw5,sw145]
  | 19 => [sw6,sw0,sw1,sw2,sw3,sw5,sw272,sw145]
  | 20 => [sw6,sw0,sw1,sw167,sw2,sw3,sw5,sw145]
  | 21 => [sw6,sw0,sw1,sw2,sw3,sw5,sw145,sw273]
  | 22 => [sw6,sw0,sw1,sw2,sw42,sw3,sw5,sw145]
  | 23 => [sw6,sw0,sw1,sw2,sw295,sw3,sw5,sw145]
  | 24 => [sw6,sw0,sw1,sw2,sw3,sw315,sw5,sw145]
  | 25 => [sw6,sw0,sw1,sw2,sw3,sw5,sw145,sw177]
  | 26 => [sw117,sw0,sw1,sw18,sw2,sw3,sw5,sw145]
  | 27 => [sw291,sw0,sw1,sw18,sw2,sw3,sw5,sw145]
  | 28 => [sw154,sw0,sw1,sw18,sw2,sw3,sw5,sw145]
  | 29 => [sw0,sw15,sw1,sw18,sw2,sw3,sw5,sw145]
  | 30 => [sw0,sw114,sw1,sw18,sw2,sw3,sw5,sw145]
  | 31 => [sw0,sw124,sw1,sw18,sw2,sw3,sw5,sw145]
  | 32 => [sw0,sw163,sw1,sw18,sw2,sw3,sw5,sw145]
  | 33 => [sw0,sw13,sw1,sw2,sw21,sw3,sw5,sw145]
  | 34 => [sw0,sw13,sw1,sw2,sw3,sw5,sw145]
  | 35 => [sw0,sw1,sw2,sw143,sw3,sw5,sw145]
  | 36 => [sw0,sw1,sw50,sw18,sw2,sw3,sw5,sw145]
  | 37 => [sw0,sw1,sw297,sw18,sw2,sw3,sw5,sw145]
  | 38 => [sw0,sw1,sw162,sw18,sw2,sw3,sw5,sw145]
  | 39 => [sw0,sw1,sw162,sw18,sw2,sw3,sw5]
  | 40 => [sw0,sw1,sw162,sw2,sw3,sw5,sw145]
  | 41 => [sw0,sw1,sw162,sw2,sw3,sw5]
  | 42 => [sw0,sw114,sw1,sw2,sw21,sw3,sw5,sw145]
  | 43 => [sw0,sw124,sw1,sw2,sw21,sw3,sw5,sw145]
  | 44 => [sw0,sw1,sw18,sw2,sw3,sw5,sw272,sw145]
  | 45 => [sw0,sw163,sw1,sw2,sw21,sw3,sw5,sw145]
  | 46 => [sw0,sw1,sw18,sw2,sw3,sw5,sw145,sw273]
  | 47 => [sw0,sw1,sw18,sw2,sw42,sw3,sw5,sw145]
  | 48 => [sw0,sw1,sw18,sw2,sw295,sw3,sw5,sw145]
  | 49 => [sw0,sw1,sw18,sw2,sw3,sw315,sw5,sw145]
  | 50 => [sw0,sw1,sw18,sw2,sw3,sw5,sw145,sw177]
  | 51 => [sw0,sw1,sw61,sw2,sw3,sw5,sw145]
  | 52 => [sw117,sw0,sw1,sw2,sw3,sw5,sw145,sw187]
  | 53 => [sw117,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 54 => [sw117,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 55 => [sw117,sw0,sw163,sw1,sw2,sw3,sw5,sw145]
  | 56 => [sw117,sw0,sw1,sw2,sw3,sw5,sw145,sw312]
  | 57 => [sw0,sw1,sw330,sw2,sw3,sw5,sw145]
  | 58 => [sw291,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 59 => [sw291,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 60 => [sw291,sw0,sw163,sw1,sw2,sw3,sw5,sw145]
  | 61 => [sw0,sw15,sw1,sw2,sw3,sw5,sw75,sw145]
  | 62 => [sw0,sw1,sw2,sw8,sw3,sw5,sw75,sw145]
  | 63 => [sw0,sw199,sw1,sw2,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st9_1 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw42,sw3,sw75,sw145]
  | 1 => [sw0,sw1,sw2,sw38,sw5,sw145]
  | 2 => [sw154,sw0,sw1,sw184,sw2,sw3,sw5,sw145]
  | 3 => [sw0,sw1,sw184,sw2,sw3,sw5,sw145]
  | 4 => [sw154,sw0,sw1,sw2,sw3,sw186,sw145]
  | 5 => [sw0,sw1,sw2,sw3,sw186,sw145]
  | 6 => [sw154,sw0,sw1,sw2,sw3,sw5,sw187]
  | 7 => [sw154,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 8 => [sw154,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 9 => [sw154,sw0,sw114,sw1,sw2,sw3,sw5,sw145]
  | 10 => [sw154,sw0,sw124,sw1,sw2,sw3,sw5,sw145]
  | 11 => [sw154,sw0,sw163,sw1,sw2,sw3,sw5]
  | 12 => [sw154,sw0,sw1,sw2,sw42,sw3,sw5,sw145]
  | 13 => [sw154,sw0,sw1,sw2,sw3,sw5,sw177]
  | 14 => [sw0,sw15,sw1,sw2,sw3,sw5,sw145,sw187]
  | 15 => [sw0,sw1,sw2,sw8,sw3,sw5,sw145,sw187]
  | 16 => [sw0,sw114,sw1,sw2,sw3,sw5,sw145,sw187]
  | 17 => [sw0,sw248,sw1,sw2,sw3,sw5,sw145]
  | 18 => [sw140,sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 19 => [sw0,sw15,sw1,sw158,sw2,sw3,sw5,sw145]
  | 20 => [sw0,sw1,sw158,sw2,sw3,sw5,sw145]
  | 21 => [sw0,sw313,sw15,sw1,sw2,sw3,sw5,sw145]
  | 22 => [sw0,sw15,sw1,sw2,sw188,sw5,sw145]
  | 23 => [sw0,sw314,sw15,sw1,sw2,sw3,sw5,sw145]
  | 24 => [sw0,sw15,sw1,sw2,sw3,sw5,sw256,sw145]
  | 25 => [sw0,sw189,sw15,sw1,sw2,sw3,sw5,sw145]
  | 26 => [sw0,sw189,sw1,sw2,sw3,sw5,sw145]
  | 27 => [sw0,sw15,sw1,sw2,sw3,sw5,sw145,sw229]
  | 28 => [sw0,sw15,sw1,sw2,sw8,sw3,sw5,sw145]
  | 29 => [sw0,sw15,sw1,sw8,sw3,sw5,sw145]
  | 30 => [sw0,sw15,sw8,sw3,sw5,sw145]
  | 31 => [sw0,sw15,sw114,sw1,sw2,sw3,sw5,sw145]
  | 32 => [sw0,sw15,sw124,sw1,sw2,sw3,sw5,sw145]
  | 33 => [sw0,sw15,sw1,sw2,sw3,sw5,sw98,sw145]
  | 34 => [sw0,sw15,sw163,sw1,sw2,sw3,sw5,sw145]
  | 35 => [sw0,sw15,sw1,sw2,sw3,sw5,sw145,sw312]
  | 36 => [sw0,sw15,sw1,sw2,sw42,sw3,sw5,sw145]
  | 37 => [sw0,sw15,sw1,sw2,sw295,sw3,sw5,sw145]
  | 38 => [sw0,sw15,sw1,sw2,sw3,sw315,sw5,sw145]
  | 39 => [sw0,sw15,sw1,sw2,sw3,sw5,sw145,sw177]
  | 40 => [sw181,sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 41 => [sw181,sw0,sw1,sw2,sw3,sw5,sw145]
  | 42 => [sw0,sw114,sw1,sw2,sw8,sw3,sw5,sw145]
  | 43 => [sw0,sw124,sw1,sw2,sw8,sw3,sw5,sw145]
  | 44 => [sw0,sw163,sw1,sw2,sw8,sw3,sw5,sw145]
  | 45 => [sw0,sw1,sw2,sw88,sw8,sw3,sw5,sw145]
  | 46 => [sw0,sw1,sw2,sw84,sw8,sw3,sw5,sw145]
  | 47 => [sw0,sw1,sw2,sw182,sw8,sw3,sw5,sw145]
  | 48 => [sw0,sw1,sw2,sw182,sw3,sw5,sw145]
  | 49 => [sw0,sw1,sw2,sw8,sw42,sw3,sw5,sw145]
  | 50 => [sw0,sw1,sw2,sw8,sw295,sw3,sw5,sw145]
  | 51 => [sw0,sw1,sw2,sw8,sw3,sw315,sw5,sw145]
  | 52 => [sw0,sw1,sw2,sw8,sw3,sw5,sw145,sw177]
  | 53 => [sw0,sw1,sw74,sw2,sw3,sw5,sw145]
  | 54 => [sw0,sw1,sw2,sw239,sw3,sw5,sw145]
  | 55 => [sw0,sw114,sw163,sw1,sw2,sw3,sw5,sw145]
  | 56 => [sw0,sw114,sw1,sw2,sw3,sw5,sw145,sw312]
  | 57 => [sw0,sw114,sw1,sw167,sw2,sw3,sw5,sw145]
  | 58 => [sw0,sw114,sw1,sw2,sw3,sw5,sw145,sw273]
  | 59 => [sw0,sw1,sw243,sw2,sw3,sw5,sw145]
  | 60 => [sw0,sw1,sw2,sw212,sw3,sw5,sw145]
  | 61 => [sw0,sw124,sw163,sw1,sw2,sw3,sw5,sw145]
  | 62 => [sw0,sw124,sw1,sw167,sw2,sw3,sw5,sw145]
  | 63 => [sw316,sw0,sw1,sw2,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_st9_2 : Nat → List Nat
  | 0 => [sw0,sw201,sw1,sw2,sw3,sw5,sw145]
  | 1 => [sw0,sw163,sw1,sw172,sw2,sw3,sw5,sw145]
  | 2 => [sw0,sw1,sw172,sw2,sw3,sw5,sw145]
  | 3 => [sw0,sw163,sw1,sw2,sw210,sw3,sw5,sw145]
  | 4 => [sw0,sw1,sw2,sw216,sw3,sw5,sw145]
  | 5 => [sw0,sw163,sw1,sw2,sw42,sw3,sw5,sw145]
  | 6 => [sw220,sw0,sw1,sw2,sw3,sw5,sw145]
  | 7 => [sw0,sw203,sw1,sw2,sw3,sw5,sw145]
  | 8 => [sw0,sw1,sw2,sw3,sw27,sw5,sw145]
  | 9 => [sw0,sw1,sw2,sw3,sw22,sw5,sw145]
  | 10 => [sw0,sw1,sw2,sw3,sw5,sw261]
  | 11 => [sw0,sw1,sw2,sw42,sw3,sw145,sw177]
  | 12 => [sw0,sw1,sw2,sw3,sw262,sw5,sw145]
  | 13 => [sw0,sw1,sw2,sw3,sw331,sw5,sw145]
  | 14 => [sw264,sw0,sw1,sw2,sw3,sw5,sw145]
  | 15 => [sw0,sw191,sw1,sw2,sw3,sw5,sw145]
  | 16 => [sw0,sw1,sw2,sw222,sw5,sw145]
  | _ => []
noncomputable def s27_st9 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s27_st9_0 (i % 64)
  | 1 => s27_st9_1 (i % 64)
  | 2 => s27_st9_2 (i % 64)
  | _ => []
noncomputable def s27_h9_0 : Nat → List (List Nat)
  | 0 => [[],[],[],[0,1],[0,2],[0,3],[0],[0],[0],[0],[0],[4,10000],[4,12],[4,6],[4,8],[13,12],[13,6],[13,8],[10064,6],[16],[18,6]]
  | 1 => [[],[],[0],[],[0,19],[0,10129],[0,10193],[0],[0],[0],[0],[0],[0],[4,25],[4,25,26],[4,12],[4,6],[4,8],[],[2000],[2002,6],[18,8],[2000,27,12],[2002,28,6],[18,8],[2003],[16],[18,6]]
  | 2 => [[0,5],[0,5,26],[0,10256],[0,5],[0,10320],[0,10384],[],[26,10449],[5],[26],[26],[26,10513],[5,27,1],[26,22],[26,15],[23,5],[33,10576],[10641,10704],[23,5],[23,5],[33,10768]]
  | 3 => [[],[],[0,10129],[0,40],[0],[],[0,17],[0],[0],[0],[0],[0],[0],[4,6],[4,6],[4,6],[4,6],[4,6],[41,12],[6],[6,10832],[18,8],[6,10896],[6,27],[16],[],[6],[6,18]]
  | 4 => [[],[],[0,35,10960],[0,1],[0,2],[],[0],[0],[0],[0],[0],[4,11024],[4,12],[4,6],[4,8],[45],[11088,6],[15],[45],[15],[15]]
  | 5 => [[],[],[0,10193],[0,16],[0,17],[0],[],[0],[0],[0],[0],[0],[0],[4,8],[4,8],[4,6],[4,8],[4,8],[16],[43],[8],[8,18],[16],[8],[8,16],[8],[8,18],[]]
  | 6 => [[],[],[],[0,10257],[0,5],[0,41],[0,49],[],[],[0,50],[0],[0,6],[0],[],[4,11152,5],[4,5,12],[4,32,5],[4,5,16],[26,11216],[5,27,12],[26,28],[18,26,11280],[23,5],[32,6],[18,8],[23,5],[16],[18,6]]
  | 7 => [[],[],[0,19],[],[0,19],[0,41],[0,55],[0,50],[0],[],[0],[0],[0],[10,25],[10,4,26],[10,12],[10,41],[10,16],[],[41,12],[32,25],[18,16],[41,27,12],[32,28,6],[18,50,11344],[32,12],[16],[18,16]]
  | 8 => [[],[],[0,10321],[0,56],[0,2],[],[0,17],[0,6],[0],[0],[0],[],[0],[6],[6],[6],[6],[6],[41,12],[6],[6,11408],[18,16],[6,11472],[6,27,11536],[16],[],[6],[6,18]]
  | 9 => [[],[],[0,10385],[0,16],[0,17],[0,3],[],[0],[0],[0],[0],[0],[],[8],[8],[8],[8],[8],[16],[32,41],[8],[8,18],[16],[8],[8,16],[8],[8,18],[]]
  | 10 => [[],[4,0,10512],[],[4,35,10448],[4,58],[4,6],[4,8],[4,50,11600],[4,11152],[53,10],[53,10],[6],[8],[],[],[4,12,38],[4,6],[4,8],[4,11664,11728],[4],[4],[4],[2000],[6],[8],[6],[8],[6]]
  | 11 => [[],[],[4,10000,25,19],[],[4,23,5],[4,33,6,7],[4,11024,8,9],[5],[25],[25,0,26],[23,5],[25,6],[25,8],[4,11664,11728],[],[4,5],[4,5],[4,5],[],[23,5],[33,6],[2000],[5,27,12],[26,28],[26,18],[23,5],[23,5],[33,6]]
  | 12 => [[],[4,0,1],[],[4,31],[4,1],[4,6],[4,8],[4,50],[4],[12,10],[12],[6],[8],[],[4,11792],[],[4,6],[4,8],[4],[4],[4],[4],[23,5],[6],[8],[6],[8],[6]]
  | 13 => [[],[4,0,2],[],[4,57],[4,48],[4,2],[4,8],[4,50,11856],[4,32],[43,10],[33,10],[6],[8],[],[4,11920],[4,12],[],[4,8],[4],[4],[4],[4],[33,59],[6],[8],[6,28],[8],[6]]
  | 14 => [[],[],[4,6,10577],[4,6,5],[4,6],[],[4,6,17],[5],[43],[23,5],[6],[6,0],[43],[4,5],[4,5],[4],[],[4,5],[23,5],[6],[6,11984],[43],[6],[5,27,6],[23,5],[],[6],[6,18]]
  | 15 => [[],[4,0,3],[],[4,10640],[4,44],[4,6],[4,3],[4,18],[4],[16,10],[16],[6],[8,18],[],[4,12048],[4,12],[4,6],[],[4],[4],[4],[4],[2000],[6],[8],[6],[8],[6]]
  | 16 => [[],[],[4,8,10705],[4,8,5],[4,8,17],[4,8],[],[5,16],[16],[16],[16],[8],[8,0],[4,5],[4,5],[4,5],[4],[],[16],[33,6],[8],[8,12112],[16],[8],[5,16],[8],[8,28],[]]
  | 17 => [[],[],[12,11,0,27,12176,12241],[12,13,2000,19],[12,11,1],[12,33,41],[12,45,16,34],[23],[12,27,50],[12,41],[12],[12,41],[12,16],[23,4,26],[2000],[23],[33],[2000],[],[],[23,27,6],[23,18,16],[12],[33,41],[2000],[23,12],[16],[33,16]]
  | 18 => [[],[],[6,13,0,28,12304,12369],[6,13,2002,35],[6,33,61],[6,22,2],[6,11088,43,17],[32],[28,50],[43,32],[33,32],[28],[43],[6,28,26],[6,33],[6,33],[6],[6,33],[],[28,12],[],[28,8],[33,61],[6],[43,63],[28],[33,61],[28]]
  | 19 => [[],[],[6,19],[6,19],[6,2],[6,0,2],[6,17],[6],[25],[25,41],[6],[6,0],[25,41],[6],[6],[6],[6,12432],[6],[41,25],[6],[],[43],[6],[6,27],[41,43],[],[6],[6,18]]
  | 20 => [[],[],[8,13,0,18,12497],[8,13,18,35],[8,18,44],[8,18,14],[8,15,3],[18],[16,18],[16,18],[16],[16,18],[16,18],[8,18,26],[8,2000],[8,16],[8,43],[8],[],[18,12],[18,6],[],[2000],[43],[8],[43],[16],[18]]
  | 21 => [[],[],[8,19,35],[8,16],[8,17],[8,3],[8,0,3],[8],[16],[16],[16],[8],[8,0],[8],[8],[8],[8],[8],[16],[63],[8],[],[16],[8],[8,16],[8],[8,28],[]]
  | 22 => [[],[],[6,10064,2003,31],[6,11,0,27,12560,12624],[6,11,12,38],[6,22,10896,2],[6,45,16,17],[23],[12,32],[12,27,50],[12,27],[12,6,11472],[12,16],[6,23],[6,23,26],[6,12,38],[6,28],[6,16],[23,27,12688],[23,12,38],[28],[43,16],[],[],[23,18,16,27,12752],[6],[16,27],[28,16]]
  | 23 => [[],[],[8,16,31],[8,11,0,16,12816],[8,11,12,1],[8,16,17],[8,15,3],[16],[12,16],[12,16],[12],[12,16],[12,8],[8,23],[8,16],[8,12],[8,23],[8],[16,18],[16],[33,41],[16],[],[16,18],[],[16,27],[8],[16]]
  | 24 => [[],[],[6,18,57],[6,18,44],[6,15,18,17],[6,18,2],[6,15,8,3],[18],[16,18],[16],[16,18],[16,6],[16],[6,33],[6,16],[6,18,26],[6],[6,8],[33,16],[18,63],[28],[18],[18,12],[28],[16],[],[],[6]]
  | 25 => [[],[],[6,10769],[6,16],[6,2],[6,3],[6,0,2],[6],[16],[16],[6],[8,16],[6,0],[6],[6],[6],[6],[6,12880],[16],[6],[8],[6,12944],[6,16],[8],[6,16,13008],[6],[],[]]
  | 26 => [[],[0,5],[],[0,13073],[],[0,33],[0,49],[0],[],[0],[0],[0],[0],[],[23],[5],[23],[18,5],[23,13137],[5,11,1],[23,33],[18,23,13200],[23],[32,33],[18,16],[23],[16],[18,16]]
  | 27 => [[],[0,5],[],[0,41],[0,5],[],[0,41],[0],[],[0],[0],[0],[0],[],[33],[33],[32],[18,16],[32,13265],[32,33],[32],[18,32,13328],[33],[32],[18,16],[32],[16],[18,16]]
  | 28 => [[],[0,5],[],[0,13393],[0,5],[0,41,13456],[],[0],[],[0],[0],[0,50],[0,49,50],[],[2005,69],[41,12],[32,41],[18,13520,16],[50,13585],[41,71,12],[32,72,17],[18,50,15],[41,12],[32,41],[18,13649,16],[32,12],[16],[18,16,41]]
  | 29 => [[4,0,10,30],[4,11152],[],[51],[23,5],[33,6],[2005],[],[],[],[4,23,5,13712,75],[4,32,6,41],[4,13776,8,49],[],[5,26],[4,5,26],[4,5],[4,13840,5],[26,13],[5,77,26],[26,78],[26,13904,13968],[23,5],[33,6],[51,8],[23,5],[23,5],[33,6]]
  | 30 => [[4,0,5],[4],[],[41],[5],[33],[41],[],[],[4,23,5],[],[4,23,5],[4,23,5],[],[4,5],[5],[4,5],[4,5],[5,14033],[5],[5,33],[5,45,14096],[5],[33],[2004,8],[5],[5],[33]]
  | 31 => [[4,0,10,30],[4,32],[],[32],[23,5],[32],[32],[],[],[4,32,14160],[4,23,5],[],[4,32,49],[],[4,5],[4,5],[5],[4,5],[26,14225],[5,33],[26,22],[26,14288,14352],[23,5],[32],[2008,8],[23,5],[23,5],[32]]
  | 32 => [[4,0,10,30],[4],[],[18,10],[18,5],[18,6],[18,13520],[],[],[4,13776,2009,14416],[4,23,5],[4,32,6,41],[],[],[4,13840,5],[4,5],[4,5],[5,26],[26,14481],[5,81,26],[26,82],[18,26,15],[23,5],[33,6],[18,8],[23,5],[18,5],[18,6]]
  | 33 => [[10,0,30],[10,30],[35],[],[31,10],[32],[50],[],[10,35],[],[10,31,19],[10,32,41],[10,14544,2004,55],[10,19],[10,35],[10,31,19],[10,32,41],[10,2004],[],[19],[32,19],[35],[19,14608,35],[32,14672,6],[35,14736,14800],[31,19],[31,19],[32,41]]
  | 34 => [[4,0,50],[4,50],[11217,35],[13136,50],[13264,6],[13584,8],[],[4,58,35],[4,27,83],[4,22,6,2],[4,15,8,3],[4,35],[4,14864,83],[4,14928,6],[4,8],[14032,35],[14224,6],[14480,8],[14992,6],[15056,8],[79]]
  | 35 => [[26],[35],[],[23,5],[32],[50],[26],[],[5],[26],[26],[],[19],[32,19],[35],[5,26,27,37],[26,22,39],[26,15,15120],[23,5],[23,5],[32,41]]
  | 36 => [[5],[5,0],[],[41],[5],[32],[41],[5],[],[5],[5],[5],[5],[],[5,23],[],[5,23],[5,23],[5,14609],[5],[5,33],[5,15184,15248],[5,23],[32,33],[2004,2009],[5,23],[5],[32,33]]
  | 37 => [[26],[32],[],[32],[23,5],[32],[32],[26],[],[26],[5],[26],[26],[],[32,41],[23,5],[],[32,41],[26,14673],[5,33],[5,26],[26,15312,15376],[23,5],[32],[2008,84],[23,5],[23,5],[32]]
  | 38 => [[18],[18,0,30],[],[18,30],[18,5],[18,30],[18,50],[18,26],[],[26],[5],[26],[18,26],[],[18,14545,2009,15440],[18,23,5],[18,32,41],[],[26,14737],[5,15184,26],[26,15312],[5,26],[23,5],[32,41],[18,15505,49,15568],[23,5],[18,23,5],[18,32,41]]
  | 39 => [[26],[50],[],[50],[23,5],[32],[26],[],[26],[5],[26],[],[15633,15696],[23,5],[32,41],[26,14801],[5,15248,26],[26,15376],[23,5],[32,41],[23,5]]
  | 40 => [[18,26],[15,50],[18,50],[18,44],[18,20],[15,50],[15,26],[13904,26],[45],[14288,20],[15,26],[15,35],[15,1],[15,2],[],[45],[15761,20],[15,15824],[45],[15,45],[15,15888]]
  | 41 => [[11280,26],[15,50],[11345,50],[13200,45],[13328,50],[15,26],[13968,26],[14096,26],[14352,26],[15,15952],[15,45],[15,16016],[16081,45],[16145,16208],[16272,45]]
  | 42 => [[10,0,30],[10],[31],[],[31],[41],[41],[],[10,31],[10,4,31,27,35],[],[10,31,41],[10,31,55],[10,19],[10,4,31,14864],[19],[10,41],[10,2004],[],[19],[31],[31],[19,31,27],[31,33],[31,45,16080],[31],[31],[41]]
  | 43 => [[10,0,30,32,50],[10],[32],[],[32],[32],[32],[],[10,32,19],[10,4,32,22,35],[10,31,32,19],[],[10,32,55],[10,57],[10,4,32,14928],[10,57],[32],[10,85],[],[41,57],[32],[57],[32,33],[32,22],[32,15760,16144],[32],[41,57],[32]]
  | 44 => [[6],[],[41],[33,32],[32],[41],[41],[],[6,33],[6,33],[6],[6,16336,5],[6,33],[41,14],[33,21,19],[32,22,2],[41,16400,2],[41,20,16208],[33,41],[32],[],[43,54],[32,6],[33,6,5],[33,41],[],[32,6],[41,84]]
  | 45 => [[10,0,30,16464,50],[10],[18],[],[18,10],[18,10],[18,13648],[],[10,13777,80,16528,19,35],[10,4,14544,15,16592,19,35],[10,31,73,19],[10,32,43,41],[],[10,80],[10,4,26],[10,73],[10,43],[55],[],[2004,73],[2011],[18,55],[2004,81,44],[2011,82,6],[18,15504,15,10,3],[2011],[18,55],[18,43]]
  | 46 => [[8],[],[16,54],[16],[16,63],[16],[16,0,49,16657],[],[8,36],[8,16],[8,36],[8],[8,16720,49,16784],[2009,34,19],[2009,31,16],[84],[49,15568,15824],[49,16848,16912],[2009],[84],[49],[],[84],[16],[16,23,5],[49],[49,32],[]]
  | 47 => [[23],[],[32],[23,30,50],[23],[32],[32],[],[23],[23,26],[5,23],[23],[23],[23,14993],[23,22,26],[5,23,27],[23,22],[23,45,16272],[23,16976],[23,61],[32],[2008,84],[],[],[23,49,17040],[5],[23],[32,41]]
  | 48 => [[16],[],[16,41],[16,0,30],[16],[16,33],[16],[],[23],[18,23,26],[5],[23],[18,5],[23,15057],[18,23,15,26],[5,11,1],[23,33],[18,23,15],[18,23,17104],[23],[33],[18,16],[],[18,23,33],[],[23],[5],[18,16]]
  | 49 => [[18],[],[18,32],[18,32],[18,0,30],[18,32],[18],[],[33],[33],[18,32,5],[32],[18,33],[32,86],[32,33],[18,32,15,17],[32],[18,32,15],[33],[18,32,84],[32],[18,49],[18,23,32,5],[32],[18,33],[],[],[32]]
  | 50 => [[6],[],[16,32],[16],[16,6,41],[16,41],[16,0,30],[],[6,33],[6,16],[6],[6,8],[6,17168,5],[41,14],[33,21,16],[32,22,2],[41,15,15888],[41,17232,2],[33,16],[32,6],[43,8],[41,17297],[32,41],[16,41],[16,23,41,17360],[32],[],[]]
  | 51 => [[0,5],[0,5,26],[0,13072],[0,5],[0,87],[0,17424],[],[26,17489],[5],[26],[26],[26,17553],[5,27,1],[26,22],[26,15],[23,5],[33,87],[17617,17680],[23,37],[23,5],[33,87]]
  | 52 => [[],[0,17424],[0,17425],[],[0,17],[0,3],[],[0],[0],[0],[0],[0],[],[17744,2004],[16],[32,41],[16],[16,18],[16],[32,41],[16],[16,18],[16,32],[16],[16],[16],[16,18],[]]
  | 53 => [[],[11,4,0,77,17808,17872],[11,4,23,77,26,17489],[11,13,31,77,35,17488],[],[11,77,6],[11,77,8],[53,17936,41],[53,23],[53,31],[58],[33,89],[53,17744],[],[],[11,58],[33,89],[18000,18,18064,16],[23,31,18128],[11,23],[33],[18192,23],[11,31],[33,31],[18193,31],[11,77],[11,58],[33,89]]
  | 54 => [[],[23],[23,19],[23,0,26],[],[23,7],[23,9],[23],[25],[23,0],[5],[25,33],[25,2004],[23,31,18128],[],[5],[23],[23],[],[19],[31],[31],[5,23,27],[23,33],[23,18],[23],[23],[33]]
  | 55 => [[],[16,4,0,18,18256],[16,4,18,26],[16,18,17616],[],[16,18,6],[16,15,3],[16,18],[16,18],[16,18],[16],[16,18],[16,18],[],[18,31],[18,1],[18,21],[],[18192,23],[23],[33],[16],[23,16],[33,43],[18],[23,43],[16],[18]]
  | 56 => [[],[16,5,26],[16,17681],[],[16,17],[16],[16,0,3],[16],[16],[5],[16],[16],[16,0],[23],[5],[23],[16],[],[16],[33],[16],[16,18321],[16,23],[16],[5,11,1],[16],[16,33],[]]
  | 57 => [[0,5],[0,5,26],[0,41],[0,5],[0,39],[0,41],[],[26],[5,26],[22,5],[26],[26,18385],[5,27,1],[22,5,2],[26,15],[23,5],[22,39],[18449,84],[22,5],[23,5],[22,39]]
  | 58 => [[],[6,0,78,18512,18576],[6,33,26],[14,57,35],[33,77,58],[],[33,78,8],[6,0,2005,32],[6,33],[14,57],[33,61],[6],[53,79],[],[],[6,33,61,18640,94],[6,22,2],[6,18,79,16],[33,57,18704],[6,33],[6],[6,33],[14,57],[14],[14,57],[33],[33,61],[33,6]]
  | 59 => [[],[25,33],[25,33,19],[25,0,33,26],[25,23,33],[],[25,33,9],[25,33],[25],[25,0,32],[25,33],[7],[25,95],[33,57,18704],[],[33],[33],[33],[],[33],[33],[57],[33],[33,22],[33,18],[33],[33],[33]]
  | 60 => [[],[6,0,18,18768],[6,18,26],[16,18,18448],[16,18,44],[],[16,15,3],[6,0,18],[6,18],[16,18],[16],[6],[16,18],[],[6,18,57],[6,18,12],[6,17],[],[6,33],[6,16],[6],[16],[33,16],[17],[17],[17],[16],[17]]
  | 61 => [[6,30,50],[6],[14],[89,10],[6],[],[79],[],[],[6,56],[6,2],[6,18832,2],[6,17],[6,14,18896],[6],[6],[6,18960],[6],[14],[6],[6,13,18961],[14],[6,19024],[6,77,19088],[79],[],[6],[6,79]]
  | 62 => [[6,30],[14,30],[2001,0,30],[33,30],[7],[],[95],[6,14,18896],[],[6,33],[6],[6,19152,5],[6,33],[],[14,57],[7],[7,19153],[14,57],[33,21,56],[7],[7,19216,19280],[95],[7,19344],[7,23,19408],[33,61],[],[7],[7,95]]
  | 63 => [[4,0,50],[4,50],[11409,50],[98,50],[2],[17],[],[4,18832,19472,35],[4,27,99],[2],[4,15,8,3],[4,18960,19152],[4,99],[2],[4,17],[98,99],[2],[17],[2,19536],[17],[2]]
  | _ => []
noncomputable def s27_h9_1 : Nat → List (List Nat)
  | 0 => [[11472,32],[11473,32],[21,32],[21,87],[],[17],[19024,19344],[21,39],[21,56],[2,19536],[17],[21,39],[21,56],[2,19537],[17],[],[],[17],[2],[17],[2]]
  | 1 => [[11536,50],[11537,50],[27,37],[2],[17],[19088,19408],[27,37],[2],[17],[27,37],[2],[17],[2],[17],[2]]
  | 2 => [[],[0],[],[0,19600],[0,5],[0,84,19664],[],[0],[0],[0],[0],[0],[0],[],[2005,69,19729],[45],[2005],[15],[2007,19793,19856],[45],[2005,72,17],[15],[45],[2017,20],[15],[45],[15],[15,19920]]
  | 3 => [[0,5],[0,5,26],[0,13392],[0,5],[0,84],[0,49],[],[26],[5,26],[26],[15,5],[26,19985],[5,27,1],[26,22],[15,26,20048],[23,5],[33,84],[15,49],[23,5],[15,5],[15,49]]
  | 4 => [[],[0,19664],[0,19665],[0,45],[],[],[0],[0],[0],[0],[0],[20112,20176],[45],[17],[15],[45],[17],[15],[17],[15],[15,17]]
  | 5 => [[0,13456],[0,13457],[0,45],[0,2],[0,17],[20240,20304],[20368,45],[2],[15,17],[20369,45],[2],[15,17],[2],[15,17],[2]]
  | 6 => [[],[0],[0],[0],[0],[],[0,50],[0,50],[0],[0],[],[20432,20496],[41,12],[17],[3,20560],[41,12],[17],[3,20561],[17],[3],[3]]
  | 7 => [[],[8,0,2005,20624,20688,20752],[8,2005,26],[34,2007,35],[53,77,74,58],[53,78,79,20112,20240],[],[8,0,2005,50],[8,2005],[34,2019],[53,74],[53,79],[8,20432],[],[],[8,71,74,20816,45],[8,72,79,17],[8,20880,15,3],[2007,20944,20945,21008],[8,74],[8,79],[8,21072],[34,74],[34,79],[34,21073],[21136,74],[74],[74,8,21200]]
  | 8 => [[],[25,11024,69,19729,5,26],[25,11025,19728,19,35],[25,0,21264,19856,5,26],[25,23,44,5],[25,33,95,20176,20304],[],[25,69],[25],[25,0,50],[25,44],[25,95],[9,20496],[2007,20944,20945,21008],[],[2004],[2007,69],[44,21328,9],[],[2004,25],[2017,25],[44,21329,9],[2004,71,12],[21392,72,25,17],[44,21456,15,9],[21520,44],[44],[44,9,21584]]
  | 9 => [[],[8,0,45,5,21648],[8,45,5],[12,45,31],[12,11,1],[12,33,41,45,20368],[],[8,0,41,50],[8,41],[12,41],[12],[12,41],[8,41],[],[8,71,21713],[],[8,71,17],[8,15,3],[8,2004],[12],[8,41],[8,45],[41,12],[105,41],[44,45],[41],[16],[44,8,41]]
  | 10 => [[],[8,0,72,21776,21840],[8,2005,26],[20,11089,2007,57],[20,33,47,48],[17],[],[8,0,32,50,72,21904],[8,32],[43,32],[43,32],[17],[8,17],[],[8,72,21969],[8,71,47],[],[8,15,17],[8,2007],[8,47],[17],[8,22032],[105,47],[17],[17,22096],[17,72],[17],[17]]
  | 11 => [[],[15,20048],[15],[15],[15],[15],[15,50,22160],[18,13520],[18,13648],[18,44],[18,17],[],[15],[15],[15,17],[21072,21328],[45],[22032,17],[45],[22097,17],[45]]
  | 12 => [[],[12,45,23],[12,45,31],[12,11,0,45,71,22224],[12,20,11,27,1],[12,17],[],[12,32],[12,32],[12,32,50],[12,43],[12,17],[16,17],[21136,21520],[24,71,22288],[41,12,45],[17,72],[17,45],[24,71,22289],[41,12,45],[17,72],[17,45],[],[],[17],[12],[16,17],[17,22352]]
  | 13 => [[],[15,19920],[15,19921],[15,16,66],[15,17],[],[16,41],[16,41],[16],[16,17],[3],[21200,21584],[41,16],[17],[3,22416],[41,16],[17],[3,22417],[17,22352],[3],[]]
  | 14 => [[8,30,50],[8],[34],[17744,10],[79],[8,20432],[],[],[],[8,16,111],[8,17],[8,3],[8,22480,3],[8,34,22544],[8],[8],[8],[8],[34],[34],[8],[8,13],[79],[8],[8,77],[8],[8,78],[]]
  | 15 => [[8,30],[34,30],[2004,0,30],[2004],[95],[9,20496],[],[8,34,22544],[],[8,88],[8,79],[8],[8,22608,5],[],[34,112],[34,79],[9],[9,22609],[2004,41,16],[95],[9],[9,22672,22736],[95],[9],[9,23],[9],[9,33],[]]
  | 16 => [[8,30],[8],[16,10],[16],[16,10],[8,41],[],[],[8,22801],[],[8,17],[8],[8,27,3],[8],[8],[8],[8],[8],[41],[41],[8],[8,22864],[41],[8],[8,11],[8],[8,33],[]]
  | 17 => [[4,0,18,50],[4,50],[18,50],[18,50],[17],[3,20560],[],[4,22480,22928,35],[4,27,113],[4,17],[3],[4,22608],[4,113],[4,17],[3],[22865,113],[17],[3],[17],[3],[3]]
  | 18 => [[],[],[],[],[4,58],[4,6,22992],[4,8,23056],[4,23120,23184],[4],[13],[53,10],[6],[8],[],[],[4,12,23248],[4,6],[4,8],[4,13,23312],[4],[4],[4],[13],[6],[8],[6],[8],[6]]
  | 19 => [[4,23120,23184],[4,10],[],[13,10],[17936,10],[2005,6],[2005,8],[],[],[],[4,41,67,23376,23440],[4,32,6,41],[4,23504,8,23568],[4,10,26],[2026,23632,23633,23696],[4,67],[4,6],[4,8],[13,10,35],[23760,77,10,58],[2005,78,6],[2005,23824,23888,23952,8],[13,67],[13,6],[13,8],[24016,6],[2031,8],[79]]
  | 20 => [[50,11600],[],[50,11601],[41],[32,50],[50],[50,10512],[24080,24144],[41,67],[32,41],[24208,24272],[50,10513],[41,27,1],[32,22,2],[50,15,24336],[41,67],[32,41],[24209,24273],[32,41],[41,67],[32,41]]
  | 21 => [[4,24400],[4,41],[4],[13],[11,10],[6],[8],[],[],[],[],[4,6],[4,8],[],[],[4,58],[4,6],[4,8],[4,13,24464],[4],[4],[4],[11,13],[6],[8],[6],[8],[6]]
  | 22 => [[4,23248,23376,23440],[4,13712],[13,13713],[58],[18640,6],[20816,8],[],[],[],[4,24528,6,24592],[4,45,8,24656],[24720,24784,24785,24848],[4,58],[4,6],[4,8],[13,58],[13,6],[13,8],[58],[58],[79]]
  | 23 => [[4,24912,24976],[4,32],[4],[13],[33,10],[6],[8],[],[],[],[4,58],[],[4,8,25040],[],[],[4,48,24528],[4,6],[4,8],[4,13,25104],[4],[4],[4],[13],[6],[8],[6,78],[8],[6]]
  | 24 => [[4,6,41],[4,6],[13,14],[89,116],[6],[6,25168],[79],[],[],[4,6,116,24592],[4,6],[],[4,6,17],[6,14,25232],[4,6],[4,6],[4,6],[4,6],[13,14],[6],[6,13],[13,8],[6],[6,77],[79],[],[6],[6,79]]
  | 25 => [[4,25296,25360],[4,23504],[4],[13],[18000,10],[6],[8,20880],[],[],[],[4,58],[4,6,25424],[],[],[],[4,44,45],[4,6],[4,8,25488],[4,13,25552],[4],[4],[4],[13],[6],[8],[6],[8],[6]]
  | 26 => [[4,0,15,50,25616],[4,13776],[13,13777],[18,44],[18,6],[15],[],[],[4,15,1],[4,15,2],[],[4,25680],[4,44],[4,6],[4,8],[13,44],[13,6],[13,8],[45],[15],[15]]
  | 27 => [[4,8,23568],[4,8],[13,34],[18064,117],[79],[8],[8,25744],[],[],[4,8,16,24656],[4,8,17],[4,8,25488],[],[8,34,25808],[4,8],[4,6],[4,8],[4,8],[13,34],[13,6],[8,13],[8,13],[79],[8],[8,77],[8],[8,78],[]]
  | 28 => [[4,10000,2026,24144],[4,11664,5,26],[13,11665,19,35],[26,25872],[23,5],[33,6],[2007,8],[],[],[],[4,23,5,24720,118],[4,33,6,7],[4,25680,8,9],[],[],[4,31,5,19],[4,57,5,14],[4,25936,5,26],[],[13,23,5],[13,33,6],[13,25937,8],[5,77,26],[26,78],[26,26000],[23,5],[23,5],[33,6]]
  | 29 => [[4,23632],[4,11728,5,26],[26],[23,5],[33,6],[20944,8],[],[],[4,5,24784],[4,6],[4,8],[],[4,26064,5,26],[4,26128,5,26],[4,26192,5,26],[5],[26],[26],[23,5],[23,5],[33,6]]
  | 30 => [[23312,23696],[26256,26],[18128,93],[18704,18896],[21008,22544],[],[24464,93,24848],[25104,25232],[25552,25808],[26320,26],[26384,26],[26448,26],[26512,93],[26576,93],[26640,26704]]
  | 31 => [[4,41],[4,26768],[4],[2000,10],[11,5],[6],[8],[4,27,1],[],[],[4,1],[4,6],[4,8],[],[4,35,26832],[],[4,6],[4,8],[4,31,26064],[4,58],[4],[4],[11,5],[6],[8],[6],[8],[6]]
  | 32 => [[4,32],[4,26896],[4],[14,10],[33,10],[6],[8],[4,22,2],[],[],[4,48,120],[4,2],[4,8],[],[4,35,26960],[4,58],[],[4,8],[4,57,26128],[4,62],[4],[4],[14,57],[6],[8],[6,78],[8],[6]]
  | 33 => [[4,6,41],[4,5],[14],[23,5],[6],[6,27024],[79],[],[],[4,6,5,122],[4,6],[],[4,6,17],[5,14,26],[4,5],[4],[],[4,5],[14],[6],[6,13],[14],[6],[5,77,6],[23,5],[],[6],[6,79]]
  | 34 => [[4,24208],[4,27088],[4,13840],[34,10],[18192,10],[6],[8,21072],[4,15,3],[],[],[4,44,45],[4,6],[4,3],[],[4,35,27152],[4,58],[4,6],[],[4,25936,26192],[4],[4],[4],[34,59],[6],[8],[6],[8],[6]]
  | 35 => [[4,8,24272],[4,5],[34],[23,5],[33,6],[8],[8,27216],[],[],[4,8,5,123],[4,8,17],[4,8],[],[5,26],[4,5],[4,5],[4],[],[23,5],[33,6],[8],[8,13],[23,5],[8],[5,77,8],[8],[8,78],[]]
  | 36 => [[6,10064,24016,32],[6,23],[14,31],[11,77,27280],[11,77],[33,6,19024],[21136,79],[],[],[6,11,22,77,27344,27408],[6,11,58],[6,78],[6,45,79,17],[23,31,26512],[6,23,26],[6,23,58],[6,78],[6,23],[11,13,31,35],[11,31,58],[14,78],[14,31],[],[],[11,77,8,27472],[6],[11,77],[33,6,27536]]
  | 37 => [[8,16,2031,41],[8,23],[34,31],[11,77,27600],[11,58],[33,79],[74,8],[],[],[8,11,15,77,27664,27728],[8,11,58],[8,33,79,17],[8,15,3],[23,31,26576],[8,23,26],[8,23],[8,23],[8],[11,13,31,35],[11,31],[33,31],[34],[],[11,77,6],[],[11,77],[8],[33,8]]
  | 38 => [[6,18,79,32],[6,33],[14,57],[33,61],[33,78,79],[33,6],[74,8],[],[],[6,33,61,79,45],[6,15,78,79,17],[6,22,2],[6,15,8,3],[33,57,26640],[6,33],[6,33,26],[6],[6,8],[14,57],[14,57,35],[14],[14,8],[33,77,58],[33],[33,8],[],[],[6]]
  | 39 => [[6,41],[6],[14],[89,126],[6],[8,21200],[6,27792],[],[],[6,16,66],[6,2],[6,3],[6,27856,2],[6,14,26704],[6],[6],[6],[6,27920],[14],[6],[8],[6,13,27921],[6,27536],[8],[6,77,27984],[6],[],[]]
  | 40 => [[],[25,26],[25,35],[],[23,5],[25,33,2001,7],[25,21264,2000,9],[25,5],[25],[5,26],[23,5],[25,2001],[25,2004],[26,35,26256],[],[5],[26],[26],[],[19],[33,19],[35],[5,28048,12],[26,28112],[26,18],[23,5],[23,5],[33,28176]]
  | 41 => [[],[0,26],[0,35],[0,1],[0,2],[0,3],[0],[0],[0],[0],[0],[25872,26],[28240,12],[28304,26],[18,16],[28241,12],[28305,35],[18,16],[28368,12],[16],[18,16]]
  | 42 => [[4,23,5],[4,5],[31],[5,28240],[5],[33],[2004],[],[4,23,5],[],[],[4,23,5],[4,23,5],[4,31,26064],[],[5],[4,5],[4,5],[],[5],[31],[31],[5],[5,33],[5,45],[5],[5],[33]]
  | 43 => [[4,33,28432],[4,5],[57],[26,28304],[23,5],[33],[2007,8],[],[4,33,19],[],[4,23,5],[],[4,33,9],[4,57,26128],[],[4,5],[5],[4,5],[],[23,5],[33],[57],[5,33],[26,22],[26,28496],[23,5],[23,5],[33]]
  | 44 => [[4,11024,2004,28560],[4,5],[2000,80],[26,18],[23,5],[33,6],[44,21328,8],[],[4,25680,80,19],[],[4,23,5],[4,33,6,7],[],[4,25936,26192],[],[4,5],[4,5],[5],[],[23,5],[33,6],[44,8],[5,81,26],[26,82],[26,15],[23,5],[23,5],[33,6]]
  | 45 => [[5],[19],[5,23],[5,28048],[5,23],[33],[2004],[5,19,26320],[5],[],[5],[5],[5],[5,19],[],[5],[19],[19],[],[],[5,23],[5,23],[5],[5,33],[5,28624],[5],[5],[33]]
  | 46 => [[26],[35],[33,28688],[26,28112],[23,5],[33],[21392,95],[26,35,26384],[26],[],[5],[26],[26],[33,19],[],[19],[33],[35],[],[23,5],[],[33,9],[5,33],[5,7],[26,28752],[23,5],[23,5],[33,28816]]
  | 47 => [[26],[35],[44,21264,2004,28880],[26,18],[23,5],[33,95],[44,21456,9],[26,35,26448],[26],[],[5],[26],[26],[35],[],[19],[33,19],[35],[],[23,5],[33,95],[],[5,28624,26],[26,28752],[5,9],[23,5],[23,5],[33,9,28944]]
  | 48 => [[18,26],[18,35],[15,50],[18,44],[18,20],[15],[26000,26],[15,26],[45],[28496,20],[15],[15,35],[45],[28497,20],[15],[15,1],[15,2],[],[45],[15],[15,29008]]
  | 49 => [[23],[31],[23,28368],[23,29072],[23],[33,19344],[21520,95],[23,31,26512],[],[23,26],[5,23],[23],[23],[],[23,19,35],[19,31],[31],[31],[23,22,26],[5,11,23,1],[23,22],[23,45],[],[],[23,9,29136],[5],[23],[33,29200]]
  | 50 => [[23],[31],[23,16],[23,29264],[23],[33],[44,9],[23,31,26576],[],[23],[5],[23],[23],[],[23,19],[19],[31],[31],[23,15,26],[5,11,1],[23,33],[23,15],[],[23,7],[],[23],[5],[33]]
  | 51 => [[33],[57],[33,18],[33],[33,95],[33],[44,9],[33,57,26640],[],[33],[33],[33],[33],[],[33],[33,19],[33],[44,9],[33],[33,15,17],[33],[33,15],[33],[33],[33],[],[],[7]]
  | 52 => [[6,33],[14,57],[28176,16,33,41],[33,61],[7],[9,21584],[7,29328],[6,14,26704],[],[6,33],[6],[6,8],[6,29392,5],[],[14,57],[7],[9],[7,29393],[33,21,16],[7,28816,39],[9,28944,29008],[7,29456,29520],[7,29200],[9],[7,23,29584],[7],[],[]]
  | 53 => [[50],[],[50],[27,5],[32,50],[50],[5,1,26],[26768,5],[5],[32,5],[29648,5],[50,29713],[5,27,1],[32,22,2],[50,15],[27,5],[32,41],[29777,29840],[27,5],[27,5],[32,41]]
  | 54 => [[26],[11793,19],[26,0],[23,5],[33,87],[21712,22800],[26,26833],[],[5],[26],[26],[19,1,26],[19],[33,19],[29905,19],[5,27,1],[26,22],[26,15],[23,5],[23,5],[33,87]]
  | 55 => [[4,29648],[4,41],[4],[2000,10],[23,5],[6],[8,45],[4,15,1],[],[4,29904],[],[4,6],[4,3],[],[4,31],[4,1],[4,6],[],[4],[4],[4],[4],[23,5],[6],[8],[6],[8],[6]]
  | 56 => [[4,8,5],[4,5],[16,2004],[5],[16,6],[8],[5,29968],[],[4,8,5],[],[4,8,5],[4,8],[],[4,5],[5],[4,5],[4],[],[5],[33],[8],[5,30032],[5],[5],[5],[8],[5,33],[]]
  | 57 => [[8,18,128,29777],[8,2004],[44,45,41],[2000,31],[31,44],[57,79],[44,45],[],[8,13,15,45,5,30097],[8,13,31,35],[],[8,128,14],[8,15,3],[8,45,5],[8,31],[44],[8,79],[8],[],[31,44,1],[44,33,45,6],[],[31],[57],[8],[31,44],[31,8],[44,8]]
  | 58 => [[8,29840],[8],[16,19],[16],[16,57],[8],[8,30161],[],[8,19],[],[8,17],[8],[8,27,3],[8],[8],[8],[8],[8,30224],[19],[31],[8],[],[31],[8],[8,11],[8],[8,33],[]]
  | 59 => [[50,11856],[],[50],[41,50],[22,30],[50,21904],[50,2],[26896,28432],[41,87],[22,39],[30288,84],[50,30353],[41,27,1],[22,30,2],[50,15],[41,87],[22,39],[30417,84],[22,39],[41,84],[22,39]]
  | 60 => [[26],[11921,14161],[26,0],[23,5],[22,7],[21968,95],[26,26961],[],[5,26],[22,5],[26],[26,2],[23,5],[22,7],[30481,95],[5,27,1],[22,5,2],[26,15],[22,5],[23,5],[22,7]]
  | 61 => [[4,30288],[4,32],[4],[43,10],[33,10],[6],[8,22032],[4,15,2],[],[4,30480],[4,44],[],[4,3],[],[4,57],[4,48],[4,2],[],[4],[4],[4],[4,8],[33,47],[6],[8],[6,82],[8],[6]]
  | 62 => [[8,18,129,30417],[8,2008],[14,11089,43,32],[14,57],[43,47],[17],[17,22096],[],[8,13,15,129,30545,30609],[8,13,57,35],[8,128,47],[],[8,15,3],[8,2000,26],[8,57],[8,47],[14],[8],[],[14,33,47,48],[14,17],[],[14,47],[14],[8],[17,129],[17],[17]]
  | 63 => [[],[0,26],[0,35],[0,1],[0,2],[0,3],[0],[0],[0],[0],[0],[27024,26],[41,12],[2],[17],[41,12],[2],[17],[2],[16],[2]]
  | _ => []
noncomputable def s27_h9_2 : Nat → List (List Nat)
  | 0 => [[4,0,30672,50],[4,12432,16336],[11985,35],[89,130],[2],[17],[],[4,58,35],[4,27,130],[2],[4,15,8,3],[4,35],[4,130],[2],[4,17],[89,35],[2],[17],[2],[17],[2]]
  | 1 => [[4,15],[4,10],[],[18,16464],[18],[18],[15],[],[],[4,15,30736],[4,15,45],[4,15,41],[],[4,10,26],[4,2004],[4,44],[4,6],[8],[18,16592],[18,44],[18,6],[15],[45],[43],[15],[43],[15],[15]]
  | 2 => [[18,30],[],[18,30,50],[18,30],[18,30],[15,50,22160],[18,3,30,26],[27088,28560],[41,45],[32,41],[15,49],[18,30801,30,35],[18,27,30,1],[18,22,30,2],[15,50,20048],[41,45],[32,41],[15,49],[32,41],[15,45],[15,41]]
  | 3 => [[4,15,30736],[4,2009],[18,80,16528],[18,80,16592],[18,44],[18,6],[15],[],[4,15],[],[4,15,19],[4,15,95],[],[4,80],[4,80,26],[4,44],[4,6],[8],[],[45],[2002,6],[15],[45],[2002,82,6],[15],[45],[15],[15]]
  | 4 => [[26],[12049,14417],[26,0],[23,5],[33,95],[15,9],[26,27153],[],[5],[26],[15,5],[26,3],[23,5],[33,95],[15,9],[5,27,1],[26,22],[15,5,3],[23,5],[15,5],[15,9]]
  | 5 => [[6,45,32],[6,23],[43,2011],[23,18,81,30864],[23,43,44],[17],[17,45],[],[6,45,31],[6,11,15,45,81,30928],[6,11,44,45,1],[6,17],[],[6,23],[6,23,26],[6,23,45],[6,82],[17],[23,81,30992],[23,44,45],[17,82],[17],[],[],[17],[6],[17],[17]]
  | 6 => [[],[0,26],[0,35],[0,1],[0,2],[0,3],[0,26],[0,16656],[0],[0],[0],[27216,26],[29968,12],[17],[3],[30160,12],[17],[3],[17],[3],[3]]
  | 7 => [[4,0,31056,50],[4,16720,16784],[12113,35],[18320,133],[17],[3],[],[4,58,35],[4,27,133],[4,17],[3],[4,35],[4,30224,133],[4,17],[3],[30033,35],[17],[3],[17],[3],[3]]
  | 8 => [[50],[50],[27,30],[],[22,30],[50],[27280,29072],[27,37],[50,31120],[22,39],[30864,108],[27,37],[50,31121],[22,39],[30865,108],[27,37],[22,37],[27,37],[22,30,2],[50,15],[22,39,31184]]
  | 9 => [[26],[12689,16977],[23,5],[26,0],[22,39],[22288,131],[26],[5,27],[],[22,5],[26],[23,5,122],[26,31249],[22,39],[30993,131],[5,2,1],[22,5],[23,5],[22,26,1],[26,15],[22,39]]
  | 10 => [[12752,17040],[12753,17041],[27,37],[17],[3],[27472,29136],[27,37],[17],[3],[27,37],[17],[3],[17],[3],[3]]
  | 11 => [[16,41],[16,41],[16,39,31184],[16,87],[16,22352],[2],[27536,29200],[21,39],[21,16,66],[17],[2,31312],[21,39],[21,16,66],[17],[2,31313],[],[17],[],[16,17],[2],[]]
  | 12 => [[16,30],[16,30],[16],[],[16,30],[15,16],[27600,29264],[27,16],[18,31376,16,26],[32,41],[15,16],[27,16],[18,31377,16,35],[32,41],[15,16],[16,3,1],[27,16],[15,16],[18,22,16,2],[15,16,3],[15,16]]
  | 13 => [[16,5,26],[16,17105],[16],[16,0,26],[16,87],[15,16],[26],[5],[],[26],[15,5],[23,5],[26,31441],[33,87],[15,16],[5,3,1],[23,37],[15,5],[26,22],[15,5,3],[15,16]]
  | 14 => [[],[0,26],[0,35],[0,1],[0,2],[0,3],[0],[0],[0],[0,2],[0,3],[27792,29328],[41,12],[2],[3],[41,12],[2],[3],[2],[3],[2]]
  | 15 => [[4,0,31504,50],[4,12880,17168],[12945,17296],[134,135],[2],[3,22416],[],[4,27856,31568,35],[4,27,135],[2],[3],[4,27920,29392],[4,135],[2],[3],[134,135],[2],[3],[2,31312],[3],[2]]
  | 16 => [[13008,17360],[13009,17361],[27,37],[2],[3],[27984,29584],[27,37],[2],[3],[27,37],[2],[3],[2],[3],[2]]
  | _ => []
noncomputable def s27_h9 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s27_h9_0 (i % 64)
  | 1 => s27_h9_1 (i % 64)
  | 2 => s27_h9_2 (i % 64)
  | _ => []
noncomputable def s27_chk9 (j : Nat) : Bool := stOKF false s27_T s27_t 8 338 s27_st8 (s27_st9 j) (s27_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C9_0 : ∀ j, 0 ≤ j → j < 32 → s27_chk9 j = true := span_ok (by decide +kernel : span s27_chk9 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C9_1 : ∀ j, 32 ≤ j → j < 64 → s27_chk9 j = true := span_ok (by decide +kernel : span s27_chk9 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C9_2 : ∀ j, 64 ≤ j → j < 96 → s27_chk9 j = true := span_ok (by decide +kernel : span s27_chk9 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C9_3 : ∀ j, 96 ≤ j → j < 128 → s27_chk9 j = true := span_ok (by decide +kernel : span s27_chk9 32 96 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C9_4 : ∀ j, 128 ≤ j → j < 145 → s27_chk9 j = true := span_ok (by decide +kernel : span s27_chk9 17 128 = true)
private theorem s27_C9 : ∀ j, 0 ≤ j → j < 145 → s27_chk9 j = true := (range_split s27_C9_0 (range_split s27_C9_1 (range_split s27_C9_2 (range_split s27_C9_3 s27_C9_4))))
theorem s27_I9 : LevelNF false s27_T 9 145 s27_st9 := levelStepF s27_B s27_W s27_I8 s27_C9
noncomputable def s27_st10 : Nat → List Nat
  | 0 => [sw6,sw0,sw1,sw2,sw3,sw5,sw145]
  | 1 => [sw0,sw1,sw18,sw2,sw3,sw5,sw145]
  | 2 => [sw117,sw0,sw1,sw2,sw3,sw5,sw145]
  | 3 => [sw291,sw0,sw1,sw2,sw3,sw5,sw145]
  | 4 => [sw0,sw1,sw2,sw3,sw5,sw75,sw145]
  | 5 => [sw154,sw0,sw1,sw2,sw3,sw5,sw145]
  | 6 => [sw0,sw1,sw2,sw3,sw5,sw145,sw187]
  | 7 => [sw0,sw15,sw1,sw2,sw3,sw5,sw145]
  | 8 => [sw0,sw1,sw2,sw8,sw3,sw5,sw145]
  | 9 => [sw0,sw114,sw1,sw2,sw3,sw5,sw145]
  | 10 => [sw0,sw124,sw1,sw2,sw3,sw5,sw145]
  | 11 => [sw0,sw1,sw2,sw3,sw5,sw98,sw145]
  | 12 => [sw0,sw163,sw1,sw2,sw3,sw5,sw145]
  | 13 => [sw0,sw1,sw2,sw3,sw5,sw145,sw312]
  | 14 => [sw0,sw1,sw2,sw42,sw3,sw5,sw145]
  | 15 => [sw0,sw1,sw2,sw295,sw3,sw5,sw145]
  | 16 => [sw0,sw1,sw2,sw3,sw315,sw5,sw145]
  | 17 => [sw0,sw1,sw2,sw3,sw5,sw145,sw177]
  | _ => []
noncomputable def s27_h10 : Nat → List (List Nat)
  | 0 => [[],[],[0,10000,10064,10129],[0,37,38],[0,39,10192,2],[0,10256,10320,3],[10384],[0,10448],[0,38],[0,10512],[0,10576],[10640,10704],[10768,38],[10832,10896],[10960,11024],[11088,38],[11152,11216],[11280,11344],[11408,38],[11472,38],[11536,11600]]
  | 1 => [[10384],[],[10449,50],[11664,50],[11728,50],[11792,50],[],[11856,26],[11920,26],[11984,26],[12048,26],[12113,12177,26,12240],[12304,37,26,1],[12368,39,26,2],[12432,12496,12560,12624,26,3],[12689,75],[12753,12816],[12881,12944],[13008,75],[13072,75],[13136,13200]]
  | 2 => [[],[0,37,13264],[0,37,13265],[],[0,37,2],[0,37,3],[0,11664],[0,11665],[1],[0,87],[0,13328],[13392,13456],[1],[87],[13520,13584],[1],[87],[13521,13585],[1,37],[1],[87]]
  | 3 => [[],[0,39,13648],[0,39,13649],[0,37,39,1],[],[0,39,3],[0,11728],[0,11729],[0,87],[2],[0,17],[13712,13776],[87],[22,2],[13840,17],[87],[22,2],[13841,17],[22,2],[87],[17]]
  | 4 => [[10512,50],[10513,50],[87,50],[2],[],[17],[13904,13968],[87,56],[2],[2,14032],[17],[87,56],[2],[2,14033],[17],[2,14096],[2,37,14160],[17],[],[2],[2,17]]
  | 5 => [[],[0,10256,14224,14288],[0,10257,14225,14289],[0,37,45,1],[0,39,17,14352,14416],[],[0,11792],[0,11793],[0,45],[0,17],[3,14480],[14544,14608],[14672,45],[14736,17],[15,14800,3],[14673,45],[14737,17],[15,14801,3],[14864,17],[15,3],[15,3,14928]]
  | 6 => [[10576,50],[10577,50],[13328,50],[17],[3,14480],[],[14992,15056],[15120,111],[17],[3],[3,15184],[15121,111],[17],[3],[3,15185],[17],[3],[3,37],[3],[3,17],[]]
  | 7 => [[15248,10000,15312,15376],[10640,11856],[10641,11857],[13392,58],[13712,13904],[14544,14992],[],[],[15440,37,58,15504,1],[15568,39,15632,2],[15696,15760,15824,3],[15888,15952,15953,16016],[16080,58],[16144,16208],[16272,16336],[16081,58],[16145,16209],[16273,16337],[16400,58],[16464,58],[16528,16592]]
  | 8 => [[10704,26],[10705,35],[16656,16720,26,12240],[13456,118],[13776,13968],[14608,15056],[15888,15952,15953,16016],[],[16784,26],[16848,26],[16912,26],[],[16785,35],[16849,35],[16913,35],[16976,37,26,1],[17040,39,26,2],[17104,17168,26,3],[17232,118],[17296,118],[17360,17424]]
  | 9 => [[27,37,17488],[10768,11920],[11089,12688],[1],[87],[14672,15120],[],[27,37,17553],[],[27,37,2],[27,37,3],[16080,16784],[1],[87],[17616,17680],[1],[87],[17744,17808],[1],[1],[87]]
  | 10 => [[22,39,17872],[10832,11984],[11153,12752],[87],[22,2],[14736,17],[],[22,39,17937],[22,37,39,1],[],[22,39,3],[16144,16848],[87],[2],[18000,17],[87],[22,2],[18064,17],[22,39],[87],[17]]
  | 11 => [[10896,26],[11217,12817],[87,122],[2],[2,18128],[17],[16208,26],[87,26],[2],[],[17],[87,122],[2],[2,18193],[17],[2],[2,37],[17],[],[2],[2,17]]
  | 12 => [[15,10256,18256,18320],[10960,12048],[11281,12880],[13520,45],[13840,17],[15,14800,3],[],[15,15760,18384,18449],[15,37,45,1],[15,39,17],[],[16272,16912],[17616,45],[18000,17],[3],[17745,45],[18065,17],[15,3],[18512,17],[15,3],[15,3]]
  | 13 => [[11024,26],[11345,12945],[13584,123],[17],[3],[3,18576],[16336,26],[17680,26],[17],[3],[],[17809,123],[17],[3],[3,18641],[17],[3],[3,37],[3],[3,17],[]]
  | 14 => [[11408,13008],[11409,13009],[22,37,18704],[1,37],[22,2,14096],[14864,17],[16400,17232],[22,37,18768],[1],[22,39],[18512,17],[22,37,18769],[1],[22,39],[18513,17],[],[],[22,37,3,18832],[1],[1,37],[17,18896]]
  | 15 => [[11472,13072],[11473,13073],[15,37,18960],[1],[87],[15,3],[16464,17296],[15,37,19024],[1],[87],[15,3],[15,37,19025],[1],[87],[15,3],[],[15,37,2],[],[1,37],[1],[15,3]]
  | 16 => [[11536,13136],[11537,13137],[87],[15,39,17],[17],[15,3],[16528,17360],[87],[15,39,17],[17],[15,3],[87],[15,39,17],[17],[15,3],[15,37,17],[17],[15,3],[],[],[2]]
  | 17 => [[11600,13200],[11601,13201],[87,66],[2],[3,14928],[2,19088],[16592,17424],[87,66],[2],[3],[2,19152],[87,66],[2],[3],[2,19153],[2,18896],[3],[2,37,19216],[2],[],[]]
  | _ => []
noncomputable def s27_chk10 (j : Nat) : Bool := stOKF false s27_T s27_t 9 145 s27_st9 (s27_st10 j) (s27_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C10 : ∀ j, 0 ≤ j → j < 18 → s27_chk10 j = true := span_ok (by decide +kernel : span s27_chk10 18 0 = true)
theorem s27_I10 : LevelNF false s27_T 10 18 s27_st10 := levelStepF s27_B s27_W s27_I9 s27_C10
noncomputable def s27_st11 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5,sw145]
  | _ => []
noncomputable def s27_h11 : Nat → List (List Nat)
  | 0 => [[10000,10064],[10001,10065],[10128,1],[10192,10256],[10320,10384],[10448,10512],[10576,1],[10640,10704],[10768,10832],[10577,1],[10641,10705],[10769,10833],[10896,1],[10960,1],[11024,11088]]
  | _ => []
noncomputable def s27_chk11 (j : Nat) : Bool := stOKF false s27_T s27_t 10 18 s27_st10 (s27_st11 j) (s27_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C11 : ∀ j, 0 ≤ j → j < 1 → s27_chk11 j = true := span_ok (by decide +kernel : span s27_chk11 1 0 = true)
theorem s27_I11 : LevelNF false s27_T 11 1 s27_st11 := levelStepF s27_B s27_W s27_I10 s27_C11
theorem s27_L : LowN false s27_R s27_T 12 := lowSearchF s27_B s27_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 11 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (18368189366657908864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 12 := s27_L
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=12) mtopL k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79146__k12_aux

theorem PEqualNP.Outside.V_meta_79146__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366657908864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366657908864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79146__k12_aux.upper, PEqualNP.Outside.V_meta_79146__k12_aux.lower⟩
