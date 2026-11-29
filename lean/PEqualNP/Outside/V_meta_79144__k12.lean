import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79144__k12_aux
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
def sw4 : Nat := 0x4c4ccccc4c4ccccc
def sw5 : Nat := 0xffff0000ffff0000
def sw6 : Nat := 0x4400ff004400ff00
def sw7 : Nat := 0xc888c888c888c888
def sw8 : Nat := 0x4444444444444444
def sw9 : Nat := 0x8888888888888888
def sw10 : Nat := 0x4c4c4c4c4c4c4c4c
def sw11 : Nat := 0xa0a0a0a0a0a0a0a0
def sw12 : Nat := 0x8800880088008800
def sw13 : Nat := 0x4444cccc4444cccc
def sw14 : Nat := 0xcc00cc00cc00cc00
def sw15 : Nat := 0x4400440044004400
def sw16 : Nat := 0x8888cccc8888cccc
def sw17 : Nat := 0xeeaaeeaaeeaaeeaa
def sw18 : Nat := 0xa0aaaaa0a0aaaaa
def sw19 : Nat := 0xfcfcfcfcfcfcfcfc
def sw20 : Nat := 0xffccffccffccffcc
def sw21 : Nat := 0xfff0fff0fff0fff0
def sw22 : Nat := 0xfe00fe00fe00fe
def sw23 : Nat := 0xffaaffaaffaaffaa
def sw24 : Nat := 0xfefefefefefefefe
def sw25 : Nat := 0xee00ee00ee00ee
def sw26 : Nat := 0xeeeeeeeeeeeeeeee
def sw27 : Nat := 0x7070707070707070
def sw28 : Nat := 0x7700770077007700
def sw29 : Nat := 0xe0e0e0e0e0e0e0e0
def sw30 : Nat := 0xee00ee00ee00ee00
def sw31 : Nat := 0x2222222222222222
def sw32 : Nat := 0xffaaaaaaffaaaaaa
def sw33 : Nat := 0xffffffff00000000
def sw34 : Nat := 0x3232222232322222
def sw35 : Nat := 0xfafaaaaafafaaaaa
def sw36 : Nat := 0x3232323222222222
def sw37 : Nat := 0xfafafafaaaaaaaaa
def sw38 : Nat := 0xc8c8c8c8aaaaaaaa
def sw39 : Nat := 0xf0e0e0e0f0e0e0e0
def sw40 : Nat := 0x5500550055005500
def sw41 : Nat := 0x1111ffff00000000
def sw42 : Nat := 0x1100ff001100ff00
def sw43 : Nat := 0xeeee0000eeee0000
def sw44 : Nat := 0x1010101010101010
def sw45 : Nat := 0xee00ff00ee00ff00
def sw46 : Nat := 0xee00ee0000000000
def sw47 : Nat := 0x11001100ff00ff00
def sw48 : Nat := 0xff000000ff000000
def sw49 : Nat := 0xff00ff0000000000
def sw50 : Nat := 0xee00ee00ff00ff00
def sw51 : Nat := 0xfcfcccccfcfccccc
def sw52 : Nat := 0xfefeeeeefefeeeee
def sw53 : Nat := 0xe0eeeee0e0eeeee
def sw54 : Nat := 0xfcfcfcfccccccccc
def sw55 : Nat := 0xfefefefeeeeeeeee
def sw56 : Nat := 0xeeeeee00eeeeee
def sw57 : Nat := 0xf2f22222f2f22222
def sw58 : Nat := 0xf2f2f2f222222222
def sw59 : Nat := 0xe0e0c0c0e0e0c0c0
def sw60 : Nat := 0xeeeecccceeeecccc
def sw61 : Nat := 0x5050505050505050
def sw62 : Nat := 0xbbbbaaaabbbbaaaa
def sw63 : Nat := 0xeecceecceecceecc
def sw64 : Nat := 0xbbaabbaaaaaaaaaa
def sw65 : Nat := 0x3300330033003300
def sw66 : Nat := 0x5454444454544444
def sw67 : Nat := 0x5454545444444444
def sw68 : Nat := 0x3322332222222222
def sw69 : Nat := 0x1100110011001100
def sw70 : Nat := 0xf0f00000f0f00000
def sw71 : Nat := 0xf0f0f0f000000000
def sw72 : Nat := 0xdd00dd00dd00dd00
def sw73 : Nat := 0xecececececececec
def sw74 : Nat := 0x5555ffff00000000
def sw75 : Nat := 0x5500ff005500ff00
def sw76 : Nat := 0x3030303030303030
def sw77 : Nat := 0xaaaa0000aaaa0000
def sw78 : Nat := 0xdcdcdcdcdcdcdcdc
def sw79 : Nat := 0xaa00ff00aa00ff00
def sw80 : Nat := 0x5555000055550000
def sw81 : Nat := 0x50f050f050f050f0
def sw82 : Nat := 0x55005500ff00ff00
def sw83 : Nat := 0xaa00aa00aa00aa00
def sw84 : Nat := 0xddccddccddccddcc
def sw85 : Nat := 0x5500550000000000
def sw86 : Nat := 0xaa00aa00ff00ff00
def sw87 : Nat := 0xbabababababababa
def sw88 : Nat := 0xcc00ff00cc00ff00
def sw89 : Nat := 0xbbaabbaabbaabbaa
def sw90 : Nat := 0x3300330000000000
def sw91 : Nat := 0xcc00cc00ff00ff00
def sw92 : Nat := 0xffaaffaaaaaaaaaa
def sw93 : Nat := 0xffccffcccccccccc
def sw94 : Nat := 0xeee0eae0eee0eae0
def sw95 : Nat := 0xf000a000f000a000
def sw96 : Nat := 0xfff0f0f0ff000000
def sw97 : Nat := 0xfafafafa00000000
def sw98 : Nat := 0xf8f8f8f888888888
def sw99 : Nat := 0xff00ff00ff000000
def sw100 : Nat := 0xff88ff88ff888888
def sw101 : Nat := 0xff888888ff888888
def sw102 : Nat := 0xff88ff8888888888
def sw103 : Nat := 0xff00aa00ff00aa00
def sw104 : Nat := 0xfefefafaeeee0000
def sw105 : Nat := 0xf0f0e0e0f0f0e0e0
def sw106 : Nat := 0xfafaeaea00000000
def sw107 : Nat := 0xff00ee00ff00ee00
def sw108 : Nat := 0xf0f0f0f0e0e0e0e0
def sw109 : Nat := 0xff00ff00ee00ee00
def sw110 : Nat := 0xf0e0f0e0f0e0f0e0
def sw111 : Nat := 0xeee0eee0eee0eee0
def sw112 : Nat := 0xffffeaeaffff0000
def sw113 : Nat := 0xfe00fe00ee00ee00
def sw114 : Nat := 0xfaaaaaaafaaaaaaa
def sw115 : Nat := 0xfff0faf0fff0faf0
def sw116 : Nat := 0xffffaaaaffff0000
def sw117 : Nat := 0xffffffffeeee0000
def sw118 : Nat := 0xfe00ee00fe00ee00
def sw119 : Nat := 0xfefe0000eeee0000
def sw120 : Nat := 0xfefe0000fefe0000
def sw121 : Nat := 0xf0e0f0e0e0e0e0e0
def sw122 : Nat := 0xffccccccffcccccc
def sw123 : Nat := 0xfff00000fff00000
def sw124 : Nat := 0xfffaaaaafffaaaaa
def sw125 : Nat := 0xfffcccccfffccccc
def sw126 : Nat := 0xf0f0f0f0f0f00000
def sw127 : Nat := 0xfefefefecccccccc
def sw128 : Nat := 0xfefecccccccccccc
def sw129 : Nat := 0xfffffafaffff0000
def sw130 : Nat := 0xfff0aaa0fff00000
def sw131 : Nat := 0xeac0eac0eac0eac0
def sw132 : Nat := 0xfffaaaaafff00000
def sw133 : Nat := 0xeaeaeaeaeaea0000
def sw134 : Nat := 0xff00ff00cc00cc00
def sw135 : Nat := 0xeeeceeeceeeceeec
def sw136 : Nat := 0xffffffffffff0000
def sw137 : Nat := 0xfff0f0f0fff00000
def sw138 : Nat := 0xffff8888ffff8888
def sw139 : Nat := 0xfff08880fff08880
def sw140 : Nat := 0xfff0fff000000000
def sw141 : Nat := 0xfafafafa88888888
def sw142 : Nat := 0xff88ff88ff88ff88
def sw143 : Nat := 0xfff0fff088808880
def sw144 : Nat := 0xfafafafafafafafa
def sw145 : Nat := 0xf8f88888f8f88888
def sw146 : Nat := 0xf8888888f8888888
def sw147 : Nat := 0xf888f88888888888
def sw148 : Nat := 0xf8f8f8f8f8f88888
def sw149 : Nat := 0xfff88888fff88888
def sw150 : Nat := 0xfff8fff888888888
def sw151 : Nat := 0xffffaaaaffffaaaa
def sw152 : Nat := 0xffffffffaaaaaaaa
def sw153 : Nat := 0xffffccccffffcccc
def sw154 : Nat := 0xffffffffcccccccc
def sw155 : Nat := 0xfafafafac8c8c8c8
def sw156 : Nat := 0xfafa0000fafa0000
def sw157 : Nat := 0xfafaeaeafafaeaea
def sw158 : Nat := 0xffffeeeeffffeeee
def sw159 : Nat := 0xffffeeee00000000
def sw160 : Nat := 0xffffffffeeeeeeee
def sw161 : Nat := 0xfafafafaeaeaeaea
def sw162 : Nat := 0xf000f000f000f000
def sw163 : Nat := 0xeaeaeaea00000000
def sw164 : Nat := 0xfafafafafafa0000
def sw165 : Nat := 0xfaf0aa00faf0aa00
def sw166 : Nat := 0xfaf0faf0aa00aa00
def sw167 : Nat := 0xfcfc0000fcfc0000
def sw168 : Nat := 0xaa88aa88aa88aa88
def sw169 : Nat := 0xffe0ffe0ffe0ffe0
def sw170 : Nat := 0xfe00fe00fe00fe00
def sw171 : Nat := 0xfefefefe00000000
def sw172 : Nat := 0xfefef0f0eeee0000
def sw173 : Nat := 0xffee0000ffee0000
def sw174 : Nat := 0xffeeffee00000000
def sw175 : Nat := 0xffeeeeeeffeeeeee
def sw176 : Nat := 0xffeeffeeeeeeeeee
def sw177 : Nat := 0xfcccccccfccccccc
def sw178 : Nat := 0xfeeeeeeefeeeeeee
def sw179 : Nat := 0xfaaafaaaaaaaaaaa
def sw180 : Nat := 0xfcccfccccccccccc
def sw181 : Nat := 0xfeeefeeeeeeeeeee
def sw182 : Nat := 0xfafafafafafaaaaa
def sw183 : Nat := 0xfcfcfcfcfcfccccc
def sw184 : Nat := 0xfefefefefefeeeee
def sw185 : Nat := 0xc8c88888c8c88888
def sw186 : Nat := 0xc8c8c8c888888888
def sw187 : Nat := 0xeaeaeaeaaaaaaaaa
def sw188 : Nat := 0xecececec00000000
def sw189 : Nat := 0xffffffffecec0000
def sw190 : Nat := 0xfefefcfceeeecccc
def sw191 : Nat := 0xecececececec0000
def sw192 : Nat := 0xeaeac0c0eaeac0c0
def sw193 : Nat := 0xffffffffaaaa0000
def sw194 : Nat := 0xfafafafaaaaa0000
def sw195 : Nat := 0xeaeaeaeaeaeaeaea
def sw196 : Nat := 0xffa0ffa0ffa0ffa0
def sw197 : Nat := 0xffffffffcccc0000
def sw198 : Nat := 0xfff0fff0aaa00000
def sw199 : Nat := 0xc0c0c0c0c0c0c0c0
def sw200 : Nat := 0xeecccccceecccccc
def sw201 : Nat := 0xe0c0c0c0e0c0c0c0
def sw202 : Nat := 0xeac0c0c0eac0c0c0
def sw203 : Nat := 0xeeeeaaaaeeeeaaaa
def sw204 : Nat := 0xececececa0a0a0a0
def sw205 : Nat := 0xeeeeeeeeaaaaaaaa
def sw206 : Nat := 0xfefefcfcaaaa0000
def sw207 : Nat := 0xfffafff0aaaa0000
def sw208 : Nat := 0xfefeccccfefecccc
def sw209 : Nat := 0xf0f0a0a0f0f0a0a0
def sw210 : Nat := 0xffeeccccffeecccc
def sw211 : Nat := 0xe0e0a0a0e0e0a0a0
def sw212 : Nat := 0xfafafafac8c80000
def sw213 : Nat := 0xfefefafacccc0000
def sw214 : Nat := 0xe0e0e0e0a0a0a0a0
def sw215 : Nat := 0xfcf0eca0fcf0eca0
def sw216 : Nat := 0xffffc8c8ffff0000
def sw217 : Nat := 0xff00fa00ff000000
def sw218 : Nat := 0xfefefefefefecccc
def sw219 : Nat := 0xfaf0faf0faf0faf0
def sw220 : Nat := 0xffaa0000ffaa0000
def sw221 : Nat := 0xff00cc00ff00cc00
def sw222 : Nat := 0xe0e0e0e0c0c0c0c0
def sw223 : Nat := 0xeeeeeeeecccccccc
def sw224 : Nat := 0xee00ee00cc00cc00
def sw225 : Nat := 0xffffffffeecc0000
def sw226 : Nat := 0xfefceeccfefceecc
def sw227 : Nat := 0xfefcfefceecceecc
def sw228 : Nat := 0xeecceecceecc0000
def sw229 : Nat := 0xffc0ffc0ffc0ffc0
def sw230 : Nat := 0xfcfcfcfc00000000
def sw231 : Nat := 0xffccffcc00000000
def sw232 : Nat := 0xeecceecccccccccc
def sw233 : Nat := 0xeaeaeaeac0c0c0c0
def sw234 : Nat := 0xeeaaeeaacc00cc00
def sw235 : Nat := 0xffc0c0c0ffc0c0c0
def sw236 : Nat := 0xfaf0eac0faf0eac0
def sw237 : Nat := 0xfaf0faf0eac0eac0
def sw238 : Nat := 0xfaf0faf0faf0aa00
def sw239 : Nat := 0xee00ee00aa00aa00
def sw240 : Nat := 0xff00ff00aa00aa00
def sw241 : Nat := 0xfcf0fcf0eca0eca0
def sw242 : Nat := 0xf0f0f0f0a0a0a0a0
def sw243 : Nat := 0xffaaffaa00000000
def sw244 : Nat := 0xea00ea00ea00ea00
def sw245 : Nat := 0xffffffffeaea0000
def sw246 : Nat := 0xff00ea00ff00ea00
def sw247 : Nat := 0xffffeaea00000000
def sw248 : Nat := 0xffffffffeaeaeaea
def sw249 : Nat := 0xfefefafaeeeeaaaa
def sw250 : Nat := 0xfff0fff0ccc00000
def sw251 : Nat := 0xeaeaeaeaeaeac0c0
def sw252 : Nat := 0xfffcfff0cccc0000
def sw253 : Nat := 0xfefeaaaafefeaaaa
def sw254 : Nat := 0xffeeaaaaffeeaaaa
def sw255 : Nat := 0xfefefefeaaaaaaaa
def sw256 : Nat := 0xf0f0c0c0f0f0c0c0
def sw257 : Nat := 0xfefefefefefeaaaa
def sw258 : Nat := 0xffffffffeeaa0000
def sw259 : Nat := 0xfefaeeaafefaeeaa
def sw260 : Nat := 0xfefafefaeeaaeeaa
def sw261 : Nat := 0xeeaaeeaaeeaa0000
def sw262 : Nat := 0xeeaaeeaaeeaacc00
def sw263 : Nat := 0xfcf0fcf0fcf0cc00
def sw264 : Nat := 0xf0f0f0f0c0c0c0c0
def sw265 : Nat := 0xaaa0aaa0aaa0aaa0
def sw266 : Nat := 0xffaaaaaa00000000
def sw267 : Nat := 0xfffffffffff00000
def sw268 : Nat := 0xfff0fff0fff00000
def sw269 : Nat := 0xf0c0c0c0f0c0c0c0
def sw270 : Nat := 0xffccffccffcccccc
def sw271 : Nat := 0xffaaffaaffaaaaaa
def sw272 : Nat := 0xfff0fff0fff0f0f0
def sw273 : Nat := 0xfff0fff0fff0ff00
def sw274 : Nat := 0xeecceecceecccccc
def sw275 : Nat := 0xffffaaa0ffff0000
def sw276 : Nat := 0xeeaaeeaaeeaaaaaa
def sw277 : Nat := 0xfaaafaaafaaaaaaa
def sw278 : Nat := 0xfcccfcccfccccccc
def sw279 : Nat := 0xfecceeccfecceecc
def sw280 : Nat := 0xfeaaeeaafeaaeeaa
def sw281 : Nat := 0xfff0ff00f0f00000
def sw282 : Nat := 0xfeccfecceecceecc
def sw283 : Nat := 0xfffafafaffaaaaaa
def sw284 : Nat := 0xfeaafeaaeeaaeeaa
def sw285 : Nat := 0xfffcfcfcffcccccc
def sw286 : Nat := 0xffffffff88888888
def sw287 : Nat := 0xf0000000f0000000
def sw288 : Nat := 0xf000f00000000000
def sw289 : Nat := 0xe000e000e000e000
def sw290 : Nat := 0xe0e00000e0e00000
def sw291 : Nat := 0xe0e0e0e000000000
def sw292 : Nat := 0xffeeffeeffeeffee
def sw293 : Nat := 0xeeeee0e0eeeee0e0
def sw294 : Nat := 0xeeeeee00eeeeee00
def sw295 : Nat := 0xeeeeeeeeee00ee00
def sw296 : Nat := 0xffffa0a0ffffa0a0
def sw297 : Nat := 0xffffffffa0a0a0a0
def sw298 : Nat := 0xec00ec00ec00ec00
def sw299 : Nat := 0xecec0000ecec0000
def sw300 : Nat := 0xffffececffffecec
def sw301 : Nat := 0xffffffffecececec
def sw302 : Nat := 0xffff000000000000
def sw303 : Nat := 0xeccceccceccceccc
def sw304 : Nat := 0xfafaf0f0fafaf0f0
def sw305 : Nat := 0xffaaff00ffaaff00
def sw306 : Nat := 0xcccc0000cccc0000
def sw307 : Nat := 0xececccccececcccc
def sw308 : Nat := 0xff00a000ff00a000
def sw309 : Nat := 0xececececcccccccc
def sw310 : Nat := 0xa0a0a0a000000000
def sw311 : Nat := 0xcccccccc00000000
def sw312 : Nat := 0xeca0eca0eca0eca0
def sw313 : Nat := 0xececa0a0ececa0a0
def sw314 : Nat := 0xffa0a0a0ffa0a0a0
def sw315 : Nat := 0xfafaf0f0aaaa0000
def sw316 : Nat := 0xffa0ffa0a0a0a0a0
def sw317 : Nat := 0xfafac8c8fafac8c8
def sw318 : Nat := 0xfcfcececfcfcecec
def sw319 : Nat := 0xc8c8c8c800000000
def sw320 : Nat := 0xffffaa00ffffaa00
def sw321 : Nat := 0xffffffffaa00aa00
def sw322 : Nat := 0xe0c0e0c0e0c0e0c0
def sw323 : Nat := 0xffffeeccffffeecc
def sw324 : Nat := 0xffffffffeecceecc
def sw325 : Nat := 0xfafafafaf0f0f0f0
def sw326 : Nat := 0xffaaffaaff00ff00
def sw327 : Nat := 0xaa00aa0000000000
def sw328 : Nat := 0xfcfcfcfca8a8a8a8
def sw329 : Nat := 0xffaaffaacc88cc88
def sw330 : Nat := 0xfcfcfcfcecececec
def sw331 : Nat := 0xffccffcceecceecc
def sw332 : Nat := 0xffaaffaaffaa0000
def sw333 : Nat := 0xffffeaeaffffeaea
def sw334 : Nat := 0xfcfcf0f0cccc0000
def sw335 : Nat := 0xffc0ffc0c0c0c0c0
def sw336 : Nat := 0xfcfcfcfcfcfc0000
def sw337 : Nat := 0xe0a0e0a0e0a0e0a0
def sw338 : Nat := 0xffffeeaaffffeeaa
def sw339 : Nat := 0xffffffffeeaaeeaa
def sw340 : Nat := 0xfcf0cc00fcf0cc00
def sw341 : Nat := 0xfcf0fcf0cc00cc00
def sw342 : Nat := 0xffaaffaaeeaaeeaa
def sw343 : Nat := 0xffccffccffcc0000
def sw344 : Nat := 0xaa00aa00aa000000
def sw345 : Nat := 0xcc00cc00cc000000
def sw346 : Nat := 0xf000f000f0000000
def sw347 : Nat := 0xfa00aa00fa00aa00
def sw348 : Nat := 0xa8a88888a8a88888
def sw349 : Nat := 0xfc00cc00fc00cc00
def sw350 : Nat := 0xeeeeececeeeeecec
def sw351 : Nat := 0xf0a0a0a0f0a0a0a0
def sw352 : Nat := 0xfa00fa00aa00aa00
def sw353 : Nat := 0xa8a8a8a888888888
def sw354 : Nat := 0xfc00fc00cc00cc00
def sw355 : Nat := 0xeeeeeecceeeeeecc
def sw356 : Nat := 0xcc00cc0000000000
def sw357 : Nat := 0xcc88cc8888888888
def sw358 : Nat := 0xf0a0f0a0a0a0a0a0
def sw359 : Nat := 0xeeaaeeaaaaaaaaaa
def sw360 : Nat := 0xf0c0f0c0c0c0c0c0
def sw361 : Nat := 0xeeeeeeeeeecceecc
def sw362 : Nat := 0xfffff0f0fffff0f0
def sw363 : Nat := 0xffffff00ffffff00
def sw364 : Nat := 0xffffffffff00ff00
def sw365 : Nat := 0xa000a000a000a000
def sw366 : Nat := 0xa0a00000a0a00000
def sw367 : Nat := 0xa8a8a8a8a8a8a8a8
def sw368 : Nat := 0xaaaaa0a0aaaaa0a0
def sw369 : Nat := 0xaaaaaa00aaaaaa00
def sw370 : Nat := 0xaaaaaaaaaa00aa00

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

def s17_T : Nat := 0xe8a8a800e8a8a800
def s17_R : List Nat := [0, 1, 2, 3, 4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0xcccccccccccccccc,5,[0, 3, 4, 2]) := mkSlice (w:=2) s17_B s9_B s9_L (by decide +kernel)
theorem s17_S1 : SliceN true s17_R s17_T (0xc0c0c0c0c0c0c0c0,4,[0, 3, 4]) := mkSlice (w:=6) s17_B s10_B s10_L (by decide +kernel)
theorem s17_S2 : SliceN true s17_R s17_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s17_B s9_B s9_L (by decide +kernel)
theorem s17_S3 : SliceN true s17_R s17_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s17_B s9_B s9_L (by decide +kernel)
theorem s17_S4 : SliceN true s17_R s17_T (0xff000000ff000000,4,[0, 1, 2]) := mkSlice (w:=24) s17_B s10_B s10_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,3,4,2])
  | 1 => (0xc0c0c0c0c0c0c0c0,4,[0,3,4])
  | 2 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 3 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 4 => (0xff000000ff000000,4,[0,1,2])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 5, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
  · exact s17_S1
  · exact s17_S2
  · exact s17_S3
  · exact s17_S4
def s17_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | _ => (0,[])
def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s17_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [1]
  | 3 => [1,3]
  | 4 => [2,3,1,2]
  | 5 => [2,3,1,2,1]
  | 6 => [1,2,3,1,2]
  | 7 => [1,2,3,1,2,1]
  | _ => []
def s17_t : FTabs := ⟨5, s17_cutAt, [11,13,15,19,21,23,27,29,30], 0, s17_kwAt, 8, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 8 0 = true) i (Nat.zero_le i) hi⟩
def s17_st3 (_ : Nat) : List Nat := []
theorem s17_I3 : LevelNF true s17_T 3 0 s17_st3 := by intro j hj; omega
noncomputable def s17_st4 : Nat → List Nat
  | 0 => [sw4,sw0,sw2,sw3,sw5]
  | 1 => [sw6,sw0,sw1,sw2,sw5]
  | 2 => [sw0,sw7,sw2,sw3,sw5]
  | _ => []
noncomputable def s17_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 0 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C4 : ∀ j, 0 ≤ j → j < 3 → s17_chk4 j = true := span_ok (by decide +kernel : span s17_chk4 3 0 = true)
theorem s17_I4 : LevelNF true s17_T 4 3 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
noncomputable def s17_st5 : Nat → List Nat
  | 0 => [sw8,sw9,sw0,sw2,sw3,sw5]
  | 1 => [sw10,sw11,sw0,sw2,sw3,sw5]
  | 2 => [sw10,sw0,sw2,sw3,sw5]
  | 3 => [sw12,sw0,sw1,sw2,sw3,sw5]
  | 4 => [sw13,sw0,sw1,sw2,sw3,sw5]
  | 5 => [sw9,sw0,sw14,sw2,sw3,sw5]
  | 6 => [sw15,sw0,sw1,sw2,sw3,sw5]
  | 7 => [sw16,sw0,sw1,sw2,sw3,sw5]
  | 8 => [sw0,sw1,sw17,sw2,sw3,sw5]
  | 9 => [sw18,sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s17_h5 : Nat → List (List Nat)
  | 0 => [[0],[],[],[],[],[],[1],[],[],[],[],[],[],[],[]]
  | 1 => [[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[1,10003],[],[2,10007],[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 5 => [[],[3],[1],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 7 => [[],[],[1,10071],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 8 => [[],[],[],[],[],[3],[],[],[],[10130,1],[0],[10133,2],[],[],[]]
  | 9 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s17_chk5 (j : Nat) : Bool := stOKF true s17_T s17_t 4 3 s17_st4 (s17_st5 j) (s17_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C5 : ∀ j, 0 ≤ j → j < 10 → s17_chk5 j = true := span_ok (by decide +kernel : span s17_chk5 10 0 = true)
theorem s17_I5 : LevelNF true s17_T 5 10 s17_st5 := levelStepF s17_B s17_W s17_I4 s17_C5
noncomputable def s17_st6 : Nat → List Nat
  | 0 => [sw9,sw0,sw1,sw2,sw3,sw5]
  | 1 => [sw8,sw0,sw1,sw2,sw3,sw5]
  | 2 => [sw0,sw14,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s17_h6 : Nat → List (List Nat)
  | 0 => [[0],[10000,0],[1,10066,10130],[10192,3,10262],[10193,2,10263],[0,10000],[1],[],[],[1],[10320,0],[10321,0],[],[],[]]
  | 1 => [[0],[10000,0],[1],[10384,3,10454],[10385,2,10455],[10000,0],[1],[],[],[0,1],[],[],[],[],[]]
  | 2 => [[10192,10512,10579,10384],[10320,0],[],[10324,3],[],[3],[1],[0],[4],[0,1],[0,3],[4],[1],[],[3,4]]
  | _ => []
noncomputable def s17_chk6 (j : Nat) : Bool := stOKF true s17_T s17_t 5 10 s17_st5 (s17_st6 j) (s17_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C6 : ∀ j, 0 ≤ j → j < 3 → s17_chk6 j = true := span_ok (by decide +kernel : span s17_chk6 3 0 = true)
theorem s17_I6 : LevelNF true s17_T 6 3 s17_st6 := levelStepF s17_B s17_W s17_I5 s17_C6
noncomputable def s17_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s17_h7 : Nat → List (List Nat)
  | 0 => [[10000,0,10064],[10002,1,10066],[10004,3,10068],[10005,2,10069],[1],[10128,0,3],[10129,0,2],[10130,1,3],[10131,1,2],[4]]
  | _ => []
noncomputable def s17_chk7 (j : Nat) : Bool := stOKF true s17_T s17_t 6 3 s17_st6 (s17_st7 j) (s17_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C7 : ∀ j, 0 ≤ j → j < 1 → s17_chk7 j = true := span_ok (by decide +kernel : span s17_chk7 1 0 = true)
theorem s17_I7 : LevelNF true s17_T 7 1 s17_st7 := levelStepF s17_B s17_W s17_I6 s17_C7
theorem s17_L : LowN true s17_R s17_T 8 := lowSearchF s17_B s17_I7 (by omega) (by decide +kernel)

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

def s1_T : Nat := 0xe888a080e888a080
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xcccccccccccccccc,5,[0, 2, 4, 3]) := mkSlice (w:=2) s1_B s9_B s9_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s1_B s9_B s9_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (0xff00ff00ff00ff00,5,[0, 2, 1, 4]) := mkSlice (w:=8) s1_B s12_B s12_L (by decide +kernel)
theorem s1_S3 : SliceN true s1_R s1_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s1_B s12_B s12_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,2,4,3])
  | 1 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 2 => (0xff00ff00ff00ff00,5,[0,2,1,4])
  | 3 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 4, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
  · exact s1_S3
def s1_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | _ => (0,[])
def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt (_ : Nat) : List Nat := []
def s1_t : FTabs := ⟨4, s1_cutAt, [7,13,19,27,29,30], 0, s1_kwAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st5 (_ : Nat) : List Nat := []
theorem s1_I5 : LevelNF true s1_T 5 0 s1_st5 := by intro j hj; omega
noncomputable def s1_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s1_h6 : Nat → List (List Nat)
  | 0 => [[0],[1],[2],[3],[0],[0],[0],[1],[1],[2]]
  | _ => []
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 0 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C6 : ∀ j, 0 ≤ j → j < 1 → s1_chk6 j = true := span_ok (by decide +kernel : span s1_chk6 1 0 = true)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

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
  | 0 => [sw0,sw19,sw20,sw21]
  | 1 => [sw22,sw0,sw1,sw2]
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
  | 0 => [sw0,sw1,sw2,sw23,sw20]
  | 1 => [sw0,sw1,sw2,sw24,sw3]
  | 2 => [sw25,sw0,sw1,sw2,sw3]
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
  | 0 => [sw0,sw1,sw26,sw2,sw3]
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

def s23_T : Nat := 0xfee8eee8fee8eee8
def s23_R : List Nat := [0, 1, 2, 3, 4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,12,28)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (0xffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s23_B s25_B s25_L (by decide +kernel)
def s23_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 1, SliceN true s23_R s23_T (s23_zAt i) := by
  intro i hi; interval_cases i
  · exact s23_S0
def s23_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s23_permAt (_ : Nat) : List Nat := []
def s23_t : FTabs := ⟨1, s23_cutAt, [3,5,6,9,10,19,21,25,28], 0, s23_kwAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st6 (_ : Nat) : List Nat := []
theorem s23_I6 : LevelNF true s23_T 6 0 s23_st6 := by intro j hj; omega
noncomputable def s23_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s23_h7 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s23_chk7 (j : Nat) : Bool := stOKF true s23_T s23_t 6 0 s23_st6 (s23_st7 j) (s23_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C7 : ∀ j, 0 ≤ j → j < 1 → s23_chk7 j = true := span_ok (by decide +kernel : span s23_chk7 1 0 = true)
theorem s23_I7 : LevelNF true s23_T 7 1 s23_st7 := levelStepF s23_B s23_W s23_I6 s23_C7
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchF s23_B s23_I7 (by omega) (by decide +kernel)

def s21_T : Nat := 0xeae8eae8eae8eae8
def s21_R : List Nat := [0, 1, 2, 3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s21_B s10_B s10_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 1, SliceN true s21_R s21_T (s21_zAt i) := by
  intro i hi; interval_cases i
  · exact s21_S0
def s21_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
def s21_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s21_permAt (_ : Nat) : List Nat := []
def s21_t : FTabs := ⟨1, s21_cutAt, [3,5,6,9,14], 0, s21_kwAt, 0, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s21_st3 (_ : Nat) : List Nat := []
theorem s21_I3 : LevelNF true s21_T 3 0 s21_st3 := by intro j hj; omega
noncomputable def s21_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s21_h4 : Nat → List (List Nat)
  | 0 => [[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 0 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C4 : ∀ j, 0 ≤ j → j < 1 → s21_chk4 j = true := span_ok (by decide +kernel : span s21_chk4 1 0 = true)
theorem s21_I4 : LevelNF true s21_T 4 1 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchF s21_B s21_I4 (by omega) (by decide +kernel)

def s20_T : Nat := 0xe8a8e888e8a8e888
def s20_R : List Nat := [0, 1, 2, 3, 4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s20_B s21_B s21_L (by decide +kernel)
theorem s20_S1 : SliceN true s20_R s20_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s20_B s10_B s10_L (by decide +kernel)
theorem s20_S2 : SliceN true s20_R s20_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s20_B s9_B s9_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 1 => (0xff000000ff00,4,[0,1,2])
  | 2 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 3, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
  · exact s20_S1
  · exact s20_S2
def s20_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | _ => (0,[])
def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s20_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s20_t : FTabs := ⟨3, s20_cutAt, [3,7,11,13,14,19,21,30], 0, s20_kwAt, 1, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s20_st3 (_ : Nat) : List Nat := []
theorem s20_I3 : LevelNF true s20_T 3 0 s20_st3 := by intro j hj; omega
noncomputable def s20_st4 : Nat → List Nat
  | 0 => [sw27,sw0,sw1,sw3,sw5]
  | 1 => [sw28,sw0,sw1,sw2,sw5]
  | 2 => [sw0,sw1,sw29,sw3,sw5]
  | 3 => [sw0,sw1,sw30,sw2,sw5]
  | _ => []
noncomputable def s20_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s20_chk4 (j : Nat) : Bool := stOKF true s20_T s20_t 3 0 s20_st3 (s20_st4 j) (s20_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C4 : ∀ j, 0 ≤ j → j < 4 → s20_chk4 j = true := span_ok (by decide +kernel : span s20_chk4 4 0 = true)
theorem s20_I4 : LevelNF true s20_T 4 4 s20_st4 := levelStepF s20_B s20_W s20_I3 s20_C4
noncomputable def s20_st5 : Nat → List Nat
  | 0 => [sw9,sw0,sw1,sw2,sw3,sw5]
  | 1 => [sw0,sw1,sw26,sw2,sw3,sw5]
  | 2 => [sw31,sw0,sw1,sw2,sw3,sw5]
  | 3 => [sw8,sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s20_h5 : Nat → List (List Nat)
  | 0 => [[],[],[0,10000],[1,10064],[2,1],[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[10128,0],[10192,1],[1,2],[],[],[]]
  | 2 => [[],[],[],[],[1,2],[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[2,1],[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s20_chk5 (j : Nat) : Bool := stOKF true s20_T s20_t 4 4 s20_st4 (s20_st5 j) (s20_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C5 : ∀ j, 0 ≤ j → j < 4 → s20_chk5 j = true := span_ok (by decide +kernel : span s20_chk5 4 0 = true)
theorem s20_I5 : LevelNF true s20_T 5 4 s20_st5 := levelStepF s20_B s20_W s20_I4 s20_C5
noncomputable def s20_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s20_h6 : Nat → List (List Nat)
  | 0 => [[10000,10064,10128,10192],[0],[1],[1,2],[0],[1],[1,2],[0],[0],[1]]
  | _ => []
noncomputable def s20_chk6 (j : Nat) : Bool := stOKF true s20_T s20_t 5 4 s20_st5 (s20_st6 j) (s20_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C6 : ∀ j, 0 ≤ j → j < 1 → s20_chk6 j = true := span_ok (by decide +kernel : span s20_chk6 1 0 = true)
theorem s20_I6 : LevelNF true s20_T 6 1 s20_st6 := levelStepF s20_B s20_W s20_I5 s20_C6
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchF s20_B s20_I6 (by omega) (by decide +kernel)

def s27_T : Nat := 0xfee8eae8fee8eae8
def s27_R : List Nat := [0, 1, 2, 3, 4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (0xffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s27_B s25_B s25_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 1, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
def s27_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s27_permAt (_ : Nat) : List Nat := []
def s27_t : FTabs := ⟨1, s27_cutAt, [3,5,6,9,14,19,21,25,26,28], 0, s27_kwAt, 0, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s27_st6 (_ : Nat) : List Nat := []
theorem s27_I6 : LevelNF true s27_T 6 0 s27_st6 := by intro j hj; omega
noncomputable def s27_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5]
  | _ => []
noncomputable def s27_h7 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s27_chk7 (j : Nat) : Bool := stOKF true s27_T s27_t 6 0 s27_st6 (s27_st7 j) (s27_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7 : ∀ j, 0 ≤ j → j < 1 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 1 0 = true)
theorem s27_I7 : LevelNF true s27_T 7 1 s27_st7 := levelStepF s27_B s27_W s27_I6 s27_C7
theorem s27_L : LowN true s27_R s27_T 8 := lowSearchF s27_B s27_I7 (by omega) (by decide +kernel)

def s5_T : Nat := 0xeac8eac8eac8eac8
def s5_R : List Nat := [0, 1, 2, 3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s5_Y : ∀ i < 0, SliceN true s5_R s5_T (s5_zAt i) := by omega
def s5_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s5_cutAt (i : Nat) : CutV := mkCutF true s5_zAt (s5_cAt i)
def s5_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s5_permAt (_ : Nat) : List Nat := []
def s5_t : FTabs := ⟨0, s5_cutAt, [3,6,9], 0, s5_kwAt, 0, s5_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_W : FTabsP true s5_R s5_T s5_t :=
  ⟨cutsGoodF s5_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s5_T (s5_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s5_T (s5_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s5_st2 (_ : Nat) : List Nat := []
theorem s5_I2 : LevelNF true s5_T 2 0 s5_st2 := by intro j hj; omega
noncomputable def s5_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s5_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s5_chk3 (j : Nat) : Bool := stOKF true s5_T s5_t 2 0 s5_st2 (s5_st3 j) (s5_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s5_C3 : ∀ j, 0 ≤ j → j < 1 → s5_chk3 j = true := span_ok (by decide +kernel : span s5_chk3 1 0 = true)
theorem s5_I3 : LevelNF true s5_T 3 1 s5_st3 := levelStepF s5_B s5_W s5_I2 s5_C3
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchF s5_B s5_I3 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfee8eae8eee88888
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,17,25),(4,5,21),(5,5,37)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x3333333333333333,8,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 4, 5, 3]) := mkSlice (w:=4) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0x5050505050505050,5,[1, 4, 5, 3]) := mkSlice (w:=4) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0x3030303030303030,5,[0, 4, 5, 3]) := mkSlice (w:=4) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0x5555000055550000,5,[1, 2, 3, 5]) := mkSlice (w:=16) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xf0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,8,[0, 1, 4, 5, 2]) := mkSlice (w:=8) s0_B s27_B s27_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0xffff0000ffff,7,[0, 1, 5, 2, 3]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0x3300330033003300,5,[0, 4, 5, 2]) := mkSlice (w:=8) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) s0_B s5_B s5_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xffff0000ffff0000,8,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s27_B s27_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0xf000f000f000f000,7,[0, 1, 4, 5]) := mkSlice (w:=12) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s0_B s21_B s21_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0xff000000ff00,5,[0, 1, 5, 2]) := mkSlice (w:=8) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (0xf0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (0xff0000,4,[0, 1, 2]) := mkSlice (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (0x3000300030003000,4,[0, 4, 5]) := mkSlice (w:=12) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,8,[0,2,3,4,5])
  | 1 => (0x5555555555555555,7,[1,2,4,3,5])
  | 2 => (0xf0f0f0f0f0f0f0f0,8,[0,1,4,5,3])
  | 3 => (0x5050505050505050,5,[1,4,5,3])
  | 4 => (0x5000500050005000,4,[1,4,5])
  | 5 => (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5])
  | 6 => (0x3030303030303030,5,[0,4,5,3])
  | 7 => (0xf0000000f0,4,[0,1,5])
  | 8 => (0x5555000055550000,5,[1,2,3,5])
  | 9 => (0xf0f0f0f,5,[0,1,3,4])
  | 10 => (0x5555555500000000,5,[1,2,3,4])
  | 11 => (0xff00ff00ff00ff00,8,[0,1,4,5,2])
  | 12 => (0xffff0000ffff,7,[0,1,5,2,3])
  | 13 => (0x5500550000000000,4,[1,2,4])
  | 14 => (0x3300330033003300,5,[0,4,5,2])
  | 15 => (0x4444444444444444,4,[2,4,3,5])
  | 16 => (0xffff0000ffff0000,8,[0,1,2,3,5])
  | 17 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 18 => (0xf000f000f000f000,7,[0,1,4,5])
  | 19 => (0xffff00000000,5,[0,1,2,3])
  | 20 => (0x5555000000000000,4,[1,2,3])
  | 21 => (0x3333000000000000,4,[0,2,3])
  | 22 => (0xff000000ff00,5,[0,1,5,2])
  | 23 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 24 => (0xf0f0000,4,[0,1,3])
  | 25 => (0xff0000,4,[0,1,2])
  | 26 => (0xffff000000000000,7,[0,1,2,3])
  | 27 => (0xf000f00,4,[0,1,4])
  | 28 => (0x3000300030003000,4,[0,4,5])
  | 29 => (0xff00000000,4,[0,1,2])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 30, SliceN true s0_R s0_T (s0_zAt i) := by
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
def s0_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[(1,0,1)])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[(1,0,1)])
  | 6 => (6,[])
  | 7 => (7,[])
  | 8 => (8,[])
  | 9 => (9,[])
  | 10 => (10,[])
  | 11 => (11,[(1,0,1)])
  | 12 => (12,[(1,0,1)])
  | 13 => (13,[])
  | 14 => (14,[])
  | 15 => (15,[])
  | 16 => (16,[(1,0,1)])
  | 17 => (17,[(1,0,1)])
  | 18 => (18,[(1,0,1)])
  | 19 => (19,[])
  | 20 => (20,[])
  | 21 => (21,[])
  | 22 => (22,[])
  | 23 => (23,[])
  | 24 => (5,[(1,0,1),(0,5,3)])
  | 25 => (24,[])
  | 26 => (2,[(1,0,1),(2,5,2)])
  | 27 => (5,[])
  | 28 => (25,[])
  | 29 => (12,[])
  | 30 => (0,[(0,1,3),(1,5,0)])
  | 31 => (2,[(1,0,2),(1,0,1)])
  | 32 => (16,[(1,0,2),(1,0,1)])
  | 33 => (16,[(1,0,1),(2,5,2)])
  | 34 => (26,[(1,0,1)])
  | 35 => (0,[(0,1,4),(1,5,0)])
  | 36 => (2,[(1,0,3),(1,0,1)])
  | 37 => (17,[(1,0,2),(1,0,1)])
  | 38 => (26,[(1,0,1),(1,0,2)])
  | 39 => (17,[(1,0,1),(1,1,2)])
  | 40 => (26,[(1,0,1),(1,1,2)])
  | 41 => (0,[(0,1,4)])
  | 42 => (17,[(1,0,1),(1,5,2)])
  | 43 => (26,[(1,0,1),(1,4,2)])
  | 44 => (0,[(0,2,3),(3,5,0)])
  | 45 => (16,[(1,0,1),(2,5,3)])
  | 46 => (26,[(1,0,1),(2,4,3)])
  | 47 => (5,[(2,0,1)])
  | 48 => (5,[(0,0,1)])
  | 49 => (11,[])
  | 50 => (18,[])
  | 51 => (0,[(0,0,1)])
  | 52 => (0,[(3,0,1)])
  | 53 => (27,[])
  | 54 => (0,[(3,0,2)])
  | 55 => (16,[])
  | 56 => (17,[])
  | 57 => (28,[])
  | 58 => (29,[])
  | 59 => (0,[(0,2,3)])
  | 60 => (0,[(0,2,3),(1,5,0)])
  | 61 => (0,[(0,1,3)])
  | 62 => (5,[(3,0,1)])
  | 63 => (26,[])
  | _ => (0,[])
def s0_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (2,[(1,0,1),(1,5,3)])
  | 1 => (0,[(0,3,2),(1,0,5),(0,6,1)])
  | 2 => (2,[(1,0,3),(2,5,1)])
  | 3 => (17,[(1,0,2),(2,5,1)])
  | 4 => (26,[(1,0,2),(2,4,1)])
  | 5 => (26,[(1,0,2)])
  | 6 => (2,[(1,0,3)])
  | 7 => (17,[(1,1,2),(2,5,0)])
  | 8 => (26,[(1,1,2),(2,4,0)])
  | 9 => (26,[(1,1,2)])
  | 10 => (0,[(0,2,4)])
  | 11 => (18,[(1,0,3),(2,4,1)])
  | 12 => (26,[(1,0,3),(2,4,1)])
  | 13 => (18,[(1,0,3)])
  | 14 => (26,[(1,0,3)])
  | 15 => (18,[(1,1,3)])
  | 16 => (26,[(1,1,3)])
  | _ => (0,[])
def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) :=
  match i / 64 with
  | 0 => s0_cAt_0 (i % 64)
  | 1 => s0_cAt_1 (i % 64)
  | _ => (0,[])
def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | _ => []
def s0_t : FTabs := ⟨81, s0_cutAt, [3,7,11,15,19,21,22,23,25,26,29,30,35,37,38,41,43,45,46,53,54,57,58,60], 0, s0_kwAt, 2, s0_permAt⟩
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
  | 0 => [sw1,sw30,sw26,sw2,sw32,sw5,sw33]
  | 1 => [sw34,sw26,sw2,sw35,sw3,sw5,sw33]
  | 2 => [sw36,sw26,sw2,sw37,sw3,sw5,sw33]
  | 3 => [sw0,sw38,sw1,sw2,sw37,sw3,sw5]
  | 4 => [sw0,sw1,sw39,sw3,sw32,sw5,sw33]
  | _ => []
noncomputable def s0_h6 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[7],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[],[65,15],[],[],[],[],[],[],[25],[],[],[],[],[]]
  | _ => []
noncomputable def s0_chk6 (j : Nat) : Bool := stOKF true s0_T s0_t 5 0 s0_st5 (s0_st6 j) (s0_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C6 : ∀ j, 0 ≤ j → j < 5 → s0_chk6 j = true := span_ok (by decide +kernel : span s0_chk6 5 0 = true)
theorem s0_I6 : LevelNF true s0_T 6 5 s0_st6 := levelStepF s0_B s0_W s0_I5 s0_C6
noncomputable def s0_st7 : Nat → List Nat
  | 0 => [sw40,sw0,sw1,sw30,sw26,sw2,sw5,sw33]
  | 1 => [sw41,sw0,sw1,sw26,sw2,sw3,sw5]
  | 2 => [sw42,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 3 => [sw0,sw1,sw29,sw43,sw2,sw3,sw5,sw33]
  | 4 => [sw44,sw0,sw1,sw43,sw2,sw3,sw5,sw33]
  | 5 => [sw0,sw1,sw45,sw26,sw2,sw3,sw5,sw33]
  | 6 => [sw0,sw1,sw46,sw26,sw2,sw3,sw5,sw33]
  | 7 => [sw47,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 8 => [sw0,sw1,sw30,sw26,sw2,sw48,sw5,sw33]
  | 9 => [sw0,sw1,sw30,sw26,sw2,sw49,sw5,sw33]
  | 10 => [sw0,sw1,sw50,sw26,sw2,sw3,sw5,sw33]
  | 11 => [sw0,sw1,sw26,sw2,sw35,sw3,sw5,sw33]
  | 12 => [sw1,sw26,sw2,sw35,sw3,sw5,sw33]
  | 13 => [sw0,sw26,sw2,sw51,sw3,sw5,sw33]
  | 14 => [sw0,sw1,sw2,sw52,sw3,sw5,sw33]
  | 15 => [sw53,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 16 => [sw53,sw0,sw1,sw2,sw3,sw5,sw33]
  | 17 => [sw0,sw1,sw26,sw2,sw37,sw3,sw5,sw33]
  | 18 => [sw1,sw26,sw2,sw37,sw3,sw5,sw33]
  | 19 => [sw0,sw26,sw2,sw54,sw3,sw5,sw33]
  | 20 => [sw0,sw1,sw2,sw55,sw3,sw5,sw33]
  | 21 => [sw56,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 22 => [sw56,sw0,sw1,sw2,sw3,sw5,sw33]
  | 23 => [sw0,sw1,sw2,sw57,sw3,sw5,sw33]
  | 24 => [sw31,sw1,sw2,sw35,sw3,sw5,sw33]
  | 25 => [sw0,sw1,sw2,sw58,sw3,sw5,sw33]
  | 26 => [sw31,sw1,sw2,sw37,sw3,sw5,sw33]
  | 27 => [sw0,sw1,sw59,sw60,sw2,sw3,sw5,sw33]
  | 28 => [sw61,sw0,sw62,sw1,sw2,sw3,sw5,sw33]
  | 29 => [sw0,sw1,sw63,sw2,sw48,sw5,sw33]
  | 30 => [sw0,sw64,sw1,sw2,sw3,sw5,sw33]
  | 31 => [sw65,sw0,sw1,sw2,sw32,sw5,sw33]
  | 32 => [sw0,sw1,sw2,sw35,sw52,sw3,sw5,sw33]
  | 33 => [sw34,sw0,sw1,sw2,sw35,sw3,sw5,sw33]
  | 34 => [sw34,sw0,sw1,sw2,sw3,sw5,sw33]
  | 35 => [sw66,sw0,sw1,sw2,sw3,sw5,sw33]
  | 36 => [sw0,sw1,sw2,sw37,sw55,sw3,sw5,sw33]
  | 37 => [sw36,sw0,sw1,sw2,sw37,sw3,sw5,sw33]
  | 38 => [sw36,sw0,sw1,sw2,sw3,sw5,sw33]
  | 39 => [sw67,sw0,sw1,sw2,sw3,sw5,sw33]
  | 40 => [sw68,sw0,sw1,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s0_h7 : Nat → List (List Nat)
  | 0 => [[],[4],[0],[4,7],[],[],[],[4],[],[],[],[],[],[],[],[],[],[],[4],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[9,19],[],[],[],[20,21],[21],[],[],[],[20],[],[],[],[9,7],[7,22],[7,12],[],[],[]]
  | 2 => [[],[],[7,4,8],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[7,22],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[5,2],[],[22,7],[8,7],[],[2,5],[],[],[23,9],[],[24],[],[],[],[]]
  | 4 => [[],[],[26],[],[],[7,8],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[23,9],[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[4,8],[],[],[],[],[],[15],[7,28],[],[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[],[],[1,0],[],[],[],[],[],[13],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 7 => [[],[],[7,4,10],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[7,13],[],[],[],[],[],[],[],[]]
  | 8 => [[],[],[],[],[10000],[],[],[],[],[],[15],[],[],[4],[],[8],[],[],[],[15],[7,28],[],[],[],[],[],[],[]]
  | 9 => [[],[],[],[],[],[],[],[],[],[],[13],[],[],[4],[],[10],[],[],[],[13,7],[],[28,13],[],[],[],[],[],[]]
  | 10 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[4,10],[],[],[],[],[],[13,7],[],[9,13],[],[],[],[],[],[]]
  | 11 => [[3],[],[],[],[],[],[],[],[],[0,15],[],[],[],[5,3],[0,5],[],[7,8],[],[],[],[],[],[],[],[],[],[],[]]
  | 12 => [[3],[],[0,30,10064],[],[],[],[5,31],[0,5],[],[12,32],[],[],[],[],[],[],[],[],[],[],[]]
  | 13 => [[6],[],[1,15],[],[],[],[5,15],[1,5],[],[12,15],[],[],[],[],[],[],[],[],[],[],[]]
  | 14 => [[],[],[15],[],[],[],[],[15],[],[],[],[5,15],[],[],[],[15,7,4],[12,15],[15,9,10],[],[],[]]
  | 15 => [[1,0],[0,1],[5],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 16 => [[1,0],[0,1],[5],[7,4],[2,8],[9,10],[],[],[],[],[],[],[],[],[],[],[],[5,26],[12,33],[],[]]
  | 17 => [[3],[],[],[],[],[],[3],[],[],[0,15],[],[],[],[5,3],[0,5],[],[],[9,10],[],[],[],[],[],[],[2],[],[],[]]
  | 18 => [[3],[],[0,35,10128],[],[],[35],[5,36],[0,5],[],[],[10001,9,37],[],[13],[],[],[],[],[36,3],[],[],[37,38]]
  | 19 => [[6],[],[1,15],[],[],[],[5,15],[1,5],[],[],[15,9],[],[],[],[],[],[],[],[],[],[39,40]]
  | 20 => [[],[],[15],[],[],[],[],[15],[],[],[],[5,15],[],[],[],[15,7,4],[15,7,8],[15,2,10],[],[],[42,43]]
  | 21 => [[1,0],[0,1],[7],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 22 => [[1,0],[0,1],[5,2],[7,4],[4,8],[9,10],[],[],[],[],[],[],[44],[],[],[],[12,45],[],[],[46],[]]
  | 23 => [[3],[],[0,3],[],[],[],[],[0,5,15],[],[],[],[3],[],[],[],[4],[2,1],[9,10],[],[],[]]
  | 24 => [[3,5],[3],[3,48],[],[3,7],[],[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 25 => [[3],[],[0,3],[],[],[3],[],[0,5,15],[],[],[10,35],[3],[3,4],[],[],[4],[7,8],[3],[],[],[10,20]]
  | 26 => [[3,5],[3],[3,48],[],[],[3,9],[],[0],[],[],[10,35],[],[3,4],[],[],[],[],[3],[],[],[10,20]]
  | 27 => [[],[],[],[],[],[],[],[1,3],[],[3],[],[],[],[2],[],[4,7],[],[],[3,5],[],[],[],[],[],[],[],[],[]]
  | 28 => [[],[5,2],[],[],[],[],[],[],[],[],[],[],[],[],[5,2],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 29 => [[4],[4],[],[8,7],[],[],[4],[],[7],[7],[13],[4],[7],[7],[20],[],[7],[],[4],[],[8,7]]
  | 30 => [[7],[15],[],[7],[],[9],[0,13],[5,2],[7],[7],[9],[],[],[],[],[7],[],[],[],[],[7]]
  | 31 => [[7,4],[4],[4],[7,10193],[],[],[60],[],[7],[7],[],[],[0],[],[],[4],[],[],[7],[],[13]]
  | 32 => [[],[],[],[62],[],[],[],[],[30,15],[],[],[],[],[],[5,3],[],[],[],[0],[],[],[],[7,4],[3,8],[9,19],[],[],[]]
  | 33 => [[3,5],[],[],[0],[],[],[],[10064],[],[],[],[],[],[],[15,30],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 34 => [[0,5],[15],[5,1],[7,4],[6,1],[9,10],[15],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 35 => [[15],[0,5],[5,0],[7,4],[3,0],[9,10],[15],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 36 => [[],[],[],[62],[],[],[],[],[35,15],[],[],[],[],[],[5,3],[],[],[],[0],[],[],[64],[28,4],[10257,20],[3,10],[],[],[]]
  | 37 => [[3,5],[],[],[0],[],[],[9,3],[10128],[],[],[],[],[],[],[15,35],[],[],[],[],[],[],[],[],[],[66],[],[],[]]
  | 38 => [[0,5],[15],[5,1],[7,4],[7,8],[6,1],[15],[],[],[],[],[],[],[35,15],[],[],[],[],[],[],[67,68]]
  | 39 => [[15],[0,5],[5,0],[7,4],[7,8],[3,0],[15],[],[],[],[],[],[],[],[],[],[],[],[],[],[71,72]]
  | 40 => [[0,7],[13],[5,2],[7,1],[7,8],[9,1],[13],[],[],[],[],[],[],[],[],[13,75],[],[],[],[],[13,76]]
  | _ => []
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 5 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7_0 : ∀ j, 0 ≤ j → j < 32 → s0_chk7 j = true := span_ok (by decide +kernel : span s0_chk7 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7_1 : ∀ j, 32 ≤ j → j < 41 → s0_chk7 j = true := span_ok (by decide +kernel : span s0_chk7 9 32 = true)
private theorem s0_C7 : ∀ j, 0 ≤ j → j < 41 → s0_chk7 j = true := (range_split s0_C7_0 s0_C7_1)
theorem s0_I7 : LevelNF true s0_T 7 41 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_st8 : Nat → List Nat
  | 0 => [sw61,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 1 => [sw40,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 2 => [sw0,sw1,sw29,sw26,sw2,sw3,sw5,sw33]
  | 3 => [sw44,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 4 => [sw0,sw1,sw30,sw26,sw2,sw3,sw5,sw33]
  | 5 => [sw0,sw1,sw30,sw2,sw3,sw5,sw33]
  | 6 => [sw69,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 7 => [sw69,sw0,sw1,sw2,sw3,sw5,sw33]
  | 8 => [sw0,sw1,sw26,sw70,sw2,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw26,sw71,sw2,sw3,sw5,sw33]
  | 10 => [sw0,sw1,sw26,sw2,sw49,sw3,sw5,sw33]
  | 11 => [sw0,sw1,sw72,sw2,sw3,sw5,sw33]
  | 12 => [sw31,sw0,sw1,sw70,sw2,sw3,sw5,sw33]
  | 13 => [sw31,sw0,sw1,sw71,sw2,sw3,sw5,sw33]
  | 14 => [sw0,sw1,sw73,sw2,sw3,sw5,sw33]
  | 15 => [sw74,sw0,sw1,sw2,sw3,sw5]
  | 16 => [sw75,sw0,sw1,sw2,sw3,sw5,sw33]
  | 17 => [sw76,sw77,sw0,sw1,sw2,sw3,sw5,sw33]
  | 18 => [sw0,sw1,sw78,sw2,sw3,sw5,sw33]
  | 19 => [sw79,sw0,sw1,sw2,sw3,sw5,sw33]
  | 20 => [sw61,sw80,sw0,sw1,sw2,sw3,sw5,sw33]
  | 21 => [sw76,sw80,sw0,sw1,sw2,sw3,sw5,sw33]
  | 22 => [sw0,sw1,sw63,sw2,sw3,sw5,sw33]
  | 23 => [sw81,sw0,sw1,sw3,sw5,sw33]
  | 24 => [sw82,sw0,sw1,sw2,sw3,sw5,sw33]
  | 25 => [sw83,sw0,sw1,sw2,sw48,sw5,sw33]
  | 26 => [sw0,sw1,sw84,sw2,sw3,sw5,sw33]
  | 27 => [sw85,sw0,sw1,sw2,sw3,sw5,sw33]
  | 28 => [sw86,sw0,sw1,sw2,sw3,sw5,sw33]
  | 29 => [sw65,sw40,sw0,sw1,sw2,sw5,sw33]
  | 30 => [sw0,sw87,sw1,sw2,sw3,sw5,sw33]
  | 31 => [sw0,sw88,sw1,sw2,sw3,sw5,sw33]
  | 32 => [sw0,sw89,sw1,sw2,sw3,sw5,sw33]
  | 33 => [sw90,sw0,sw1,sw2,sw3,sw5,sw33]
  | 34 => [sw0,sw91,sw1,sw2,sw3,sw5,sw33]
  | 35 => [sw65,sw0,sw1,sw2,sw48,sw5,sw33]
  | 36 => [sw0,sw1,sw2,sw35,sw3,sw5,sw33]
  | 37 => [sw0,sw1,sw2,sw51,sw3,sw5,sw33]
  | 38 => [sw0,sw1,sw2,sw37,sw3,sw5,sw33]
  | 39 => [sw0,sw1,sw2,sw54,sw3,sw5,sw33]
  | 40 => [sw0,sw1,sw2,sw3,sw92,sw5,sw33]
  | 41 => [sw0,sw1,sw2,sw3,sw93,sw5,sw33]
  | _ => []
noncomputable def s0_h8 : Nat → List (List Nat)
  | 0 => [[2],[0,3,2],[3,0,2],[1],[4],[5,3],[5,3],[1,6],[1,6],[1,2],[],[],[],[1],[2,5],[],[],[],[5,2],[4],[7,8],[9,10],[2,4],[],[],[],[],[]]
  | 1 => [[4],[0,4,11],[4,0,11],[4],[1],[12,4,8],[13],[1,14],[1,14],[],[1,4],[],[],[1],[],[4,15],[],[],[4],[10000,4,7],[7,8],[13],[3],[],[],[],[],[]]
  | 2 => [[3,6],[1,0],[6],[2,5],[],[],[],[0,1],[3],[2,5],[],[],[],[2],[5],[5,4,11,18,10065],[5,8,12],[5,10,10129],[2,5],[18],[10192,25,10257],[9,23],[5,2],[5,2],[5,2],[],[],[]]
  | 3 => [[5,6],[3],[2],[5],[5,4,18],[5,8,12],[5,10,10321],[3,6],[6],[],[],[],[],[3],[],[],[],[],[5,2],[18],[10256,15,25],[9,15,23],[],[],[],[],[],[]]
  | 4 => [[4,14],[1,0],[14],[],[11,10000],[],[],[0,1],[4],[],[11,15],[],[],[4],[5,2],[15],[12,8],[10384,10,10449],[18],[11,15,7],[7,28],[28,13],[18],[],[],[10512,11],[10576,11],[]]
  | 5 => [[4,11,14],[4,7,0],[4],[4,11,7],[4,7],[4,13],[7,1,0],[7],[7,11],[7],[14,13,28],[7],[7],[7],[7,10,9],[4,7],[7],[7],[7],[7,11],[7]]
  | 6 => [[14],[4],[4],[5,2],[15,11],[12,8],[15,10,10641],[4,14],[14],[],[],[],[],[4],[],[],[],[],[18],[15,7,4,11],[7,15,28],[28,13],[11,18],[],[],[],[],[]]
  | 7 => [[7,14],[4],[7],[7],[7],[7,10,9],[4,11,14],[4],[4],[4,7],[4,13],[7],[7],[7],[14,13,15],[4,7],[7],[7],[7],[7],[7]]
  | 8 => [[3,6],[6],[1,10704,5,10768],[],[],[],[],[3],[0,15,5,10832],[],[],[],[],[5,15,10896,10960,11024],[5,2],[7,4],[12,16],[9,19],[5],[5,4,18],[2],[5,10,34],[],[2,5],[5,2],[12,16],[],[]]
  | 9 => [[3,6],[6],[1,11088,5,11152],[],[],[],[3],[3],[0,15,5,11216],[],[],[],[17,41],[5,15,11280,11345,11409],[5,2],[7,4],[7,20],[10513,9,10,17],[5],[5,4,18],[5,8,12],[2],[2,5],[5,2],[2,5],[],[18],[17,34]]
  | 10 => [[4,13,14],[13,14],[],[1,13],[],[],[],[4],[],[0,13,15],[],[],[],[9,4],[10384,7,13,15],[10576,7,4,11],[7,20],[10577,9,10,13],[5,2],[11,18],[],[18],[10],[12,8],[4],[34],[4,10],[13,34]]
  | 11 => [[1],[1],[1],[1],[1],[1],[4,0,7],[4],[4,7],[7],[13],[4],[1],[4,7],[4,7],[4],[4],[4],[4],[4],[7]]
  | 12 => [[3],[3,2],[1,3,47,11472],[3],[3,4],[3,8],[3,19,9],[3,6],[1,3,47,11536],[],[],[],[],[0,15],[],[],[],[],[8],[4],[3],[20],[],[3,8],[20],[4],[],[]]
  | 13 => [[3],[3,2],[1,3,47,11600],[3],[3,4],[3,20],[3,10],[3,6],[1,3,47,11664],[],[],[],[3],[0,15],[],[],[],[10,41],[10],[4],[20],[3],[3,4],[20],[3,10],[],[4],[10,20]]
  | 14 => [[1],[1],[1],[1],[1],[1],[1],[2],[6,4,15],[6,8,15],[6,10,9],[2],[18],[11729,7,8,15],[9,10],[2],[2],[2],[18],[9,4,10],[9,8,10]]
  | 15 => [[1],[9,10],[9],[7,4],[7,8],[1],[1],[1],[1],[9,3],[7,4],[7,8],[4],[7],[7]]
  | 16 => [[1],[4,0,7],[4],[1],[4,7],[4,7],[1],[1],[1],[1],[1],[4],[4,7],[7],[13],[4],[4],[4],[4,7],[4],[7]]
  | 17 => [[3,6,5],[1,3],[3],[15,3],[4],[7],[15,10,25],[3],[0,15],[3,2,5],[3,4],[3,7],[3,21,23,9],[],[3],[],[3,7],[],[15,3],[],[],[],[],[],[],[],[],[]]
  | 18 => [[3],[3],[3],[3],[3],[3],[3,2],[3],[4],[6,15],[6,15],[3],[3,4],[3,7,8],[3,9,10],[3],[3],[3],[4],[4],[9,23]]
  | 19 => [[4,7,8],[7,22],[7],[7],[4,7],[7,10,9],[4,8],[4],[4,8],[4,7],[4,8],[7],[7],[7],[20],[4],[7],[7],[7],[7],[7,8]]
  | 20 => [[3,7,5],[3],[21,3,25],[1],[4],[7,3],[20],[7,1],[6,8,7],[3,7,5],[4],[1],[7,8],[],[1,3],[],[1,7],[],[3,25],[],[8,7],[],[3,4],[],[],[],[],[8,7]]
  | 21 => [[5,7,6],[1,11793,25],[3],[21],[7],[7],[25],[7,21],[0,15],[5,2],[7],[3],[7,21,9],[],[7,25],[],[3,7],[],[21,3],[],[15],[],[],[],[],[],[],[25]]
  | 22 => [[1],[1],[1],[1],[1],[1],[1],[14,3,15],[7,4],[7,8],[14,10,15],[18],[7,4],[7,8],[28,10],[4],[7],[18],[7,11856,11],[7,4],[7,8]]
  | 23 => [[1],[5,3],[4],[5,3],[5,3],[1],[1],[1],[1],[7,4],[7,8],[9,10],[7],[7,4],[7,8]]
  | 24 => [[1],[4,0,7],[4],[1],[4,7],[4,7],[1],[1],[1],[1],[1],[4],[4,7],[7],[9,10],[4],[4],[4],[4],[4,7],[7]]
  | 25 => [[4,7,8],[4,7,11856],[4,7,50],[4,7,16],[4,7],[4,7,20],[4,8],[4],[4,7,8],[4,7],[4,8],[7],[7],[7],[20],[7],[7],[7],[4],[7],[7,8]]
  | 26 => [[4],[4],[4],[4],[4],[4],[4,7],[4],[4],[7,15,14],[13],[4],[4],[4,7,8],[4,9,10],[4],[4],[4],[4],[4],[7,13]]
  | 27 => [[7,13],[7,13],[7],[7],[7],[4],[4,13],[4],[4],[4,7],[4,9],[7],[7],[7],[9],[4,7],[7],[7],[7],[7],[7]]
  | 28 => [[4,7,10],[7,53],[7,2,27],[7],[7],[4,7,1],[4,10],[4],[4,10],[4,7],[4,10],[7],[7],[7],[9,10],[4],[7],[7],[7],[7,9],[7]]
  | 29 => [[7,0],[4,7],[4],[7],[7],[7],[4,7,11],[7,0],[4,6],[7],[7],[4,15],[4],[4,7],[4,13],[7],[7],[14,13,15],[7],[7],[7]]
  | 30 => [[5],[3,6],[3,5],[3,4],[3,25,11793],[3,23,9],[3,6],[5,3],[6,7,4],[6,7,8],[6,9,10],[5,3],[6],[6],[6],[4],[5,3],[5,3],[57],[9,4,23],[9,23]]
  | 31 => [[7,22],[14,21],[7],[7],[7],[21],[7,16,0],[7],[7],[7],[7,10,9],[7],[7,21],[7],[14,19,21],[7],[7],[7],[7],[7],[7]]
  | 32 => [[7],[4,14],[4],[4,7],[4,28,7],[4,13],[4,14],[14,5,2],[7,4],[7,14,8],[14,9,10],[14],[7,4],[7,14],[14],[4,14,57],[7],[28,4,13],[7],[7,4],[7,13,28]]
  | 33 => [[7,11920,1],[7,13],[7],[7],[7],[7,9],[13,15],[7],[7],[7],[9],[7],[7],[7],[9],[7],[7],[7],[7],[7],[7]]
  | 34 => [[7,53],[13,21],[7],[7],[7],[9,13],[7,17,0],[7],[7],[7],[7,4,0],[7],[7,21],[7],[9,13],[7],[7],[7],[7],[7,9],[7]]
  | 35 => [[7,8],[7,11],[7],[7,0],[7],[7,25],[14,59],[7],[7,11984],[7],[28],[7],[7,0],[7],[14,21],[7],[7],[7],[7],[7],[7,28]]
  | 36 => [[3,10704,10768,11536,30],[3,5],[5],[3,4],[3,7,8],[3,19,9],[5,3],[30,12048,10896,12112,12176],[7,4],[7,8],[9,19],[5,3],[4],[5,3],[5,3],[7,4],[7,8],[9,19],[7],[7,4],[7,8]]
  | 37 => [[6,15,10832,61],[5,6],[15,1,10896,12240],[7,22],[7,21],[9,19],[5,6],[5],[6,15],[6,7,15],[6,15],[5,6],[5,6],[5,6],[5,6],[7,15,4,22],[7,15,0,6],[9,15,10,19],[7],[7,19,9],[7,19]]
  | 38 => [[3,11088,11152,11664,35],[3,5],[5],[3,4],[3,20],[3,9,10],[5,3],[35,12304,11280,12368,12432],[28,4],[35,20,69],[9,10,69,11985],[5,3],[4,13],[5,3],[5,3],[28,4],[69],[9,70,3],[28],[9,4,10],[9,10,69]]
  | 39 => [[6,15,11216,41],[5,6],[15,1,11280,12496],[15,53,28],[15,21,73],[9,21],[5,6],[5],[6,15],[6,15],[6,9,15],[5,6],[5,6],[5,6],[5,6],[28,15,4,53],[73],[9,15,0,6],[28],[9,21],[9,21,73]]
  | 40 => [[4,13],[4],[4,7],[7],[4,13],[4,9,10],[9,4],[7,4],[13,0,12560],[7,20],[9,10],[4,13,77],[9,4],[7],[9],[7,4],[7],[7,4],[7,13,8],[9,10],[7,10,13,78]]
  | 41 => [[13],[9,7],[7,13],[13],[7,13],[9,13],[9,7],[7,13],[7],[7,15,14],[9,13],[7,13,79],[9,7],[7],[9,79],[7,13],[7,80],[7,13],[7,13,8],[9,13],[7,13,80]]
  | _ => []
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 41 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_0 : ∀ j, 0 ≤ j → j < 32 → s0_chk8 j = true := span_ok (by decide +kernel : span s0_chk8 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_1 : ∀ j, 32 ≤ j → j < 42 → s0_chk8 j = true := span_ok (by decide +kernel : span s0_chk8 10 32 = true)
private theorem s0_C8 : ∀ j, 0 ≤ j → j < 42 → s0_chk8 j = true := (range_split s0_C8_0 s0_C8_1)
theorem s0_I8 : LevelNF true s0_T 8 42 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_st9 : Nat → List Nat
  | 0 => [sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 1 => [sw31,sw0,sw1,sw2,sw3,sw5,sw33]
  | 2 => [sw11,sw0,sw1,sw2,sw3,sw5,sw33]
  | 3 => [sw61,sw0,sw1,sw2,sw3,sw5,sw33]
  | 4 => [sw83,sw0,sw1,sw2,sw3,sw5,sw33]
  | 5 => [sw40,sw0,sw1,sw2,sw3,sw5,sw33]
  | 6 => [sw76,sw0,sw1,sw2,sw3,sw5,sw33]
  | 7 => [sw65,sw0,sw1,sw2,sw3,sw5,sw33]
  | 8 => [sw0,sw1,sw70,sw2,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw71,sw2,sw3,sw5,sw33]
  | 10 => [sw0,sw1,sw2,sw49,sw3,sw5,sw33]
  | _ => []
noncomputable def s0_h9 : Nat → List (List Nat)
  | 0 => [[0,1],[0],[1,2,10000],[1,11,10064],[1,16,10001],[1,17,10065],[0,1],[0],[0],[0],[0],[10128,27,2,10192],[10256,10320,11,10384,10448],[10129,29,16,10193],[10257,10321,17,10385,10449],[18],[10512,2,16],[10576,2,17],[10577,11,16],[10640,11,17],[34]]
  | 1 => [[0],[0,1],[1,2,27],[1,11,10704],[1,16,29],[1,17,10705],[0,1],[1],[1],[1],[1],[0],[0],[0],[0],[4],[10768,3,8],[10832,3,10],[10833,4,8],[13],[20]]
  | 2 => [[1],[1,10896,0],[1,27],[1,11,49,50,10961],[1,16,29],[1,17,11025],[1],[1,2],[1],[1],[1],[5,2],[50],[51,8,11089],[9,10],[4],[5,2],[5,2],[50],[9,4,10],[9,8,10]]
  | 3 => [[2],[5,0,3,11152,27],[1],[4,27,11,50],[5,27,16,29],[5,27,17,11217],[1,10000,52],[1,2],[1,4],[1,25,11280],[1,23,9],[5,2,50,27],[50],[52,25,11345],[9,23],[4,50],[5,2],[5,2],[50],[9,4,23],[9,23]]
  | 4 => [[1],[1,11408,0],[1,2,50,11472],[1,49],[1,16,29],[1,17,11537],[1],[1],[1,11],[1],[1],[50],[7,4],[7,8],[28,10],[4],[7],[28,3,10],[7,11600,49],[7,4],[7,8]]
  | 5 => [[4,11],[7,0,4,11664,10448],[4,27,2],[1],[7,29,16],[7,11728,4,17,11793],[1,10064,54],[1,4],[1,4,11],[1,28,7],[1,13],[50],[7,4,49,11856],[7,28],[28,13],[4,49,50],[7],[28,4,13],[7],[7,4],[7,13,28]]
  | 6 => [[5,1,6,11920,27],[0,2],[0],[5,27,11,50],[5,27,16,29],[5,27,17,11985],[0],[5,2,50,27],[50],[11088,25,11344],[9,23],[0,2],[0],[0],[0],[5,2],[5,2],[5,2],[50],[9,18,23],[9,23]]
  | 7 => [[7,1,14,12048,10448],[0,11],[7,27,2],[0],[7,29,16],[7,12112,14,17,12177],[0],[50],[7,11,49,11856],[7,28],[28,58],[0],[0,11],[0],[0],[7,49,50],[7],[28,7,50],[7,12240,49],[7,11],[7,28]]
  | 8 => [[61,10512,10768],[5,1,27,12304],[5,2],[7,18],[7,16],[9,19],[5,0,27,12368],[5,2],[7,18],[7,16],[9,19],[5,16],[5,27,11,50],[2],[5,27,17,63],[5,2],[2,16],[5,27,50],[7,29,50],[7,18],[7,16]]
  | 9 => [[41,10576,10832],[5,1,27,12432],[5,2],[28,18],[63],[9,11601,17,56],[5,0,27,12496],[5,2],[28,18],[41,25,63],[9,17,56,12241],[5,17],[5,27,11,50],[5,27,16,29],[2],[5,2,50],[5,27,50],[2,17],[28],[9,50],[9,17,56,63]]
  | 10 => [[13,10640,74],[9,7],[7,1,13,12560,11728],[7,11],[7,25],[9,13],[9,7],[7,0,13,12624,12112],[7,11],[7,25],[9,13],[7,27,2],[7,49,50],[7],[9,50],[7,17],[7,29,16],[9,11],[7,63],[11,17],[7,13,56,63]]
  | _ => []
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 42 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : ∀ j, 0 ≤ j → j < 11 → s0_chk9 j = true := span_ok (by decide +kernel : span s0_chk9 11 0 = true)
theorem s0_I9 : LevelNF true s0_T 9 11 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_st10 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s0_h10 : Nat → List (List Nat)
  | 0 => [[0,10000,10064],[10128,50,10192],[10256,49,10320],[10129,55,10193],[10257,56,10321],[0,50,10384],[0,49,10448],[0,55,10385],[0,56,10449],[50],[10512,50,55],[10576,50,56],[10577,49,55],[10640,49,56],[63]]
  | _ => []
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 11 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10 : ∀ j, 0 ≤ j → j < 1 → s0_chk10 j = true := span_ok (by decide +kernel : span s0_chk10 1 0 = true)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s46_T : Nat := 0xe8a8a800e8a8a800
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 8 := lower_down s17_L

def s52_T : Nat := 0xfee8eee8fee8eee8
def s52_R : List Nat := [0, 1, 2, 3, 4]
def s52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,12,28)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_L : LowN false s52_R s52_T 8 := lower_down s23_L

def s30_T : Nat := 0xe888a080e888a080
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_L : LowN false s30_R s30_T 7 := lower_down s1_L

def s38_T : Nat := 0xe8a8e8a8e8a8e8a8
def s38_R : List Nat := [0, 1, 2, 3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 5 := lower_down s9_L

def s39_T : Nat := 0xe8e8e8e8e8e8e8e8
def s39_R : List Nat := [0, 1, 2]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
theorem s39_L : LowN false s39_R s39_T 4 := lower_down s10_L

def s24_T : Nat := 0xeee8eee8eee8eee8
def s24_R : List Nat := [0, 1, 2, 3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s24_B s10_B s10_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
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
def s24_t : FTabs := ⟨1, s24_cutAt, [3,5,6,9,10], 0, s24_kwAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st3 (_ : Nat) : List Nat := []
theorem s24_I3 : LevelNF true s24_T 3 0 s24_st3 := by intro j hj; omega
noncomputable def s24_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s24_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[0]]
  | _ => []
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 0 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C4 : ∀ j, 0 ≤ j → j < 1 → s24_chk4 j = true := span_ok (by decide +kernel : span s24_chk4 1 0 = true)
theorem s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchF s24_B s24_I4 (by omega) (by decide +kernel)

def s53_T : Nat := 0xeee8eee8eee8eee8
def s53_R : List Nat := [0, 1, 2, 3]
def s53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_L : LowN false s53_R s53_T 5 := lower_down s24_L

def s54_T : Nat := 0xfee8fee8fee8fee8
def s54_R : List Nat := [0, 1, 2, 3]
def s54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_L : LowN false s54_R s54_T 7 := lower_down s25_L

def s56_T : Nat := 0xfee8eae8fee8eae8
def s56_R : List Nat := [0, 1, 2, 3, 4]
def s56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s56_B : baseOK s56_T s56_R s56_E = true := by decide +kernel
theorem s56_L : LowN false s56_R s56_T 8 := lower_down s27_L

def s50_T : Nat := 0xeae8eae8eae8eae8
def s50_R : List Nat := [0, 1, 2, 3]
def s50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_L : LowN false s50_R s50_T 5 := lower_down s21_L

def s34_T : Nat := 0xeac8eac8eac8eac8
def s34_R : List Nat := [0, 1, 2, 3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_L : LowN false s34_R s34_T 4 := lower_down s5_L

def s49_T : Nat := 0xe8a8e888e8a8e888
def s49_R : List Nat := [0, 1, 2, 3, 4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_L : LowN false s49_R s49_T 7 := lower_down s20_L

def s29_T : Nat := 0xfee8eae8eee88888
def s29_R : List Nat := [0, 1, 2, 3, 4, 5]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,17,25),(4,5,21),(5,5,37)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN false s29_R s29_T (0x3333333333333333,8,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s29_B s46_B s46_L (by decide +kernel)
theorem s29_S1 : SliceN false s29_R s29_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 4, 5, 3]) := mkSlice (w:=4) s29_B s52_B s52_L (by decide +kernel)
theorem s29_S2 : SliceN false s29_R s29_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s29_B s30_B s30_L (by decide +kernel)
theorem s29_S3 : SliceN false s29_R s29_T (0x3030303030303030,5,[0, 4, 5, 3]) := mkSlice (w:=4) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S4 : SliceN false s29_R s29_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S5 : SliceN false s29_R s29_T (0xffff0000ffff0000,8,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s29_B s52_B s52_L (by decide +kernel)
theorem s29_S6 : SliceN false s29_R s29_T (0xffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s29_B s53_B s53_L (by decide +kernel)
theorem s29_S7 : SliceN false s29_R s29_T (0x3300330033003300,5,[0, 4, 5, 2]) := mkSlice (w:=8) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S8 : SliceN false s29_R s29_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s29_B s54_B s54_L (by decide +kernel)
theorem s29_S9 : SliceN false s29_R s29_T (0x3000300030003000,4,[0, 4, 5]) := mkSlice (w:=12) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S10 : SliceN false s29_R s29_T (0xf0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S11 : SliceN false s29_R s29_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S12 : SliceN false s29_R s29_T (0xff00ff00ff00ff00,8,[0, 1, 4, 5, 2]) := mkSlice (w:=8) s29_B s56_B s56_L (by decide +kernel)
theorem s29_S13 : SliceN false s29_R s29_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s29_B s50_B s50_L (by decide +kernel)
theorem s29_S14 : SliceN false s29_R s29_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s29_B s56_B s56_L (by decide +kernel)
theorem s29_S15 : SliceN false s29_R s29_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S16 : SliceN false s29_R s29_T (0xf000f000f000f00,5,[0, 1, 4, 5]) := mkSlice (w:=8) s29_B s50_B s50_L (by decide +kernel)
theorem s29_S17 : SliceN false s29_R s29_T (0x5555000055550000,5,[1, 2, 3, 5]) := mkSlice (w:=16) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S18 : SliceN false s29_R s29_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S19 : SliceN false s29_R s29_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S20 : SliceN false s29_R s29_T (0x3333000033330000,5,[0, 2, 3, 5]) := mkSlice (w:=16) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S21 : SliceN false s29_R s29_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) s29_B s34_B s34_L (by decide +kernel)
theorem s29_S22 : SliceN false s29_R s29_T (0xf000f000f000f000,7,[0, 1, 4, 5]) := mkSlice (w:=12) s29_B s54_B s54_L (by decide +kernel)
theorem s29_S23 : SliceN false s29_R s29_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s29_B s49_B s49_L (by decide +kernel)
theorem s29_S24 : SliceN false s29_R s29_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S25 : SliceN false s29_R s29_T (0xffff0000ffff,7,[0, 1, 5, 2, 3]) := mkSlice (w:=0) s29_B s49_B s49_L (by decide +kernel)
theorem s29_S26 : SliceN false s29_R s29_T (0xff000000ff00,5,[0, 1, 5, 2]) := mkSlice (w:=8) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S27 : SliceN false s29_R s29_T (0xf000f0,4,[0, 1, 4]) := mkSlice (w:=4) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S28 : SliceN false s29_R s29_T (0xff0000,4,[0, 1, 2]) := mkSlice (w:=16) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S29 : SliceN false s29_R s29_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S30 : SliceN false s29_R s29_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S31 : SliceN false s29_R s29_T (0xf0000000f000,4,[0, 1, 5]) := mkSlice (w:=12) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S32 : SliceN false s29_R s29_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S33 : SliceN false s29_R s29_T (0xf0f000000000000,4,[0, 1, 3]) := mkSlice (w:=48) s29_B s39_B s39_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,8,[0,2,3,4,5])
  | 1 => (0xf0f0f0f0f0f0f0f0,8,[0,1,4,5,3])
  | 2 => (0x5555555555555555,7,[1,2,4,3,5])
  | 3 => (0x3030303030303030,5,[0,4,5,3])
  | 4 => (0x5000500050005000,4,[1,4,5])
  | 5 => (0xffff0000ffff0000,8,[0,1,2,3,5])
  | 6 => (0xffff0000,5,[0,1,2,3])
  | 7 => (0x3300330033003300,5,[0,4,5,2])
  | 8 => (0xffff000000000000,7,[0,1,2,3])
  | 9 => (0x3000300030003000,4,[0,4,5])
  | 10 => (0xf0f0000,4,[0,1,3])
  | 11 => (0x5500550000000000,4,[1,2,4])
  | 12 => (0xff00ff00ff00ff00,8,[0,1,4,5,2])
  | 13 => (0xffff00000000,5,[0,1,2,3])
  | 14 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 15 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 16 => (0xf000f000f000f00,5,[0,1,4,5])
  | 17 => (0x5555000055550000,5,[1,2,3,5])
  | 18 => (0x3333333300000000,5,[0,2,3,4])
  | 19 => (0x5555000000000000,4,[1,2,3])
  | 20 => (0x3333000033330000,5,[0,2,3,5])
  | 21 => (0x4444444444444444,4,[2,4,3,5])
  | 22 => (0xf000f000f000f000,7,[0,1,4,5])
  | 23 => (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5])
  | 24 => (0xf0000000f0,4,[0,1,5])
  | 25 => (0xffff0000ffff,7,[0,1,5,2,3])
  | 26 => (0xff000000ff00,5,[0,1,5,2])
  | 27 => (0xf000f0,4,[0,1,4])
  | 28 => (0xff0000,4,[0,1,2])
  | 29 => (0x3333000000000000,4,[0,2,3])
  | 30 => (0xf000f00,4,[0,1,4])
  | 31 => (0xf0000000f000,4,[0,1,5])
  | 32 => (0xff00000000,4,[0,1,2])
  | 33 => (0xf0f000000000000,4,[0,1,3])
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 34, SliceN false s29_R s29_T (s29_zAt i) := by
  intro i hi; interval_cases i
  · exact s29_S0
  · exact s29_S1
  · exact s29_S2
  · exact s29_S3
  · exact s29_S4
  · exact s29_S5
  · exact s29_S6
  · exact s29_S7
  · exact s29_S8
  · exact s29_S9
  · exact s29_S10
  · exact s29_S11
  · exact s29_S12
  · exact s29_S13
  · exact s29_S14
  · exact s29_S15
  · exact s29_S16
  · exact s29_S17
  · exact s29_S18
  · exact s29_S19
  · exact s29_S20
  · exact s29_S21
  · exact s29_S22
  · exact s29_S23
  · exact s29_S24
  · exact s29_S25
  · exact s29_S26
  · exact s29_S27
  · exact s29_S28
  · exact s29_S29
  · exact s29_S30
  · exact s29_S31
  · exact s29_S32
  · exact s29_S33
def s29_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[(1,0,2)])
  | 6 => (6,[])
  | 7 => (7,[])
  | 8 => (5,[(1,0,3)])
  | 9 => (8,[])
  | 10 => (9,[])
  | 11 => (10,[])
  | 12 => (11,[])
  | 13 => (5,[(1,2,3)])
  | 14 => (12,[])
  | 15 => (13,[])
  | 16 => (14,[(1,0,2)])
  | 17 => (8,[(1,0,2)])
  | 18 => (15,[])
  | 19 => (8,[(1,2,3)])
  | 20 => (16,[])
  | 21 => (17,[])
  | 22 => (18,[])
  | 23 => (19,[])
  | 24 => (0,[(0,0,1)])
  | 25 => (20,[])
  | 26 => (21,[])
  | 27 => (22,[])
  | 28 => (1,[(1,0,2)])
  | 29 => (1,[(1,0,3)])
  | 30 => (23,[(0,0,1)])
  | 31 => (24,[])
  | 32 => (1,[(1,2,3)])
  | 33 => (22,[(1,2,3)])
  | 34 => (0,[(0,1,3)])
  | 35 => (25,[(0,0,1)])
  | 36 => (22,[(1,0,2)])
  | 37 => (0,[(0,1,3),(1,5,0)])
  | 38 => (0,[(0,1,4)])
  | 39 => (22,[(1,0,3)])
  | 40 => (0,[(0,1,4),(1,5,0)])
  | 41 => (22,[(1,0,1)])
  | 42 => (25,[(1,0,1)])
  | 43 => (14,[(1,0,1)])
  | 44 => (5,[(1,0,1)])
  | 45 => (23,[(1,0,1)])
  | 46 => (26,[])
  | 47 => (1,[(1,0,1),(1,0,2)])
  | 48 => (5,[(1,0,1),(1,0,2)])
  | 49 => (27,[])
  | 50 => (1,[(1,0,1),(1,0,3)])
  | 51 => (14,[(1,0,1),(1,0,2)])
  | 52 => (22,[(1,0,1),(1,0,3)])
  | 53 => (8,[(1,0,1),(1,0,2)])
  | 54 => (8,[(1,0,1),(1,4,2)])
  | 55 => (0,[(0,0,2)])
  | 56 => (28,[])
  | 57 => (0,[(0,0,4)])
  | 58 => (12,[(1,0,1),(1,0,2)])
  | 59 => (1,[(1,0,1),(1,5,3)])
  | 60 => (22,[(1,0,1),(1,0,2)])
  | 61 => (22,[(1,0,1),(1,4,2)])
  | 62 => (8,[(1,0,1)])
  | 63 => (29,[])
  | _ => (0,[])
def s29_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (5,[(1,0,1),(1,0,3)])
  | 1 => (0,[(0,0,2),(0,2,3)])
  | 2 => (30,[])
  | 3 => (1,[(1,0,1),(1,1,3)])
  | 4 => (14,[(1,0,1),(1,1,2)])
  | 5 => (5,[(1,1,2)])
  | 6 => (14,[(1,1,2)])
  | 7 => (5,[(1,1,3)])
  | 8 => (1,[(1,0,1),(1,0,3),(1,1,3)])
  | 9 => (8,[(1,0,1),(1,0,3)])
  | 10 => (31,[])
  | 11 => (25,[(1,0,1),(0,5,3)])
  | 12 => (23,[(1,0,1),(0,5,2)])
  | 13 => (23,[(1,0,1),(0,5,3)])
  | 14 => (0,[(0,0,3)])
  | 15 => (23,[])
  | 16 => (32,[])
  | 17 => (22,[(1,0,1),(1,1,2)])
  | 18 => (22,[(1,0,1),(1,1,3)])
  | 19 => (22,[(1,0,1),(1,4,3)])
  | 20 => (25,[])
  | 21 => (8,[(1,0,1),(1,1,2)])
  | 22 => (8,[(1,0,1),(1,1,3)])
  | 23 => (0,[(0,2,4)])
  | 24 => (0,[(0,2,4),(1,5,0)])
  | 25 => (0,[(0,0,1),(0,5,4)])
  | 26 => (12,[(1,1,2)])
  | 27 => (0,[(0,2,3)])
  | 28 => (22,[(1,1,2)])
  | 29 => (5,[(1,0,1),(1,5,3)])
  | 30 => (12,[(1,1,2),(1,0,2)])
  | 31 => (1,[(1,1,3)])
  | 32 => (1,[(1,0,3),(1,1,3)])
  | 33 => (5,[(1,1,2),(1,5,3)])
  | 34 => (1,[(1,1,2),(1,5,3)])
  | 35 => (5,[(1,0,3),(1,1,3)])
  | 36 => (8,[(1,1,2)])
  | 37 => (22,[(1,1,3)])
  | 38 => (8,[(1,1,3)])
  | 39 => (0,[(0,2,3),(1,5,0)])
  | 40 => (1,[(1,0,2),(1,2,3)])
  | 41 => (5,[(1,0,2),(1,5,3)])
  | 42 => (1,[(1,0,2),(1,5,3)])
  | 43 => (33,[])
  | 44 => (8,[(1,1,3),(1,2,3)])
  | 45 => (1,[(1,0,3),(1,2,3)])
  | 46 => (1,[(1,1,3),(1,2,3)])
  | 47 => (22,[(1,1,3),(1,2,3)])
  | 48 => (0,[(0,1,3),(1,0,5),(0,6,2)])
  | 49 => (0,[(0,1,4),(1,0,5),(0,6,2)])
  | 50 => (0,[(0,3,2),(1,0,5),(0,6,1)])
  | 51 => (22,[(1,0,3),(1,0,2)])
  | 52 => (8,[(1,0,2),(1,0,3)])
  | 53 => (8,[(1,0,3)])
  | 54 => (22,[(1,0,2),(1,4,3)])
  | 55 => (8,[(1,0,2),(1,4,3)])
  | _ => (0,[])
def s29_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) :=
  match i / 64 with
  | 0 => s29_cAt_0 (i % 64)
  | 1 => s29_cAt_1 (i % 64)
  | _ => (0,[])
def s29_cutAt (i : Nat) : CutV := mkCutF false s29_zAt (s29_cAt i)
def s29_kwAt_0 : Nat → KwD
  | 0 => (25,44,24,41,9,60)
  | 1 => (41,52,44,37,33,60)
  | 2 => (25,52,28,21,17,60)
  | 3 => (41,28,56,25,9,60)
  | 4 => (26,44,24,38,9,60)
  | 5 => (22,56,20,26,17,60)
  | 6 => (3,40,20,41,1,60)
  | 7 => (21,40,17,38,5,26)
  | 8 => (60,5,56,3,28,37)
  | 9 => (21,42,17,38,5,26)
  | 10 => (60,5,56,3,44,21)
  | 11 => (26,44,24,41,9,60)
  | 12 => (37,28,52,21,5,60)
  | 13 => (22,44,20,38,5,60)
  | 14 => (38,28,36,22,5,60)
  | 15 => (60,5,44,3,28,37)
  | 16 => (26,52,24,22,17,60)
  | 17 => (21,42,20,41,1,22)
  | 18 => (25,42,24,41,9,26)
  | 19 => (41,6,40,3,9,38)
  | 20 => (41,6,42,3,9,38)
  | 21 => (22,42,18,38,6,26)
  | 22 => (38,5,33,3,6,37)
  | 23 => (26,17,9,3,18,25)
  | 24 => (60,18,56,3,49,26)
  | 25 => (60,6,44,3,13,38)
  | 26 => (22,5,17,3,6,21)
  | 27 => (41,50,42,3,33,26)
  | 28 => (41,6,44,3,9,38)
  | 29 => (60,14,28,38,44,26)
  | 30 => (3,28,18,25,1,26)
  | 31 => (41,18,56,3,33,26)
  | 32 => (3,52,6,37,1,38)
  | 33 => (41,14,42,3,9,38)
  | 34 => (3,28,18,21,1,22)
  | 35 => (3,52,6,21,1,22)
  | 36 => (60,9,28,41,44,25)
  | 37 => (60,5,28,37,44,21)
  | 38 => (60,6,28,3,13,22)
  | 39 => (21,44,52,3,5,60)
  | 40 => (22,44,52,38,6,60)
  | 41 => (60,18,56,22,52,26)
  | 42 => (60,6,52,26,28,38)
  | 43 => (21,44,52,37,5,60)
  | 44 => (21,56,28,3,17,60)
  | 45 => (22,56,28,26,18,60)
  | 46 => (22,56,36,25,17,60)
  | 47 => (60,5,56,37,44,21)
  | 48 => (60,5,52,3,44,21)
  | 49 => (60,9,52,41,44,25)
  | 50 => (60,6,52,3,28,38)
  | 51 => (25,6,42,3,9,22)
  | 52 => (60,42,56,22,36,26)
  | 53 => (60,33,56,37,52,41)
  | 54 => (60,42,56,38,44,26)
  | 55 => (37,18,33,22,42,3)
  | 56 => (41,18,42,3,33,22)
  | 57 => (41,6,42,3,9,22)
  | 58 => (26,52,28,22,18,60)
  | 59 => (60,18,28,38,52,26)
  | 60 => (60,9,44,21,28,41)
  | 61 => (60,13,44,21,28,41)
  | 62 => (22,17,20,25,18,21)
  | 63 => (22,9,20,3,6,25)
  | _ => (0,0,0,0,0,0)
def s29_kwAt_1 : Nat → KwD
  | 0 => (38,24,52,22,2,60)
  | 1 => (38,28,52,22,6,60)
  | 2 => (3,28,2,21,1,26)
  | 3 => (3,28,6,21,1,22)
  | 4 => (26,5,24,3,10,21)
  | 5 => (60,50,56,38,52,26)
  | 6 => (26,5,24,3,14,21)
  | 7 => (21,56,28,25,17,60)
  | 8 => (3,52,18,21,1,22)
  | 9 => (21,42,20,25,17,22)
  | 10 => (41,52,56,21,1,60)
  | 11 => (41,52,56,21,33,60)
  | 12 => (21,6,28,3,5,22)
  | 13 => (21,42,20,41,5,26)
  | _ => (0,0,0,0,0,0)
def s29_kwAt (i : Nat) : KwD :=
  match i / 64 with
  | 0 => s29_kwAt_0 (i % 64)
  | 1 => s29_kwAt_1 (i % 64)
  | _ => (0,0,0,0,0,0)
def s29_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | _ => []
def s29_t : FTabs := ⟨120, s29_cutAt, [3,21,22,25,26,37,38,41,60], 78, s29_kwAt, 2, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP false s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 78 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s29_st4 (_ : Nat) : List Nat := []
theorem s29_I4 : LevelNF false s29_T 4 0 s29_st4 := by intro j hj; omega
noncomputable def s29_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw94,sw95,sw5,sw33]
  | 1 => [sw0,sw26,sw70,sw71,sw48,sw93]
  | 2 => [sw0,sw1,sw70,sw93,sw96]
  | _ => []
noncomputable def s29_h5 : Nat → List (List Nat)
  | 0 => [[4],[],[],[],[],[],[],[],[],[61],[],[],[],[],[]]
  | 1 => [[],[],[],[],[4],[],[],[],[4],[12],[12],[],[2048],[],[]]
  | 2 => [[2048],[],[],[],[11],[],[49],[],[11],[]]
  | _ => []
noncomputable def s29_chk5 (j : Nat) : Bool := stOKF false s29_T s29_t 4 0 s29_st4 (s29_st5 j) (s29_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C5 : ∀ j, 0 ≤ j → j < 3 → s29_chk5 j = true := span_ok (by decide +kernel : span s29_chk5 3 0 = true)
theorem s29_I5 : LevelNF false s29_T 5 3 s29_st5 := levelStepF s29_B s29_W s29_I4 s29_C5
noncomputable def s29_st6_0 : Nat → List Nat
  | 0 => [sw9,sw29,sw26,sw97,sw3,sw5]
  | 1 => [sw9,sw0,sw29,sw43,sw70,sw3,sw33]
  | 2 => [sw0,sw1,sw2,sw98,sw99,sw5]
  | 3 => [sw0,sw1,sw71,sw2,sw100,sw5]
  | 4 => [sw0,sw1,sw71,sw2,sw49,sw101,sw5]
  | 5 => [sw0,sw1,sw71,sw2,sw48,sw102,sw5]
  | 6 => [sw0,sw1,sw26,sw2,sw97,sw103,sw5]
  | 7 => [sw1,sw29,sw26,sw97,sw37,sw3,sw5]
  | 8 => [sw0,sw1,sw26,sw2,sw104,sw3,sw5]
  | 9 => [sw0,sw1,sw26,sw105,sw97,sw3,sw5]
  | 10 => [sw0,sw1,sw26,sw2,sw106,sw3,sw5]
  | 11 => [sw0,sw1,sw26,sw2,sw97,sw107,sw5]
  | 12 => [sw0,sw1,sw26,sw108,sw97,sw3,sw5]
  | 13 => [sw0,sw1,sw26,sw2,sw97,sw109,sw5]
  | 14 => [sw0,sw1,sw26,sw110,sw103,sw5,sw33]
  | 15 => [sw0,sw1,sw111,sw2,sw103,sw5,sw33]
  | 16 => [sw0,sw1,sw26,sw2,sw97,sw3,sw112]
  | 17 => [sw0,sw1,sw26,sw2,sw97,sw113,sw5]
  | 18 => [sw0,sw1,sw26,sw39,sw103,sw5,sw33]
  | 19 => [sw1,sw26,sw2,sw114,sw103,sw5,sw33]
  | 20 => [sw0,sw1,sw26,sw95,sw115,sw5,sw33]
  | 21 => [sw0,sw1,sw94,sw2,sw103,sw5,sw33]
  | 22 => [sw1,sw26,sw71,sw2,sw37,sw3,sw116]
  | 23 => [sw1,sw26,sw2,sw37,sw3,sw116]
  | 24 => [sw1,sw26,sw2,sw3,sw32,sw117]
  | 25 => [sw1,sw29,sw43,sw35,sw3,sw33]
  | 26 => [sw0,sw1,sw29,sw118,sw5,sw33]
  | 27 => [sw0,sw1,sw29,sw113,sw5,sw33]
  | 28 => [sw0,sw1,sw29,sw119,sw3,sw33]
  | 29 => [sw0,sw1,sw105,sw120,sw3,sw33]
  | 30 => [sw0,sw1,sw26,sw105,sw106,sw3,sw5]
  | 31 => [sw0,sw1,sw30,sw39,sw5,sw33]
  | 32 => [sw0,sw1,sw30,sw121,sw5,sw33]
  | 33 => [sw1,sw111,sw37,sw3,sw5,sw33]
  | 34 => [sw0,sw1,sw111,sw71,sw49,sw5]
  | 35 => [sw0,sw1,sw111,sw2,sw32,sw5,sw33]
  | 36 => [sw1,sw111,sw2,sw32,sw5,sw33]
  | 37 => [sw0,sw111,sw2,sw122,sw5,sw33]
  | 38 => [sw0,sw1,sw26,sw71,sw49,sw123]
  | 39 => [sw26,sw2,sw3,sw124,sw125,sw33]
  | 40 => [sw0,sw1,sw26,sw70,sw71,sw48,sw49]
  | 41 => [sw0,sw26,sw70,sw71,sw3,sw93,sw5]
  | 42 => [sw0,sw26,sw71,sw2,sw48,sw93,sw5]
  | 43 => [sw0,sw1,sw126,sw127,sw3,sw5]
  | 44 => [sw0,sw1,sw2,sw128,sw3,sw129]
  | 45 => [sw0,sw1,sw63,sw126,sw48,sw33]
  | 46 => [sw0,sw1,sw71,sw3,sw130]
  | 47 => [sw0,sw1,sw131,sw2,sw32,sw5,sw33]
  | 48 => [sw0,sw1,sw71,sw3,sw123,sw132]
  | 49 => [sw0,sw1,sw133,sw2,sw48,sw3,sw33]
  | 50 => [sw0,sw1,sw71,sw134,sw123]
  | 51 => [sw1,sw135,sw2,sw32,sw5,sw33]
  | 52 => [sw0,sw1,sw71,sw37,sw49,sw123]
  | 53 => [sw1,sw2,sw37,sw3,sw32,sw136]
  | 54 => [sw0,sw1,sw2,sw54,sw3,sw32,sw136]
  | 55 => [sw0,sw1,sw71,sw54,sw49,sw123]
  | 56 => [sw0,sw1,sw71,sw93,sw123,sw5]
  | 57 => [sw0,sw1,sw71,sw93,sw123]
  | 58 => [sw0,sw1,sw71,sw49,sw123,sw124]
  | 59 => [sw0,sw1,sw71,sw49,sw123,sw125]
  | 60 => [sw0,sw1,sw71,sw49,sw123,sw137]
  | 61 => [sw0,sw1,sw71,sw99,sw123]
  | 62 => [sw0,sw1,sw126,sw49,sw123]
  | 63 => [sw0,sw1,sw70,sw49,sw96]
  | _ => []
noncomputable def s29_st6_1 : Nat → List Nat
  | 0 => [sw0,sw1,sw70,sw71,sw48,sw93]
  | 1 => [sw0,sw1,sw2,sw93,sw96,sw5]
  | _ => []
noncomputable def s29_st6 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s29_st6_0 (i % 64)
  | 1 => s29_st6_1 (i % 64)
  | _ => []
noncomputable def s29_h6_0 : Nat → List (List Nat)
  | 0 => [[3],[],[3],[3],[3],[],[],[4],[],[],[4],[],[],[],[]]
  | 1 => [[],[],[],[2006],[],[],[],[],[2007],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[12],[],[],[],[],[],[],[],[],[9,12],[12],[23],[],[],[]]
  | 3 => [[12],[],[],[],[],[],[],[],[],[],[],[],[12],[23],[]]
  | 4 => [[],[],[],[],[],[],[],[],[],[],[],[],[4],[2001],[23],[],[4],[2017],[12],[],[]]
  | 5 => [[],[],[],[],[],[],[],[],[],[],[],[],[2001],[4],[23],[4],[],[2017],[12],[],[]]
  | 6 => [[4],[],[],[],[],[],[],[],[],[],[],[11],[],[],[31],[],[],[],[],[],[]]
  | 7 => [[],[],[],[3],[],[],[],[],[],[52],[],[11],[3],[],[],[],[],[],[],[],[]]
  | 8 => [[2001],[],[],[],[],[],[],[],[],[],[],[2028],[],[],[54],[],[],[],[],[],[]]
  | 9 => [[23],[],[],[],[],[],[],[],[],[],[],[3],[],[],[2001],[],[],[],[],[],[]]
  | 10 => [[23],[],[],[],[],[],[],[],[],[],[],[11],[],[],[2032],[],[],[],[],[],[]]
  | 11 => [[23],[],[],[],[],[],[],[],[],[],[],[11],[],[],[31],[],[],[],[],[],[]]
  | 12 => [[12],[],[],[],[],[],[],[],[],[],[],[3],[11],[],[],[],[],[],[],[],[]]
  | 13 => [[12],[],[],[],[],[],[],[],[],[],[],[18],[18],[],[],[],[],[],[],[],[]]
  | 14 => [[4],[],[],[],[],[],[],[],[],[],[],[],[7],[46],[],[],[],[],[],[],[]]
  | 15 => [[4],[],[],[58],[],[],[],[],[],[],[],[],[11],[31],[],[],[],[],[],[],[]]
  | 16 => [[23],[],[],[53],[],[],[],[],[],[],[],[11],[54],[],[],[],[],[],[],[],[]]
  | 17 => [[2001],[],[],[],[],[],[],[],[],[],[],[2028],[49],[],[],[],[],[],[],[],[]]
  | 18 => [[2003],[],[],[],[],[],[],[],[],[],[],[],[2034],[2031],[],[],[],[],[],[],[]]
  | 19 => [[],[],[25],[],[],[],[],[11],[],[31],[],[],[60],[],[],[],[],[],[],[],[]]
  | 20 => [[4],[],[60],[],[],[],[],[],[],[],[],[61],[10000],[31],[],[],[],[],[],[],[]]
  | 21 => [[4],[],[],[60],[],[],[],[],[],[],[],[4],[11],[31],[],[10000],[],[],[],[],[]]
  | 22 => [[],[2039],[],[63],[],[],[],[11],[6],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 23 => [[],[],[2016],[],[],[2024,4,11],[6],[4],[53],[],[4],[53],[],[],[53]]
  | 24 => [[],[],[12],[2046],[],[31],[2020,31],[15],[12],[12],[],[12],[73],[12],[]]
  | 25 => [[],[],[2007],[],[],[],[],[77],[],[],[],[75],[],[],[]]
  | 26 => [[],[],[],[],[],[],[],[],[],[76],[],[],[],[],[]]
  | 27 => [[26],[],[],[],[],[],[],[],[],[76],[],[],[],[],[2020]]
  | 28 => [[26],[],[],[],[],[],[],[],[],[],[77],[],[],[75],[]]
  | 29 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 30 => [[23],[],[],[],[],[],[],[],[],[],[],[11],[],[],[2032],[],[],[],[],[],[]]
  | 31 => [[],[],[],[],[],[],[],[],[],[76],[],[],[],[],[]]
  | 32 => [[],[],[],[],[],[],[],[],[],[76],[],[],[],[],[12]]
  | 33 => [[],[2011],[12],[],[12],[],[12],[],[2038],[2043],[],[50],[2055],[12],[12]]
  | 34 => [[4],[],[2043],[],[],[],[2040],[12],[],[80],[12],[15],[],[],[]]
  | 35 => [[4],[4],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 36 => [[21],[],[2003],[],[],[],[31],[2020],[],[],[],[2056],[],[],[12]]
  | 37 => [[],[81],[],[],[],[],[],[2015],[],[2020],[],[2027],[],[],[]]
  | 38 => [[4],[],[2001],[],[2053],[],[2040],[12],[2053],[11,2001],[11,12],[15,2017],[],[],[]]
  | 39 => [[],[],[3],[4],[],[],[],[],[2053],[2003],[],[2053],[4],[],[]]
  | 40 => [[],[],[],[],[],[],[],[],[],[],[10064],[11],[6],[15],[6],[12],[12],[],[2060],[],[]]
  | 41 => [[],[],[],[],[4],[],[],[],[],[4],[],[12],[12],[],[],[],[],[],[],[10064],[]]
  | 42 => [[],[],[],[],[4],[],[],[],[],[4],[],[],[2048],[],[86],[82],[],[10064],[],[],[]]
  | 43 => [[],[],[],[],[],[],[],[],[],[],[],[],[31],[],[49]]
  | 44 => [[],[],[54],[],[],[],[],[31],[],[9],[31],[6],[31],[6],[6]]
  | 45 => [[12],[12],[],[],[],[],[2036],[49],[12],[2036],[25],[6],[],[],[]]
  | 46 => [[4],[4],[4],[4],[11,49],[4],[2032,2064],[4,11],[11,19],[4,19]]
  | 47 => [[],[],[],[],[],[],[],[],[],[],[],[4],[],[],[],[],[],[],[],[],[]]
  | 48 => [[],[],[],[4],[4],[],[4],[2053],[2053],[],[49],[31],[4],[4,49],[]]
  | 49 => [[],[],[],[2071],[],[],[],[],[],[],[],[],[66],[],[9],[],[],[],[],[],[11]]
  | 50 => [[10,12],[12],[12],[12],[10,49],[10,12],[10,15],[12],[15],[12]]
  | 51 => [[],[],[2003],[21],[12],[],[31],[2020],[],[],[],[],[],[],[12]]
  | 52 => [[2001],[4],[],[],[],[2001],[10,2001],[12],[],[],[11],[2001],[11],[15,2000],[]]
  | 53 => [[],[2020],[12],[],[],[],[12],[],[12],[49],[15],[12],[49],[12],[12]]
  | 54 => [[2020],[],[2020],[],[],[],[],[],[],[],[],[],[],[],[],[],[2073],[],[6],[],[]]
  | 55 => [[2040],[2001],[4,2001],[],[],[10],[],[101],[],[],[],[2001],[11],[15,2001],[]]
  | 56 => [[12],[],[],[],[12],[],[],[],[10,11],[],[11],[11],[],[12],[]]
  | 57 => [[10,12],[11,12],[12],[12],[10,101],[],[10,2001],[11,12],[11,2001],[12]]
  | 58 => [[2053],[],[],[4],[],[],[12],[2053],[10,2017],[],[2074],[11,2000],[12],[11,31],[]]
  | 59 => [[2053],[],[],[2053],[4,2017],[],[2001],[10],[],[],[2001],[11,2001],[],[11,12],[]]
  | 60 => [[],[2001],[],[2074],[4,2000],[2001],[2001],[2001],[10,2001],[11],[11],[],[11],[11],[]]
  | 61 => [[12],[11,12],[12],[12],[11,49],[12],[15],[11,12],[11,15],[12]]
  | 62 => [[12],[11],[11],[12],[11],[11,12],[15],[11],[11],[11]]
  | 63 => [[2001,2060],[11],[6],[49],[11],[6,10128],[49],[6],[11],[6]]
  | _ => []
noncomputable def s29_h6_1 : Nat → List (List Nat)
  | 0 => [[10064],[],[],[],[4],[11],[],[],[],[11,12],[11,12],[11],[6,31,10128],[6],[31]]
  | 1 => [[2048],[],[],[],[],[],[],[49],[],[],[],[11,10128],[],[],[]]
  | _ => []
noncomputable def s29_h6 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s29_h6_0 (i % 64)
  | 1 => s29_h6_1 (i % 64)
  | _ => []
noncomputable def s29_chk6 (j : Nat) : Bool := stOKF false s29_T s29_t 5 3 s29_st5 (s29_st6 j) (s29_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C6_0 : ∀ j, 0 ≤ j → j < 32 → s29_chk6 j = true := span_ok (by decide +kernel : span s29_chk6 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C6_1 : ∀ j, 32 ≤ j → j < 64 → s29_chk6 j = true := span_ok (by decide +kernel : span s29_chk6 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C6_2 : ∀ j, 64 ≤ j → j < 66 → s29_chk6 j = true := span_ok (by decide +kernel : span s29_chk6 2 64 = true)
private theorem s29_C6 : ∀ j, 0 ≤ j → j < 66 → s29_chk6 j = true := (range_split s29_C6_0 (range_split s29_C6_1 s29_C6_2))
theorem s29_I6 : LevelNF false s29_T 6 66 s29_st6 := levelStepF s29_B s29_W s29_I5 s29_C6
noncomputable def s29_st7_0 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw97,sw3,sw138]
  | 1 => [sw0,sw1,sw2,sw3,sw139,sw33]
  | 2 => [sw0,sw1,sw2,sw3,sw140,sw138]
  | 3 => [sw0,sw1,sw2,sw141,sw3,sw5]
  | 4 => [sw0,sw1,sw126,sw142,sw5,sw33]
  | 5 => [sw0,sw1,sw2,sw3,sw143,sw5]
  | 6 => [sw9,sw29,sw26,sw144,sw3,sw5,sw33]
  | 7 => [sw9,sw26,sw2,sw97,sw3,sw5,sw33]
  | 8 => [sw9,sw26,sw2,sw97,sw3,sw5]
  | 9 => [sw9,sw0,sw29,sw43,sw2,sw3,sw5,sw33]
  | 10 => [sw9,sw0,sw29,sw26,sw70,sw3,sw5,sw33]
  | 11 => [sw9,sw0,sw29,sw26,sw71,sw3,sw5,sw33]
  | 12 => [sw0,sw26,sw2,sw145,sw3,sw5,sw33]
  | 13 => [sw9,sw26,sw2,sw35,sw3,sw5,sw33]
  | 14 => [sw0,sw26,sw2,sw98,sw3,sw5,sw33]
  | 15 => [sw9,sw26,sw2,sw37,sw3,sw5,sw33]
  | 16 => [sw0,sw1,sw2,sw97,sw141,sw3,sw5]
  | 17 => [sw0,sw1,sw2,sw146,sw3,sw5,sw33]
  | 18 => [sw0,sw1,sw2,sw147,sw3,sw5,sw33]
  | 19 => [sw0,sw1,sw2,sw98,sw3,sw5,sw136]
  | 20 => [sw9,sw0,sw1,sw71,sw2,sw99,sw5]
  | 21 => [sw0,sw1,sw2,sw148,sw3,sw5,sw33]
  | 22 => [sw0,sw1,sw126,sw148,sw3,sw5,sw33]
  | 23 => [sw0,sw1,sw2,sw3,sw149,sw33]
  | 24 => [sw0,sw1,sw2,sw3,sw150,sw5]
  | 25 => [sw0,sw1,sw71,sw145,sw3,sw5,sw33]
  | 26 => [sw0,sw1,sw70,sw2,sw3,sw101,sw33]
  | 27 => [sw0,sw1,sw71,sw2,sw3,sw101,sw5,sw33]
  | 28 => [sw0,sw1,sw2,sw98,sw49,sw3,sw5]
  | 29 => [sw9,sw0,sw1,sw71,sw2,sw48,sw49,sw5]
  | 30 => [sw0,sw1,sw71,sw2,sw3,sw102,sw5]
  | 31 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw151]
  | 32 => [sw1,sw26,sw2,sw35,sw3,sw5,sw33]
  | 33 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw152]
  | 34 => [sw0,sw1,sw26,sw2,sw37,sw3,sw5,sw33]
  | 35 => [sw1,sw26,sw2,sw37,sw3,sw5,sw33]
  | 36 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw153]
  | 37 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw154]
  | 38 => [sw0,sw1,sw26,sw2,sw155,sw3,sw5,sw33]
  | 39 => [sw0,sw1,sw29,sw26,sw97,sw3,sw5,sw33]
  | 40 => [sw0,sw1,sw29,sw26,sw97,sw3,sw5]
  | 41 => [sw0,sw1,sw29,sw156,sw3,sw5,sw33]
  | 42 => [sw0,sw1,sw29,sw97,sw3,sw5]
  | 43 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw117]
  | 44 => [sw0,sw1,sw29,sw26,sw2,sw103,sw5,sw33]
  | 45 => [sw0,sw1,sw26,sw105,sw144,sw3,sw5,sw33]
  | 46 => [sw0,sw1,sw26,sw2,sw157,sw3,sw5,sw33]
  | 47 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw158]
  | 48 => [sw0,sw1,sw26,sw2,sw144,sw107,sw5,sw33]
  | 49 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw159]
  | 50 => [sw0,sw1,sw30,sw26,sw2,sw103,sw5,sw33]
  | 51 => [sw0,sw1,sw26,sw108,sw144,sw3,sw5,sw33]
  | 52 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw160]
  | 53 => [sw0,sw1,sw26,sw2,sw161,sw3,sw5,sw33]
  | 54 => [sw0,sw1,sw26,sw2,sw144,sw109,sw5,sw33]
  | 55 => [sw0,sw1,sw26,sw110,sw3,sw5,sw151,sw33]
  | 56 => [sw0,sw1,sw2,sw52,sw3,sw5,sw33]
  | 57 => [sw0,sw1,sw2,sw55,sw3,sw5,sw33]
  | 58 => [sw0,sw1,sw26,sw162,sw2,sw103,sw5,sw33]
  | 59 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw136]
  | 60 => [sw0,sw1,sw26,sw2,sw97,sw37,sw3,sw5]
  | 61 => [sw1,sw26,sw2,sw97,sw37,sw3,sw5]
  | 62 => [sw0,sw1,sw26,sw2,sw97,sw127,sw3,sw5]
  | 63 => [sw0,sw1,sw163,sw26,sw2,sw97,sw3,sw5]
  | _ => []
noncomputable def s29_st7_1 : Nat → List Nat
  | 0 => [sw0,sw1,sw26,sw2,sw97,sw55,sw3,sw5]
  | 1 => [sw0,sw1,sw2,sw97,sw55,sw3,sw5]
  | 2 => [sw0,sw1,sw26,sw95,sw2,sw103,sw5,sw33]
  | 3 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw129]
  | 4 => [sw0,sw1,sw111,sw2,sw3,sw5,sw151,sw33]
  | 5 => [sw0,sw1,sw26,sw2,sw164,sw3,sw5,sw33]
  | 6 => [sw0,sw1,sw26,sw71,sw2,sw3,sw116]
  | 7 => [sw83,sw0,sw1,sw29,sw2,sw48,sw5,sw33]
  | 8 => [sw0,sw1,sw26,sw2,sw165,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw26,sw2,sw166,sw3,sw5,sw33]
  | 10 => [sw83,sw1,sw26,sw2,sw3,sw32,sw5,sw33]
  | 11 => [sw83,sw1,sw26,sw2,sw48,sw32,sw5,sw33]
  | 12 => [sw83,sw1,sw26,sw2,sw32,sw5,sw33]
  | 13 => [sw0,sw26,sw2,sw51,sw3,sw5,sw33]
  | 14 => [sw0,sw26,sw2,sw54,sw3,sw5,sw33]
  | 15 => [sw0,sw1,sw29,sw167,sw3,sw5,sw33]
  | 16 => [sw168,sw1,sw26,sw2,sw48,sw5,sw33]
  | 17 => [sw0,sw1,sw63,sw2,sw48,sw5,sw33]
  | 18 => [sw0,sw1,sw26,sw2,sw37,sw3,sw5,sw154]
  | 19 => [sw1,sw26,sw2,sw37,sw3,sw5,sw154]
  | 20 => [sw0,sw1,sw26,sw71,sw2,sw134,sw3,sw5]
  | 21 => [sw0,sw1,sw26,sw71,sw169,sw5,sw33]
  | 22 => [sw0,sw1,sw29,sw26,sw170,sw5,sw33]
  | 23 => [sw0,sw1,sw29,sw26,sw120,sw3,sw33]
  | 24 => [sw0,sw1,sw29,sw26,sw171,sw3,sw5]
  | 25 => [sw0,sw1,sw29,sw170,sw5,sw33]
  | 26 => [sw0,sw1,sw29,sw120,sw3,sw5,sw33]
  | 27 => [sw0,sw1,sw29,sw120,sw3,sw33]
  | 28 => [sw0,sw1,sw29,sw171,sw3,sw5]
  | 29 => [sw0,sw1,sw29,sw30,sw162,sw5,sw33]
  | 30 => [sw0,sw1,sw29,sw30,sw71,sw3,sw5,sw33]
  | 31 => [sw0,sw1,sw29,sw30,sw2,sw49,sw5,sw33]
  | 32 => [sw0,sw1,sw29,sw43,sw70,sw3,sw33]
  | 33 => [sw1,sw29,sw26,sw35,sw3,sw5,sw33]
  | 34 => [sw0,sw29,sw26,sw51,sw3,sw5,sw33]
  | 35 => [sw0,sw1,sw29,sw52,sw3,sw5,sw33]
  | 36 => [sw0,sw1,sw29,sw26,sw37,sw3,sw5,sw33]
  | 37 => [sw1,sw29,sw26,sw37,sw3,sw5,sw33]
  | 38 => [sw0,sw29,sw26,sw54,sw3,sw5,sw33]
  | 39 => [sw0,sw1,sw29,sw55,sw3,sw5,sw33]
  | 40 => [sw0,sw29,sw26,sw2,sw3,sw93,sw5,sw33]
  | 41 => [sw0,sw1,sw2,sw172,sw3,sw5,sw33]
  | 42 => [sw0,sw1,sw105,sw24,sw3,sw5,sw33]
  | 43 => [sw0,sw1,sw108,sw24,sw3,sw5,sw33]
  | 44 => [sw0,sw1,sw2,sw171,sw3,sw5,sw160]
  | 45 => [sw0,sw1,sw26,sw105,sw157,sw3,sw5,sw33]
  | 46 => [sw0,sw1,sw105,sw52,sw3,sw5,sw33]
  | 47 => [sw0,sw1,sw2,sw171,sw55,sw3,sw5]
  | 48 => [sw0,sw1,sw30,sw26,sw110,sw5,sw33]
  | 49 => [sw0,sw1,sw30,sw26,sw2,sw173,sw33]
  | 50 => [sw0,sw1,sw30,sw26,sw2,sw174,sw5]
  | 51 => [sw0,sw1,sw30,sw110,sw5,sw33]
  | 52 => [sw0,sw1,sw30,sw2,sw173,sw33]
  | 53 => [sw0,sw1,sw30,sw2,sw174,sw5]
  | 54 => [sw0,sw1,sw30,sw26,sw2,sw32,sw5,sw33]
  | 55 => [sw1,sw30,sw26,sw2,sw32,sw5,sw33]
  | 56 => [sw0,sw30,sw26,sw2,sw122,sw5,sw33]
  | 57 => [sw0,sw1,sw30,sw2,sw175,sw5,sw33]
  | 58 => [sw0,sw30,sw26,sw2,sw93,sw5,sw33]
  | 59 => [sw0,sw1,sw30,sw2,sw176,sw5,sw33]
  | 60 => [sw0,sw1,sw30,sw2,sw32,sw5,sw33]
  | 61 => [sw0,sw1,sw30,sw2,sw122,sw5,sw33]
  | 62 => [sw0,sw1,sw30,sw2,sw92,sw5,sw33]
  | 63 => [sw0,sw1,sw30,sw2,sw93,sw5,sw33]
  | _ => []
noncomputable def s29_st7_2 : Nat → List Nat
  | 0 => [sw0,sw1,sw26,sw108,sw161,sw3,sw5,sw33]
  | 1 => [sw0,sw1,sw108,sw55,sw3,sw5,sw33]
  | 2 => [sw1,sw26,sw2,sw114,sw3,sw5,sw33]
  | 3 => [sw0,sw26,sw2,sw177,sw3,sw5,sw33]
  | 4 => [sw0,sw1,sw2,sw178,sw3,sw5,sw33]
  | 5 => [sw1,sw26,sw2,sw179,sw3,sw5,sw33]
  | 6 => [sw0,sw26,sw2,sw180,sw3,sw5,sw33]
  | 7 => [sw0,sw1,sw2,sw181,sw3,sw5,sw33]
  | 8 => [sw0,sw1,sw111,sw71,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw111,sw2,sw48,sw5,sw33]
  | 10 => [sw0,sw1,sw111,sw2,sw49,sw5,sw33]
  | 11 => [sw1,sw26,sw2,sw3,sw32,sw33,sw136]
  | 12 => [sw0,sw1,sw26,sw71,sw49,sw21,sw5]
  | 13 => [sw0,sw1,sw26,sw71,sw3,sw123,sw33]
  | 14 => [sw0,sw1,sw26,sw2,sw37,sw3,sw5,sw136]
  | 15 => [sw1,sw26,sw2,sw37,sw3,sw5,sw136]
  | 16 => [sw0,sw26,sw2,sw54,sw3,sw5,sw136]
  | 17 => [sw0,sw1,sw2,sw55,sw3,sw5,sw136]
  | 18 => [sw0,sw1,sw26,sw71,sw2,sw99,sw5]
  | 19 => [sw0,sw1,sw26,sw126,sw49,sw3,sw5]
  | 20 => [sw1,sw26,sw2,sw182,sw3,sw5,sw33]
  | 21 => [sw0,sw26,sw2,sw183,sw3,sw5,sw33]
  | 22 => [sw0,sw1,sw2,sw184,sw3,sw5,sw33]
  | 23 => [sw1,sw26,sw126,sw182,sw3,sw5,sw33]
  | 24 => [sw0,sw26,sw126,sw183,sw3,sw5,sw33]
  | 25 => [sw0,sw1,sw126,sw184,sw3,sw5,sw33]
  | 26 => [sw26,sw2,sw35,sw51,sw3,sw5,sw33]
  | 27 => [sw185,sw26,sw2,sw35,sw3,sw5,sw33]
  | 28 => [sw0,sw1,sw26,sw2,sw118,sw5,sw33]
  | 29 => [sw0,sw1,sw2,sw118,sw52,sw5,sw33]
  | 30 => [sw0,sw1,sw2,sw118,sw5,sw33]
  | 31 => [sw0,sw1,sw26,sw70,sw71,sw48,sw3,sw33]
  | 32 => [sw0,sw1,sw26,sw70,sw71,sw49,sw3,sw5]
  | 33 => [sw0,sw26,sw70,sw2,sw3,sw93,sw5,sw33]
  | 34 => [sw26,sw2,sw37,sw54,sw3,sw5,sw33]
  | 35 => [sw186,sw26,sw2,sw37,sw3,sw5,sw33]
  | 36 => [sw1,sw187,sw26,sw2,sw37,sw3,sw5,sw33]
  | 37 => [sw1,sw26,sw71,sw2,sw3,sw32,sw5,sw33]
  | 38 => [sw0,sw1,sw26,sw2,sw113,sw5,sw33]
  | 39 => [sw0,sw1,sw26,sw39,sw3,sw5,sw33]
  | 40 => [sw0,sw1,sw39,sw48,sw3,sw5,sw33]
  | 41 => [sw0,sw1,sw2,sw113,sw55,sw5,sw33]
  | 42 => [sw0,sw1,sw2,sw113,sw5,sw33]
  | 43 => [sw0,sw1,sw39,sw3,sw175,sw5,sw33]
  | 44 => [sw0,sw1,sw26,sw71,sw2,sw48,sw49,sw5]
  | 45 => [sw0,sw1,sw26,sw71,sw2,sw3,sw93,sw5]
  | 46 => [sw0,sw26,sw71,sw2,sw3,sw93,sw5]
  | 47 => [sw0,sw1,sw26,sw121,sw3,sw5,sw33]
  | 48 => [sw0,sw1,sw73,sw2,sw103,sw5,sw33]
  | 49 => [sw0,sw59,sw60,sw19,sw3,sw5,sw33]
  | 50 => [sw0,sw1,sw188,sw2,sw3,sw5,sw154]
  | 51 => [sw0,sw188,sw73,sw2,sw3,sw5,sw154]
  | 52 => [sw0,sw1,sw73,sw2,sw3,sw5,sw189]
  | 53 => [sw0,sw73,sw2,sw3,sw122,sw5,sw33]
  | 54 => [sw0,sw1,sw2,sw190,sw3,sw5,sw33]
  | 55 => [sw0,sw1,sw191,sw2,sw3,sw5,sw33]
  | 56 => [sw0,sw1,sw73,sw2,sw99,sw5,sw33]
  | 57 => [sw0,sw1,sw192,sw2,sw3,sw5,sw193]
  | 58 => [sw0,sw1,sw2,sw194,sw3,sw5]
  | 59 => [sw0,sw1,sw195,sw2,sw3,sw5,sw193]
  | 60 => [sw0,sw1,sw2,sw196,sw5,sw197]
  | 61 => [sw0,sw1,sw17,sw2,sw3,sw5,sw193]
  | 62 => [sw0,sw1,sw2,sw3,sw198,sw5]
  | 63 => [sw0,sw199,sw200,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_st7_3 : Nat → List Nat
  | 0 => [sw0,sw201,sw200,sw2,sw3,sw5,sw33]
  | 1 => [sw0,sw1,sw202,sw2,sw3,sw5,sw33]
  | 2 => [sw0,sw1,sw192,sw2,sw3,sw151,sw33]
  | 3 => [sw11,sw1,sw203,sw144,sw3,sw5,sw33]
  | 4 => [sw0,sw1,sw204,sw144,sw3,sw5,sw33]
  | 5 => [sw11,sw1,sw205,sw144,sw3,sw5,sw33]
  | 6 => [sw0,sw1,sw2,sw97,sw194,sw3,sw5]
  | 7 => [sw0,sw1,sw2,sw206,sw3,sw5,sw33]
  | 8 => [sw0,sw1,sw2,sw3,sw207,sw5]
  | 9 => [sw0,sw1,sw2,sw208,sw3,sw151,sw33]
  | 10 => [sw0,sw1,sw209,sw97,sw3,sw5]
  | 11 => [sw0,sw1,sw2,sw97,sw103,sw5]
  | 12 => [sw0,sw1,sw63,sw2,sw103,sw5,sw33]
  | 13 => [sw0,sw1,sw2,sw97,sw3,sw116]
  | 14 => [sw0,sw1,sw2,sw3,sw210,sw151,sw33]
  | 15 => [sw0,sw1,sw2,sw127,sw3,sw5,sw152]
  | 16 => [sw0,sw1,sw195,sw2,sw103,sw3,sw5,sw33]
  | 17 => [sw0,sw1,sw195,sw2,sw103,sw5,sw33]
  | 18 => [sw1,sw211,sw203,sw144,sw3,sw5,sw33]
  | 19 => [sw0,sw1,sw2,sw212,sw3,sw5]
  | 20 => [sw0,sw1,sw2,sw213,sw3,sw5,sw33]
  | 21 => [sw0,sw1,sw2,sw97,sw213,sw3,sw5]
  | 22 => [sw0,sw1,sw2,sw213,sw3,sw5]
  | 23 => [sw0,sw1,sw17,sw2,sw103,sw5,sw33]
  | 24 => [sw1,sw214,sw205,sw144,sw3,sw5,sw33]
  | 25 => [sw0,sw1,sw2,sw215,sw3,sw5,sw33]
  | 26 => [sw0,sw1,sw2,sw127,sw3,sw5,sw136]
  | 27 => [sw0,sw1,sw126,sw97,sw3,sw5]
  | 28 => [sw0,sw1,sw2,sw97,sw99,sw5]
  | 29 => [sw0,sw1,sw2,sw37,sw127,sw3,sw5]
  | 30 => [sw0,sw1,sw187,sw2,sw97,sw3,sw5]
  | 31 => [sw1,sw187,sw2,sw97,sw3,sw5]
  | 32 => [sw0,sw1,sw2,sw97,sw3,sw216]
  | 33 => [sw0,sw1,sw2,sw127,sw3,sw5,sw129]
  | 34 => [sw0,sw1,sw2,sw114,sw103,sw5,sw33]
  | 35 => [sw0,sw1,sw2,sw97,sw128,sw3,sw5]
  | 36 => [sw0,sw1,sw95,sw115,sw5,sw33]
  | 37 => [sw0,sw1,sw2,sw97,sw217,sw5]
  | 38 => [sw0,sw1,sw2,sw3,sw125,sw151,sw33]
  | 39 => [sw0,sw1,sw2,sw218,sw3,sw5,sw33]
  | 40 => [sw0,sw1,sw63,sw219,sw48,sw5,sw33]
  | 41 => [sw0,sw1,sw63,sw2,sw220,sw5,sw33]
  | 42 => [sw0,sw1,sw63,sw2,sw221,sw5,sw33]
  | 43 => [sw0,sw222,sw223,sw19,sw3,sw5,sw33]
  | 44 => [sw0,sw1,sw224,sw2,sw20,sw5,sw33]
  | 45 => [sw0,sw1,sw63,sw2,sw134,sw5,sw33]
  | 46 => [sw0,sw224,sw223,sw2,sw20,sw5,sw33]
  | 47 => [sw0,sw63,sw71,sw2,sw3,sw5,sw154]
  | 48 => [sw0,sw1,sw63,sw2,sw3,sw5,sw225]
  | 49 => [sw0,sw1,sw63,sw2,sw107,sw5,sw33]
  | 50 => [sw0,sw1,sw63,sw2,sw109,sw5,sw33]
  | 51 => [sw0,sw63,sw2,sw51,sw3,sw5,sw33]
  | 52 => [sw0,sw1,sw2,sw226,sw3,sw5,sw33]
  | 53 => [sw0,sw1,sw63,sw70,sw2,sw48,sw33]
  | 54 => [sw0,sw63,sw2,sw54,sw3,sw5,sw33]
  | 55 => [sw0,sw1,sw2,sw227,sw3,sw5,sw33]
  | 56 => [sw0,sw1,sw63,sw2,sw3,sw32,sw5,sw33]
  | 57 => [sw0,sw63,sw2,sw3,sw122,sw5,sw33]
  | 58 => [sw0,sw1,sw63,sw2,sw48,sw32,sw5,sw33]
  | 59 => [sw0,sw1,sw63,sw2,sw32,sw5,sw33]
  | 60 => [sw0,sw63,sw2,sw48,sw122,sw5,sw33]
  | 61 => [sw0,sw1,sw63,sw2,sw48,sw33,sw136]
  | 62 => [sw0,sw1,sw228,sw2,sw3,sw5,sw33]
  | 63 => [sw0,sw1,sw63,sw126,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_st7_4 : Nat → List Nat
  | 0 => [sw0,sw1,sw63,sw2,sw99,sw5,sw33]
  | 1 => [sw0,sw1,sw195,sw2,sw3,sw116,sw33]
  | 2 => [sw0,sw1,sw2,sw229,sw116,sw33]
  | 3 => [sw0,sw1,sw2,sw230,sw3,sw116]
  | 4 => [sw0,sw1,sw17,sw2,sw3,sw116,sw33]
  | 5 => [sw0,sw1,sw2,sw3,sw231,sw116]
  | 6 => [sw0,sw1,sw71,sw3,sw21,sw116]
  | 7 => [sw0,sw1,sw2,sw3,sw130,sw33]
  | 8 => [sw0,sw1,sw2,sw3,sw140,sw116]
  | 9 => [sw0,sw1,sw71,sw2,sw37,sw3,sw116]
  | 10 => [sw0,sw1,sw2,sw37,sw3,sw116]
  | 11 => [sw0,sw1,sw71,sw2,sw54,sw3,sw116]
  | 12 => [sw0,sw1,sw232,sw71,sw2,sw3,sw5]
  | 13 => [sw0,sw232,sw71,sw2,sw3,sw5]
  | 14 => [sw0,sw1,sw233,sw2,sw3,sw5,sw152]
  | 15 => [sw83,sw1,sw203,sw2,sw23,sw5,sw33]
  | 16 => [sw0,sw1,sw234,sw2,sw3,sw5,sw152]
  | 17 => [sw0,sw1,sw131,sw2,sw48,sw5,sw33]
  | 18 => [sw83,sw0,sw1,sw195,sw2,sw48,sw5,sw33]
  | 19 => [sw83,sw0,sw199,sw1,sw2,sw32,sw5,sw33]
  | 20 => [sw83,sw0,sw1,sw2,sw235,sw5,sw33]
  | 21 => [sw0,sw1,sw2,sw236,sw3,sw5,sw33]
  | 22 => [sw0,sw1,sw2,sw166,sw3,sw5,sw154]
  | 23 => [sw0,sw1,sw2,sw237,sw3,sw5,sw33]
  | 24 => [sw83,sw0,sw1,sw126,sw48,sw33]
  | 25 => [sw0,sw1,sw2,sw238,sw3,sw5,sw33]
  | 26 => [sw0,sw1,sw126,sw238,sw3,sw5,sw33]
  | 27 => [sw0,sw1,sw2,sw3,sw132,sw33]
  | 28 => [sw0,sw1,sw163,sw2,sw3,sw5,sw152]
  | 29 => [sw1,sw163,sw195,sw2,sw3,sw5,sw152]
  | 30 => [sw0,sw1,sw239,sw2,sw23,sw5,sw33]
  | 31 => [sw0,sw1,sw17,sw2,sw240,sw5,sw33]
  | 32 => [sw0,sw1,sw2,sw241,sw3,sw5,sw33]
  | 33 => [sw0,sw1,sw242,sw3,sw123,sw33]
  | 34 => [sw0,sw1,sw126,sw3,sw243,sw5]
  | 35 => [sw0,sw1,sw244,sw195,sw2,sw48,sw5,sw33]
  | 36 => [sw0,sw1,sw195,sw2,sw3,sw5,sw245]
  | 37 => [sw0,sw1,sw195,sw2,sw246,sw5,sw33]
  | 38 => [sw0,sw1,sw195,sw2,sw3,sw5,sw247]
  | 39 => [sw0,sw1,sw195,sw2,sw3,sw112,sw33]
  | 40 => [sw0,sw1,sw163,sw2,sw3,sw5,sw248]
  | 41 => [sw0,sw1,sw195,sw2,sw3,sw32,sw5,sw33]
  | 42 => [sw1,sw195,sw2,sw3,sw32,sw5,sw33]
  | 43 => [sw0,sw1,sw2,sw249,sw3,sw5,sw33]
  | 44 => [sw0,sw1,sw195,sw2,sw48,sw3,sw33,sw136]
  | 45 => [sw1,sw195,sw2,sw3,sw92,sw5,sw33]
  | 46 => [sw0,sw1,sw133,sw2,sw3,sw5,sw33]
  | 47 => [sw0,sw1,sw195,sw2,sw99,sw5,sw33]
  | 48 => [sw0,sw1,sw2,sw3,sw250,sw5]
  | 49 => [sw0,sw1,sw2,sw3,sw235,sw33,sw136]
  | 50 => [sw0,sw1,sw251,sw2,sw3,sw5,sw33]
  | 51 => [sw0,sw1,sw2,sw3,sw252,sw5]
  | 52 => [sw0,sw1,sw2,sw253,sw3,sw153,sw33]
  | 53 => [sw0,sw1,sw2,sw3,sw254,sw153,sw33]
  | 54 => [sw0,sw1,sw2,sw255,sw3,sw5,sw154]
  | 55 => [sw0,sw1,sw2,sw253,sw3,sw33,sw136]
  | 56 => [sw0,sw1,sw2,sw106,sw157,sw3,sw5]
  | 57 => [sw0,sw1,sw2,sw106,sw3,sw5]
  | 58 => [sw0,sw1,sw256,sw3,sw140,sw5]
  | 59 => [sw0,sw1,sw2,sw255,sw3,sw5,sw136]
  | 60 => [sw0,sw1,sw2,sw230,sw99,sw5]
  | 61 => [sw0,sw1,sw2,sw3,sw124,sw153,sw33]
  | 62 => [sw0,sw1,sw2,sw257,sw3,sw5,sw33]
  | 63 => [sw0,sw1,sw17,sw2,sw3,sw5,sw258]
  | _ => []
noncomputable def s29_st7_5 : Nat → List Nat
  | 0 => [sw0,sw1,sw17,sw2,sw107,sw5,sw33]
  | 1 => [sw0,sw1,sw17,sw2,sw109,sw5,sw33]
  | 2 => [sw1,sw17,sw2,sw35,sw3,sw5,sw33]
  | 3 => [sw0,sw1,sw2,sw259,sw3,sw5,sw33]
  | 4 => [sw1,sw17,sw2,sw37,sw3,sw5,sw33]
  | 5 => [sw0,sw1,sw2,sw260,sw3,sw5,sw33]
  | 6 => [sw1,sw17,sw2,sw3,sw32,sw5,sw33]
  | 7 => [sw0,sw1,sw261,sw2,sw3,sw5,sw33]
  | 8 => [sw0,sw1,sw17,sw126,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw17,sw2,sw99,sw5,sw33]
  | 10 => [sw0,sw1,sw262,sw2,sw3,sw5,sw33]
  | 11 => [sw0,sw1,sw2,sw263,sw3,sw5,sw33]
  | 12 => [sw0,sw1,sw126,sw263,sw3,sw5,sw33]
  | 13 => [sw0,sw1,sw71,sw2,sw141,sw3,sw5]
  | 14 => [sw0,sw1,sw2,sw141,sw37,sw3,sw5]
  | 15 => [sw0,sw1,sw71,sw134,sw21,sw5]
  | 16 => [sw0,sw1,sw71,sw3,sw123,sw154]
  | 17 => [sw0,sw1,sw2,sw97,sw161,sw3,sw5]
  | 18 => [sw0,sw1,sw264,sw3,sw123,sw33]
  | 19 => [sw0,sw1,sw126,sw3,sw231,sw5]
  | 20 => [sw0,sw1,sw2,sw179,sw3,sw5,sw136]
  | 21 => [sw0,sw1,sw2,sw180,sw3,sw5,sw136]
  | 22 => [sw0,sw1,sw135,sw2,sw48,sw5,sw33]
  | 23 => [sw0,sw1,sw71,sw2,sw194,sw3,sw5]
  | 24 => [sw265,sw1,sw2,sw48,sw32,sw5,sw33]
  | 25 => [sw265,sw1,sw2,sw32,sw5,sw33]
  | 26 => [sw0,sw1,sw71,sw37,sw49,sw21,sw5]
  | 27 => [sw0,sw1,sw71,sw37,sw3,sw123,sw33]
  | 28 => [sw0,sw1,sw71,sw2,sw3,sw32,sw136]
  | 29 => [sw0,sw1,sw2,sw3,sw266,sw32,sw136]
  | 30 => [sw0,sw1,sw71,sw54,sw49,sw21,sw5]
  | 31 => [sw0,sw1,sw71,sw54,sw3,sw123,sw33]
  | 32 => [sw0,sw1,sw71,sw32,sw21,sw5,sw33]
  | 33 => [sw0,sw1,sw71,sw122,sw21,sw5,sw33]
  | 34 => [sw0,sw1,sw71,sw49,sw123,sw33]
  | 35 => [sw0,sw1,sw71,sw93,sw21,sw5]
  | 36 => [sw0,sw1,sw71,sw49,sw123,sw5]
  | 37 => [sw0,sw1,sw71,sw49,sw123]
  | 38 => [sw0,sw1,sw71,sw3,sw123,sw136]
  | 39 => [sw0,sw1,sw71,sw3,sw123,sw124,sw33]
  | 40 => [sw0,sw1,sw71,sw3,sw123,sw125,sw33]
  | 41 => [sw0,sw1,sw71,sw3,sw123,sw137,sw33]
  | 42 => [sw0,sw1,sw71,sw3,sw123,sw267]
  | 43 => [sw0,sw1,sw71,sw99,sw21,sw5]
  | 44 => [sw0,sw1,sw71,sw3,sw268,sw5]
  | 45 => [sw0,sw1,sw71,sw2,sw37,sw99,sw5]
  | 46 => [sw0,sw1,sw2,sw194,sw37,sw3,sw5]
  | 47 => [sw0,sw1,sw269,sw48,sw21,sw5,sw33]
  | 48 => [sw0,sw1,sw71,sw2,sw54,sw99,sw5]
  | 49 => [sw0,sw1,sw269,sw122,sw21,sw5,sw33]
  | 50 => [sw0,sw1,sw71,sw2,sw3,sw270,sw5]
  | 51 => [sw0,sw1,sw71,sw2,sw99,sw271,sw5]
  | 52 => [sw0,sw1,sw71,sw2,sw99,sw270,sw5]
  | 53 => [sw0,sw1,sw71,sw99,sw272,sw5]
  | 54 => [sw0,sw1,sw126,sw2,sw3,sw93,sw5]
  | 55 => [sw0,sw1,sw126,sw3,sw93,sw5]
  | 56 => [sw0,sw1,sw126,sw49,sw21,sw5]
  | 57 => [sw0,sw1,sw2,sw49,sw268,sw5]
  | 58 => [sw0,sw1,sw126,sw182,sw49,sw3,sw5]
  | 59 => [sw0,sw1,sw126,sw183,sw49,sw3,sw5]
  | 60 => [sw0,sw1,sw126,sw49,sw273,sw5]
  | 61 => [sw0,sw1,sw2,sw97,sw182,sw3,sw5]
  | 62 => [sw0,sw1,sw126,sw3,sw123,sw33]
  | 63 => [sw0,sw1,sw126,sw3,sw140,sw5]
  | _ => []
noncomputable def s29_st7_6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw124,sw125,sw33]
  | 1 => [sw0,sw1,sw126,sw97,sw182,sw3,sw5]
  | 2 => [sw0,sw1,sw2,sw99,sw140,sw5]
  | 3 => [sw0,sw1,sw274,sw2,sw99,sw5,sw33]
  | 4 => [sw0,sw274,sw2,sw99,sw5,sw33]
  | 5 => [sw0,sw1,sw2,sw3,sw140,sw275]
  | 6 => [sw0,sw1,sw276,sw2,sw99,sw5,sw33]
  | 7 => [sw0,sw1,sw2,sw277,sw99,sw5,sw33]
  | 8 => [sw0,sw1,sw2,sw278,sw99,sw5,sw33]
  | 9 => [sw0,sw1,sw2,sw35,sw118,sw5,sw33]
  | 10 => [sw0,sw1,sw2,sw279,sw3,sw5,sw33]
  | 11 => [sw1,sw2,sw35,sw3,sw92,sw5,sw33]
  | 12 => [sw0,sw1,sw2,sw51,sw118,sw5,sw33]
  | 13 => [sw0,sw1,sw2,sw280,sw3,sw5,sw33]
  | 14 => [sw0,sw2,sw51,sw3,sw93,sw5,sw33]
  | 15 => [sw0,sw1,sw70,sw3,sw96,sw33]
  | 16 => [sw0,sw1,sw70,sw71,sw48,sw49]
  | 17 => [sw0,sw1,sw70,sw71,sw3,sw93,sw5]
  | 18 => [sw0,sw1,sw71,sw3,sw281,sw5]
  | 19 => [sw0,sw1,sw2,sw37,sw113,sw5,sw33]
  | 20 => [sw0,sw1,sw39,sw3,sw32,sw5,sw33]
  | 21 => [sw0,sw1,sw2,sw282,sw3,sw5,sw33]
  | 22 => [sw1,sw2,sw37,sw3,sw32,sw5,sw33]
  | 23 => [sw0,sw1,sw2,sw37,sw3,sw122,sw5,sw33]
  | 24 => [sw0,sw1,sw2,sw3,sw283,sw5,sw33]
  | 25 => [sw0,sw1,sw2,sw54,sw113,sw5,sw33]
  | 26 => [sw0,sw1,sw39,sw3,sw122,sw5,sw33]
  | 27 => [sw0,sw1,sw2,sw284,sw3,sw5,sw33]
  | 28 => [sw0,sw2,sw54,sw3,sw122,sw5,sw33]
  | 29 => [sw0,sw1,sw2,sw3,sw285,sw5,sw33]
  | 30 => [sw0,sw1,sw2,sw49,sw96,sw5]
  | 31 => [sw0,sw1,sw71,sw2,sw48,sw93,sw5]
  | _ => []
noncomputable def s29_st7 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s29_st7_0 (i % 64)
  | 1 => s29_st7_1 (i % 64)
  | 2 => s29_st7_2 (i % 64)
  | 3 => s29_st7_3 (i % 64)
  | 4 => s29_st7_4 (i % 64)
  | 5 => s29_st7_5 (i % 64)
  | 6 => s29_st7_6 (i % 64)
  | _ => []
noncomputable def s29_h7_0 : Nat → List (List Nat)
  | 0 => [[3],[3],[4],[4],[4],[3],[3],[3],[3],[3],[3],[3],[4],[6],[4]]
  | 1 => [[3],[3],[4],[4],[4],[3],[3],[3],[3],[3],[3],[3,12],[4],[4,11],[11,12]]
  | 2 => [[3],[3],[4],[4],[4],[3],[3],[3],[3],[3],[3],[3],[4],[4,6],[6]]
  | 3 => [[3],[3],[4],[4],[4],[3],[3],[3],[3],[3],[3],[3],[4],[17],[4]]
  | 4 => [[12],[12],[12],[12],[12],[20],[12],[21],[12],[12],[20],[12],[12],[12],[12]]
  | 5 => [[3],[3],[4],[4],[4],[3],[3],[3],[3],[3],[3],[3],[4],[4,19],[12]]
  | 6 => [[3],[],[],[3],[3],[3],[],[],[4],[],[],[],[4],[],[],[4],[],[3,2000,10000],[],[],[]]
  | 7 => [[],[3],[3],[3],[3],[3],[2000],[22],[],[],[2002,12],[2],[3],[],[3],[4],[21],[],[],[4],[23]]
  | 8 => [[],[3],[3],[3],[3],[3,10000],[2002,2001],[4],[2001,23],[3],[3],[3],[4],[2001],[4]]
  | 9 => [[],[],[],[],[],[],[],[25],[3],[],[],[],[],[3],[],[],[],[],[],[],[],[],[],[10064],[],[],[],[]]
  | 10 => [[],[],[],[2008],[],[],[],[],[],[2009],[],[],[],[],[21],[],[],[],[],[],[10064],[],[],[],[],[],[],[]]
  | 11 => [[],[],[],[2010],[],[],[],[],[],[2011],[],[],[4],[],[12],[4],[],[],[26],[],[],[],[],[],[],[],[],[]]
  | 12 => [[],[3],[2,2002],[4],[21],[4],[2008],[2004],[],[2015],[],[4],[],[],[23],[],[4],[],[4],[],[]]
  | 13 => [[],[4],[],[4],[4],[4],[2009],[0],[],[2009],[],[2],[],[],[],[4],[2],[23],[],[],[]]
  | 14 => [[],[3],[2,2001],[4],[23],[4],[2010],[2005],[],[],[2016],[4],[4],[23],[],[],[],[4],[],[4],[12]]
  | 15 => [[],[4],[],[4],[4],[4],[2011],[0],[],[],[2016],[2],[4],[],[],[4],[21],[4],[],[],[12]]
  | 16 => [[3],[],[4],[4],[],[],[],[3],[3],[],[],[3],[3],[3],[],[],[4],[17],[4],[17],[]]
  | 17 => [[4],[],[2,4],[],[],[],[],[0,10],[],[],[],[4],[4],[],[],[4],[4],[6,9],[],[],[]]
  | 18 => [[4],[],[2,4],[],[],[],[],[0,6],[],[],[],[4],[4],[],[],[4],[15,5],[4],[],[],[12]]
  | 19 => [[12],[],[6],[],[12],[4,12],[],[6],[],[],[12],[9,12],[12],[23],[12],[12],[15],[12],[12],[12,10128],[]]
  | 20 => [[],[],[6,12,2001,10128],[11,12,31],[12,10192],[12,6],[12],[],[],[],[],[],[],[],[],[],[],[],[12],[23],[]]
  | 21 => [[12],[12],[2,5],[],[],[],[22],[0,11],[],[],[12],[5,12],[12],[21],[12],[12],[1,5],[1,9],[12],[12],[]]
  | 22 => [[12],[12],[12],[],[],[],[22],[22],[],[],[12],[],[12],[21],[12],[12],[15,5],[6,9],[12],[12],[]]
  | 23 => [[3,4],[3],[4],[4],[4],[3],[3],[3],[3],[3],[3],[3,12],[4],[4,12],[12]]
  | 24 => [[3,4],[3],[4],[4],[4],[3],[3],[3],[3],[3],[3],[3],[4],[4,10193],[12]]
  | 25 => [[23],[],[],[],[],[4],[],[],[],[],[23],[12,21],[],[23],[],[4],[1,23],[23],[2017],[2018],[23]]
  | 26 => [[4],[],[],[4],[],[],[],[],[4],[],[],[],[4],[3,4],[12],[4],[4],[2017],[4],[2018],[]]
  | 27 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[4],[6,2001],[21],[],[12],[1],[2017],[],[3],[],[10256],[3],[9],[12]]
  | 28 => [[4],[],[],[4],[],[],[],[],[10],[],[],[4],[4],[4,12],[2018],[3,4],[4],[6],[],[12],[10257]]
  | 29 => [[],[],[10257],[27],[10256],[10320],[6],[],[],[],[],[],[],[],[],[],[],[],[],[2001],[4],[23],[4],[],[2017],[12],[],[]]
  | 30 => [[4],[],[],[],[4],[],[],[],[],[6],[],[],[4],[3,4],[23],[4,12],[4],[2018],[4],[10320],[6]]
  | 31 => [[4],[],[],[],[],[],[],[],[],[],[],[],[3],[11],[],[],[31],[3,6],[],[],[],[2022],[],[],[],[],[10384],[]]
  | 32 => [[],[],[37],[],[],[],[45],[0,11],[],[42],[],[],[],[],[],[],[],[],[],[],[]]
  | 33 => [[4],[],[],[],[],[],[],[],[],[],[],[],[3],[11],[6],[],[],[3,12],[],[],[],[],[],[],[],[],[],[]]
  | 34 => [[4],[],[],[],[],[],[4],[],[],[0],[],[],[],[11],[0,26],[],[],[6],[],[],[],[],[],[],[3],[],[],[]]
  | 35 => [[],[],[40],[],[],[40],[45],[0,6],[],[],[2027],[],[12],[],[],[],[],[50],[],[],[51]]
  | 36 => [[3],[],[],[],[],[],[4],[],[],[],[],[],[],[11],[],[],[31],[4,6],[],[],[],[],[],[],[],[],[],[]]
  | 37 => [[3],[],[],[40],[],[],[4],[],[],[],[],[],[],[11],[6],[],[],[4,12],[],[],[],[],[],[],[],[],[],[]]
  | 38 => [[3],[],[],[2],[],[],[51],[],[26],[0],[],[],[],[18],[4,26],[],[],[49],[],[],[],[],[],[],[3],[],[],[]]
  | 39 => [[2000],[],[],[45],[],[],[],[],[],[],[],[],[],[],[],[12],[],[],[26],[],[],[11,18],[],[],[],[],[],[]]
  | 40 => [[4,3,10000],[],[],[10448],[],[],[],[],[],[],[],[],[],[41],[],[11,2028],[41],[2028,11],[],[],[]]
  | 41 => [[],[],[11],[],[11],[],[],[26],[],[3],[],[11],[11],[],[],[41],[],[11],[41],[],[]]
  | 42 => [[3,41],[4,11],[4,11],[4],[4,11],[3,11],[3,11],[3,4],[3,11],[11],[11,4,27],[11],[11],[11],[11]]
  | 43 => [[12],[],[],[],[],[53],[],[],[],[22],[],[],[],[18],[18,31],[],[],[],[],[],[],[],[],[],[2029],[],[],[]]
  | 44 => [[2003],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[10513],[],[],[2030],[],[2031],[],[],[],[],[],[],[]]
  | 45 => [[21],[],[],[],[],[],[],[],[],[25],[],[],[],[3],[11,26],[],[2001],[],[],[],[],[],[],[],[10576],[],[],[]]
  | 46 => [[21],[],[],[],[],[],[],[],[],[0],[],[],[],[11],[0,26],[],[2032],[],[21],[],[],[],[],[],[10640],[],[],[]]
  | 47 => [[23],[],[],[],[],[],[],[],[],[],[],[],[],[11],[],[],[2032],[],[],[],[],[10576],[],[],[10640],[],[10704],[]]
  | 48 => [[21],[],[],[],[],[],[],[],[],[25],[],[],[],[11],[11,26],[],[31],[],[],[],[],[],[],[],[10704],[],[],[]]
  | 49 => [[21],[],[],[],[],[],[],[],[],[25],[],[],[],[11],[11,26],[],[2032],[],[],[],[],[],[],[],[10640],[],[],[]]
  | 50 => [[2012],[],[],[],[2020],[],[],[],[],[],[],[],[],[],[],[21],[],[],[],[26],[31],[],[],[],[],[],[],[]]
  | 51 => [[12],[],[],[],[],[],[],[],[],[22],[],[],[],[3],[11,26],[],[],[11],[],[],[],[],[],[],[10768],[],[],[]]
  | 52 => [[12],[],[],[],[],[],[],[],[],[],[],[],[],[18],[18],[],[],[],[],[],[],[10768],[],[],[],[],[10832],[10897]]
  | 53 => [[12],[],[],[],[],[],[],[],[],[0],[],[],[],[11],[0,26],[],[],[11],[12],[],[],[],[],[],[3],[],[],[]]
  | 54 => [[12],[],[],[],[],[],[],[],[],[22],[],[],[],[18],[18,26],[],[],[49],[],[],[],[],[],[],[10832],[],[],[]]
  | 55 => [[4],[],[],[],[],[],[],[],[],[],[],[7],[],[],[2034],[46],[7,11],[],[],[],[],[],[],[10896],[],[],[],[]]
  | 56 => [[],[],[],[],[],[],[],[],[],[],[],[5,26],[],[],[],[26,31],[26,1],[26,6],[],[],[]]
  | 57 => [[],[],[],[],[],[],[],[],[],[],[],[9,26],[],[],[],[26,31],[26,15],[26,1],[],[],[54]]
  | 58 => [[4],[],[],[],[],[],[],[],[],[],[],[],[],[11,4],[11],[10],[31],[],[],[3],[],[],[3],[],[],[],[],[]]
  | 59 => [[12],[],[],[51],[],[],[],[],[],[],[],[],[],[11],[54],[],[],[10961,6],[],[],[],[2036],[],[],[],[],[2037],[]]
  | 60 => [[4],[],[],[4],[],[],[],[],[],[],[3],[],[],[11],[6],[3,59],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 61 => [[],[],[2001],[3,2001],[],[],[10448],[2038],[3,6],[],[],[],[],[50],[],[],[],[53],[],[],[]]
  | 62 => [[3],[],[],[2001],[4],[],[],[],[],[],[],[],[],[11],[6],[4,59],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 63 => [[2002],[3],[],[],[2038],[],[],[],[],[],[],[],[],[],[],[],[],[11024],[11],[2035],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s29_h7_1 : Nat → List (List Nat)
  | 0 => [[2001],[],[],[],[],[],[],[],[],[],[],[],[],[2028],[2035],[],[],[],[],[10768],[],[],[],[],[],[11088],[11153],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[],[],[],[11,2001],[59],[],[],[],[54],[2001,31],[2001,31],[]]
  | 2 => [[2003],[],[11216],[],[],[],[],[],[],[],[],[],[],[11,2030],[11],[31],[31],[],[],[],[],[],[11280],[],[],[],[],[]]
  | 3 => [[23],[],[],[53],[],[],[],[],[],[],[],[],[],[11],[54],[],[6],[11345,6],[],[],[],[2036],[],[11281],[],[],[2037],[]]
  | 4 => [[4],[25],[47],[58],[],[],[],[],[],[],[],[3],[],[],[4],[15],[3,5],[],[],[],[],[],[],[10960],[],[],[],[]]
  | 5 => [[12],[],[],[45],[],[],[],[],[],[],[],[],[],[11],[11,26],[],[],[12],[12],[],[],[],[],[],[3],[],[],[]]
  | 6 => [[4],[],[4,11408,11472],[],[],[],[],[2040],[],[],[],[6,2032],[2029,11],[4],[62],[],[],[],[4],[62],[62]]
  | 7 => [[],[],[41],[41],[11],[],[],[],[],[],[2003],[],[],[],[],[],[],[],[],[2034],[20],[],[],[20],[],[],[],[]]
  | 8 => [[4],[],[],[37],[],[],[],[],[],[],[],[],[],[20],[7,26],[],[31],[],[2],[],[],[],[],[],[],[],[],[]]
  | 9 => [[4],[],[],[40],[],[],[],[],[],[],[],[],[],[20],[7,26],[],[],[49],[2],[],[],[],[],[],[3],[],[],[]]
  | 10 => [[],[],[60],[],[],[],[],[],[],[],[7],[],[],[],[],[7],[31],[],[],[],[],[],[],[],[],[],[],[]]
  | 11 => [[],[],[11409],[64],[],[],[],[],[],[2044],[65],[],[],[],[],[31],[31],[],[],[],[],[],[],[],[],[],[],[]]
  | 12 => [[2020],[],[21,60,11473],[],[],[],[],[],[2014],[],[],[2003],[31],[2025,21,31],[12],[],[],[],[],[],[12]]
  | 13 => [[],[],[2],[],[],[],[26],[2,11],[],[26],[],[],[],[],[],[],[],[],[],[],[]]
  | 14 => [[],[],[2],[],[],[],[26,11],[2,6],[],[],[26],[],[],[],[],[],[],[],[],[],[68]]
  | 15 => [[],[],[2030],[],[4],[],[],[11],[],[11],[],[11],[11],[],[],[41],[],[11],[41],[],[11]]
  | 16 => [[4],[],[21],[21,25],[],[],[],[],[2012],[21],[12],[20],[],[2020],[],[],[41],[],[],[],[12]]
  | 17 => [[4],[4],[],[21],[],[],[],[],[31],[21],[12],[4],[25],[],[6],[],[31],[],[],[],[12]]
  | 18 => [[12],[],[],[],[],[],[4],[],[],[0],[],[],[],[18],[0],[],[],[4],[],[],[],[],[],[],[3],[],[],[]]
  | 19 => [[],[72],[40],[12],[],[],[2024],[0,18],[],[],[2027],[],[12],[],[],[],[],[2001,3],[],[],[51]]
  | 20 => [[],[],[],[],[],[],[],[],[],[],[12],[],[],[18],[18],[4],[31],[],[],[],[],[],[],[12],[],[],[],[]]
  | 21 => [[4],[],[12,45,11537],[],[],[4],[],[45],[],[],[12],[11,45],[12],[74,11],[2027,11],[12],[],[],[12],[12],[12]]
  | 22 => [[4],[],[],[],[],[],[],[],[],[],[],[],[41],[],[],[41],[2020],[2009],[],[],[]]
  | 23 => [[4],[],[],[],[],[],[],[],[],[],[],[],[],[41],[],[75,26],[41],[2009],[],[],[]]
  | 24 => [[4],[],[],[],[],[],[],[],[],[],[],[],[],[41],[],[11,26],[41],[2020],[],[],[]]
  | 25 => [[3,26],[4,41],[4],[4,2030],[4,2009],[3,26],[3,4],[3,26],[3,26],[41],[76,2020],[76,2027],[41],[41],[2009,2027]]
  | 26 => [[],[],[2030],[],[4,2003],[],[],[26],[],[3,26],[],[2003],[41],[75,2003],[],[41],[],[11],[41],[],[75,2027]]
  | 27 => [[3,26],[4,41],[4,2030],[4],[4,2009],[3,26],[3,26],[3,4],[3,26],[75,2003],[41],[77,2027],[41],[75,2027],[41]]
  | 28 => [[3,26],[4,11],[4,11],[4],[4,11],[3,11],[3,11],[3,4],[3,11],[11],[11],[11],[11],[11],[11]]
  | 29 => [[4],[],[],[],[],[],[],[],[],[],[],[41],[41],[],[],[41],[],[],[76],[76],[]]
  | 30 => [[],[],[],[2043],[],[],[],[],[],[2009],[],[],[],[12],[12],[12],[],[],[2009],[],[],[11],[76],[],[],[],[2047],[]]
  | 31 => [[],[],[],[],[],[],[],[],[],[],[2048],[],[],[12],[],[12],[],[49],[41],[18],[],[],[76],[],[2047],[],[],[]]
  | 32 => [[10064],[],[],[2009,75,11600],[],[],[],[],[75],[],[],[],[77,44],[77],[77],[75,41],[75],[75],[75],[75],[]]
  | 33 => [[],[],[2009],[],[],[],[],[],[45],[],[],[11],[2009],[2009,75,11600],[18],[],[],[],[],[],[]]
  | 34 => [[],[],[],[],[],[],[],[],[45],[],[],[11],[2008],[75],[18],[],[],[],[],[],[]]
  | 35 => [[],[],[],[],[],[],[],[],[],[],[],[],[45],[],[],[26,2009,11664],[26,41],[26,11],[],[],[]]
  | 36 => [[2011],[],[],[],[],[],[2024],[],[],[],[],[],[],[],[],[12],[],[],[26],[],[],[11],[],[],[41],[],[],[]]
  | 37 => [[],[],[2011],[],[],[2024],[],[],[45,12,11537],[],[],[11],[2043],[11],[2024,11],[],[],[10448],[],[],[2024]]
  | 38 => [[],[],[],[],[],[],[],[],[45],[],[],[11,26],[2009],[2019,11],[26,11],[],[],[],[],[],[2020]]
  | 39 => [[26],[],[],[],[],[],[],[],[],[],[],[],[45],[],[],[26,2009,11728],[26,75,11792],[26,11],[],[],[2020]]
  | 40 => [[],[],[],[],[4],[],[],[],[],[12],[],[],[2036],[26],[2048],[4],[],[],[],[],[],[2047],[],[],[],[],[],[]]
  | 41 => [[],[],[2,40],[],[54],[2035],[],[0,26],[],[54],[15],[9,15],[31],[15],[],[31],[15],[1,15],[15],[31],[15]]
  | 42 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[26,56],[26,54,11856],[26,6],[],[],[]]
  | 43 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[26,80],[26,15],[26,11],[],[],[54]]
  | 44 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[11,26],[],[9],[],[],[31,26],[31,26]]
  | 45 => [[21],[],[],[],[],[],[],[],[],[25],[],[],[],[11],[11,26],[],[2032],[],[],[],[],[],[],[],[11920],[],[],[]]
  | 46 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[26,56],[26,54,11856],[26,6],[],[],[]]
  | 47 => [[],[],[],[],[],[],[],[],[],[],[],[],[11,26],[],[],[],[],[54],[26,31],[26,31],[]]
  | 48 => [[4],[],[],[],[],[],[],[],[],[],[],[],[4],[],[],[41],[2020],[2009],[],[],[]]
  | 49 => [[4],[],[],[],[],[],[],[],[],[],[],[],[4],[],[],[41],[31,26],[2009],[],[],[]]
  | 50 => [[4],[],[],[],[],[],[],[],[],[],[],[],[4],[],[],[41],[49,12],[2020],[],[],[]]
  | 51 => [[4,26],[4,41],[4],[4,2034],[4,12],[7,26],[7,4],[7,26],[7,12],[41],[2020],[2009],[41],[41],[2009,12]]
  | 52 => [[4,26],[4,31],[4],[4,31],[4,12],[7,26],[7,4],[7,26],[7,12],[31],[31],[31],[31],[31],[31]]
  | 53 => [[4,26],[4,41],[4],[4,12],[4,56],[7,26],[7,4],[7,12],[7,26],[41],[49],[49],[41],[41],[49]]
  | 54 => [[2014],[21],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[26],[31],[],[],[],[],[],[],[]]
  | 55 => [[2020],[],[],[2014],[],[],[],[60],[2050],[],[],[2003],[31],[2020,31],[80],[],[],[],[],[],[2051]]
  | 56 => [[],[],[],[],[],[],[],[81],[],[],[],[2020],[26],[26,31],[26],[],[],[],[],[],[]]
  | 57 => [[],[],[],[],[],[],[],[],[],[],[],[61],[],[],[],[76,26,11984],[],[],[26,31],[26,49],[]]
  | 58 => [[],[],[],[12],[],[],[],[82],[],[2048],[],[2048],[12],[26],[26,12,49],[],[],[2048],[],[],[12]]
  | 59 => [[],[],[],[],[],[],[],[],[],[],[],[83],[],[],[],[76,12,12048],[],[],[12,31],[12,41],[12]]
  | 60 => [[2020],[4,31],[31],[],[31],[49],[21],[],[26],[],[],[4],[31],[],[],[31],[],[],[31],[49],[12]]
  | 61 => [[26],[],[],[26],[],[],[26],[31],[],[31],[26],[10],[26],[],[],[31],[],[],[31],[49],[]]
  | 62 => [[],[],[],[],[31],[],[],[],[12],[],[],[4],[12],[],[],[31],[],[],[31],[12],[12]]
  | 63 => [[12],[],[],[12],[],[],[12],[31],[],[26],[12],[10],[12],[31],[],[31],[],[31],[31],[12],[12]]
  | _ => []
noncomputable def s29_h7_2 : Nat → List (List Nat)
  | 0 => [[12],[],[],[],[],[],[],[],[],[22],[],[],[],[11],[11,26],[],[],[11],[],[],[],[],[],[],[10768],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[26,80],[26,15],[26,11],[],[],[54]]
  | 2 => [[],[],[2009],[],[],[],[45],[0,11],[2009],[42],[15],[],[45],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[2],[],[],[],[26],[2,11],[26],[26,15],[15],[],[45],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[],[],[],[],[11,26],[45],[],[],[26,31],[26,4],[26,6],[],[],[]]
  | 5 => [[],[],[2004],[],[],[],[45],[0,6],[2009],[6],[2009,6],[],[45],[],[],[],[],[],[],[],[2020]]
  | 6 => [[],[],[2],[],[],[],[26,11],[2,6],[26],[6],[26,6],[],[45],[],[],[],[],[],[],[],[2020]]
  | 7 => [[],[],[],[],[],[],[],[],[],[],[],[11,26],[45],[],[],[26,31],[26,15],[26,4],[],[],[2020]]
  | 8 => [[4],[],[12,2043,12112],[12],[],[4],[],[2040],[12],[],[12],[80],[12],[15],[2054],[76],[],[],[2056],[12,12176],[12]]
  | 9 => [[4],[4],[41],[12240,2003,12304],[],[],[21],[],[2020,12368],[],[],[4],[2020,11],[2020],[6],[41],[41],[2056],[],[2020],[12]]
  | 10 => [[4],[],[12],[12],[],[],[],[],[12],[],[],[4],[12],[15],[2054],[41],[],[41,12,12176],[2020],[],[12]]
  | 11 => [[],[],[12],[2046],[12],[],[],[2051],[15],[12],[2051,12,12113],[12],[],[2051],[12],[64],[12],[12],[2051],[],[]]
  | 12 => [[4],[],[2043],[],[],[],[],[2040],[12],[],[],[11,2032],[11,12],[2047,12176],[31,11],[],[],[],[],[],[12,2053,12432]]
  | 13 => [[4],[],[2001],[],[2053],[4],[],[2040],[12],[2053],[12],[11,2001],[12],[15,2017],[2053,49],[],[],[],[],[12,12432],[12]]
  | 14 => [[12],[],[],[],[],[53],[4],[],[],[],[],[],[],[11],[54],[],[],[12241],[],[],[],[],[],[],[4],[],[],[]]
  | 15 => [[],[],[2001],[],[],[51],[2024],[6],[],[],[2027,12305],[],[12],[],[51],[],[],[2001],[2057],[51],[]]
  | 16 => [[],[],[],[],[85],[],[2020,11],[6],[],[],[2020,68,12369],[],[],[],[68],[],[2020],[],[2020],[68],[]]
  | 17 => [[],[],[],[],[54],[],[],[],[],[],[],[9,54],[],[],[54],[2001,31],[2001,15],[2001,31],[2020],[54],[]]
  | 18 => [[12],[],[2001],[],[],[],[],[2027],[],[12],[],[6,2001],[2027,11],[31,12],[15,6],[],[],[],[12],[62],[]]
  | 19 => [[12],[],[2036],[],[],[],[],[2036],[12],[],[],[11,2030],[6,12],[2036,31],[15,6],[],[12],[],[],[],[12,62,12433]]
  | 20 => [[],[2001],[2001],[],[],[51],[45],[0,11],[],[],[],[45],[12],[],[],[],[],[2001],[],[],[]]
  | 21 => [[],[26],[2],[],[],[],[26],[2,11],[],[],[],[26],[],[],[],[],[],[],[],[],[]]
  | 22 => [[],[],[],[],[],[],[],[],[],[],[],[5,26],[],[],[],[26,31],[26,1],[26,1],[],[],[]]
  | 23 => [[],[2001,12497],[2001],[],[],[51],[45],[22,11],[],[],[],[],[12],[],[],[],[],[2001],[2036],[2036],[]]
  | 24 => [[],[2036,12497],[12],[],[],[],[45],[12,11],[],[],[],[],[],[],[],[],[],[],[2036],[2036],[]]
  | 25 => [[],[],[],[],[],[],[],[],[],[],[54],[],[],[],[],[2001,31,56],[2001,15],[2001,6],[2017],[2030],[]]
  | 26 => [[45],[34],[42],[],[42],[],[],[],[],[],[45],[2002],[],[],[],[],[],[],[42],[],[]]
  | 27 => [[],[37],[],[37],[37],[37],[2009],[0],[],[2009],[],[3],[],[],[],[2009],[25],[2002],[],[],[]]
  | 28 => [[26],[],[],[],[],[],[],[],[],[],[],[26,76,11664],[31,26],[26,31],[49,26],[],[],[],[],[],[]]
  | 29 => [[],[],[],[],[],[],[],[],[],[],[],[],[56,26],[],[],[],[],[],[26,31],[26,49],[]]
  | 30 => [[26],[26,31],[26,31],[26,31],[26,49],[31],[31],[31],[49],[31],[31],[31],[31],[31],[31]]
  | 31 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[11],[6],[15],[31],[6],[12],[12],[],[],[2060],[],[],[],[],[12560]]
  | 32 => [[],[],[],[],[],[],[],[],[],[],[12624],[],[],[11],[6],[6],[31],[15],[12],[12],[12],[],[],[],[],[],[],[12560]]
  | 33 => [[],[2009],[],[],[4],[],[],[26],[],[],[4],[],[],[],[12],[12],[],[12],[],[],[],[12624],[],[12625],[],[],[],[]]
  | 34 => [[45],[38],[45],[],[],[2027],[],[],[2039],[45],[],[2001],[],[],[2001],[],[],[2001],[],[2039],[2001]]
  | 35 => [[],[40],[],[40],[40],[40],[2011],[0],[],[],[2016],[3],[2011],[],[],[2011],[25],[2001,3],[],[],[2001]]
  | 36 => [[40],[],[],[0],[],[],[],[],[],[],[],[],[2038],[11],[40],[],[],[6],[],[],[],[],[],[],[3],[],[],[]]
  | 37 => [[],[2020],[],[],[],[],[],[2020],[],[],[3],[],[],[],[58],[2000],[64],[],[2056],[],[],[],[],[],[],[],[],[2051]]
  | 38 => [[26],[],[],[],[],[],[],[],[],[],[],[26,76,11728],[31,26],[31,26],[26,49],[],[],[],[],[],[2020]]
  | 39 => [[26],[],[],[],[],[],[],[],[],[],[],[11,26],[26,2009,11984],[26,75,11793],[11,18],[45],[],[],[],[],[]]
  | 40 => [[],[],[26,2003],[2034],[],[],[],[75,26],[20],[],[],[11],[11],[11],[],[],[],[11],[],[11],[11]]
  | 41 => [[],[],[],[],[],[],[],[],[],[],[],[],[76,26,80],[],[],[],[],[],[26,31],[26,31],[2001]]
  | 42 => [[26],[26,31],[26,31],[26,31],[26,49],[31],[31],[31],[49],[31],[31],[31],[31],[31],[31]]
  | 43 => [[],[],[],[],[],[],[],[],[],[],[],[2003],[],[],[],[11,26],[],[],[26,20],[26,11],[]]
  | 44 => [[],[],[],[],[],[],[],[],[],[],[],[12688],[],[6],[11],[15],[6],[15],[],[2061],[41],[62],[41],[],[12560],[43],[],[]]
  | 45 => [[],[],[],[],[],[4],[],[],[],[],[],[],[],[6],[11],[31],[4],[],[],[],[],[],[12],[],[],[],[],[]]
  | 46 => [[],[2039],[],[],[4,12],[],[2036],[2047],[2048],[4,6],[],[],[12],[12],[86],[12],[],[12624],[],[12688],[]]
  | 47 => [[12],[],[],[],[],[],[],[],[],[],[],[11,26],[26,12,12048],[2019,11],[26,11],[12],[],[],[],[],[12]]
  | 48 => [[4],[4,21],[21],[],[],[],[],[],[],[11],[11],[11],[31,2003],[11],[6,9],[],[],[],[],[],[11]]
  | 49 => [[4],[],[],[],[4],[],[],[],[4],[],[],[4],[],[],[18],[],[4],[],[],[],[]]
  | 50 => [[],[0],[],[],[],[],[0,6],[],[],[],[],[6],[],[6],[],[],[],[],[],[12],[]]
  | 51 => [[12],[],[12],[],[],[],[],[11],[],[11],[],[],[],[],[6],[],[],[11],[],[],[]]
  | 52 => [[12],[12],[12],[],[],[],[],[],[],[11],[12],[11,18],[12],[15,9],[12],[],[],[12],[12],[],[]]
  | 53 => [[26],[26],[],[2],[],[],[],[],[2,15],[26,15],[],[81],[26],[],[],[],[],[],[11],[12],[]]
  | 54 => [[],[],[2,26],[],[26],[],[],[],[],[],[],[9,26],[],[],[],[31,4],[26,15],[1,9],[],[],[54]]
  | 55 => [[12],[2,0],[12],[],[],[],[0,2,11],[],[],[],[12],[11],[12],[11],[6,12],[],[],[],[12],[11],[]]
  | 56 => [[12],[12],[12],[],[],[],[],[],[12],[11],[11],[11],[12],[11],[6,9],[],[],[11],[],[],[]]
  | 57 => [[],[2,4],[],[],[4],[],[4],[4],[],[],[],[4],[4],[15,6],[63],[],[],[63],[],[],[]]
  | 58 => [[4],[4],[4],[4],[4],[4],[2001],[4],[17],[4],[4],[4],[4],[17],[4]]
  | 59 => [[4],[],[],[],[4,11,63],[18],[4],[4],[],[],[],[4],[4],[15,6],[18],[],[],[18],[],[],[]]
  | 60 => [[7],[10],[7],[12],[12],[7],[7],[7],[7],[7],[10],[10,12],[7],[7],[12]]
  | 61 => [[],[],[],[],[4,31,63],[],[4],[],[4],[],[],[4],[4],[15,6],[12],[],[],[],[],[12],[]]
  | 62 => [[4],[4],[4],[4],[4],[4],[4],[12],[19],[4],[4],[4],[4],[4,19],[12]]
  | 63 => [[2,4],[],[],[],[],[],[],[],[4],[15,21],[49],[4],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s29_h7_3 : Nat → List (List Nat)
  | 0 => [[2,4],[],[],[],[],[],[],[],[4],[15,21],[49],[4],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[2,0],[],[],[],[],[0,2,4],[4],[],[],[],[4],[4],[15,0],[6,9],[],[],[],[],[],[]]
  | 2 => [[],[2,11],[],[],[],[],[2],[4],[],[11],[],[],[],[11],[9],[],[11],[],[11],[],[]]
  | 3 => [[3],[],[],[10],[],[],[],[3],[],[3],[],[3],[],[],[],[],[3],[3],[],[],[]]
  | 4 => [[],[1,3],[],[],[],[],[2],[],[],[],[3],[3],[4],[],[],[],[],[3],[],[],[]]
  | 5 => [[3],[],[],[10],[],[],[],[],[],[],[3],[3],[],[],[],[],[],[3],[],[],[]]
  | 6 => [[],[],[4],[4],[],[4],[],[6,2001],[3,2001],[],[],[4],[4],[4],[],[],[4],[6],[4],[6],[]]
  | 7 => [[],[],[2,4],[],[4],[4],[],[0,26],[],[],[26],[4],[],[],[],[4],[6],[1,4],[],[4],[6]]
  | 8 => [[4],[4],[4],[4],[4],[4],[4],[12],[31],[4],[4],[4],[4],[4],[12]]
  | 9 => [[],[],[2],[],[],[],[],[],[],[3],[],[],[],[],[],[],[3,4],[9],[54],[],[]]
  | 10 => [[4,2022],[4,11],[4,6],[4],[4,6],[11],[6],[31,4],[6],[6],[11,4],[6],[6],[6],[6]]
  | 11 => [[4,10384],[4],[4,6],[4,31],[4,6],[11],[6],[31],[6],[6],[11,31],[6],[6],[6],[6]]
  | 12 => [[4],[4,21],[],[21],[],[],[],[],[],[21],[12],[11,4],[31],[21],[6,9],[],[],[],[21],[],[12]]
  | 13 => [[4],[4],[4],[4],[4],[4],[6],[4],[6],[4],[4],[4,6],[4],[6],[4,6]]
  | 14 => [[],[],[],[2],[],[],[],[],[],[7,93],[],[94],[],[],[],[],[93],[],[7,4],[9],[]]
  | 15 => [[],[],[2],[],[],[],[],[],[],[],[3],[],[],[],[11],[],[6],[3,4],[],[],[6]]
  | 16 => [[],[],[],[60],[],[],[],[],[],[],[],[],[],[],[7,61],[31,4],[31],[],[],[],[],[],[],[],[],[],[],[]]
  | 17 => [[25],[],[],[2003],[11],[11],[25],[25],[],[],[],[11],[31,2003],[2023,11,31],[6,9],[],[],[],[],[],[11]]
  | 18 => [[3],[],[3],[],[3],[],[],[],[10],[],[],[3],[],[],[],[],[3],[3],[],[],[]]
  | 19 => [[3],[3,12],[12,16],[10],[12,17],[3],[3],[3],[3],[3],[3],[3],[10],[17],[10]]
  | 20 => [[],[],[2,40],[],[],[6,54],[],[0,3],[],[3],[3],[3],[3],[],[3],[10],[6],[3],[],[6,10],[6]]
  | 21 => [[],[],[6,2001],[4,2001],[],[],[],[3],[3],[],[3],[3],[3],[3],[],[],[6,10],[6],[10],[6],[]]
  | 22 => [[3],[3],[2002,2001],[10],[31],[3],[3],[3],[3],[3],[3],[3],[10],[31],[10]]
  | 23 => [[25],[],[],[31],[25],[],[25],[],[25],[],[],[11,4],[31],[25],[6,9],[],[],[],[],[],[12]]
  | 24 => [[3],[],[],[],[],[3],[],[],[10],[],[],[3],[],[],[],[],[],[3],[],[],[]]
  | 25 => [[],[31],[1,31],[],[],[],[20],[0,11],[20],[],[],[5,0],[],[],[20],[20],[1,5],[6,9],[],[],[]]
  | 26 => [[],[],[54],[],[6],[6],[],[],[],[],[3],[9],[],[],[11,12752],[31],[2001,15],[3,6],[49],[6],[]]
  | 27 => [[12,2036],[11],[6],[12],[6],[11],[6,12752],[31,12],[6],[6],[11,4],[6],[6],[6],[6,33]]
  | 28 => [[12,2037],[11],[6],[12],[6],[11],[6],[31],[6],[6],[11,12],[6],[6],[6],[6]]
  | 29 => [[2001],[],[],[4],[],[],[],[3],[],[],[],[11],[],[96],[],[4,3],[],[6],[],[6],[]]
  | 30 => [[3],[],[3],[6],[10],[6],[3],[],[3],[],[],[3],[6],[10],[6],[],[3],[],[],[],[]]
  | 31 => [[3],[3],[3],[3],[3],[3],[6],[10],[6],[3],[3],[3],[6],[6],[6]]
  | 32 => [[3],[3],[6],[10],[6],[3],[3],[3],[3],[3],[3],[3],[6],[6],[6]]
  | 33 => [[],[],[54],[],[6],[6],[],[],[],[6],[3],[9],[56],[11],[11,12752],[31],[2001,31],[3,6],[49],[6],[]]
  | 34 => [[11216],[],[],[],[11],[11],[],[25,2030],[],[],[],[11],[4,31,36],[],[],[31],[11],[6,9],[],[],[11]]
  | 35 => [[],[],[],[4,2032],[],[],[],[],[],[31],[],[],[11],[31],[],[6],[],[6,12816],[31],[6],[]]
  | 36 => [[4,11280],[4,11,36],[4],[4,11],[4,11],[11,12817],[31],[11],[11],[],[11],[11],[11,31],[11],[11]]
  | 37 => [[23,2037],[11],[6],[23,31],[6],[11],[6],[31],[6],[6],[11,31],[6,11],[6],[6],[6]]
  | 38 => [[26],[],[],[2],[],[],[],[],[],[3],[],[],[],[],[],[],[97],[],[3,4],[9],[]]
  | 39 => [[],[],[2,26],[],[26],[26],[],[],[],[],[],[5,26],[],[],[98],[26,31],[26,1],[26,1],[],[],[]]
  | 40 => [[4],[4,21],[],[21],[],[],[],[],[31],[21],[12],[31],[31],[21],[23],[],[31],[31],[],[],[12]]
  | 41 => [[4],[4],[],[21],[21],[],[],[],[31],[7,21],[12],[4],[],[31],[],[],[31],[],[],[],[12]]
  | 42 => [[21],[21],[],[21],[],[],[],[],[26],[21],[23],[10],[25],[],[6],[],[],[],[21],[],[]]
  | 43 => [[4],[],[],[],[],[4],[],[],[4],[],[],[4],[],[],[11],[],[],[4],[],[],[]]
  | 44 => [[],[0],[],[],[],[],[0,4],[],[],[],[],[3],[],[31],[],[],[],[4],[31],[],[]]
  | 45 => [[12],[12],[],[12],[],[],[],[],[12],[23],[12],[10],[12],[15],[],[],[],[31],[23],[],[12]]
  | 46 => [[4],[],[],[],[],[4],[],[4],[],[49],[],[],[4],[],[],[],[],[4],[],[4],[]]
  | 47 => [[],[12],[],[12],[],[4],[49],[],[],[],[4,6],[],[],[23],[],[12],[23],[],[23],[12],[12]]
  | 48 => [[12],[12],[],[12],[],[],[],[],[],[23],[12],[18,31],[12],[15,9],[12],[],[],[],[23],[12],[]]
  | 49 => [[21],[21],[],[21],[],[],[],[],[],[21],[23],[11,26],[31],[21],[6,9],[],[],[],[21],[],[]]
  | 50 => [[12],[12],[],[12],[],[],[],[],[],[23],[12],[18,26],[12],[15,9],[12],[],[],[],[23],[],[12]]
  | 51 => [[26],[],[2],[26],[],[],[],[2,11],[],[26],[],[],[],[],[],[26],[21],[12],[31],[],[]]
  | 52 => [[],[],[2,26],[26],[],[],[],[],[],[],[],[5,1],[],[],[],[26,31],[26,1],[6,9],[31],[],[]]
  | 53 => [[4],[4],[],[],[],[],[],[31],[],[31],[23],[31],[4],[31],[6],[],[31],[12],[31],[49],[]]
  | 54 => [[26],[],[2],[26],[],[],[11],[2,6],[],[],[26],[],[],[],[],[26],[21],[12],[49],[],[56]]
  | 55 => [[],[],[2,26],[26],[],[],[],[],[],[],[],[9,1],[],[],[],[26,31],[15,5],[26,1],[49],[],[56]]
  | 56 => [[],[42],[],[],[],[],[],[],[],[],[7],[],[],[],[31,4],[7,26],[],[],[],[],[],[],[21],[],[],[],[],[]]
  | 57 => [[26],[],[26],[2],[],[],[],[26],[2,15],[15],[],[31],[],[],[],[26],[31],[],[21],[12],[]]
  | 58 => [[],[],[],[],[],[],[],[],[],[2045],[65],[],[],[],[99],[46],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 59 => [[4,2020],[4,2020],[21],[],[21],[23],[],[],[2062],[21],[12],[4],[2063],[],[],[],[],[],[21],[],[12]]
  | 60 => [[],[],[2045],[4],[],[],[],[31],[21],[],[],[31],[],[31],[],[],[],[],[21],[12],[49]]
  | 61 => [[12],[12],[],[12],[12],[],[],[],[49],[12],[12],[31],[25],[6,12],[12],[],[49],[49,12,12880],[31],[],[]]
  | 62 => [[12],[2,0],[],[12],[],[],[0,2,12],[],[],[],[12],[11,1],[12],[15,5],[6,12],[],[],[56],[21],[],[]]
  | 63 => [[12],[12],[],[12],[],[],[],[2036],[],[21],[12],[11,2036],[12],[15,5],[6,9],[],[],[],[12,21,12880],[12],[]]
  | _ => []
noncomputable def s29_h7_4 : Nat → List (List Nat)
  | 0 => [[12],[12],[],[12],[],[],[],[],[12],[21],[12],[11,31],[12],[15,5],[6,9],[],[],[31],[21],[],[]]
  | 1 => [[4],[],[],[],[11],[4,11,63],[4],[4],[],[],[],[4],[4],[11],[6,9],[],[11],[4],[11],[],[]]
  | 2 => [[4],[4],[4],[4],[4],[4],[4],[11],[11],[4],[4],[4],[4,11],[4],[11]]
  | 3 => [[4],[4],[4],[4],[4],[4],[6],[4],[6],[4],[4],[4],[4],[6],[4,6]]
  | 4 => [[4],[],[],[],[25],[4],[4],[],[4],[],[],[4],[4],[25],[6,9],[],[],[4],[25],[],[]]
  | 5 => [[4],[4],[4],[4],[4],[4],[4],[6],[6],[4],[4],[4],[4],[4,6],[6]]
  | 6 => [[4],[4],[4],[4],[4],[11,49],[4],[4],[19],[4,11],[],[11],[],[4,19],[4,19,12944]]
  | 7 => [[4],[4],[4],[4],[4],[4],[4],[2032,2065],[11,12],[4],[4],[4,12,12944],[4,13],[4,11],[11,12]]
  | 8 => [[4],[4],[4],[4],[4],[4],[4],[6],[6],[4],[4],[4],[4],[4,6],[6]]
  | 9 => [[11408],[4],[4],[],[4],[4],[6,2040],[],[63,2032],[],[],[],[],[4],[6],[4],[4],[6],[4],[6],[6]]
  | 10 => [[4,11472],[4],[],[4],[4],[4],[2058,2040],[4],[17],[4],[4],[4,17],[4],[17],[4,17]]
  | 11 => [[2040],[2040],[],[4,2032],[],[],[6],[11],[],[],[],[],[],[],[6],[9,4],[49],[6],[49],[6],[6]]
  | 12 => [[4],[4],[],[],[],[],[],[6],[4],[4],[6],[3],[],[4],[6],[],[],[],[4],[6],[6]]
  | 13 => [[4],[4],[4],[4],[4],[6],[4],[4],[6],[],[4],[6],[4],[4,6],[4,6]]
  | 14 => [[],[2,11],[],[],[],[],[2],[4],[],[],[],[],[],[6],[11],[],[],[4,11],[],[],[]]
  | 15 => [[7],[],[10],[],[],[],[],[],[],[7],[],[],[7],[],[],[],[],[],[7],[],[]]
  | 16 => [[],[2],[],[],[],[],[2],[],[4],[],[],[],[],[6],[12],[],[],[4],[],[12],[]]
  | 17 => [[],[4],[],[13008],[],[],[21],[31],[],[],[],[31],[2012,11],[],[6],[],[20],[],[],[],[49]]
  | 18 => [[],[],[],[41],[11],[],[],[],[],[],[2050],[],[],[],[],[],[],[],[],[2067],[31],[],[],[],[],[],[],[]]
  | 19 => [[],[13008],[],[36],[],[],[],[2050],[],[],[],[],[],[],[],[2067],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 20 => [[],[65],[31,92],[31,11],[],[11],[],[],[2067],[],[],[31],[],[],[],[],[],[],[4],[],[49]]
  | 21 => [[],[20],[2,5],[20],[],[],[26],[0,26],[],[],[],[5,1,21],[20],[],[20],[20],[1,5],[6,9],[21],[],[]]
  | 22 => [[],[],[12],[12],[],[4],[],[0],[],[],[],[9,12],[12],[23],[],[],[6],[4,3],[23],[12],[12]]
  | 23 => [[],[12],[2,11],[12],[],[],[26],[0,26],[],[],[],[9,1,12],[12],[20],[],[12],[15,5],[49],[23],[],[12]]
  | 24 => [[],[12,12880],[12,13073],[12,5],[12],[12],[12],[12],[12],[20,2036],[31,49],[12],[20,49],[12],[12]]
  | 25 => [[],[12],[2,5],[12],[],[],[20,31],[0,26],[],[],[12],[5,12],[12],[20,21],[12],[12],[1,5],[31],[21],[],[]]
  | 26 => [[],[12],[12],[12],[],[],[20,2036],[22,2036],[],[],[12],[],[12],[20,21],[12],[12],[15,5],[56],[12,21,13073],[12],[]]
  | 27 => [[4],[4],[4],[4],[4],[4],[4],[2032,2053],[11,12],[4],[4],[4],[4,49],[4],[11,12]]
  | 28 => [[],[2,6],[],[],[],[],[2],[],[],[],[18],[],[],[6,9],[],[],[],[11],[],[49],[6]]
  | 29 => [[22],[],[22],[],[],[],[],[],[],[11,63],[],[],[],[],[6],[],[],[11],[],[],[]]
  | 30 => [[],[2],[],[],[],[],[2],[],[],[],[],[4],[],[],[],[],[],[],[31],[],[]]
  | 31 => [[],[],[],[],[31],[],[12],[],[12],[],[],[4],[12],[15],[],[],[],[],[],[],[12]]
  | 32 => [[],[49],[1,40],[],[],[],[20],[0,11],[20],[],[],[9,0],[],[],[],[20],[15,5],[1,9],[],[],[22]]
  | 33 => [[4,12],[4,12],[4],[4,12],[4,12],[11,20],[12],[15],[11,12],[11,4],[11,15],[11,1],[12],[11,4],[11,12]]
  | 34 => [[12],[11],[12],[6],[6],[11],[12],[6,12],[6],[11],[6],[6],[6],[6,12],[6]]
  | 35 => [[],[],[],[],[2050],[],[],[],[],[],[],[],[],[],[41],[11],[],[],[],[2067],[31],[],[],[],[],[],[],[]]
  | 36 => [[22],[],[],[],[63],[18],[22],[22],[],[],[],[11,12],[31,12],[15,9],[18],[],[],[18],[2029],[],[]]
  | 37 => [[25],[],[],[],[11],[11],[25],[25],[],[],[],[11],[31,2003],[11],[6,9],[],[],[],[],[],[11]]
  | 38 => [[25],[],[],[],[11],[11],[25],[25],[],[],[],[11],[49,66],[11],[6,9],[],[],[],[],[],[11]]
  | 39 => [[25],[],[],[],[11],[63],[25],[25],[],[],[25],[11],[49,66],[11],[6,63],[],[11],[11],[11],[11],[11]]
  | 40 => [[],[11],[],[],[],[],[],[],[],[],[18],[],[],[11,9],[],[],[],[11],[],[49],[11]]
  | 41 => [[],[],[],[2050],[],[],[],[],[],[],[0],[],[],[],[31],[0,61],[15],[],[],[11],[],[],[11],[],[],[],[],[]]
  | 42 => [[42],[60],[60],[0,103],[],[],[],[2050],[0,15],[2025],[],[60],[2003],[],[],[2003],[],[],[11],[18],[2071]]
  | 43 => [[],[],[],[],[],[2072],[],[0,40],[],[40],[40],[9,54],[2043],[],[],[2001,31],[2001,15],[2001,1],[],[],[54]]
  | 44 => [[],[],[],[2071],[],[63],[],[],[],[],[],[],[],[],[2067],[31],[9],[13136],[],[],[],[20],[],[],[],[11],[],[]]
  | 45 => [[],[52],[],[0],[],[],[],[],[0,6],[],[11],[11],[11],[],[],[],[],[],[11],[11],[11]]
  | 46 => [[22],[2,0,11],[],[],[11],[18],[0,2],[22],[],[],[18],[11],[31,4],[11],[6,18],[],[],[11],[13136],[11],[11]]
  | 47 => [[22],[],[],[2037],[11],[11],[22],[22],[],[],[],[11],[31,12],[11],[6,9],[],[],[11],[],[],[]]
  | 48 => [[3],[3],[7],[12],[12],[3],[3],[3],[3],[3],[3],[3],[7],[7,19],[12]]
  | 49 => [[],[],[49],[2067],[63],[],[25],[25],[],[25],[],[11],[],[11],[11],[5,11],[11],[11],[11],[11],[]]
  | 50 => [[4],[2,0],[],[],[4],[4],[0,2],[4],[],[],[],[4],[4],[11],[6,9],[],[],[4],[],[],[]]
  | 51 => [[3],[3],[7],[12],[12],[3],[3],[3],[3],[3],[3],[3],[7],[7,31],[12]]
  | 52 => [[],[],[],[],[4],[],[],[0],[],[],[],[],[],[],[],[2002],[4,3],[],[],[],[15]]
  | 53 => [[],[],[],[],[4],[],[],[],[0],[],[],[94],[],[],[],[93],[],[],[4,7],[],[12]]
  | 54 => [[],[],[],[],[],[4],[],[0],[],[],[],[9],[],[],[],[],[6],[4,3],[],[],[6]]
  | 55 => [[],[],[],[],[15],[4],[],[],[],[15],[15],[],[],[104],[15],[80],[2002],[4,15],[31],[15],[]]
  | 56 => [[],[11],[],[],[],[],[2002],[],[49,2002],[],[],[],[6,11],[66],[],[],[],[11],[49,66],[11],[]]
  | 57 => [[23,10640],[11],[6],[23,49],[6],[11],[6],[49],[6],[6],[11,49],[6],[6],[6],[6]]
  | 58 => [[3,2020],[11],[20],[6],[6],[3,11],[3,10],[3,6],[3,6],[11],[6],[6],[6],[6],[6]]
  | 59 => [[],[],[],[],[6],[4],[],[54],[],[],[6],[9],[],[],[6],[31],[6],[4,6],[49],[6],[]]
  | 60 => [[22,2009],[11],[6],[31],[6],[11],[6],[22,31],[6],[6],[11],[6],[6],[6],[6]]
  | 61 => [[2002],[],[],[],[4],[],[],[94],[0],[],[],[],[],[],[],[105],[],[],[4,3],[],[12]]
  | 62 => [[],[],[],[],[],[],[],[0,54],[],[],[54],[5,54],[],[],[],[2001,31],[106],[106],[],[],[]]
  | 63 => [[],[],[],[],[12,31,63],[],[12],[],[12],[],[],[18,31],[12],[15,9],[12],[],[],[],[],[12],[]]
  | _ => []
noncomputable def s29_h7_5 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[25],[],[25],[],[25],[],[],[11,31],[31],[25],[6,9],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[31],[],[12],[],[12],[],[],[18,31],[12],[15,9],[12],[],[],[],[],[],[12]]
  | 2 => [[37],[],[],[37],[],[],[],[0,11],[],[31],[],[],[],[],[],[31],[25],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[0,26],[37],[],[],[5,1],[],[],[],[31],[31],[6,9],[],[],[]]
  | 4 => [[40],[],[],[40],[],[40],[],[0,6],[],[],[49],[],[12],[],[],[49],[25],[49],[],[],[56]]
  | 5 => [[],[],[],[],[],[],[],[0,26],[40],[],[],[9,1],[],[],[],[49],[15,5],[49],[],[],[56]]
  | 6 => [[42],[],[58],[],[],[],[],[31],[0,15],[],[],[31],[],[],[],[31],[],[],[25],[],[12]]
  | 7 => [[],[2,0],[],[],[12],[12],[0,2],[],[12],[],[],[11,1],[12],[15,5],[6,12],[],[],[56],[],[],[]]
  | 8 => [[],[],[2001],[],[25],[],[12],[],[12],[],[12],[11,2001],[12],[15,5],[6,9],[],[],[],[12],[12],[]]
  | 9 => [[],[],[],[],[25],[],[12],[],[12],[],[],[11,31],[12],[15,5],[6,9],[],[],[31],[],[],[]]
  | 10 => [[],[2,0],[],[],[4],[4],[0,2],[],[4],[],[],[4],[4],[15,5],[6,9],[],[],[4],[],[],[]]
  | 11 => [[],[31],[2,2001],[],[],[],[20],[0,11],[20],[],[],[5,20],[],[25],[20],[20],[1,5],[1,9],[],[],[]]
  | 12 => [[],[2001],[12,2001],[],[],[],[20],[12,11],[20],[],[22],[],[],[25],[20],[20],[15,5],[6,9],[20],[20],[]]
  | 13 => [[3],[4],[],[4],[],[],[3],[],[3],[],[],[],[],[4],[17],[],[3],[17],[4],[6],[]]
  | 14 => [[2001],[],[4],[],[],[],[],[96],[3,2001],[],[],[],[4],[4],[],[],[],[6],[4],[17],[]]
  | 15 => [[10,12],[12],[12],[12],[12],[10,49],[10,12],[10],[10,19],[12],[],[18,19],[],[12],[12,15,13200]]
  | 16 => [[3,12],[12],[12],[12],[12],[3,95],[3,10,12],[3,15],[],[12],[15],[],[12],[12,13200],[12]]
  | 17 => [[],[11],[],[],[],[],[59],[],[1,59],[],[],[],[11],[12],[],[],[],[11],[31,4],[11],[]]
  | 18 => [[3,12],[11,12],[12],[12],[11,12],[3,20],[3,10,12],[3,15],[3,12],[11,10],[11,15],[11,1],[12],[11,10],[11,12]]
  | 19 => [[12],[11],[12],[6],[6],[11],[12],[6,12],[6],[11],[6],[6],[6],[6,12,13201],[6]]
  | 20 => [[2020],[],[],[],[6],[6],[],[2020],[],[],[],[11],[11],[],[6],[12],[6],[6],[12],[6],[]]
  | 21 => [[2020],[],[2020],[],[6],[],[11],[],[],[6],[6],[11],[11],[],[6],[31],[31],[6],[31],[6],[]]
  | 22 => [[4],[4,21],[21],[21,2003,13264],[],[],[],[],[2020],[21],[12],[4],[2003],[2020],[6],[],[41],[],[],[],[12]]
  | 23 => [[],[4],[],[4],[],[4],[6,2001],[],[2001],[],[],[],[],[4],[6],[],[4],[6],[4],[6],[]]
  | 24 => [[2003],[21],[4,21],[],[],[],[],[31,2003],[7],[],[],[31],[],[31],[],[],[],[23],[],[],[12]]
  | 25 => [[4,21,13264],[4,21],[],[4,21],[4,12],[36],[2003],[21],[23],[36],[21],[23],[21],[23],[21]]
  | 26 => [[2043],[4],[],[],[12],[],[2040],[10,2032],[12],[],[],[],[11],[],[11],[11],[12],[11],[],[],[12,11,13328]]
  | 27 => [[2001],[4],[],[],[],[4],[2001],[3,2001],[12],[],[12],[],[4],[2001],[],[49],[15,2000],[29],[],[12,13328],[12]]
  | 28 => [[2051],[12,49,13392],[],[12],[],[12],[13456],[],[12],[],[],[],[12],[49],[],[12],[],[12],[6,49],[12],[12]]
  | 29 => [[2051],[],[12],[12],[],[12],[],[12],[2071],[2071],[],[12],[49],[49],[12],[12],[6,49],[12],[],[],[12]]
  | 30 => [[2040],[2040],[4,2032],[],[],[],[10],[],[101],[20],[],[],[],[],[11],[11],[20],[11],[],[],[20,11,13520]]
  | 31 => [[2040],[2001],[4,2001],[],[],[49],[3],[],[20],[],[95],[],[],[2001],[],[20],[15,2001],[1,95],[],[20,11,13520],[2001]]
  | 32 => [[2056],[12,49,13393],[],[12],[],[4],[],[2018],[],[],[12],[11],[],[49],[],[11],[12],[49],[12],[12],[12]]
  | 33 => [[2027],[13457],[2018],[],[],[49],[49],[],[49],[31],[108],[11,49],[],[49],[],[11],[12],[11,108],[49],[49],[56]]
  | 34 => [[12],[11],[11],[12],[11,12],[11],[11,12],[15],[11,12],[11],[11],[],[11],[],[11,12]]
  | 35 => [[10,12],[11,12],[12],[12],[12],[10,101],[],[10,12],[10,11],[11,12],[],[11],[12],[12],[12,13584,13648]]
  | 36 => [[12,2053],[11],[11],[12,15],[11,12],[11],[11,13584],[15],[11,15],[11],[11],[11],[11],[11],[]]
  | 37 => [[12,12432],[11,13328],[11,12],[12,13712],[11,13520],[11,12,13648],[15,13776],[11],[11,13840],[11,12]]
  | 38 => [[12],[11,12],[12],[12],[12],[11,56],[12],[15],[12],[11,12],[11,15],[],[12],[12,13904],[]]
  | 39 => [[2053],[],[],[4],[],[4],[],[12],[2053],[3,2017],[12],[],[2075],[11,2000],[],[],[12,80],[12,13712],[],[12],[2053,49]]
  | 40 => [[2053],[],[],[2053],[4,2017],[2053],[],[92],[3],[],[15],[],[2001],[11,2001],[],[],[19,4],[31,15,13776],[],[15],[11,15]]
  | 41 => [[],[2001],[],[2075],[4,2000],[49],[2001],[20],[2001],[3,2001],[15],[20],[11,15],[],[],[15],[19],[20,11,13840],[],[11,15],[1,15]]
  | 42 => [[12],[12],[12],[12],[12],[49,2001],[12],[15],[12],[12],[15],[],[12],[12,13904],[]]
  | 43 => [[12],[11,12],[12],[12],[12],[11,49],[12],[12],[19],[11,12],[],[11],[],[12],[12,15,13904]]
  | 44 => [[12],[11,12],[12],[12],[12],[11,56],[12],[12],[19],[11,12],[],[11],[12],[12,19],[12]]
  | 45 => [[2001],[6],[],[],[],[],[2001],[],[22,2001],[],[],[],[],[12],[6],[9,11],[12],[6],[31,12],[6],[]]
  | 46 => [[2001],[],[4],[],[],[4],[],[2001],[2001],[],[],[],[4],[4],[],[],[],[6],[4],[17],[]]
  | 47 => [[],[2067],[31,2003],[2045],[],[],[],[10,92],[20],[],[],[11],[],[],[11],[],[],[11],[20],[11],[11]]
  | 48 => [[2027],[2001],[],[12,2001],[],[],[6],[11],[],[],[],[],[],[49],[6],[9,11],[49],[6],[31,12],[6],[]]
  | 49 => [[2020],[2076],[2012,2003],[],[],[],[],[],[92],[31],[],[],[],[],[49],[11,10],[20,11],[11,18],[92],[92],[]]
  | 50 => [[12],[],[],[12],[4],[],[],[],[22],[],[],[],[12],[12],[],[12],[],[31],[6,12],[31],[6]]
  | 51 => [[],[],[],[12],[],[],[],[],[12],[22,12],[],[],[12],[6,12],[],[12],[11,12],[31],[],[],[15,6]]
  | 52 => [[12],[],[],[12],[12],[],[],[],[22],[],[],[],[12],[6,12],[],[12],[11,12],[31],[],[31],[15,6]]
  | 53 => [[12],[11,12],[12],[12],[12],[11,49],[12],[12],[19],[11,12],[],[11],[],[12],[12,15,13904]]
  | 54 => [[12],[],[11,12],[],[],[],[],[11,31],[],[],[],[],[11],[],[6],[11,12],[11,12],[11],[9],[12,11,13585],[]]
  | 55 => [[12],[11,12],[12],[12],[12],[11,2000],[12],[],[22,6],[11,12],[11,12],[11],[12],[12,102,13649],[12]]
  | 56 => [[12],[11],[11],[12],[11],[11],[11,12],[12],[11],[11],[],[11],[],[11],[11,12,13968]]
  | 57 => [[12],[11,12],[11,12],[12],[11],[11],[11,12],[12],[11],[11],[11],[11],[],[11],[11,12]]
  | 58 => [[2036],[11],[],[],[],[],[2036],[22,2030],[12],[],[],[],[11],[11],[],[11],[12],[11],[],[],[12,11,13713]]
  | 59 => [[2036],[2036],[12,2030],[],[],[],[11],[],[2000],[],[],[],[],[11],[],[6,11],[20],[11],[],[],[20,11,13777]]
  | 60 => [[12],[11],[11],[12],[11],[11],[11,12],[12],[11],[11],[],[11],[],[11],[11,12,13968]]
  | 61 => [[2001],[11],[],[],[],[],[106],[2001],[3,2001],[],[],[],[6,11],[12],[],[],[],[],[31,4],[1,6],[]]
  | 62 => [[12],[11,12],[12],[12],[11,12],[11,20],[12],[15],[11,12],[11,12],[11,13],[11,1],[12],[11,12,13968],[11,12]]
  | 63 => [[12],[11],[12],[6],[6],[11],[12],[6,12],[6],[11],[6],[6],[6],[6,12,13905],[6]]
  | _ => []
noncomputable def s29_h7_6 : Nat → List (List Nat)
  | 0 => [[2053,12496],[],[],[],[4],[],[],[94],[3],[],[],[],[],[],[2053],[2003],[],[2053],[4,3],[],[12]]
  | 1 => [[2001],[11],[],[],[],[],[2001],[2001],[2000,2001],[],[],[],[],[12],[],[],[11],[],[31,12],[11],[66]]
  | 2 => [[12],[11],[12],[6],[6],[11],[12],[6],[6],[11],[6],[6],[6],[6],[6]]
  | 3 => [[12],[12],[],[12],[],[],[],[31],[12],[21],[12],[11,31],[12],[15,5],[6,9],[],[],[31],[21],[],[]]
  | 4 => [[12],[12],[12],[12],[12],[31],[12],[21],[12],[12],[21],[12,31],[12,21],[12],[12]]
  | 5 => [[4],[4],[4],[4],[4],[4],[4],[6],[6],[4],[4],[4],[4],[4,6],[6]]
  | 6 => [[],[],[31],[],[25],[],[12],[],[12],[],[],[11,31],[12],[15,5],[6,9],[],[],[31],[],[],[]]
  | 7 => [[2009],[],[],[],[],[],[],[22,2009],[],[],[],[11],[11],[],[11],[12],[11],[6,9],[],[],[]]
  | 8 => [[2009],[],[12,2009],[],[],[],[],[],[],[],[],[11],[11],[],[11],[31],[11],[6,9],[],[],[]]
  | 9 => [[2002],[],[],[],[],[],[],[112,26],[],[],[],[31],[],[],[],[31],[31],[49,80],[],[],[]]
  | 10 => [[],[],[2,26],[26],[],[],[],[],[26],[],[26],[11,1],[31],[],[],[26,31],[4,5],[6,9],[31],[],[]]
  | 11 => [[],[],[],[2009],[],[],[],[11],[],[],[],[],[11],[],[],[],[],[],[],[],[11]]
  | 12 => [[26],[],[26],[],[],[],[],[],[],[],[],[31],[],[],[],[31],[31],[49,26],[],[],[]]
  | 13 => [[],[],[],[26],[],[],[],[0,26],[26],[],[],[11,1],[31],[],[],[31],[4,5],[6,9],[],[],[]]
  | 14 => [[],[26],[],[26],[],[],[],[11],[],[],[11],[],[11],[],[],[],[11],[],[],[],[11]]
  | 15 => [[2001,2060],[11,15],[20],[49],[6,15],[11,15],[20],[49],[6,15],[11,15],[11,15],[6,11],[19],[6,20,14032],[6,15]]
  | 16 => [[2017,12560],[11],[6],[15],[6],[11],[6],[15],[6,14096],[6,9],[11,15,27],[6,11],[6,15,14032],[6],[6,9]]
  | 17 => [[12624],[],[],[],[4],[],[11],[],[],[],[],[11,12],[11,10,12],[11],[],[6],[6],[6],[9],[31,14096],[6]]
  | 18 => [[12],[6],[12],[11],[6],[6],[12],[11],[6],[6],[6],[6],[11],[6],[6]]
  | 19 => [[2001],[],[],[],[],[49],[],[113,26],[],[],[2001],[49],[49],[],[],[31,49],[31,56],[49],[],[],[56]]
  | 20 => [[2003],[],[2045],[],[],[],[],[2003],[114,26],[],[],[2003],[11,2003],[],[],[11,2003],[],[],[20,11],[11,18],[2045]]
  | 21 => [[],[],[2,26],[26],[],[],[],[],[26],[26],[],[11,1],[31],[],[],[26,31],[15,5],[4,9],[31],[],[31]]
  | 22 => [[],[2020],[115],[2018],[],[116],[],[49,13393],[],[],[],[49],[6,15],[],[49],[49],[],[],[],[49],[56,13392]]
  | 23 => [[2027],[],[],[],[2018],[],[],[],[26],[],[],[],[],[],[13457],[],[],[],[],[2077,26],[],[10],[],[],[],[],[12],[]]
  | 24 => [[2000],[],[],[],[],[],[],[118],[0,26],[],[119],[],[9,1],[],[],[5,49],[],[],[4,5],[49],[]]
  | 25 => [[26],[],[26],[],[],[],[49],[],[],[],[],[49],[],[],[],[31,26],[31,26],[31,26],[],[],[56]]
  | 26 => [[26],[],[],[26],[],[],[],[],[],[75],[],[2003],[11,26],[],[],[11,20],[],[],[20,11],[11,18],[]]
  | 27 => [[],[],[],[26],[31],[],[],[0,26],[26],[],[],[11,1],[31],[],[],[31],[15,5],[4,9],[],[],[31]]
  | 28 => [[],[26],[],[26],[],[],[],[49],[11],[],[],[],[6,15],[15],[],[],[],[],[],[],[56]]
  | 29 => [[26],[],[],[2,26],[],[],[],[],[],[],[],[],[9,1],[],[],[5,4],[],[],[4,5],[1,9],[]]
  | 30 => [[2001,2061],[11],[6],[49],[6],[11],[6,14160],[49],[6],[6],[11],[6,11,14032],[6],[6],[6]]
  | 31 => [[12688],[],[],[],[4],[],[],[],[],[],[],[],[6,31,14160],[6],[6,102],[10,31,101],[],[11,14096],[31],[],[]]
  | _ => []
noncomputable def s29_h7 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s29_h7_0 (i % 64)
  | 1 => s29_h7_1 (i % 64)
  | 2 => s29_h7_2 (i % 64)
  | 3 => s29_h7_3 (i % 64)
  | 4 => s29_h7_4 (i % 64)
  | 5 => s29_h7_5 (i % 64)
  | 6 => s29_h7_6 (i % 64)
  | _ => []
noncomputable def s29_chk7 (j : Nat) : Bool := stOKF false s29_T s29_t 6 66 s29_st6 (s29_st7 j) (s29_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_0 : ∀ j, 0 ≤ j → j < 32 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_1 : ∀ j, 32 ≤ j → j < 64 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_2 : ∀ j, 64 ≤ j → j < 96 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_3 : ∀ j, 96 ≤ j → j < 128 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 96 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_4 : ∀ j, 128 ≤ j → j < 160 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 128 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_5 : ∀ j, 160 ≤ j → j < 192 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 160 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_6 : ∀ j, 192 ≤ j → j < 224 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 192 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_7 : ∀ j, 224 ≤ j → j < 256 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 224 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_8 : ∀ j, 256 ≤ j → j < 288 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 256 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_9 : ∀ j, 288 ≤ j → j < 320 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 288 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_10 : ∀ j, 320 ≤ j → j < 352 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 320 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_11 : ∀ j, 352 ≤ j → j < 384 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 352 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7_12 : ∀ j, 384 ≤ j → j < 416 → s29_chk7 j = true := span_ok (by decide +kernel : span s29_chk7 32 384 = true)
private theorem s29_C7 : ∀ j, 0 ≤ j → j < 416 → s29_chk7 j = true := (range_split s29_C7_0 (range_split s29_C7_1 (range_split s29_C7_2 (range_split s29_C7_3 (range_split s29_C7_4 (range_split s29_C7_5 (range_split s29_C7_6 (range_split s29_C7_7 (range_split s29_C7_8 (range_split s29_C7_9 (range_split s29_C7_10 (range_split s29_C7_11 s29_C7_12))))))))))))
theorem s29_I7 : LevelNF false s29_T 7 416 s29_st7 := levelStepF s29_B s29_W s29_I6 s29_C7
noncomputable def s29_st8_0 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw144,sw3,sw138,sw33]
  | 1 => [sw0,sw1,sw2,sw3,sw23,sw138,sw33]
  | 2 => [sw0,sw1,sw162,sw2,sw3,sw138,sw33]
  | 3 => [sw0,sw1,sw2,sw3,sw21,sw138,sw33]
  | 4 => [sw0,sw1,sw2,sw144,sw3,sw5,sw286]
  | 5 => [sw0,sw1,sw2,sw3,sw23,sw5,sw286]
  | 6 => [sw0,sw1,sw162,sw2,sw3,sw5,sw286]
  | 7 => [sw0,sw1,sw2,sw3,sw21,sw5,sw286]
  | 8 => [sw9,sw26,sw2,sw144,sw3,sw5,sw33]
  | 9 => [sw9,sw0,sw29,sw26,sw2,sw3,sw5,sw33]
  | 10 => [sw9,sw0,sw30,sw26,sw2,sw3,sw5,sw33]
  | 11 => [sw9,sw0,sw26,sw70,sw2,sw3,sw5,sw33]
  | 12 => [sw9,sw0,sw26,sw71,sw2,sw3,sw5,sw33]
  | 13 => [sw9,sw0,sw1,sw209,sw2,sw3,sw5,sw33]
  | 14 => [sw9,sw0,sw1,sw2,sw97,sw3,sw5,sw33]
  | 15 => [sw9,sw0,sw1,sw2,sw97,sw3,sw5]
  | 16 => [sw9,sw0,sw1,sw242,sw2,sw3,sw5,sw33]
  | 17 => [sw9,sw0,sw1,sw287,sw2,sw3,sw5,sw33]
  | 18 => [sw9,sw0,sw1,sw288,sw2,sw3,sw5,sw33]
  | 19 => [sw9,sw0,sw1,sw71,sw2,sw3,sw5,sw136]
  | 20 => [sw9,sw0,sw1,sw126,sw2,sw3,sw5,sw33]
  | 21 => [sw9,sw0,sw1,sw126,sw3,sw5,sw33]
  | 22 => [sw9,sw0,sw1,sw2,sw99,sw5,sw33]
  | 23 => [sw0,sw1,sw70,sw2,sw145,sw3,sw5,sw33]
  | 24 => [sw0,sw1,sw2,sw145,sw3,sw5,sw33]
  | 25 => [sw9,sw0,sw1,sw2,sw35,sw3,sw5,sw33]
  | 26 => [sw9,sw0,sw1,sw70,sw71,sw3,sw5,sw33]
  | 27 => [sw0,sw1,sw71,sw2,sw98,sw3,sw5,sw33]
  | 28 => [sw0,sw1,sw2,sw98,sw3,sw5,sw33]
  | 29 => [sw9,sw0,sw1,sw2,sw37,sw3,sw5,sw33]
  | 30 => [sw9,sw0,sw1,sw71,sw2,sw48,sw3,sw5,sw33]
  | 31 => [sw9,sw0,sw1,sw71,sw2,sw49,sw3,sw5]
  | 32 => [sw0,sw1,sw2,sw3,sw102,sw5,sw33]
  | 33 => [sw0,sw1,sw73,sw26,sw2,sw3,sw5,sw33]
  | 34 => [sw0,sw1,sw26,sw2,sw3,sw5,sw193]
  | 35 => [sw11,sw0,sw1,sw30,sw2,sw3,sw5,sw33]
  | 36 => [sw11,sw0,sw1,sw43,sw2,sw3,sw5,sw33]
  | 37 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw151,sw33]
  | 38 => [sw1,sw26,sw2,sw144,sw3,sw5,sw151,sw33]
  | 39 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw33,sw152]
  | 40 => [sw1,sw26,sw2,sw144,sw3,sw5,sw33,sw152]
  | 41 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw153,sw33]
  | 42 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw33,sw154]
  | 43 => [sw0,sw1,sw29,sw26,sw144,sw3,sw5,sw33]
  | 44 => [sw0,sw1,sw29,sw144,sw3,sw5,sw33]
  | 45 => [sw0,sw1,sw29,sw26,sw2,sw3,sw5,sw151,sw33]
  | 46 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw158,sw33]
  | 47 => [sw0,sw1,sw30,sw26,sw2,sw3,sw5,sw151,sw33]
  | 48 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw33,sw160]
  | 49 => [sw0,sw1,sw26,sw209,sw2,sw3,sw5,sw33]
  | 50 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5,sw33]
  | 51 => [sw0,sw1,sw26,sw2,sw97,sw3,sw5]
  | 52 => [sw0,sw1,sw26,sw162,sw2,sw3,sw5,sw151,sw33]
  | 53 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw33,sw136]
  | 54 => [sw0,sw1,sw63,sw26,sw2,sw3,sw5,sw33]
  | 55 => [sw0,sw1,sw26,sw2,sw3,sw116,sw33]
  | 56 => [sw83,sw0,sw1,sw29,sw2,sw3,sw5,sw33]
  | 57 => [sw83,sw0,sw1,sw26,sw70,sw2,sw3,sw5,sw33]
  | 58 => [sw83,sw0,sw1,sw26,sw71,sw2,sw3,sw5,sw33]
  | 59 => [sw83,sw0,sw1,sw26,sw2,sw48,sw3,sw5,sw33]
  | 60 => [sw83,sw0,sw1,sw26,sw2,sw48,sw5,sw33]
  | 61 => [sw0,sw1,sw30,sw26,sw2,sw23,sw5,sw33]
  | 62 => [sw0,sw1,sw30,sw2,sw23,sw5,sw33]
  | 63 => [sw0,sw1,sw26,sw242,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_st8_1 : Nat → List Nat
  | 0 => [sw0,sw1,sw26,sw2,sw240,sw3,sw5,sw33]
  | 1 => [sw0,sw26,sw2,sw19,sw3,sw5,sw153,sw33]
  | 2 => [sw0,sw26,sw2,sw19,sw3,sw5,sw33,sw154]
  | 3 => [sw0,sw1,sw29,sw26,sw19,sw3,sw5,sw33]
  | 4 => [sw0,sw1,sw29,sw19,sw3,sw5,sw33]
  | 5 => [sw0,sw1,sw73,sw2,sw3,sw5,sw33]
  | 6 => [sw0,sw1,sw26,sw256,sw2,sw3,sw5,sw33]
  | 7 => [sw0,sw1,sw26,sw2,sw230,sw3,sw5,sw33]
  | 8 => [sw168,sw1,sw26,sw2,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw30,sw26,sw2,sw20,sw5,sw33]
  | 10 => [sw0,sw1,sw30,sw2,sw20,sw5,sw33]
  | 11 => [sw0,sw1,sw63,sw2,sw3,sw5,sw33]
  | 12 => [sw0,sw1,sw26,sw71,sw2,sw3,sw5,sw154]
  | 13 => [sw0,sw1,sw26,sw264,sw2,sw3,sw5,sw33]
  | 14 => [sw0,sw1,sw26,sw2,sw134,sw3,sw5,sw33]
  | 15 => [sw0,sw1,sw289,sw26,sw2,sw3,sw5,sw33]
  | 16 => [sw0,sw1,sw29,sw26,sw2,sw169,sw5,sw33]
  | 17 => [sw0,sw1,sw26,sw2,sw3,sw5,sw117]
  | 18 => [sw0,sw1,sw290,sw26,sw2,sw3,sw5,sw33]
  | 19 => [sw0,sw1,sw291,sw26,sw2,sw3,sw5,sw33]
  | 20 => [sw0,sw1,sw29,sw26,sw24,sw3,sw5,sw33]
  | 21 => [sw0,sw1,sw29,sw24,sw3,sw5,sw33]
  | 22 => [sw0,sw1,sw29,sw30,sw2,sw3,sw5,sw33]
  | 23 => [sw0,sw1,sw29,sw43,sw2,sw3,sw5,sw33]
  | 24 => [sw0,sw1,sw29,sw26,sw162,sw3,sw5,sw33]
  | 25 => [sw0,sw1,sw29,sw26,sw70,sw3,sw5,sw33]
  | 26 => [sw0,sw1,sw29,sw26,sw71,sw3,sw5,sw33]
  | 27 => [sw0,sw1,sw29,sw26,sw2,sw49,sw3,sw5,sw33]
  | 28 => [sw0,sw1,sw29,sw26,sw2,sw3,sw5,sw33]
  | 29 => [sw0,sw1,sw29,sw2,sw48,sw3,sw5,sw33]
  | 30 => [sw0,sw1,sw2,sw24,sw3,sw5,sw158,sw33]
  | 31 => [sw0,sw1,sw2,sw24,sw3,sw5,sw33,sw160]
  | 32 => [sw0,sw1,sw26,sw2,sw170,sw5,sw33]
  | 33 => [sw0,sw1,sw26,sw105,sw2,sw3,sw5,sw33]
  | 34 => [sw0,sw1,sw26,sw105,sw3,sw5,sw33]
  | 35 => [sw0,sw1,sw26,sw2,sw171,sw3,sw5,sw33]
  | 36 => [sw0,sw1,sw26,sw2,sw171,sw3,sw5]
  | 37 => [sw0,sw1,sw46,sw26,sw2,sw3,sw5,sw33]
  | 38 => [sw0,sw1,sw30,sw26,sw2,sw292,sw5,sw33]
  | 39 => [sw0,sw1,sw30,sw2,sw292,sw5,sw33]
  | 40 => [sw0,sw1,sw30,sw26,sw162,sw2,sw5,sw33]
  | 41 => [sw0,sw1,sw30,sw26,sw71,sw2,sw3,sw5,sw33]
  | 42 => [sw0,sw1,sw30,sw26,sw2,sw48,sw5,sw33]
  | 43 => [sw0,sw1,sw30,sw26,sw2,sw49,sw5,sw33]
  | 44 => [sw0,sw1,sw30,sw26,sw2,sw3,sw5,sw33]
  | 45 => [sw0,sw1,sw30,sw17,sw2,sw3,sw5,sw33]
  | 46 => [sw0,sw1,sw30,sw63,sw2,sw3,sw5,sw33]
  | 47 => [sw0,sw1,sw46,sw2,sw3,sw5,sw33]
  | 48 => [sw0,sw1,sw30,sw162,sw2,sw5,sw33]
  | 49 => [sw0,sw1,sw30,sw2,sw48,sw5,sw33]
  | 50 => [sw0,sw1,sw30,sw2,sw49,sw5,sw33]
  | 51 => [sw0,sw1,sw26,sw110,sw3,sw5,sw33]
  | 52 => [sw0,sw1,sw26,sw108,sw2,sw3,sw5,sw33]
  | 53 => [sw0,sw1,sw26,sw108,sw3,sw5,sw33]
  | 54 => [sw0,sw1,sw26,sw2,sw109,sw3,sw5,sw33]
  | 55 => [sw0,sw1,sw26,sw2,sw109,sw5,sw33]
  | 56 => [sw0,sw1,sw26,sw287,sw2,sw3,sw5,sw33]
  | 57 => [sw0,sw1,sw26,sw288,sw2,sw3,sw5,sw33]
  | 58 => [sw0,sw1,sw111,sw26,sw2,sw3,sw5,sw33]
  | 59 => [sw0,sw1,sw111,sw2,sw3,sw5,sw33]
  | 60 => [sw0,sw1,sw26,sw71,sw3,sw21,sw5,sw33]
  | 61 => [sw0,sw1,sw26,sw71,sw2,sw3,sw5,sw136]
  | 62 => [sw0,sw1,sw26,sw2,sw49,sw3,sw5,sw136]
  | 63 => [sw0,sw1,sw26,sw126,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_st8_2 : Nat → List Nat
  | 0 => [sw0,sw1,sw26,sw126,sw3,sw5,sw33]
  | 1 => [sw0,sw1,sw26,sw2,sw99,sw3,sw5,sw33]
  | 2 => [sw0,sw1,sw26,sw2,sw99,sw5,sw33]
  | 3 => [sw0,sw1,sw26,sw70,sw2,sw35,sw3,sw5,sw33]
  | 4 => [sw0,sw1,sw26,sw2,sw35,sw3,sw5,sw33]
  | 5 => [sw1,sw26,sw70,sw2,sw35,sw3,sw5,sw33]
  | 6 => [sw1,sw26,sw2,sw35,sw3,sw5,sw33]
  | 7 => [sw0,sw1,sw26,sw2,sw51,sw3,sw5,sw33]
  | 8 => [sw0,sw26,sw70,sw2,sw51,sw3,sw5,sw33]
  | 9 => [sw0,sw26,sw2,sw51,sw3,sw5,sw33]
  | 10 => [sw0,sw1,sw26,sw2,sw52,sw3,sw5,sw33]
  | 11 => [sw0,sw1,sw70,sw2,sw52,sw3,sw5,sw33]
  | 12 => [sw0,sw1,sw2,sw52,sw3,sw5,sw33]
  | 13 => [sw0,sw1,sw26,sw70,sw71,sw3,sw5,sw33]
  | 14 => [sw0,sw1,sw26,sw70,sw2,sw49,sw3,sw5,sw33]
  | 15 => [sw0,sw1,sw293,sw26,sw2,sw3,sw5,sw33]
  | 16 => [sw0,sw1,sw293,sw2,sw3,sw5,sw33]
  | 17 => [sw0,sw1,sw26,sw71,sw2,sw37,sw3,sw5,sw33]
  | 18 => [sw0,sw1,sw26,sw2,sw37,sw3,sw5,sw33]
  | 19 => [sw1,sw26,sw71,sw2,sw37,sw3,sw5,sw33]
  | 20 => [sw1,sw26,sw2,sw37,sw3,sw5,sw33]
  | 21 => [sw0,sw1,sw26,sw2,sw54,sw3,sw5,sw33]
  | 22 => [sw0,sw26,sw71,sw2,sw54,sw3,sw5,sw33]
  | 23 => [sw0,sw26,sw2,sw54,sw3,sw5,sw33]
  | 24 => [sw0,sw1,sw26,sw2,sw55,sw3,sw5,sw33]
  | 25 => [sw0,sw1,sw71,sw2,sw55,sw3,sw5,sw33]
  | 26 => [sw0,sw1,sw2,sw55,sw3,sw5,sw33]
  | 27 => [sw0,sw1,sw26,sw71,sw2,sw48,sw3,sw5,sw33]
  | 28 => [sw0,sw1,sw26,sw71,sw2,sw49,sw3,sw5,sw33]
  | 29 => [sw0,sw1,sw26,sw71,sw2,sw49,sw3,sw5]
  | 30 => [sw0,sw1,sw294,sw26,sw2,sw3,sw5,sw33]
  | 31 => [sw0,sw1,sw294,sw2,sw3,sw5,sw33]
  | 32 => [sw0,sw1,sw26,sw2,sw3,sw92,sw5,sw33]
  | 33 => [sw0,sw1,sw26,sw2,sw3,sw93,sw5,sw33]
  | 34 => [sw0,sw26,sw2,sw3,sw93,sw5,sw33]
  | 35 => [sw0,sw1,sw26,sw2,sw3,sw176,sw5,sw33]
  | 36 => [sw0,sw1,sw2,sw3,sw176,sw5,sw33]
  | 37 => [sw0,sw1,sw295,sw26,sw2,sw3,sw5,sw33]
  | 38 => [sw0,sw1,sw295,sw2,sw3,sw5,sw33]
  | 39 => [sw0,sw1,sw73,sw2,sw196,sw5,sw33]
  | 40 => [sw0,sw1,sw73,sw2,sw3,sw5,sw296,sw33]
  | 41 => [sw0,sw1,sw73,sw2,sw3,sw5,sw33,sw297]
  | 42 => [sw11,sw0,sw1,sw298,sw2,sw3,sw5,sw33]
  | 43 => [sw11,sw0,sw1,sw299,sw2,sw3,sw5,sw33]
  | 44 => [sw0,sw1,sw73,sw144,sw3,sw5,sw33]
  | 45 => [sw0,sw1,sw73,sw2,sw3,sw5,sw151,sw33]
  | 46 => [sw0,sw1,sw73,sw2,sw3,sw5,sw33,sw152]
  | 47 => [sw0,sw1,sw73,sw2,sw3,sw5,sw153,sw33]
  | 48 => [sw0,sw73,sw2,sw3,sw5,sw153,sw33]
  | 49 => [sw0,sw1,sw73,sw2,sw3,sw5,sw33,sw154]
  | 50 => [sw0,sw73,sw2,sw3,sw5,sw33,sw154]
  | 51 => [sw0,sw1,sw298,sw73,sw2,sw3,sw5,sw33]
  | 52 => [sw0,sw1,sw298,sw2,sw3,sw5,sw33]
  | 53 => [sw0,sw1,sw59,sw60,sw2,sw3,sw5,sw33]
  | 54 => [sw0,sw1,sw73,sw2,sw3,sw5,sw300,sw33]
  | 55 => [sw0,sw1,sw188,sw73,sw2,sw3,sw5,sw33]
  | 56 => [sw0,sw1,sw188,sw2,sw3,sw5,sw33]
  | 57 => [sw0,sw1,sw73,sw2,sw3,sw5,sw33,sw301]
  | 58 => [sw0,sw1,sw73,sw2,sw48,sw3,sw5,sw33]
  | 59 => [sw0,sw1,sw73,sw2,sw49,sw3,sw5,sw33]
  | 60 => [sw0,sw1,sw73,sw2,sw3,sw302,sw5,sw33]
  | 61 => [sw0,sw1,sw73,sw2,sw3,sw5,sw33,sw136]
  | 62 => [sw0,sw1,sw303,sw2,sw3,sw5,sw33]
  | 63 => [sw0,sw1,sw2,sw304,sw3,sw5,sw193]
  | _ => []
noncomputable def s29_st8_3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw305,sw5,sw193]
  | 1 => [sw11,sw0,sw306,sw1,sw2,sw196,sw5,sw33]
  | 2 => [sw0,sw1,sw2,sw144,sw3,sw5,sw193]
  | 3 => [sw0,sw1,sw2,sw3,sw23,sw5,sw193]
  | 4 => [sw0,sw199,sw1,sw2,sw3,sw5,sw193]
  | 5 => [sw0,sw1,sw2,sw19,sw3,sw5,sw193]
  | 6 => [sw0,sw14,sw1,sw2,sw3,sw5,sw193]
  | 7 => [sw0,sw1,sw2,sw3,sw20,sw5,sw193]
  | 8 => [sw0,sw1,sw162,sw2,sw3,sw5,sw193]
  | 9 => [sw0,sw1,sw2,sw3,sw21,sw5,sw193]
  | 10 => [sw0,sw1,sw307,sw2,sw3,sw5,sw33]
  | 11 => [sw0,sw307,sw2,sw3,sw5,sw33]
  | 12 => [sw11,sw0,sw1,sw2,sw308,sw3,sw5,sw33]
  | 13 => [sw0,sw1,sw309,sw2,sw3,sw5,sw33]
  | 14 => [sw0,sw309,sw2,sw3,sw5,sw33]
  | 15 => [sw310,sw0,sw306,sw1,sw2,sw3,sw5,sw33]
  | 16 => [sw11,sw0,sw306,sw1,sw144,sw3,sw5,sw33]
  | 17 => [sw11,sw0,sw311,sw1,sw144,sw3,sw5,sw33]
  | 18 => [sw11,sw0,sw1,sw2,sw103,sw3,sw5,sw33]
  | 19 => [sw11,sw0,sw1,sw2,sw103,sw5,sw33]
  | 20 => [sw11,sw0,sw1,sw312,sw2,sw3,sw5,sw33]
  | 21 => [sw0,sw1,sw312,sw2,sw3,sw5,sw33]
  | 22 => [sw11,sw0,sw1,sw17,sw2,sw3,sw5,sw33]
  | 23 => [sw11,sw0,sw1,sw313,sw2,sw3,sw5,sw33]
  | 24 => [sw0,sw1,sw192,sw2,sw3,sw5,sw33]
  | 25 => [sw11,sw0,sw1,sw203,sw2,sw3,sw5,sw33]
  | 26 => [sw11,sw0,sw1,sw2,sw3,sw5,sw197]
  | 27 => [sw11,sw0,sw1,sw2,sw221,sw3,sw5,sw33]
  | 28 => [sw0,sw1,sw204,sw2,sw3,sw5,sw33]
  | 29 => [sw11,sw0,sw1,sw205,sw2,sw3,sw5,sw33]
  | 30 => [sw11,sw0,sw1,sw2,sw3,sw314,sw5,sw33]
  | 31 => [sw0,sw1,sw71,sw2,sw315,sw3,sw5,sw33]
  | 32 => [sw0,sw1,sw2,sw315,sw3,sw5,sw33]
  | 33 => [sw11,sw0,sw1,sw2,sw3,sw32,sw5,sw33]
  | 34 => [sw11,sw0,sw1,sw2,sw3,sw122,sw5,sw33]
  | 35 => [sw0,sw1,sw2,sw3,sw316,sw5,sw33]
  | 36 => [sw11,sw0,sw1,sw2,sw99,sw5,sw33]
  | 37 => [sw0,sw1,sw209,sw144,sw3,sw5,sw33]
  | 38 => [sw0,sw1,sw2,sw35,sw3,sw5,sw33]
  | 39 => [sw0,sw1,sw2,sw97,sw3,sw5,sw151]
  | 40 => [sw0,sw1,sw63,sw2,sw3,sw5,sw151,sw33]
  | 41 => [sw0,sw1,sw2,sw144,sw3,sw116,sw33]
  | 42 => [sw83,sw0,sw1,sw209,sw2,sw3,sw5,sw33]
  | 43 => [sw83,sw0,sw1,sw2,sw103,sw5,sw33]
  | 44 => [sw0,sw1,sw242,sw144,sw3,sw5,sw33]
  | 45 => [sw0,sw1,sw2,sw97,sw3,sw5,sw152]
  | 46 => [sw0,sw1,sw2,sw37,sw3,sw5,sw33]
  | 47 => [sw0,sw1,sw195,sw2,sw3,sw5,sw151,sw33]
  | 48 => [sw1,sw195,sw2,sw3,sw5,sw151,sw33]
  | 49 => [sw0,sw1,sw2,sw144,sw3,sw5,sw197]
  | 50 => [sw0,sw199,sw1,sw2,sw103,sw3,sw5,sw33]
  | 51 => [sw0,sw199,sw1,sw2,sw103,sw5,sw33]
  | 52 => [sw0,sw1,sw2,sw317,sw3,sw5,sw33]
  | 53 => [sw0,sw1,sw2,sw97,sw3,sw5,sw153]
  | 54 => [sw0,sw1,sw17,sw2,sw3,sw5,sw151,sw33]
  | 55 => [sw1,sw17,sw2,sw3,sw5,sw151,sw33]
  | 56 => [sw0,sw14,sw1,sw209,sw2,sw3,sw5,sw33]
  | 57 => [sw0,sw14,sw1,sw2,sw103,sw5,sw33]
  | 58 => [sw0,sw1,sw2,sw97,sw3,sw5,sw154]
  | 59 => [sw0,sw1,sw2,sw155,sw3,sw5,sw33]
  | 60 => [sw0,sw1,sw2,sw318,sw3,sw5,sw33]
  | 61 => [sw0,sw1,sw2,sw97,sw37,sw3,sw5,sw33]
  | 62 => [sw0,sw1,sw2,sw97,sw127,sw3,sw5,sw33]
  | 63 => [sw0,sw1,sw2,sw127,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_st8_4 : Nat → List Nat
  | 0 => [sw0,sw1,sw162,sw2,sw103,sw5,sw33]
  | 1 => [sw0,sw1,sw2,sw97,sw3,sw5,sw136]
  | 2 => [sw0,sw1,sw2,sw97,sw37,sw3,sw5]
  | 3 => [sw0,sw319,sw1,sw2,sw97,sw3,sw5]
  | 4 => [sw0,sw1,sw2,sw97,sw127,sw3,sw5]
  | 5 => [sw0,sw1,sw95,sw2,sw103,sw5,sw33]
  | 6 => [sw0,sw1,sw2,sw97,sw3,sw5,sw129]
  | 7 => [sw0,sw1,sw126,sw144,sw3,sw5,sw33]
  | 8 => [sw0,sw1,sw2,sw164,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw2,sw144,sw99,sw5,sw33]
  | 10 => [sw0,sw1,sw63,sw219,sw3,sw5,sw33]
  | 11 => [sw0,sw1,sw63,sw2,sw3,sw5,sw320,sw33]
  | 12 => [sw0,sw1,sw63,sw2,sw3,sw5,sw33,sw321]
  | 13 => [sw83,sw0,sw1,sw322,sw2,sw3,sw5,sw33]
  | 14 => [sw83,sw0,sw1,sw63,sw2,sw48,sw5,sw33]
  | 15 => [sw0,sw1,sw63,sw2,sw23,sw5,sw33]
  | 16 => [sw0,sw1,sw63,sw2,sw3,sw5,sw33,sw152]
  | 17 => [sw0,sw1,sw63,sw2,sw3,sw5,sw153,sw33]
  | 18 => [sw0,sw63,sw2,sw3,sw5,sw153,sw33]
  | 19 => [sw0,sw1,sw63,sw2,sw3,sw5,sw33,sw154]
  | 20 => [sw0,sw63,sw2,sw3,sw5,sw33,sw154]
  | 21 => [sw0,sw1,sw322,sw63,sw2,sw3,sw5,sw33]
  | 22 => [sw0,sw1,sw30,sw2,sw3,sw5,sw33]
  | 23 => [sw0,sw1,sw222,sw223,sw2,sw3,sw5,sw33]
  | 24 => [sw0,sw1,sw63,sw2,sw3,sw5,sw323,sw33]
  | 25 => [sw0,sw1,sw224,sw223,sw2,sw3,sw5,sw33]
  | 26 => [sw0,sw1,sw224,sw2,sw3,sw5,sw33]
  | 27 => [sw0,sw1,sw63,sw2,sw3,sw5,sw33,sw324]
  | 28 => [sw0,sw1,sw63,sw70,sw2,sw3,sw5,sw33]
  | 29 => [sw0,sw1,sw63,sw71,sw2,sw3,sw5,sw33]
  | 30 => [sw0,sw1,sw63,sw2,sw48,sw3,sw5,sw33]
  | 31 => [sw0,sw1,sw63,sw2,sw48,sw5,sw33]
  | 32 => [sw0,sw1,sw63,sw2,sw49,sw3,sw5,sw33]
  | 33 => [sw0,sw1,sw63,sw2,sw3,sw302,sw5,sw33]
  | 34 => [sw0,sw1,sw63,sw2,sw3,sw5,sw33,sw136]
  | 35 => [sw0,sw1,sw2,sw325,sw3,sw116,sw33]
  | 36 => [sw0,sw1,sw2,sw3,sw326,sw116,sw33]
  | 37 => [sw83,sw0,sw1,sw219,sw48,sw5,sw33]
  | 38 => [sw0,sw1,sw2,sw3,sw23,sw116,sw33]
  | 39 => [sw0,sw199,sw1,sw2,sw3,sw116,sw33]
  | 40 => [sw0,sw1,sw2,sw19,sw3,sw116,sw33]
  | 41 => [sw0,sw14,sw1,sw2,sw3,sw116,sw33]
  | 42 => [sw0,sw1,sw2,sw3,sw20,sw116,sw33]
  | 43 => [sw0,sw1,sw162,sw2,sw3,sw116,sw33]
  | 44 => [sw0,sw1,sw2,sw3,sw21,sw116,sw33]
  | 45 => [sw0,sw1,sw71,sw2,sw3,sw116]
  | 46 => [sw0,sw1,sw232,sw2,sw3,sw5,sw33]
  | 47 => [sw0,sw232,sw2,sw3,sw5,sw33]
  | 48 => [sw327,sw0,sw1,sw71,sw2,sw3,sw5]
  | 49 => [sw83,sw0,sw306,sw1,sw2,sw23,sw5,sw33]
  | 50 => [sw83,sw0,sw311,sw1,sw2,sw23,sw5,sw33]
  | 51 => [sw83,sw0,sw1,sw2,sw220,sw5,sw33]
  | 52 => [sw83,sw0,sw1,sw242,sw2,sw3,sw5,sw33]
  | 53 => [sw83,sw0,sw1,sw131,sw2,sw3,sw5,sw33]
  | 54 => [sw0,sw1,sw131,sw2,sw3,sw5,sw33]
  | 55 => [sw83,sw0,sw1,sw195,sw2,sw3,sw5,sw33]
  | 56 => [sw83,sw0,sw199,sw1,sw2,sw48,sw5,sw33]
  | 57 => [sw83,sw0,sw1,sw17,sw2,sw3,sw5,sw33]
  | 58 => [sw0,sw1,sw233,sw2,sw3,sw5,sw33]
  | 59 => [sw83,sw0,sw1,sw203,sw2,sw3,sw5,sw33]
  | 60 => [sw83,sw0,sw1,sw2,sw3,sw5,sw197]
  | 61 => [sw83,sw0,sw1,sw256,sw2,sw3,sw5,sw33]
  | 62 => [sw83,sw0,sw1,sw2,sw221,sw5,sw33]
  | 63 => [sw0,sw1,sw234,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_st8_5 : Nat → List Nat
  | 0 => [sw83,sw0,sw1,sw205,sw2,sw3,sw5,sw33]
  | 1 => [sw83,sw0,sw1,sw71,sw2,sw3,sw5,sw154]
  | 2 => [sw83,sw0,sw1,sw264,sw2,sw3,sw5,sw33]
  | 3 => [sw83,sw0,sw1,sw2,sw134,sw5,sw33]
  | 4 => [sw0,sw1,sw2,sw165,sw3,sw5,sw33]
  | 5 => [sw83,sw0,sw1,sw2,sw35,sw3,sw5,sw33]
  | 6 => [sw83,sw0,sw1,sw2,sw51,sw3,sw5,sw33]
  | 7 => [sw83,sw0,sw1,sw70,sw2,sw48,sw33]
  | 8 => [sw0,sw1,sw2,sw166,sw3,sw5,sw33]
  | 9 => [sw83,sw0,sw1,sw2,sw37,sw3,sw5,sw33]
  | 10 => [sw83,sw0,sw1,sw2,sw54,sw3,sw5,sw33]
  | 11 => [sw83,sw0,sw1,sw2,sw3,sw32,sw5,sw33]
  | 12 => [sw83,sw0,sw1,sw2,sw3,sw122,sw5,sw33]
  | 13 => [sw83,sw0,sw1,sw2,sw48,sw32,sw5,sw33]
  | 14 => [sw83,sw0,sw1,sw2,sw32,sw5,sw33]
  | 15 => [sw83,sw0,sw1,sw2,sw48,sw122,sw5,sw33]
  | 16 => [sw83,sw0,sw1,sw2,sw48,sw33,sw136]
  | 17 => [sw83,sw0,sw1,sw126,sw2,sw3,sw5,sw33]
  | 18 => [sw83,sw0,sw1,sw126,sw3,sw5,sw33]
  | 19 => [sw83,sw0,sw1,sw2,sw99,sw5,sw33]
  | 20 => [sw0,sw1,sw2,sw240,sw23,sw5,sw33]
  | 21 => [sw0,sw1,sw2,sw3,sw92,sw5,sw33]
  | 22 => [sw0,sw1,sw195,sw2,sw3,sw5,sw33,sw152]
  | 23 => [sw1,sw195,sw2,sw3,sw5,sw33,sw152]
  | 24 => [sw0,sw1,sw2,sw3,sw23,sw5,sw197]
  | 25 => [sw0,sw199,sw1,sw2,sw240,sw3,sw5,sw33]
  | 26 => [sw0,sw1,sw2,sw328,sw3,sw5,sw33]
  | 27 => [sw0,sw1,sw17,sw2,sw3,sw5,sw33,sw152]
  | 28 => [sw0,sw14,sw1,sw242,sw2,sw3,sw5,sw33]
  | 29 => [sw0,sw14,sw1,sw2,sw240,sw5,sw33]
  | 30 => [sw0,sw1,sw2,sw3,sw329,sw5,sw33]
  | 31 => [sw0,sw1,sw2,sw330,sw3,sw5,sw33]
  | 32 => [sw0,sw1,sw242,sw3,sw21,sw5,sw33]
  | 33 => [sw0,sw1,sw2,sw3,sw331,sw5,sw33]
  | 34 => [sw0,sw1,sw2,sw240,sw21,sw5,sw33]
  | 35 => [sw0,sw1,sw126,sw3,sw23,sw5,sw33]
  | 36 => [sw0,sw1,sw2,sw99,sw23,sw5,sw33]
  | 37 => [sw0,sw1,sw2,sw3,sw332,sw5,sw33]
  | 38 => [sw0,sw1,sw244,sw195,sw2,sw3,sw5,sw33]
  | 39 => [sw0,sw1,sw244,sw2,sw3,sw5,sw33]
  | 40 => [sw0,sw1,sw211,sw203,sw2,sw3,sw5,sw33]
  | 41 => [sw0,sw1,sw195,sw2,sw3,sw5,sw333,sw33]
  | 42 => [sw0,sw1,sw163,sw195,sw2,sw3,sw5,sw33]
  | 43 => [sw0,sw1,sw163,sw2,sw3,sw5,sw33]
  | 44 => [sw0,sw1,sw195,sw2,sw3,sw5,sw33,sw248]
  | 45 => [sw0,sw1,sw195,sw2,sw48,sw3,sw5,sw33]
  | 46 => [sw0,sw1,sw195,sw2,sw49,sw3,sw5,sw33]
  | 47 => [sw0,sw1,sw195,sw2,sw3,sw302,sw5,sw33]
  | 48 => [sw0,sw1,sw195,sw2,sw3,sw5,sw33,sw136]
  | 49 => [sw0,sw1,sw162,sw2,sw3,sw5,sw197]
  | 50 => [sw0,sw1,sw2,sw3,sw21,sw5,sw197]
  | 51 => [sw0,sw199,sw1,sw2,sw3,sw32,sw5,sw33]
  | 52 => [sw0,sw1,sw71,sw2,sw334,sw3,sw5,sw33]
  | 53 => [sw0,sw1,sw2,sw334,sw3,sw5,sw33]
  | 54 => [sw0,sw199,sw1,sw2,sw48,sw3,sw33,sw136]
  | 55 => [sw0,sw199,sw1,sw2,sw3,sw92,sw5,sw33]
  | 56 => [sw0,sw1,sw2,sw3,sw335,sw5,sw33]
  | 57 => [sw265,sw0,sw306,sw1,sw2,sw3,sw5,sw33]
  | 58 => [sw0,sw199,sw1,sw2,sw99,sw3,sw5,sw33]
  | 59 => [sw0,sw199,sw1,sw2,sw99,sw5,sw33]
  | 60 => [sw0,sw1,sw256,sw19,sw3,sw5,sw33]
  | 61 => [sw0,sw1,sw2,sw51,sw3,sw5,sw33]
  | 62 => [sw0,sw1,sw264,sw19,sw3,sw5,sw33]
  | 63 => [sw0,sw1,sw2,sw230,sw3,sw5,sw154]
  | _ => []
noncomputable def s29_st8_6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw54,sw3,sw5,sw33]
  | 1 => [sw0,sw1,sw2,sw157,sw3,sw5,sw33]
  | 2 => [sw0,sw1,sw256,sw3,sw21,sw5,sw33]
  | 3 => [sw0,sw1,sw2,sw230,sw255,sw3,sw5,sw33]
  | 4 => [sw0,sw1,sw2,sw255,sw3,sw5,sw33]
  | 5 => [sw0,sw1,sw2,sw230,sw54,sw3,sw5,sw33]
  | 6 => [sw0,sw1,sw2,sw230,sw3,sw5,sw136]
  | 7 => [sw0,sw1,sw126,sw19,sw3,sw5,sw33]
  | 8 => [sw0,sw1,sw2,sw336,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw2,sw19,sw99,sw5,sw33]
  | 10 => [sw0,sw1,sw337,sw17,sw2,sw3,sw5,sw33]
  | 11 => [sw0,sw1,sw214,sw205,sw2,sw3,sw5,sw33]
  | 12 => [sw0,sw1,sw17,sw2,sw3,sw5,sw338,sw33]
  | 13 => [sw0,sw1,sw239,sw205,sw2,sw3,sw5,sw33]
  | 14 => [sw0,sw1,sw239,sw2,sw3,sw5,sw33]
  | 15 => [sw0,sw1,sw17,sw2,sw3,sw5,sw33,sw339]
  | 16 => [sw0,sw1,sw17,sw70,sw2,sw3,sw5,sw33]
  | 17 => [sw0,sw1,sw17,sw71,sw2,sw3,sw5,sw33]
  | 18 => [sw0,sw1,sw17,sw2,sw48,sw3,sw5,sw33]
  | 19 => [sw0,sw1,sw17,sw2,sw49,sw3,sw5,sw33]
  | 20 => [sw0,sw1,sw17,sw2,sw3,sw302,sw5,sw33]
  | 21 => [sw0,sw1,sw17,sw2,sw3,sw5,sw33,sw136]
  | 22 => [sw0,sw14,sw1,sw2,sw35,sw3,sw5,sw33]
  | 23 => [sw0,sw1,sw2,sw340,sw3,sw5,sw33]
  | 24 => [sw0,sw14,sw1,sw2,sw37,sw3,sw5,sw33]
  | 25 => [sw0,sw1,sw2,sw341,sw3,sw5,sw33]
  | 26 => [sw0,sw14,sw1,sw2,sw3,sw32,sw5,sw33]
  | 27 => [sw0,sw14,sw1,sw2,sw3,sw92,sw5,sw33]
  | 28 => [sw265,sw0,sw311,sw1,sw2,sw3,sw5,sw33]
  | 29 => [sw0,sw14,sw1,sw126,sw2,sw3,sw5,sw33]
  | 30 => [sw0,sw14,sw1,sw126,sw3,sw5,sw33]
  | 31 => [sw0,sw14,sw1,sw2,sw99,sw5,sw33]
  | 32 => [sw168,sw0,sw1,sw2,sw48,sw5,sw33]
  | 33 => [sw0,sw1,sw2,sw134,sw20,sw5,sw33]
  | 34 => [sw0,sw1,sw2,sw3,sw93,sw5,sw33]
  | 35 => [sw0,sw1,sw71,sw2,sw37,sw3,sw5,sw154]
  | 36 => [sw0,sw1,sw2,sw37,sw3,sw5,sw154]
  | 37 => [sw0,sw1,sw71,sw2,sw54,sw3,sw5,sw154]
  | 38 => [sw0,sw1,sw71,sw3,sw21,sw5,sw154]
  | 39 => [sw0,sw1,sw71,sw2,sw134,sw3,sw5]
  | 40 => [sw0,sw1,sw2,sw161,sw3,sw5,sw33]
  | 41 => [sw0,sw1,sw264,sw3,sw21,sw5,sw33]
  | 42 => [sw0,sw1,sw2,sw3,sw342,sw5,sw33]
  | 43 => [sw0,sw1,sw2,sw134,sw21,sw5,sw33]
  | 44 => [sw0,sw1,sw126,sw3,sw20,sw5,sw33]
  | 45 => [sw0,sw1,sw2,sw99,sw20,sw5,sw33]
  | 46 => [sw0,sw1,sw2,sw3,sw343,sw5,sw33]
  | 47 => [sw0,sw1,sw2,sw114,sw3,sw5,sw33]
  | 48 => [sw0,sw1,sw2,sw177,sw3,sw5,sw33]
  | 49 => [sw0,sw1,sw2,sw179,sw3,sw5,sw33]
  | 50 => [sw0,sw1,sw2,sw180,sw3,sw5,sw33]
  | 51 => [sw0,sw1,sw288,sw2,sw3,sw5,sw136]
  | 52 => [sw0,sw1,sw162,sw2,sw99,sw5,sw33]
  | 53 => [sw0,sw1,sw135,sw2,sw3,sw5,sw33]
  | 54 => [sw265,sw0,sw1,sw2,sw48,sw5,sw33]
  | 55 => [sw0,sw1,sw71,sw37,sw3,sw21,sw5,sw33]
  | 56 => [sw0,sw1,sw2,sw3,sw32,sw33,sw136]
  | 57 => [sw0,sw1,sw71,sw54,sw3,sw21,sw5,sw33]
  | 58 => [sw0,sw1,sw71,sw2,sw48,sw3,sw136]
  | 59 => [sw0,sw1,sw71,sw49,sw21,sw5,sw33]
  | 60 => [sw0,sw1,sw71,sw49,sw21,sw5]
  | 61 => [sw0,sw1,sw71,sw3,sw123,sw5,sw33]
  | 62 => [sw0,sw1,sw71,sw3,sw123,sw33]
  | 63 => [sw0,sw1,sw71,sw3,sw21,sw5,sw136]
  | _ => []
noncomputable def s29_st8_7 : Nat → List Nat
  | 0 => [sw0,sw1,sw71,sw2,sw37,sw3,sw5,sw136]
  | 1 => [sw0,sw1,sw2,sw37,sw3,sw5,sw136]
  | 2 => [sw0,sw1,sw71,sw2,sw54,sw3,sw5,sw136]
  | 3 => [sw0,sw1,sw2,sw54,sw3,sw5,sw136]
  | 4 => [sw0,sw1,sw71,sw2,sw99,sw3,sw5]
  | 5 => [sw0,sw1,sw71,sw2,sw99,sw5]
  | 6 => [sw0,sw1,sw2,sw3,sw92,sw5,sw136]
  | 7 => [sw0,sw1,sw2,sw3,sw93,sw5,sw136]
  | 8 => [sw0,sw1,sw2,sw49,sw21,sw5,sw136]
  | 9 => [sw0,sw1,sw126,sw2,sw49,sw3,sw5]
  | 10 => [sw0,sw1,sw126,sw49,sw3,sw5]
  | 11 => [sw0,sw1,sw2,sw182,sw3,sw5,sw33]
  | 12 => [sw0,sw1,sw2,sw183,sw3,sw5,sw33]
  | 13 => [sw0,sw1,sw126,sw3,sw21,sw5,sw33]
  | 14 => [sw0,sw1,sw126,sw182,sw3,sw5,sw33]
  | 15 => [sw0,sw1,sw126,sw183,sw3,sw5,sw33]
  | 16 => [sw0,sw1,sw126,sw3,sw273,sw5,sw33]
  | 17 => [sw0,sw1,sw2,sw3,sw271,sw5,sw33]
  | 18 => [sw0,sw1,sw2,sw3,sw270,sw5,sw33]
  | 19 => [sw0,sw1,sw2,sw99,sw21,sw5,sw33]
  | 20 => [sw344,sw0,sw1,sw2,sw99,sw5,sw33]
  | 21 => [sw0,sw1,sw2,sw99,sw271,sw5,sw33]
  | 22 => [sw0,sw345,sw1,sw2,sw99,sw5,sw33]
  | 23 => [sw0,sw1,sw2,sw99,sw270,sw5,sw33]
  | 24 => [sw0,sw1,sw346,sw2,sw99,sw5,sw33]
  | 25 => [sw0,sw1,sw2,sw99,sw272,sw5,sw33]
  | 26 => [sw0,sw1,sw2,sw3,sw268,sw5,sw33]
  | 27 => [sw0,sw1,sw2,sw35,sw51,sw3,sw5,sw33]
  | 28 => [sw0,sw185,sw1,sw2,sw35,sw3,sw5,sw33]
  | 29 => [sw0,sw1,sw2,sw35,sw52,sw3,sw5,sw33]
  | 30 => [sw0,sw1,sw2,sw347,sw35,sw3,sw5,sw33]
  | 31 => [sw0,sw1,sw2,sw347,sw3,sw5,sw33]
  | 32 => [sw0,sw1,sw2,sw35,sw49,sw3,sw5,sw33]
  | 33 => [sw348,sw0,sw1,sw70,sw2,sw3,sw5,sw33]
  | 34 => [sw348,sw0,sw1,sw2,sw51,sw3,sw5,sw33]
  | 35 => [sw0,sw1,sw2,sw51,sw52,sw3,sw5,sw33]
  | 36 => [sw0,sw1,sw2,sw349,sw51,sw3,sw5,sw33]
  | 37 => [sw0,sw1,sw2,sw349,sw3,sw5,sw33]
  | 38 => [sw0,sw1,sw2,sw51,sw49,sw3,sw5,sw33]
  | 39 => [sw0,sw1,sw70,sw71,sw48,sw3,sw33]
  | 40 => [sw0,sw1,sw70,sw71,sw49,sw3,sw5]
  | 41 => [sw0,sw1,sw70,sw2,sw3,sw92,sw5,sw33]
  | 42 => [sw0,sw1,sw70,sw2,sw3,sw93,sw5,sw33]
  | 43 => [sw0,sw1,sw2,sw3,sw281,sw5,sw33]
  | 44 => [sw0,sw1,sw350,sw2,sw3,sw5,sw33]
  | 45 => [sw0,sw1,sw2,sw37,sw54,sw3,sw5,sw33]
  | 46 => [sw0,sw1,sw351,sw2,sw48,sw3,sw5,sw33]
  | 47 => [sw0,sw1,sw71,sw2,sw97,sw37,sw3,sw5]
  | 48 => [sw0,sw1,sw71,sw2,sw37,sw49,sw3,sw5]
  | 49 => [sw0,sw186,sw1,sw2,sw37,sw3,sw5,sw33]
  | 50 => [sw0,sw1,sw2,sw37,sw55,sw3,sw5,sw33]
  | 51 => [sw0,sw1,sw2,sw352,sw37,sw3,sw5,sw33]
  | 52 => [sw0,sw1,sw2,sw352,sw3,sw5,sw33]
  | 53 => [sw0,sw1,sw351,sw2,sw3,sw32,sw5,sw33]
  | 54 => [sw0,sw1,sw71,sw2,sw3,sw32,sw5,sw33]
  | 55 => [sw0,sw1,sw2,sw37,sw49,sw3,sw5,sw33]
  | 56 => [sw353,sw0,sw1,sw71,sw2,sw3,sw5,sw33]
  | 57 => [sw0,sw1,sw269,sw2,sw48,sw3,sw5,sw33]
  | 58 => [sw0,sw1,sw71,sw2,sw54,sw49,sw3,sw5]
  | 59 => [sw353,sw0,sw1,sw2,sw54,sw3,sw5,sw33]
  | 60 => [sw0,sw1,sw2,sw54,sw55,sw3,sw5,sw33]
  | 61 => [sw0,sw1,sw2,sw354,sw54,sw3,sw5,sw33]
  | 62 => [sw0,sw1,sw2,sw354,sw3,sw5,sw33]
  | 63 => [sw0,sw1,sw269,sw2,sw3,sw122,sw5,sw33]
  | _ => []
noncomputable def s29_st8_8 : Nat → List Nat
  | 0 => [sw0,sw1,sw71,sw2,sw3,sw122,sw5,sw33]
  | 1 => [sw0,sw1,sw2,sw54,sw49,sw3,sw5,sw33]
  | 2 => [sw0,sw1,sw2,sw3,sw96,sw5,sw33]
  | 3 => [sw0,sw1,sw71,sw2,sw48,sw49,sw5]
  | 4 => [sw0,sw1,sw71,sw2,sw3,sw92,sw5,sw33]
  | 5 => [sw0,sw1,sw71,sw2,sw3,sw93,sw5,sw33]
  | 6 => [sw0,sw1,sw71,sw2,sw49,sw3,sw92,sw5]
  | 7 => [sw0,sw1,sw71,sw2,sw49,sw3,sw93,sw5]
  | 8 => [sw0,sw1,sw71,sw2,sw3,sw93,sw5]
  | 9 => [sw0,sw1,sw355,sw2,sw3,sw5,sw33]
  | 10 => [sw0,sw1,sw232,sw2,sw49,sw3,sw5,sw33]
  | 11 => [sw0,sw232,sw2,sw49,sw3,sw5,sw33]
  | 12 => [sw0,sw356,sw1,sw2,sw3,sw92,sw5,sw33]
  | 13 => [sw0,sw1,sw288,sw2,sw3,sw92,sw5,sw33]
  | 14 => [sw0,sw357,sw1,sw2,sw3,sw92,sw5,sw33]
  | 15 => [sw0,sw1,sw358,sw2,sw3,sw92,sw5,sw33]
  | 16 => [sw0,sw1,sw359,sw2,sw49,sw3,sw5,sw33]
  | 17 => [sw0,sw1,sw288,sw2,sw3,sw93,sw5,sw33]
  | 18 => [sw0,sw1,sw360,sw2,sw3,sw93,sw5,sw33]
  | 19 => [sw0,sw1,sw2,sw179,sw49,sw3,sw5,sw33]
  | 20 => [sw0,sw1,sw2,sw180,sw49,sw3,sw5,sw33]
  | 21 => [sw0,sw1,sw361,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_st8 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s29_st8_0 (i % 64)
  | 1 => s29_st8_1 (i % 64)
  | 2 => s29_st8_2 (i % 64)
  | 3 => s29_st8_3 (i % 64)
  | 4 => s29_st8_4 (i % 64)
  | 5 => s29_st8_5 (i % 64)
  | 6 => s29_st8_6 (i % 64)
  | 7 => s29_st8_7 (i % 64)
  | 8 => s29_st8_8 (i % 64)
  | _ => []
noncomputable def s29_h8_0 : Nat → List (List Nat)
  | 0 => [[2,3],[2],[],[2],[2],[2],[3],[3],[3],[3],[3],[],[3],[3],[3],[3,4],[3,5],[3,6,10000],[4],[4],[5]]
  | 1 => [[2],[2],[2],[],[2],[2],[4],[4],[4,0],[7],[7],[4],[4],[4],[4],[],[4],[4],[4,8],[4,6],[8]]
  | 2 => [[3,4],[4],[4],[4],[4],[4],[3,4],[3],[3,4],[3,10],[3,10],[],[],[4,11],[4,6],[3],[4],[4],[4],[4],[11]]
  | 3 => [[3],[3],[4],[3,2],[4],[4],[3],[3],[3],[3],[3],[3],[],[3],[3,12],[],[4,13],[4,11],[3,13,10064],[3,6,10128],[11]]
  | 4 => [[2,3],[2],[],[2],[2],[2],[3],[3],[3],[3],[3],[],[3],[3],[3],[3,4],[3,15],[3,16,10192],[4],[4],[16]]
  | 5 => [[2],[2],[2],[],[2],[2],[4],[4],[4,0],[7],[7],[4],[4],[4],[4],[],[4],[4],[4,15],[4,12],[12]]
  | 6 => [[3,4],[4],[4],[4],[4],[4],[3,4],[3],[3,4],[3,10],[3,10],[],[],[4,15],[4,18],[3],[4],[4],[4],[4],[18]]
  | 7 => [[3],[3],[4],[3,2],[4],[4],[3],[3],[3],[3],[3],[3],[],[3],[3,12],[],[4,19],[4,12],[3,15,10257],[3,12,10320],[12]]
  | 8 => [[],[2],[],[2],[2],[2],[3,10384],[3,0],[4],[2001,21],[2002,12],[],[3],[3],[3],[3,4],[3],[3,10448,10512],[4],[4],[23]]
  | 9 => [[],[0,4],[],[4],[4],[4],[4],[2,0,24],[],[4,10384],[4],[2003],[4],[],[],[4],[2004,21],[2005,12],[4],[4],[10576],[],[4],[10640],[10704],[],[],[]]
  | 10 => [[],[0,4],[],[4],[4],[4],[4],[2,4],[],[4],[4],[2012],[4],[],[4],[],[2013,21],[12],[4],[4],[],[],[4],[],[],[2014],[12],[]]
  | 11 => [[],[],[0,4,2014,10768],[4],[4],[4],[4],[],[2,4,2002,10832],[3],[4],[21],[4],[2004,26],[10640],[],[10641],[],[],[4],[],[23],[],[],[23],[4],[],[]]
  | 12 => [[],[],[0,4,2004,10896],[4],[4],[4],[4],[],[2,4,2001,10960],[3],[4],[23],[4],[2005,26],[10704],[],[],[2016],[],[4],[23],[],[4],[23],[],[],[4],[12]]
  | 13 => [[],[],[0,4,28],[4,28],[4,20],[4,5],[4,9],[4],[2,4],[4],[],[],[],[0,25],[25],[],[],[],[],[4],[3,2],[23],[],[],[23],[],[],[]]
  | 14 => [[],[],[3,1],[0,3,16],[3,4,27],[3,6],[3,12,16],[4,3,10448],[],[2,4],[],[],[4],[],[0,3],[],[],[3],[3],[3],[],[3],[4],[23],[],[],[4],[23]]
  | 15 => [[],[],[3,1],[3,11024,10192],[3,4,27],[3,6,10000],[3,4,10512],[3],[4],[4],[4],[3],[3],[3],[3],[3],[3],[3],[4],[2001],[4]]
  | 16 => [[],[],[0,4,29],[4,29],[4,20],[4,9],[4,9],[4],[2,4],[4],[],[],[4],[0,22],[22],[],[],[12],[],[4],[23],[3,2],[4],[23],[],[],[],[12]]
  | 17 => [[],[],[0,4,30,11088],[4,27],[4,20],[4,11],[4,15],[4],[2,4],[],[],[],[],[0,10],[],[],[],[],[],[],[],[30,12],[4],[],[],[],[],[]]
  | 18 => [[],[],[0,4,30,11152],[4,27],[4,20],[4,6],[4,12,18],[4],[2,4],[],[],[],[],[0,10],[],[],[],[],[],[],[30,21],[],[4],[],[],[],[],[12]]
  | 19 => [[],[],[6,12,2001,11216],[11,12,31,32],[12,33],[12,6],[12,6],[12],[12],[],[],[12],[4,12],[22],[],[],[],[12],[],[12],[23],[],[12],[23],[12],[12],[12,11280],[]]
  | 20 => [[],[],[0,11,12,30,11344],[12,30,32],[12,20],[12,5],[6,12,9],[12],[2,12],[12],[],[],[],[0,22],[22],[],[],[12],[],[12],[3,21],[3,12],[12],[21],[12],[12],[12],[]]
  | 21 => [[],[],[12,11408,11473],[12,10256],[12,5],[12,9],[12],[12],[12],[12],[12],[22],[12],[21],[12],[12],[21],[12],[12],[12],[12]]
  | 22 => [[],[],[12,31,10129],[12,11537],[12,5],[12,9],[12],[12],[12],[12],[12],[22],[12],[21],[12],[12],[21],[12,11280],[12],[12],[12]]
  | 23 => [[2014],[4,2002],[],[4,5],[],[],[],[3,34],[],[3,11],[],[],[],[],[],[30,4],[],[30,23],[5,1,34],[],[],[30],[31,4],[1,34],[6,9],[35],[],[]]
  | 24 => [[3,34,10768],[4],[4,2002,5],[4],[4,21],[4,23],[3],[3,34],[3,4],[3,21],[3,23],[30,3,34],[4],[30,3],[30,11600,3],[2003,31,4],[34],[2001,6,9],[35,11601,4],[2018],[23]]
  | 25 => [[],[],[4,28],[],[4,36],[4,5],[4,15,17],[4,37,10832],[],[],[],[],[],[],[0,26],[],[],[],[4],[],[],[],[4],[3,2],[23],[],[],[]]
  | 26 => [[],[],[11,23,30,11600],[6,23,30,11665],[23,20],[15,23,6],[6,23,9],[23],[],[],[],[],[4],[],[],[],[],[23],[21,12],[4],[],[23],[],[23],[],[2017],[2018],[23]]
  | 27 => [[2004],[4,2001],[],[4,6],[],[],[4],[3,38],[],[3,6],[],[],[38],[],[],[30,4],[30,23],[],[9,1,38],[12],[30],[],[31,4],[15,6],[1,38],[],[2000],[2001]]
  | 28 => [[3,38,10896],[4],[4,2001,16],[4],[4,23],[4,12],[3],[3,38],[3,4],[3,23],[3,12,38],[30,3,38],[4,12],[30,11665,3],[30,3],[2000,31,4],[2001,15,5],[38],[11729,4],[12,11792],[23,11216]]
  | 29 => [[],[],[4,29],[],[4,39],[4,6,17],[4,12,16],[4,40,10960],[],[],[],[],[4],[],[0,26],[],[],[12],[4],[4],[],[],[4],[23],[4],[],[],[12]]
  | 30 => [[],[],[4,11729],[27],[3,11728],[20],[6],[9],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[30,2001],[4],[21],[],[3],[12],[2017],[],[],[],[12],[],[11856],[12]]
  | 31 => [[],[],[4,2000,11792],[4,27],[4,12,11920],[4,20],[4,6],[4],[],[],[4],[],[],[],[],[10],[],[],[],[3,4],[4],[23],[4],[4,12],[2018],[],[12],[11856]]
  | 32 => [[4,12],[4],[4],[4,12],[4,12],[4,12],[7,4],[7],[7,12],[7,23],[7,12],[4,12],[12,11],[2018,4],[12,11920],[12,0],[12,11921],[12],[12,15],[12,0],[12]]
  | 33 => [[2],[2],[],[2],[],[],[],[],[],[],[],[21],[12],[],[24],[41],[42,21],[2009,12],[11,3],[41],[2019,11],[11,12],[],[],[],[],[],[]]
  | 34 => [[2],[],[2],[2],[2],[2],[],[22,4],[22,4],[22,21],[22],[2020,18,4],[2020,31,4],[42,21],[43],[4],[42,4],[43],[42,4],[12],[23]]
  | 35 => [[],[4,41],[2,4,31,41],[],[4,41],[4,31],[4,12],[],[2,4],[4],[4],[],[],[3,2],[],[4],[],[],[4],[],[31],[11,12],[4],[],[],[31],[12],[]]
  | 36 => [[],[21,2019],[2,15,21,31,44],[],[21,31,46],[15,21,44],[21,15],[],[2,21],[21],[],[21],[],[3,2],[],[],[21],[],[11,1],[31],[],[11,23],[],[31],[],[31],[],[23]]
  | 37 => [[2],[],[2],[],[],[2],[],[],[],[],[25],[],[],[3],[],[11],[11,4],[],[31],[3,5],[],[],[],[],[2022],[],[],[2023],[2009,3],[11984],[],[11985],[],[],[],[]]
  | 38 => [[],[47],[25,47],[],[48],[3,48],[],[2024],[25,11],[],[2025],[3,31],[],[],[47],[],[48],[],[47],[47],[47,48,12048],[47],[],[48],[],[],[48],[48]]
  | 39 => [[2],[],[2],[],[],[],[2],[],[],[],[22],[],[],[],[3],[18],[18,4],[],[],[49],[3,12],[],[],[],[],[2026],[],[],[12112],[12176,3],[],[],[],[],[],[]]
  | 40 => [[],[50],[50],[],[],[51],[3,51],[2027],[22,18],[],[],[2027],[3,49],[],[12],[],[],[51],[],[],[50],[50,51,12240],[],[],[],[51],[48],[]]
  | 41 => [[3],[],[],[],[],[48],[2],[],[],[26],[0],[],[],[],[],[11],[0,3],[],[31],[2,5],[],[],[],[],[],[],[],[],[2020],[12304],[],[],[],[],[],[]]
  | 42 => [[3],[],[],[],[],[],[51],[2],[],[26],[0],[],[],[],[],[18],[0,3],[],[],[49],[2,12],[],[],[],[],[],[],[],[12368],[12432,3],[],[],[],[],[],[]]
  | 43 => [[4,3,10384],[2],[],[],[],[2024],[2027],[2],[],[41],[],[],[],[],[],[41],[],[],[41],[41],[2028,11],[11,18],[41],[2020],[41,12496,12560],[],[],[]]
  | 44 => [[3,41],[4,41],[],[4],[4,11],[4,18],[3,41],[3,41],[3,4],[3,11],[3,18],[],[11,4,41],[11],[11],[4,41],[41,12624],[11,41,12688],[41],[11,4],[11]]
  | 45 => [[2003],[25],[],[2024],[],[],[],[],[],[],[],[],[],[24],[],[],[],[12753],[],[24,21],[],[2030],[],[2031],[24,11],[],[],[],[45],[],[],[12816],[],[],[],[]]
  | 46 => [[21],[],[],[],[],[],[],[],[],[],[25],[],[],[],[],[11],[11,26],[],[2032],[],[],[],[],[],[12880],[],[],[],[12944,3],[13008],[],[13072],[],[],[],[13136]]
  | 47 => [[2012],[25],[],[],[2033],[],[],[],[],[],[],[],[],[55],[],[],[],[],[],[55,21],[],[],[2034],[31],[31,56],[],[],[],[],[],[],[13200],[],[],[],[]]
  | 48 => [[12],[],[],[],[],[],[],[],[],[],[22],[],[],[],[],[18],[18,26],[],[],[2035],[],[],[],[],[],[13264],[],[],[13328],[13392,3],[],[],[13456],[],[13521],[]]
  | 49 => [[4],[],[2,2009,45,12048],[2022],[],[],[],[],[0,26],[25],[],[],[],[24,11,26,45,13584],[45],[31,4],[2020,12625],[6,9],[],[45,4],[34,2],[45,12],[],[],[45],[],[],[]]
  | 50 => [[4,3,10448],[],[],[2,12176,2001,12240],[],[],[4,12112],[],[],[0,26],[],[],[3,12368],[12496,11,1],[57,6,26,2001,13648],[31,4],[31,6],[13201,6,13328,12,16],[38,2],[12],[],[41],[41],[42,21],[],[],[41],[13713,13776]]
  | 51 => [[3,4,10512],[],[4],[4,13840,13904],[4],[4,11984],[],[3],[3,13968],[3,4],[3,12304],[41,12560,12688],[14032,6,14096,14160],[41],[12817,31,13008,6],[41],[4,41],[41],[41],[14225,14288],[41]]
  | 52 => [[4],[],[60],[],[],[],[],[],[],[],[],[],[],[10],[],[11,4],[11],[31],[31],[10,11],[],[],[],[],[45,4],[],[],[],[],[],[],[13712],[],[],[],[]]
  | 53 => [[12],[],[],[],[],[48],[51],[48],[],[],[22],[],[],[],[],[11],[11,31],[],[],[12],[14353,5],[],[],[],[],[2036],[],[],[13776],[14416,3],[],[],[2037],[],[],[]]
  | 54 => [[2],[2],[],[],[2],[],[],[],[],[],[],[21],[12],[],[41],[41],[42,21],[2009],[41],[31,4],[31,21],[49,12],[],[],[],[2020],[],[]]
  | 55 => [[2],[],[2],[2],[2],[2],[],[25,4],[25,4],[25],[25,12],[2029,11,4],[2009,49,4],[44],[62],[4],[44],[62,14480],[44],[12],[23]]
  | 56 => [[],[3,41],[2,4,20,41],[4,41],[],[4,11],[4,18],[4],[2,4],[4],[4],[],[],[4],[4],[],[],[],[],[4],[20,21],[20,12],[4],[20],[20],[14544],[],[]]
  | 57 => [[],[],[],[2,14608],[41],[],[],[],[4],[],[2009],[],[],[],[],[],[26],[],[],[],[],[20,26],[20],[],[31],[],[],[],[],[],[],[],[],[2042],[],[]]
  | 58 => [[],[],[],[2,14672],[41],[],[],[4],[4],[],[2043],[],[],[],[],[],[26],[],[],[],[],[20,26],[20],[],[],[49],[],[],[],[],[],[],[],[],[],[]]
  | 59 => [[],[],[],[41],[2,44],[],[],[],[4],[],[],[14736],[],[],[],[],[],[26],[],[],[],[],[31,26],[31,4],[31],[],[],[],[],[],[],[],[],[],[],[]]
  | 60 => [[],[2020],[],[21,41,14481],[21,44],[],[21],[4,21],[],[],[21,14800,14864],[],[],[],[],[2045],[],[],[14544,4],[31,2034],[2041,31],[23],[],[2042],[],[],[],[12]]
  | 61 => [[4],[2],[],[],[],[2033],[],[2],[],[],[41],[],[],[],[4],[],[],[],[41],[41],[31,56],[49,12],[41],[],[],[2020],[2009],[]]
  | 62 => [[4,41],[4,41],[4],[],[4,56],[4,12],[7,41],[7,4],[7,41],[7,56],[7,12],[31,4],[],[31],[31,12],[4,41],[31],[41],[31,4],[12,49],[31,12]]
  | 63 => [[4],[],[2,12176,45,12240],[2026],[],[],[4],[],[0,26],[22],[],[],[43],[24,11,26,45,13648],[45],[49,4],[15,9],[2027,11],[],[45,4],[42,21],[38,2],[12],[45],[],[],[],[43]]
  | _ => []
noncomputable def s29_h8_1 : Nat → List (List Nat)
  | 0 => [[4],[],[],[2,12],[12],[],[],[],[],[0,12],[22],[],[],[18,4],[55,12],[2009,31],[15,9],[2009,49],[45,3],[12],[],[],[],[42,12],[12],[62],[],[12]]
  | 1 => [[],[26],[21],[],[26],[4],[],[26],[21,11],[],[26],[4,26],[],[],[],[],[26],[],[26],[26],[26,14928],[],[],[],[],[],[],[26]]
  | 2 => [[],[26],[12],[],[],[26],[4,26],[26,11,18],[12,18],[],[],[26],[4,26],[],[],[],[67],[26],[12],[],[26],[26,14992],[],[],[],[68],[26],[]]
  | 3 => [[4],[0],[],[26],[],[],[],[0],[],[],[],[26],[26],[],[],[41],[],[],[24,26,41],[41],[2019,11],[11,18],[41],[2020],[2009],[],[],[]]
  | 4 => [[3,24],[4,24],[4,41],[4],[4,11],[4,18],[3,24],[],[3,4],[3,11],[3,18],[],[11,4,41],[11],[11],[4,41],[41,15056],[11,3],[41],[11,4],[11]]
  | 5 => [[2],[2],[2],[2],[2],[2],[],[3],[3,4],[3,11],[3,12],[11,3],[41],[2000,15,11],[11,12],[4],[11],[11],[41],[11,4],[11]]
  | 6 => [[21],[],[2,12944],[21],[],[],[],[],[0,26,45,14928],[26],[],[],[],[45,26,13584],[45],[31,10],[2020,15057],[6,9],[],[45,4],[34],[45,12],[2020],[],[45],[],[],[]]
  | 7 => [[4],[],[],[2,2009],[],[],[4],[],[],[0,26,2009,14992],[],[],[26],[2009,11],[2009,6,13648],[31,4],[31,6],[2009,6],[38],[],[],[],[41],[42,21],[],[],[41],[2027]]
  | 8 => [[2],[],[2],[2],[2],[2],[],[7,4],[7],[7,21],[7,12],[41],[41],[2020],[2009],[4],[41],[41],[41,15120],[12],[23]]
  | 9 => [[4],[0],[],[],[26],[],[],[0],[],[],[],[26],[12],[],[3],[],[2020],[],[41],[26,41],[31,26],[49,12],[41],[],[],[2020],[2009],[]]
  | 10 => [[4,26],[4,41],[4],[4,41],[4,56],[4,12],[7,26],[7,4],[],[7,26],[7,12],[31,3],[],[31,46],[31,12],[4,41],[31],[41],[31,4],[12,49],[31,12]]
  | 11 => [[2],[2],[2],[2],[2],[2],[],[7,4],[7],[7,21],[7,12],[41],[31,4],[31,21],[49,12],[4],[31],[41],[31,15184],[12],[23]]
  | 12 => [[12],[],[15248,2001,15312],[],[],[],[4,43,15121],[],[0,2027],[67],[12],[],[],[2027,18],[2027,18],[49,10],[15,6],[2027,15185],[],[],[23],[],[12],[62],[],[],[15376],[43]]
  | 13 => [[12],[],[2,13392],[12],[],[],[],[],[0,26,45,14992],[26],[],[],[],[45,26,13648],[45],[49,10],[15,9],[2020,11],[],[45,4],[42,21],[38],[12],[45],[],[],[],[43]]
  | 14 => [[12],[],[],[2,12],[12],[],[],[],[],[0,12],[12],[],[],[18,10],[2009,31,12],[2009,31],[15,9],[2009,49],[45,3],[12],[],[15376],[],[42,12],[12],[62],[],[12]]
  | 15 => [[4],[2,0],[],[],[],[],[],[0,2],[],[],[],[],[],[],[],[],[42,21],[45,12],[11,4],[31,4],[31,11],[11,18],[],[],[],[],[],[]]
  | 16 => [[4],[4,41],[],[41],[],[],[],[7,41],[],[41],[],[],[],[],[],[],[45,2020],[45,12],[41],[41],[2019,11],[11,18],[41],[45],[45],[41],[41],[]]
  | 17 => [[12],[],[12,12752],[12],[12,23,62],[12],[],[22,2020],[22,12],[22,23],[22],[2020,18,31],[2020,31,12],[42,23],[43],[2020],[42,23],[43],[42,15441,12],[12,43],[23,43]]
  | 18 => [[2004],[2,0,42],[],[],[],[],[],[0,2,42],[],[],[],[],[],[],[],[42,4,41],[],[42,12,43],[11,31],[31,20],[15,11],[11,15],[],[],[45],[42],[],[]]
  | 19 => [[2005],[2,0,45],[],[],[],[],[],[0,2,45],[],[],[],[],[2027],[],[],[45,4,41],[42,45,21,44],[],[11,45],[49,20],[2027],[6,18],[],[45],[],[],[2036],[]]
  | 20 => [[4],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[41],[],[],[],[41],[2020],[2009],[26,41,15504],[26,2020,15568],[26,2009,15632],[],[],[]]
  | 21 => [[3,26],[4,41],[],[4],[4,2030],[4,2009],[3,26],[],[3,4],[3,26],[3,26],[],[41],[45,2020],[45,2027],[4,41,15696],[41,15760,15824],[41,11,15888],[41],[41],[2009,2027]]
  | 22 => [[4],[4,41],[4,24],[41],[41],[],[],[7,41],[3,41],[41],[41],[],[],[11,31,41],[],[31,41],[31,56],[49,12],[11,41],[],[2019,11],[11,18],[41,15952],[2020],[16016],[2020],[16080],[]]
  | 23 => [[10576],[21,78],[4,24],[2028],[],[2031],[],[25,2019],[3,2019],[2019],[],[2019],[],[11,15,41,44],[],[31,2019,46],[15,2019,44],[2027],[11,2019,41],[2019],[],[11,2019,18],[2019],[77,75,16144],[2027],[2019],[],[2019]]
  | 24 => [[4],[],[],[41],[],[],[],[],[],[26],[],[],[],[],[41],[41],[],[],[11,26,4,41],[2009,15952],[2019,11],[11,18],[],[45],[45],[],[],[]]
  | 25 => [[10640],[],[],[2009,45,16208],[],[],[],[],[],[26,45,16272],[],[],[],[],[45,44],[45],[],[45],[11,26,45,16336],[2020],[2020,16144],[11,18],[45],[],[45],[2020],[],[]]
  | 26 => [[10704],[],[],[16400,45,16464],[],[],[2029],[],[],[26,45,16528],[],[],[2027],[],[45,43],[45,12,15440],[45],[],[11,26,45,16592],[16016,20],[2027],[2027,11],[45],[45],[],[],[2047],[2027]]
  | 27 => [[],[],[],[],[],[],[],[],[],[],[],[16656],[],[],[],[],[],[45,12],[12],[],[2036],[41],[11,2019],[16080],[],[11],[45],[],[],[2047],[],[],[],[],[],[]]
  | 28 => [[4],[2,0],[],[41],[],[],[],[0,2],[],[24],[],[],[],[],[],[41],[42,21],[45,12],[26,3,41],[41],[2019,11],[11,18],[41],[45],[45],[],[],[]]
  | 29 => [[],[4,41],[41],[4,2003],[14544],[],[],[7,41],[41],[3,2003],[20],[],[],[],[11,2003,16721],[11,4,14],[11,15],[6,9],[11],[11],[11,20],[11],[],[],[11],[],[11],[11]]
  | 30 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[45,26,16784],[],[26,56],[26,42,16785],[26,13584,1],[26,6],[],[31,26],[],[],[],[26,49]]
  | 31 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[45,26,16848],[26,80],[26,15],[26,54,16912],[26,13648,1],[],[],[31,26],[54],[31,26],[]]
  | 32 => [[3,4],[],[4],[4],[4,13137],[4,2009],[],[3],[3,4],[3,26],[3,26],[41,15504,15696],[41],[2020,31,56],[2009,49,80],[4],[41],[41],[41],[41],[2009,2027]]
  | 33 => [[21],[],[2,12944],[21,12880],[],[],[],[],[0,26],[25,26],[],[],[],[24,11,26,45,13584],[45,26,16784],[56,20],[2020,15761],[6,9],[],[45,4],[34,21],[45,12],[45,2020],[44],[45,23],[],[],[]]
  | 34 => [[21],[],[21,16976],[21,2009],[21],[21,23],[],[25,26],[25,26],[25],[25,23],[45,26,17040],[2009,56,20],[44,15569,15825],[62],[45,2020],[44],[45,23],[44],[62],[23]]
  | 35 => [[4],[],[],[2,2009],[],[],[4,2009],[],[],[0,26],[],[],[3,26],[2009,11],[43,6,26,2001,13648],[31,4],[31,6],[2009,6,16912],[38,3],[],[],[41],[41],[42,21],[],[],[41],[2009,2027]]
  | 36 => [[3,4],[],[4],[4,2009],[4],[4,13073],[],[3],[3,26],[3,4],[3,26],[41,15632,15888],[2009,6,17104],[41],[2020,31,6],[41],[4],[41],[41],[2009,2027],[41]]
  | 37 => [[12],[2,0],[],[],[],[],[],[0,2,2009],[],[],[],[],[],[],[45,3],[],[42,21],[],[11,31],[31,12],[31,6],[6,12],[],[],[2029],[2041],[],[]]
  | 38 => [[4],[],[],[],[],[],[],[],[],[],[],[],[],[],[4],[],[],[],[41],[],[2020],[2009],[41,17168],[],[],[26,2020,17232],[26,2009,17296],[]]
  | 39 => [[4,26],[4,41],[4],[],[4,2034],[4,12],[7,26],[7,4],[],[7,26],[7,12],[41],[],[2020],[2009],[4,41,17360],[41],[41],[41,31,17424],[12,41,49,17488],[2009,12]]
  | 40 => [[4],[],[],[41],[],[],[],[],[],[26],[],[],[],[],[41],[3],[],[],[31,26,4,41],[2009,41,15952],[31,56],[49,80],[],[2009],[2009],[],[],[]]
  | 41 => [[],[],[],[2043],[],[],[],[],[],[],[2009],[],[],[],[],[],[45,2009],[41],[],[],[2029],[49,2009],[16016],[41],[],[49],[],[2009],[],[],[],[],[],[],[2049],[]]
  | 42 => [[2014],[21],[],[],[17552,2020,17616],[],[],[2020],[],[],[26,2020,17680],[],[],[],[41],[2009,44],[],[2041],[2020],[31,26,2020,17744],[2020,31],[49,80],[2009],[2020],[],[],[2009],[2052]]
  | 43 => [[12],[],[],[],[2009],[],[],[],[],[],[26,12,17808],[],[],[],[41],[2009,43],[2053],[],[16080,31],[31,26,12,17872],[31,56],[2009,49],[2009],[],[2049],[2009],[],[2054]]
  | 44 => [[4],[2,0],[],[],[41],[],[],[0,2],[],[],[26],[],[],[],[41],[],[42,21],[2009],[41],[26,4,41],[31,56],[49,12],[41],[],[],[2020],[2009],[]]
  | 45 => [[],[4],[],[],[41],[31],[],[0,41],[7,41],[],[41],[],[],[],[31],[],[31],[31,12],[31],[41],[31],[49],[31],[],[],[31],[31],[]]
  | 46 => [[4],[2,41],[4,41],[],[41],[],[],[7],[],[],[26],[31],[12],[],[31],[],[31],[31,12],[31],[26,4,41],[31],[49],[31],[],[],[31],[31],[]]
  | 47 => [[12,2009],[6,0],[11],[12],[6],[6],[6,2],[11],[31],[6],[6],[6,1],[],[6],[],[11],[6],[6],[6],[6],[6]]
  | 48 => [[4,41],[4,31],[4,41],[4],[4,31],[4,49],[10,31],[10,41],[10],[10,31],[10,49],[31,1],[31],[31],[31],[],[31],[31],[31],[31],[31]]
  | 49 => [[65,2020],[31],[31],[31,17936],[31],[49],[31,15184],[31],[31,18000],[31],[49],[31],[31,5],[31],[31],[31],[31],[31],[],[31],[31,49]]
  | 50 => [[12,2009],[12,31],[12,31],[12,18064],[12,31],[12],[31],[31],[31,18128],[31],[49],[31],[31,9],[31],[31],[31],[31],[31],[31],[],[31]]
  | 51 => [[4],[],[4],[4],[4,13520],[4,12],[],[7,4],[7],[7,26],[7,12],[41],[41,17168,17360],[2020,46,11],[2009,11,12],[4,41],[41],[41],[41],[12],[2009,12]]
  | 52 => [[12],[],[2,13392],[12,13264],[],[],[],[],[0,26],[22,26],[],[],[],[24,11,26,45,13648],[45,26,16848],[80,12],[15,9],[2020,11],[],[45,4],[42,21],[38,12],[45,12],[45,23],[43],[],[],[43]]
  | 53 => [[12],[],[12,18192],[12],[12,23],[12],[],[22,26],[22,12],[22,23],[22],[45,26,18256],[2009,80,12],[62],[43,17233,17425],[45,12],[45,23],[43],[62],[12],[23,43]]
  | 54 => [[12],[],[],[2,12],[12],[],[],[],[],[0,12],[22,12],[],[],[18,31],[41,12],[2009,31,12],[15,9],[2009,49],[45,3],[2009,12],[],[],[],[42,12],[12],[62],[12],[12]]
  | 55 => [[12],[],[12,13456],[12],[12,23],[12],[],[22,26],[22,12],[22,23],[22],[2020,18,31],[2009,31,12],[62],[43,17297,17489],[2009,12],[62],[43],[62],[12],[23,43]]
  | 56 => [[4],[],[2,2009,18320],[],[],[],[],[],[0,26,42,18384],[],[],[],[],[42,26,18448],[45],[2009,31],[42],[11,15],[],[],[],[42,12],[41],[],[],[],[],[]]
  | 57 => [[4],[],[2,2009,18512],[],[],[],[],[],[0,26,45,18576],[],[],[],[],[45,26,18640],[45],[2009,31],[31,6],[2009,6],[],[],[42,21],[],[41],[],[],[],[],[2020]]
  | 58 => [[4],[2,0],[],[41],[41],[],[],[0,2],[],[],[41],[],[],[],[24,3],[41],[42,21],[2009,12],[41],[41],[2020],[2054],[41],[],[2054],[2020],[2054],[]]
  | 59 => [[3,4,41],[4,41],[4,41],[4,41],[4,14352],[4,12],[3,41],[3],[3,4,41],[3,2020],[3,12],[41],[41],[2020,15,5],[2054,6,9],[4,41],[41],[41,18704],[41,18768],[12,18832],[2020,12]]
  | 60 => [[4],[],[12,2043,18897],[12],[],[],[4],[],[2040],[12],[],[],[12],[11,2032],[12],[2054,18704],[31,11],[2054,49],[45],[],[],[],[],[2056],[12,18960],[12,2053,19024],[12],[12]]
  | 61 => [[12],[],[19088,2001,19152],[],[],[62],[4],[],[2020,2027,19216],[],[],[],[43],[6,2020,2001,19280],[2027,11],[31,12],[15,6],[2027,18769],[],[2020],[42],[],[12],[62],[43],[2057],[2037,43,19344],[]]
  | 62 => [[12],[],[],[12],[],[12],[],[],[],[12],[],[],[],[11,31],[6,12],[2054,31],[15,6],[2054,18833],[2020],[12],[],[2036,12,19408],[],[42],[],[12,62,18961],[12],[]]
  | 63 => [[12],[],[2,2036,19472],[12,2036],[],[],[],[],[0,26,45,19536],[22,2027],[],[],[43],[45,26,19600],[45,2027,32],[31,12],[15,5],[6,9],[],[45,4],[34,21],[38,12],[45,12],[44],[43],[2036],[2036],[]]
  | _ => []
noncomputable def s29_h8_2 : Nat → List (List Nat)
  | 0 => [[12],[],[12,2036,19664],[12],[12,21],[12],[],[22,2027,19728],[22,12],[22,21],[22,43],[45,2027,19792],[2036,56,12],[44],[43],[45,12],[44],[43],[44,19025],[12,19408],[23]]
  | 1 => [[12],[],[],[2,12],[12],[],[],[],[],[0,12],[22,12],[],[],[11,31],[2009,31,12],[2009,31,12],[15,5],[6,9],[45,3],[2009,12],[],[2037],[],[41,12],[12],[44],[12],[]]
  | 2 => [[12],[],[12,2037],[12],[12,21],[12],[],[22,2021],[22,12],[22,21],[22],[2027,11,31],[2009,31,12],[44],[43],[2009,12],[44],[43,19344],[44],[12],[23]]
  | 3 => [[2002],[],[42],[],[],[],[],[],[],[2058],[],[34],[],[],[],[11,2002],[11],[11,42],[],[15],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[4,37,10832],[],[45,47],[],[2009],[42,48],[2002,53],[],[],[0,2009],[],[],[],[2009,11,79],[0,79,26,2002,13584],[31,4],[2009,15,84],[11,15],[44,2],[],[],[],[2009],[41,2],[2009],[],[],[]]
  | 5 => [[],[37,2002,19856],[],[2002],[],[],[],[42,2002],[45],[34,11],[],[42],[],[],[],[42,60],[],[42,53],[],[],[],[45],[],[],[],[42],[],[]]
  | 6 => [[],[37,47],[37,19920,2002],[37,60],[37,48],[37,53],[45,16208,47],[2009,0,79],[2009],[42,16209,48],[2002,53],[45,47],[45,47],[42,47],[45,47],[2009],[42,48],[2002],[42,48],[2009],[42,48]]
  | 7 => [[26],[],[],[2,26],[],[],[],[],[34,26],[],[34,26],[34,26],[34,26],[26,11,79],[2,26,13584],[31,10],[26,15,84],[11,15],[34],[],[],[],[2009,4],[34],[2009,12],[],[],[]]
  | 8 => [[],[26,2058,19856],[],[4],[],[],[],[42,26],[45],[42],[],[42],[],[],[],[42,81],[],[42,85],[],[],[],[45],[],[],[],[42],[],[]]
  | 9 => [[],[26,81],[26,2],[26,81],[26,85],[26,85],[45,16272,26],[26,2,79],[2020],[42,16273,26],[2021],[45,26],[45,81],[42,81],[45,81],[2020],[42,26],[2021],[42,81],[2021],[42,85]]
  | 10 => [[26],[],[],[],[],[],[],[],[],[],[],[],[],[26,45,16336],[],[2009],[26,42,16337],[2002,26],[44,26],[],[],[],[26,2009,19984],[26,41],[26,2009,19985],[],[],[]]
  | 11 => [[],[26,2002],[],[],[],[],[],[37,26],[],[],[],[],[],[],[],[42,61],[],[42,54],[5,45],[],[],[45],[2002,31],[42],[2002,11],[42],[],[]]
  | 12 => [[26],[26,61],[],[26,61],[26,54],[26,54],[37,26],[],[37,26],[37,26],[37,26],[45,17040,5,26,1],[45,61],[42,54],[45,54],[2009,20048,31,20112,4],[42,17041,1,26,5],[2002,20049,6,20113,9],[42,54],[2009],[42,54]]
  | 13 => [[23],[],[45],[45],[],[],[2059],[],[45],[45],[],[],[62],[45],[45],[31,20],[2027,15],[2027,6],[44,43],[12],[],[45],[],[45],[],[20176],[20240],[62]]
  | 14 => [[],[],[2009],[],[],[],[],[],[],[2021],[],[20304],[],[],[],[11,2009],[11],[6,2019],[31],[15],[6],[],[42,12],[12],[],[12],[],[],[],[20240],[],[],[],[20241],[],[]]
  | 15 => [[4],[2,0],[],[],[],[],[],[0,2],[],[],[],[],[],[],[24,3],[41],[42,21],[62],[41],[41],[44],[62],[],[],[],[],[],[]]
  | 16 => [[3,4,41],[4,41],[4],[4],[4,21],[4,23],[3,41],[3],[3,4],[3,21],[3,23],[41],[41],[44],[62],[4],[41],[41],[41],[41],[23]]
  | 17 => [[2001],[],[45],[],[],[],[],[14801],[],[2040],[],[38],[],[],[],[6,2001],[11],[6,45],[],[],[6],[],[],[],[],[],[],[],[],[],[],[],[41],[],[],[]]
  | 18 => [[4,40,10960],[],[45,50],[],[2043,52],[2001,53],[4,14737,14865,51],[],[],[0,2016,26],[],[],[15248],[16400,11,79,4],[0,79,26,2001,13648],[49,4],[2001,6],[17553,6,17937,12],[43,2],[12],[],[],[2009],[42,21],[13840,41,2],[],[],[19088]]
  | 19 => [[],[40,2001,20368],[],[2001],[],[],[2001],[45,2001],[45],[38,6],[],[],[2027],[],[],[45,52],[45,53],[],[],[2043],[45],[],[],[],[2001],[],[2043],[2001]]
  | 20 => [[],[40,50],[40,20432,2001],[40,52],[40,53],[40,51,15312],[45,16464,50],[20496,0,79,2001],[2043,52],[2001,53],[2027,17617],[45,50],[45,50,18897],[45,50],[45,50],[2043],[2001],[2001,13904],[20561,52],[2043],[53,19152]]
  | 21 => [[26],[],[],[2,26],[],[],[],[],[38,26],[],[38,26],[38,26],[38,26],[26,11,79],[2,26,13648],[49,10],[2001,6],[26,6,18001],[38],[],[],[],[2009],[42,21],[38],[],[],[2020]]
  | 22 => [[],[26,2040,20368],[],[4],[],[],[2040],[45,26],[45],[45],[],[],[2027],[],[],[45,82],[45,85],[],[],[2040],[45],[],[],[],[2027],[],[2040],[2027]]
  | 23 => [[],[26,67],[26,2],[26,82],[26,85],[26,68],[45,16528,79,26],[26,2,79],[2009],[2020],[2009,17681],[45,26],[45,67],[45,67],[45,67],[2009],[2020],[2009],[2020],[2009],[85,19216]]
  | 24 => [[26],[],[],[],[],[],[],[],[],[],[],[],[],[26,45,16592],[],[2009],[2001,26],[26,2009,17745],[43,26],[],[],[],[26,2009,20624],[26,42,20689],[26,41],[],[],[2020]]
  | 25 => [[],[26,2001],[],[],[],[],[2035],[40,26],[],[],[],[],[2001],[],[],[45,83],[45,54],[],[9,45],[2032],[45],[],[2001,31,49],[2001,20753],[2001,1],[],[2032],[2001]]
  | 26 => [[26],[26,59],[],[26,83],[26,54],[26,54],[40,26],[],[40,26],[40,26],[40,26],[45,18256,9,26,1],[45,59],[45,54],[45,54],[2009,20816,31,20880,4],[2001,20945,15,84,5],[2001,17104,1,9],[2020],[2009],[54,19280]]
  | 27 => [[],[],[20561],[],[20560],[],[],[],[],[2020],[],[2027],[],[],[],[6,2020],[11],[15,2018],[31],[15],[6],[],[42,2061],[41],[44],[],[41],[2056],[20176],[],[],[],[43],[],[21008],[2057]]
  | 28 => [[],[],[2043],[],[],[],[],[],[],[2009],[],[12],[],[],[],[6,2009],[11],[6,12],[31],[],[6,9],[],[41],[12],[],[],[12],[12],[],[],[],[],[],[],[],[]]
  | 29 => [[4],[],[2043],[],[4],[],[],[],[2040],[],[21072,12,21136],[],[],[2036,6,2032],[2047,11,4],[2029,6,12],[2049,31,4],[31,6],[],[41],[41],[62],[12],[41,18960],[20240],[],[62],[21008]]
  | 30 => [[4],[2,0],[],[],[],[],[],[0,2],[],[],[],[],[],[],[41],[41],[42,21],[62],[41],[31,4],[31,21],[62],[],[],[],[],[],[]]
  | 31 => [[4,41],[4,31,0],[4],[4],[4,21],[4,12],[7,31,2],[7,4],[7],[7,21],[7,12],[31],[31],[31],[31,9],[4],[31],[31],[31],[12],[23]]
  | 32 => [[4],[],[52],[],[],[73],[],[],[],[],[0,12],[],[],[11,4],[2009,18064],[0,12],[31,6],[2009,18065],[12],[45,3],[],[],[12],[],[],[42,12],[12],[12]]
  | 33 => [[12],[],[],[],[2,12],[],[],[],[87,26],[12],[],[87,26],[12],[11,10],[26,12,18128],[2,12],[31,6],[26,6,18129],[12],[45,3],[],[21072],[12],[21073],[],[42,12],[12],[12]]
  | 34 => [[],[12],[12],[12,2],[12],[12],[16656,26],[12,17808],[12,2],[16657,26],[12,17809],[12],[12],[20304,82],[12,21136],[12],[12,21137],[12],[12],[12],[12]]
  | 35 => [[12],[],[],[],[],[],[],[],[],[],[],[],[],[2019,26],[26,12,17872],[],[2019,26],[26,12,17873],[12],[45,12,21200],[],[],[12,43],[],[],[12,42,21201],[12,41],[12]]
  | 36 => [[12],[12],[12],[],[12],[12],[88,26],[12],[],[88,26],[12],[12],[12,11,79],[2019],[12],[12,9],[12],[12],[12,15,84],[12,14],[12]]
  | 37 => [[4],[2,0],[],[],[],[],[],[0,2],[],[],[],[],[],[],[41],[41],[42,21],[43],[41],[41],[62],[43],[],[],[],[],[],[]]
  | 38 => [[4,41],[4,41],[4],[4],[4,23],[4,12],[7,41],[7,4],[7],[7,23],[7,12],[41],[41],[49,5],[43],[4],[41],[41],[41],[12],[23]]
  | 39 => [[2],[2],[2],[2],[2],[2],[],[10],[10],[10,11],[10,12],[11,4],[41],[2000,46,11],[11,12],[4],[11],[11],[41],[11,4],[11]]
  | 40 => [[2],[2],[2],[],[2],[2],[],[],[],[],[11],[3,11],[11],[11],[31,4],[11],[24,11],[6,9],[],[],[11],[],[],[2003],[],[],[11],[11]]
  | 41 => [[2],[2],[2],[],[],[2],[2],[],[],[],[11],[12],[3,12],[11],[12],[11],[11],[11,12],[],[],[],[11],[],[],[11,4],[11],[11],[]]
  | 42 => [[],[4,41],[2,4,31,24],[],[4,41],[4,31],[4,12],[],[2,4],[4],[],[],[],[3,2],[],[4],[],[],[4],[],[31],[11,12],[],[],[],[],[],[]]
  | 43 => [[],[11,2000],[2,11,31,24],[],[11,31,46],[11],[11],[],[2,21],[21],[],[],[],[3,2,11],[],[],[11],[],[11],[31],[],[11,23],[],[],[],[31],[],[]]
  | 44 => [[2],[2],[],[2],[2],[2],[],[3,41],[3,4],[3,21],[3,12],[41],[41],[2028],[2021],[4],[41],[41],[41],[12],[23]]
  | 45 => [[2],[2],[2],[],[2],[],[],[],[],[],[11],[3,11,24],[11],[11],[31,4],[11],[24,11],[6,9],[],[],[11],[],[],[2003,21264],[],[],[11],[11]]
  | 46 => [[2],[2],[2],[],[],[2],[],[],[],[],[11],[12],[3,12,24],[11,4],[12],[15,6],[6,9],[24,12],[],[],[],[11,3],[],[],[12],[12],[23],[]]
  | 47 => [[21],[21],[21],[],[11],[2,11],[],[],[11],[24,26],[3,11,24],[],[11],[11],[31,7],[26,11,84],[2,11],[6,9],[],[],[11,79],[],[],[2003],[],[],[],[11]]
  | 48 => [[21],[11,21],[21],[11],[11,2],[11],[11],[2003],[11,21329],[11,2],[11],[11],[11],[11],[11],[11],[11],[11],[],[11],[11]]
  | 49 => [[12],[12],[12],[],[],[12],[2,12],[],[11,18],[12],[23],[3,11,24],[],[11,0],[12],[15,6],[26,6,21392],[2,12],[],[],[18],[11,12,79],[],[],[12],[12],[23],[]]
  | 50 => [[12],[11,12],[12],[12],[11,12],[12],[11,18],[12],[23],[11,21456,12],[12,2],[11,12],[11],[11,18],[11,12],[12],[11,12],[12],[11,12],[12],[]]
  | 51 => [[4],[2,24],[4,41],[41],[],[],[],[3,2],[],[],[26],[2003],[12],[],[11,3],[],[2000,11],[11,12],[20,4],[26,4,41],[31,56],[49,12],[],[],[],[],[],[]]
  | 52 => [[4,41],[4,31,0],[4],[4],[4,31],[4,12],[10,31,2],[10],[10,41],[10,31],[10,12],[20,4],[],[31],[31,9],[4],[20,4],[20,4],[31],[12],[31]]
  | 53 => [[4],[2,78],[4,45],[],[],[2029],[],[25,2,2001],[],[26,4,21328],[4],[],[],[],[],[31,2001,4,21521],[15,21],[2001],[4],[31,4],[31,11],[11,18],[],[],[2001],[],[],[]]
  | 54 => [[21],[21],[21],[],[],[2,11],[],[],[],[],[11],[],[11],[11],[56,26],[11],[],[6,9],[],[],[11,79],[],[],[2003],[],[],[],[11]]
  | 55 => [[12],[2,24],[12,2009],[2021],[],[],[],[3,2,11],[],[],[],[11],[26,11,21456],[],[11],[11,4],[11],[],[11],[49,12],[11],[11],[],[],[],[],[11],[]]
  | 56 => [[12,2009],[6,0],[11],[12],[6],[6],[6,2],[11],[49],[6],[6,21392],[6,0],[6,4],[6],[],[11],[6],[6],[6],[6],[6]]
  | 57 => [[12],[12],[12],[],[],[],[2,12],[],[],[],[11],[12],[],[11,18],[12],[15,9],[11],[],[],[],[],[11,12,79],[],[],[12],[12],[23],[]]
  | 58 => [[4],[4,41],[41],[2,2003],[21],[],[],[],[],[3,26,2003,21584],[41],[11],[12],[11,4],[2000,15,26,2003,21649],[31,41],[2000,15,5],[6,9],[11,3],[41],[20],[],[],[],[11,12],[],[11],[12]]
  | 59 => [[4],[4,12],[12],[2,12],[],[],[],[],[],[3,12],[],[11],[11],[11],[11,12],[12],[11],[11],[11],[11],[],[11],[],[11],[],[11],[],[11]]
  | 60 => [[12],[12,23],[23],[],[2,23],[],[],[],[],[],[3,23],[11],[11],[11],[31,12],[11,23],[11],[6,9],[],[11],[],[],[11,4],[],[],[],[],[11]]
  | 61 => [[12],[12],[12],[],[11],[12],[2,11],[],[],[],[11],[12],[3,11],[11],[12],[11],[6,12],[2000,11,21712],[],[],[11],[11,79],[12],[11],[12,21776],[11],[],[]]
  | 62 => [[2],[2],[2],[2],[2],[2],[],[10],[10],[10,11],[10,12],[11,4],[31,4],[31,11],[11,12],[4],[11],[11],[31],[11,4],[11]]
  | 63 => [[2],[2],[2],[2],[2],[2],[4],[4,22],[4],[15,17],[17],[],[4],[4],[4,17],[4],[4,15],[4,17],[4],[4],[15]]
  | _ => []
noncomputable def s29_h8_3 : Nat → List (List Nat)
  | 0 => [[2],[2],[2],[2],[2],[2],[4],[4],[4,22],[15,21],[12],[4],[4],[4],[4],[],[4],[4,12],[4,15],[4,12],[12]]
  | 1 => [[],[2,7,11,10,21841],[7,10],[],[],[11],[11],[2,21],[],[10],[],[],[],[],[10],[10],[],[10,11,12],[],[],[10],[],[],[],[],[10],[],[]]
  | 2 => [[2],[2],[],[2],[2],[2],[4],[4,22],[4],[17],[16],[],[4],[4],[4,16],[4],[4,15],[4,16,21904],[4],[4],[16]]
  | 3 => [[2],[2],[2],[],[2],[2],[4],[4],[4,22],[31,21],[12],[4],[4],[4],[4],[],[4],[4,12],[4,15],[4,12],[12]]
  | 4 => [[4,18,21968],[4,22],[4],[4],[4,11,63],[4,18],[],[],[11,18,4,22033],[11,15,9],[11,18],[4,22],[22],[22],[18],[4],[11],[11,18],[31],[18],[18]]
  | 5 => [[4],[4],[4],[4],[4],[4],[4,22],[],[4],[22,26],[22],[],[4],[4],[4],[4],[4,15,84],[4,70],[4],[4],[31]]
  | 6 => [[4,22,22096],[4,22],[4],[4],[4,31,63],[4,12],[],[22,4],[],[22,9],[22],[22],[4,22],[22],[22],[4],[31],[22],[31],[12,22],[22]]
  | 7 => [[4],[4],[4],[4],[4],[4],[4],[4,22],[],[22,26],[12],[4],[4],[4],[4],[],[4,46],[4],[4,15,84],[4,12],[12]]
  | 8 => [[4],[4],[4],[4],[4],[4],[4,18],[4],[4],[31],[18],[],[],[4,15],[4,18],[4],[4],[4],[4],[4],[18]]
  | 9 => [[4],[4],[4],[4],[4],[4],[4],[4],[4,22],[19],[12],[4],[],[4],[4,12],[],[4,19],[4,12],[4,15,84],[4,12,22160],[12]]
  | 10 => [[2],[2],[2],[2],[2],[2],[],[11,4],[31,4],[15,11],[11,12],[11,4],[31,4],[15,11],[11,12],[4],[11],[11],[15,4],[11,4],[11]]
  | 11 => [[2],[2],[2],[2],[2],[11,4],[31,4],[15,11],[11,12],[4],[11],[11],[15,4],[11,4],[11]]
  | 12 => [[],[4,2003],[],[2,4,31,36],[4,36],[4,5],[4,9],[],[4],[2,4],[4],[],[],[],[3,26],[4],[],[],[4],[4],[],[],[],[4],[11],[],[11],[11]]
  | 13 => [[2],[2],[2],[2],[2],[2],[],[11,4],[49,4],[89,22225,6],[6,12],[11,4],[49,4],[2000,15,6],[6,12],[4],[11],[6,4],[49,4],[6,4],[6]]
  | 14 => [[2],[2],[2],[2],[2],[11,4],[49,4],[22289,6],[6,12],[4],[11],[6,4],[49,4],[6,4],[6]]
  | 15 => [[],[2,0,6,89,22353],[0,6,89,22225],[],[6,7],[6,5],[],[2,21],[],[],[],[],[],[],[11],[49,4],[],[6,23],[],[],[6],[],[],[],[],[],[],[]]
  | 16 => [[],[2,21,3,22417],[3],[],[10],[],[],[2,21,3,22480],[],[],[],[],[],[],[3],[3,4],[],[3,12],[3],[],[3],[],[],[3],[3],[],[],[]]
  | 17 => [[],[2,11,22544],[3],[],[10],[],[],[2,12,3,22608],[],[],[],[],[],[],[3],[3,4],[3,11],[],[],[],[],[3],[],[],[3],[],[],[]]
  | 18 => [[],[4,2003],[],[2,4,31,36],[4,11,36],[4,5],[4,9],[],[4],[2,4],[4],[],[],[],[3,26],[31,4],[],[],[4],[4],[],[],[],[4],[11],[11],[11],[11]]
  | 19 => [[],[4,11,21264],[],[4,11,22673,21905],[4,11],[4,6,11],[4,21],[4,21],[4,21],[4,11],[4,11],[11],[31,2003],[11],[11],[11],[11],[11],[11],[11],[11]]
  | 20 => [[],[3,24],[],[],[4,41],[4,2003],[4,12],[],[1,4],[4],[],[],[],[3,2],[],[4],[],[],[4],[4],[31,11],[11,12],[],[],[],[],[],[]]
  | 21 => [[3,24],[4,24],[4,41],[4],[4,2003],[4,12],[3,24],[3],[3,4,24],[3,24],[3,12],[20,3],[31,4,41],[31,2003,5],[49,12],[4],[20,3],[20,3],[31],[12],[31,12]]
  | 22 => [[],[0,24],[],[],[4,41],[4,25],[4,12],[],[],[4],[],[2003],[],[3,2],[],[4],[],[],[4],[4],[31,11],[11,12],[],[],[],[],[],[]]
  | 23 => [[],[3,24],[],[],[11,10,21841],[11],[11],[],[1,21],[21],[],[],[],[3,2],[],[],[11],[],[11],[31,4],[11],[11],[],[],[],[],[],[]]
  | 24 => [[4,78],[4,78],[4],[4],[4,11,22416],[4,63],[25,78],[11,4,78],[25,4],[25],[11,63],[11,4],[31,4],[31,11],[11,63],[4],[11],[11],[31],[11,4],[11]]
  | 25 => [[],[0,24],[],[],[21,7,21969],[15,21],[21,15],[3],[],[21,3,22480],[10],[],[],[3,2],[],[],[21],[],[11,1],[31,4],[21],[11,12],[],[],[],[],[],[]]
  | 26 => [[],[3,12,24],[],[11,12,22032],[11,12,9],[11,12],[3,12],[3,12],[12],[12],[12],[3],[3,10],[3,11],[3,12],[10],[11],[11,12],[12],[12],[12]]
  | 27 => [[],[7,2003],[],[2,11,31,22737],[11,7,90],[11],[6,9],[],[21],[2,21],[21],[],[],[],[3,26],[26],[],[],[11],[11],[],[],[],[4,11],[11],[],[11],[]]
  | 28 => [[3,24],[11,0],[11,22544],[12],[11],[11],[3,11,2],[3],[3,10],[3,11],[3,11,24],[11],[11,4],[11],[11],[10],[11],[11],[11],[11],[11]]
  | 29 => [[],[0,24],[],[],[11,7,22097],[11],[6,11],[],[],[12,3,22608],[],[],[],[3,2],[],[],[],[12],[11],[12],[11],[11],[],[],[],[],[],[]]
  | 30 => [[],[4,2003],[],[4,36],[],[4,11],[4,11],[],[4],[4],[1,4],[],[],[],[4],[3,26],[],[],[4],[4],[],[],[4],[],[11],[4],[11],[11]]
  | 31 => [[],[4,17],[],[4,6],[],[6],[4],[6,2001],[],[3,2001],[],[],[17],[],[],[6,4],[6],[],[9,1],[12],[6],[],[31,4],[6],[1,17],[],[6],[6]]
  | 32 => [[4,2027],[4],[4,17],[4],[4,6,17],[4,12],[11,4],[2001,0,21648],[31,4],[15,6],[6,12,17],[11,4],[4,12],[11],[6,4],[31,4],[15,6],[6,12,17],[15,4],[6,31,4],[6,17]]
  | 33 => [[],[4,2003],[],[4,36],[],[4,8],[4,12],[2003],[4],[4,21],[],[],[],[],[4],[3,26],[],[],[4],[4],[],[],[4,21],[],[],[4],[11,12],[12]]
  | 34 => [[],[7,26,21584],[],[26,7,90],[2,26,21649],[15,25],[26,15],[26],[26],[],[2,26],[],[],[],[],[],[31],[],[92],[11,26],[],[],[11,4],[],[],[4,11],[11,12],[]]
  | 35 => [[4,12],[4,12],[4],[4,11,12],[4,11],[4,11],[11],[12],[11,12],[11],[11],[4,11],[11],[11],[11],[11,2],[11],[11],[11],[11],[11]]
  | 36 => [[],[11,21776],[],[11,12,22801],[11],[11],[12],[11,12],[12],[11],[11],[11],[12],[11],[11],[11],[11],[11],[11],[11],[11]]
  | 37 => [[4,2022],[4,5],[],[4],[4,5],[4,17],[11,79,22865],[28,25],[31,4],[5],[11,17],[],[11,4],[5],[11],[4],[5],[11,28,22928],[5],[11,4],[5]]
  | 38 => [[4,2009,12048],[4],[],[4],[4,5],[4,15],[11,4],[37,2002,13584],[31,4],[5],[11,15],[5],[4],[5],[11],[31,4],[5],[11,15],[5],[11,4],[5]]
  | 39 => [[4,11984],[4],[4,6],[4],[4],[],[11],[6],[31,4],[6],[6,3],[6],[4,28],[6],[6,11,22928],[6],[6],[6],[6],[6,31,22992],[]]
  | 40 => [[2],[2],[],[2],[2],[],[],[],[],[],[21],[7,21,55],[12],[11,4],[31,4],[15,5],[55,21],[6,9],[],[],[2012],[],[21],[31,21,23056],[],[],[12],[23]]
  | 41 => [[2],[2],[],[2],[2],[2],[4],[4,25],[4],[5],[11,12],[],[4],[4,5],[4],[4],[4,5],[4,6,23120],[4,5],[4],[5]]
  | 42 => [[],[4,2012],[2,4,20,28],[4,28],[],[4,5],[4,9],[],[2,4],[4],[4],[],[],[7,26],[20],[],[],[],[],[4],[4],[20,12],[],[],[20],[21],[],[]]
  | 43 => [[],[4,21,23056],[4,11,21,31,23121],[],[4,21],[4,6,12,9],[4,21],[4],[21],[4,21],[4,12],[31],[31],[21],[23],[31],[21],[23],[21],[23],[21]]
  | 44 => [[4,2026],[4,16],[],[4],[4,11],[4,12],[11,79,23185],[29,22],[39],[17],[11,12,16],[],[11,4],[11],[11],[4,12],[17],[11,29],[17],[11,4],[11,16]]
  | 45 => [[4,12112],[4],[4,16],[4],[4,6],[],[11,4],[6,2001,23248],[39],[17],[16,3],[6,4],[4,12],[11],[11,4],[6,4],[6,9],[],[17],[12,31,4],[16,17]]
  | 46 => [[4,12176,12240],[4],[],[4],[4,6],[4,12],[11,4],[40,2001,13648],[39],[17],[6,12,16],[11,4],[4,12],[11],[6,4],[39],[17],[6,29],[17],[6,4],[6,16]]
  | 47 => [[25],[],[11],[2012,60],[4,11,22481],[],[11],[25],[25],[],[11],[0,11],[],[11],[31,4],[2023,11,84],[0,11],[6,9],[],[],[11,79],[],[],[23312,11,23376],[],[],[11],[11]]
  | 48 => [[25],[11,25],[25],[11],[11,0],[11],[11],[2012,60],[11,23441],[11,0],[11],[11],[11],[11],[11],[11],[11],[11],[],[11],[11]]
  | 49 => [[3],[3,12],[],[10],[12,17],[12],[3],[3],[3],[3],[3],[],[3],[3],[3],[3,10],[3,15],[3,16,23504],[10],[10],[16]]
  | 50 => [[4,23312],[],[],[4,36],[31,36],[],[],[],[],[0,11,31,23569],[11,4,36],[11],[6,9],[25],[0,25],[25],[],[],[11],[11],[],[],[],[7,11],[11],[11],[11],[11]]
  | 51 => [[11,23376],[25],[11],[31,2003],[11],[11],[],[],[11,23633,23697],[11],[11],[11,25],[25],[11],[11],[11],[11],[11],[11],[11],[11]]
  | 52 => [[3,2020],[11,21,3],[5],[21,10],[5],[11,17],[3,92],[3,92],[3,10],[3,5],[3,17],[5],[10,92],[5],[11],[31,10],[5],[11,17],[5],[11,10],[5]]
  | 53 => [[3,12304],[11],[6],[23,10],[6],[6,4],[3],[3,6],[3,10],[3],[],[6],[10,56],[6],[6,11],[6],[6],[6],[6],[6,31],[]]
  | 54 => [[25],[],[2003,31],[31,56],[4,25,22609],[],[56],[25],[],[25],[25],[0,25],[],[11,4],[31,2],[2040,15,84,5],[0,25],[6,9],[],[],[2033,3],[],[],[31,25,23760],[],[],[12],[49,12]]
  | 55 => [[25],[25],[25],[25],[25],[25],[2003,31],[31,56],[25,23825],[25,0],[56],[31],[25],[25],[56],[25],[25],[31,56],[],[25],[25]]
  | 56 => [[4,2033],[],[3,31],[31],[],[],[],[],[0,11,25,20,23888],[11,4],[],[25],[6,9],[0,25],[20],[20],[],[],[],[20],[3,25],[20,12],[],[],[20],[],[],[]]
  | 57 => [[25,23760],[25],[31],[31],[25],[49],[],[25,31],[25,5],[25],[25,9],[25],[25],[25],[25],[31],[25],[31],[25],[31],[25]]
  | 58 => [[3,12368],[11,3],[6,16],[12],[12,6],[12,4,16],[3],[3,95],[3,10],[3,6],[],[6,9,3],[10,12],[11],[11,3],[6,10],[6,9],[],[17],[12,31,4],[16,17]]
  | 59 => [[3,12432],[12,3],[12,16],[12],[12,17],[12,16],[3,95],[3,95],[3,10],[3,17],[3,12],[16],[10,12],[17],[16,95],[49,10],[17],[16,95],[17],[12],[16]]
  | 60 => [[25,26],[11,61,22865],[26,1,13584],[26,20],[26,11],[11,18],[11,25,26],[],[25,20],[25],[11,18],[11,69],[11,20],[11],[11],[2003,31,4],[69],[11,18],[69],[11,18],[11]]
  | 61 => [[2001],[],[4],[],[],[],[4,16],[],[6,2001],[3,2001],[],[],[6,16],[6,4],[11],[12],[],[6,4],[],[6,4],[6],[],[31,4],[6],[16],[],[6,4],[6]]
  | 62 => [[],[],[6,2001],[4,2001],[],[],[6,2001],[],[3],[],[],[],[3,95],[6,3],[11],[49],[],[6,3],[],[6,10],[6],[],[31,4],[6],[6,95],[],[6,10],[6]]
  | 63 => [[3,26],[11,3],[26,2,13648],[26,10],[26,6],[6,54,23248],[3],[],[3,10],[3,6],[3,26],[11,3],[10],[11],[6,95],[49,10],[2001,15,5],[6,95],[49,6],[6,10],[6,23952]]
  | _ => []
noncomputable def s29_h8_4 : Nat → List (List Nat)
  | 0 => [[4,13712],[4,11,36],[4],[4,31],[4,11],[4,11],[11,36],[11],[31],[11],[11],[],[11,5],[11],[11],[11,31,1],[11],[11],[11],[11],[11]]
  | 1 => [[12,13776],[11],[6,16],[12],[6],[6,4],[11],[6,23952],[31,12],[6],[6,3],[6],[11,12],[6],[6,11,24016],[6],[6],[],[6,33],[6,31,24080],[]]
  | 2 => [[4,13840,13904],[4],[4],[],[4],[4,6],[11,4],[6,2001,24144],[2001,3,14160],[39],[2001],[6,4],[11,4],[4,29],[11],[],[6,4],[6,17],[39],[2001,31,6],[39]]
  | 3 => [[3,24208,24272],[3],[3],[6],[10],[6],[],[3,1],[],[3,4,27],[3,6,24336],[3],[3],[3],[3],[3],[3],[3],[6],[6],[6]]
  | 4 => [[3,13968],[11,3],[6,2001,24144],[2002,4,2001,14160],[49,10],[2001,6],[3],[3],[],[3,10],[3,6],[6,95],[11,3],[10,95],[11],[],[6,10],[6,24400],[49,10],[2001,31,6],[49,6]]
  | 5 => [[2003,14224],[11,24464],[11],[31],[11],[11],[11,24529],[11],[31],[11],[11],[],[],[11],[11],[11,31,24592],[11],[11],[11],[11],[11]]
  | 6 => [[23,14288],[11],[6,17],[23,33],[6],[6,4],[11],[6,24400],[31,33],[6],[6,3],[6],[11,32],[6,11],[6,11,24016],[6],[6,24593],[],[6,33],[6,31,24656],[]]
  | 7 => [[12,2036],[11,2,5],[],[12],[5],[11,12],[11,79,24721],[32,22],[31,12],[5],[11,12,16],[],[11,12],[5],[11],[31,33],[5],[11,32,24016],[5,33],[11,31,12],[5]]
  | 8 => [[12,14416],[11,12,5],[5],[12],[5],[11,12,16],[11,31,32],[2001,0,24784],[31,12],[5],[11,12,16],[5],[11,12],[5],[11,32],[31,12],[5],[11,32],[5,33],[11,31,12],[5]]
  | 9 => [[12,2037],[11,12],[],[12],[5],[11,12],[11,31],[31,22],[31],[5],[11,12],[],[11,12],[5],[11,31],[31],[5],[11,31,24080],[5],[11,12],[5]]
  | 10 => [[2],[2],[2],[2],[2],[2],[],[10],[10],[10,21],[10,12],[41],[31,4],[31,21],[49,12],[4],[31],[41],[31,24848],[12],[23]]
  | 11 => [[2],[2],[],[2],[2],[2],[],[],[],[],[21],[7,21],[12],[11,4],[31],[21],[31,21],[6,9],[],[],[31],[],[21],[31,23056],[],[],[12],[23]]
  | 12 => [[2],[2],[],[2],[],[2],[2],[],[],[],[21],[12],[7,12],[18,4],[12],[15,9],[12],[49,12],[],[],[],[49],[23],[],[12],[12],[23],[]]
  | 13 => [[],[4,41],[2,4,20,41],[4,41],[],[4,11],[4,18],[],[2,4],[],[4],[],[],[4],[4],[],[],[],[],[4],[20,21],[20,12],[],[],[],[31],[],[]]
  | 14 => [[],[21],[],[21,31,24848],[21,31,23056],[21],[21,23],[4],[4,21],[],[21],[],[],[],[],[31],[21],[12],[31],[31],[21],[23],[],[31],[],[],[],[12]]
  | 15 => [[2],[2],[2],[],[2],[2],[],[7,4],[7,41],[7,21],[7,12],[41],[41],[2033],[2009],[4],[41],[41],[41,24912],[12],[23]]
  | 16 => [[2],[2],[],[2],[],[2],[],[],[],[],[21],[12],[7,12,55],[11,4],[12],[15,6],[6,9],[55,12],[],[],[],[2043],[23],[],[12],[12],[23],[]]
  | 17 => [[21],[21],[],[21],[21],[2,21],[],[],[55,26],[31,26],[7,21,55],[],[23],[11,3],[31,0],[26,15,84],[2,21],[6,9],[],[],[2012],[],[21],[31,21,24976],[],[],[],[23]]
  | 18 => [[21],[21],[21],[21],[21],[21],[2012],[31,26],[21,25041],[21,2],[23],[31],[21],[21],[23],[21],[21],[23],[],[21],[21]]
  | 19 => [[12],[12],[],[12],[],[12],[2,12],[],[55,26],[12],[23],[7,12,55],[],[11,3],[12],[15,6],[26,6,25105],[2,12],[],[],[2043],[2020,4],[23],[],[12,25168],[12],[23],[]]
  | 20 => [[12],[12],[12],[12],[12],[12],[2043],[12],[23],[12,25233],[12,2],[12],[23],[12,25296],[12],[12,23],[12],[12],[12],[12],[]]
  | 21 => [[4],[2,41],[4,41],[],[41],[],[],[7,2],[],[26],[],[2012],[2043],[],[],[31,41],[31,21],[49,12],[26,4,41],[31,4],[31,11],[11,18],[],[],[],[2012],[],[]]
  | 22 => [[4,41],[4,31,0],[4],[4,41],[4,31],[4,12],[7,31,2],[7,4],[7,41],[7,31],[7,12],[31],[],[31],[31,9],[4,31],[31],[31],[31],[12,31],[31]]
  | 23 => [[4],[2,57],[4,45],[],[],[],[2027],[11,2],[],[26,4,25040],[4],[],[],[],[],[11,4,25361],[11],[6,11],[4],[49,4],[11],[11],[],[11],[11],[],[],[]]
  | 24 => [[21],[21],[],[21],[],[2,21],[],[],[],[],[21],[],[23],[11,26],[31,25],[21],[],[6,9],[],[],[2012],[],[21],[31,21,25424],[],[],[],[23]]
  | 25 => [[4],[2,57],[4,2009],[],[],[],[2009],[22,2,49],[],[4],[26,4,25232],[],[],[],[11,4],[],[49,6],[6,12],[49],[4],[31,56],[49],[],[],[49],[49],[],[]]
  | 26 => [[4,2009],[4,31,0],[4],[4],[4,31],[4,12],[31,2],[31],[31,25104],[31],[49],[31],[],[31],[31,0],[4],[31],[31],[31],[12],[31]]
  | 27 => [[12],[12],[],[12],[],[],[2,12],[],[],[],[23],[12],[],[18,26],[12],[15,9],[12],[],[],[],[],[2020],[23],[],[12,25488],[12],[23],[]]
  | 28 => [[4],[4,34],[2,2009],[],[41],[],[],[],[7,26,31,25552],[],[],[21],[23],[31,26,25616],[11,1],[31],[31],[6,9],[],[31],[],[31,12],[],[],[56],[31,25680],[],[]]
  | 29 => [[4],[4,38],[2,2043],[],[41],[],[4],[],[7,26,49,25744],[],[],[23],[2043,25296],[49,26,25808],[11,1],[31,4],[15,6],[49],[],[31,4],[31,21],[],[12],[56],[],[49],[31],[56]]
  | 30 => [[4],[4,41],[],[2,25872],[21,41],[],[],[],[],[7,26,31,25936],[31,41],[21],[12],[11,4],[31,26,71],[31,41],[15,5],[6,9],[31],[31],[31],[],[],[],[31,12],[21],[31,23],[12]]
  | 31 => [[21,2020],[21,2020],[21,31],[21,26000,26064],[21],[21,23],[],[65,31],[31,2012,26128],[31,21],[49,23],[2012,27],[31,2012,71],[31,21],[49,23],[31],[31,25680],[49],[],[31,23],[23,26192]]
  | 32 => [[4],[4,12],[],[2,12],[12],[],[],[],[],[7,12],[31],[23],[12],[11,4],[31,12],[31],[15,6],[6,9],[31],[12],[],[31],[],[31],[],[31],[],[12]]
  | 33 => [[12],[12,23],[],[23],[2,23],[],[],[],[],[],[7,23],[21],[12],[11,31],[31],[31,23],[15,5],[6,9],[],[31],[],[],[31],[23],[],[],[],[21]]
  | 34 => [[12],[12],[],[12],[12],[12],[2,12],[],[],[],[21],[12],[7,12],[11,31],[12],[15,5],[6,12],[2009,12,26256],[],[],[56],[2036,12,26320],[12,21,26192],[12],[12,26384],[21],[],[]]
  | 35 => [[2],[2],[2],[2],[2],[2],[4],[4,11],[4],[11],[6,11],[],[4],[4,11],[4],[4],[4,11],[4,6,23120],[4,11],[4],[6]]
  | 36 => [[2],[2],[2],[2],[2],[2],[4],[4],[4,25],[56],[6,12],[4],[4],[4],[4],[],[4,49],[4],[4,49],[4,6],[6]]
  | 37 => [[],[4,21,24848],[],[4,21,31,23121],[4,21],[4,21,23],[4,21],[4],[4,21],[4,21],[4,12],[27],[31],[21],[23],[27],[21,27],[23,27],[],[23],[21]]
  | 38 => [[2],[2],[2],[],[2],[2],[4],[4],[4,25],[8],[12],[4],[4],[4],[4],[],[4,8],[4],[4,8],[4,6],[8]]
  | 39 => [[4,11,26448],[4,25],[4],[4],[4,11],[4,11,63],[],[],[11,4,26512],[11],[11],[4,25],[25],[11],[11],[4],[11],[11],[11],[11],[11]]
  | 40 => [[4],[4],[4],[4],[4],[4],[4,25],[],[4],[25],[11,26],[],[4],[4],[4],[4],[4,69],[4,6,26576],[4,49],[4],[11]]
  | 41 => [[4,25,26640],[4,25],[4],[4],[4,25],[4,12,63],[],[25,4],[],[25],[25,9],[25],[4,25],[25],[25],[4],[25],[49],[25],[12],[25]]
  | 42 => [[4],[4],[4],[4],[4],[4],[4],[4,25],[],[25],[12],[4],[4],[4],[4],[],[4,71],[4],[4,71],[4,6,26704],[12]]
  | 43 => [[4],[4],[4],[4],[4],[4],[4,11],[4],[4],[11],[11],[],[],[4,11],[4,6],[4],[4],[4],[4,11],[4],[11]]
  | 44 => [[4],[4],[4],[4],[4],[4],[4],[4],[4,25],[13],[11,12],[4],[],[4],[4,12,26768],[],[4,13],[4,11],[4,13,26832],[4,6,26896],[11]]
  | 45 => [[4,14480],[4,26960,27024],[4],[4],[4,6],[6,27088],[11,4],[49,4],[9],[],[6,4],[6],[4,26768],[9],[9]]
  | 46 => [[2],[2],[2],[2],[2],[2],[],[11,4],[31,4],[31,6],[6,12],[11,4],[31,4],[31,6],[6,12],[4],[11],[6,27152,4],[31,27153],[6,4],[6]]
  | 47 => [[2],[2],[2],[2],[2],[11,4],[31,4],[31,6],[6,12],[4],[11],[6,27216,4],[31,27217],[6,4],[6]]
  | 48 => [[],[4,27152,27216],[4,1],[4],[],[4,6,9],[4],[4],[4],[4],[4],[6],[4],[4],[6],[],[4],[6],[4],[4,6],[4,6]]
  | 49 => [[],[2,21,7,27281],[7],[10],[],[],[],[2,21,7,27344],[],[],[],[],[],[],[7,4],[7],[],[7,12],[],[],[7],[],[],[],[],[7,21,31],[],[]]
  | 50 => [[],[2,12,7,27409],[7],[10],[],[],[],[2,12],[],[],[],[],[],[],[7,4],[7],[7,21],[],[],[],[],[7],[],[],[],[23],[7],[]]
  | 51 => [[],[4,21,24912],[4,21,27],[4,21],[4,21],[4,12],[4,21],[4],[4,21],[4,21],[4,12],[27],[31],[21,31],[23],[27],[21,27],[23],[],[23],[21]]
  | 52 => [[],[4,2043],[2,4,20,29],[4,29],[],[4,9],[4,9],[],[2,4],[4],[4],[],[4],[7,26],[20],[],[],[12],[],[4],[20,21],[4],[4],[20],[],[23],[],[12]]
  | 53 => [[],[4,41],[],[4,41],[],[4,31],[4,49],[],[2,4],[],[4],[],[],[4],[4],[],[],[],[4],[4],[31],[49],[],[],[],[31],[],[]]
  | 54 => [[4,41],[4,41],[4],[4,41],[4,2012],[4,2043],[7,41],[7,4,41],[7],[7,55],[7,55],[20,4,41],[31,4,41],[31,2012,5],[49,2043,9],[4],[20,4],[20,4],[31,27472],[31,4],[31,2066]]
  | 55 => [[],[0,41],[],[4,41],[],[4,11],[4,18],[4],[],[],[4],[2012],[2043],[4],[4],[],[],[],[4],[4],[31,21],[49,12],[],[],[],[27536],[],[]]
  | 56 => [[],[4,31,65,27472],[65],[27],[31,11],[],[11],[4,27536],[],[],[27600],[],[],[],[],[31,65,27664],[31],[49],[27],[],[],[],[],[20],[],[],[],[49]]
  | 57 => [[],[0,41],[],[4,41],[],[4,25],[4,12],[4],[],[],[4],[31],[],[4],[],[4],[],[],[4],[4],[31],[12],[4],[],[],[31],[12],[]]
  | 58 => [[4,57],[4,11,0],[4],[4],[4,11],[4,11,27280],[11,2],[11,57],[22,4],[11],[11],[11],[11,4],[11],[11],[4],[11],[11],[11],[11],[11]]
  | 59 => [[],[0,55],[],[21,3,26449],[],[15,21],[21,15],[7],[],[10],[21,7,27344],[],[],[7,2],[],[],[21],[],[20,4],[31],[21],[23],[],[],[],[21],[],[]]
  | 60 => [[],[7,12,55],[12,3,26513],[],[12,9],[12],[7,12],[12],[7,12],[12],[12],[7,10],[7],[7,23],[7,12],[10],[23],[12],[12,23],[12],[12]]
  | 61 => [[],[3,2012],[2,11,21,20,27728],[11,21,3,92],[],[21],[6,9],[],[2,21],[20],[20],[],[],[4,26],[26],[],[],[],[],[20],[4,21],[20,12],[20],[],[20],[21],[],[]]
  | 62 => [[],[21,24976],[21,31,26577],[21,5],[21],[21],[21],[21],[21],[21],[21],[31],[31],[21],[23],[31],[21],[23],[21],[23],[21]]
  | 63 => [[4,57],[4,49,0],[4],[4],[4,56],[4,12,27408],[22,49,2],[22,4],[22,4,57],[22,56],[22],[49],[49],[49,5],[49],[4],[49],[49],[49],[12],[49]]
  | _ => []
noncomputable def s29_h8_5 : Nat → List (List Nat)
  | 0 => [[],[0,55],[],[11,12,3,26641],[],[12,6],[6,12],[7],[],[10],[12],[],[],[7,2],[],[],[],[12],[20,4],[12],[23],[12],[],[],[],[23],[],[]]
  | 1 => [[],[3,12,2043,25296],[6,12,49,27792],[11,12,3,95],[],[12,6],[4,12],[],[12],[],[12],[],[4],[7],[],[],[],[],[],[],[23],[],[12],[23],[],[23],[12,31],[12]]
  | 2 => [[],[3,2020],[2,11,12,20,27856],[11,12,3,95],[],[12,9],[11,9],[],[2,12],[12],[12],[],[],[4,26],[26],[],[],[],[],[12],[20,21],[4,12],[12],[20],[],[23],[],[12]]
  | 3 => [[],[12,25168],[12,31,26705],[12,9],[12],[12],[12],[12],[12],[12],[12],[31],[12],[23],[12],[12],[23],[12,31],[12,23],[12],[12]]
  | 4 => [[4,14608],[4],[4,31,5],[4,36],[4,21],[4,23],[20,4],[31,25616],[31],[31],[49,23],[20,4,31,1],[4],[20,4],[20,56,4],[31],[31],[31,9],[31],[31],[23]]
  | 5 => [[],[4,2009],[4,28],[],[],[4,5],[4,15],[2009],[4],[],[4],[],[],[],[7,26],[],[],[],[4],[],[],[],[4],[4],[23],[21],[],[]]
  | 6 => [[],[3,26,25552],[11,26,3,92],[2,26,25616],[],[15,11],[11,15],[26],[],[2,26],[26],[],[],[],[],[],[],[],[20,4],[],[],[],[26,31],[4,21],[49,12],[31],[],[]]
  | 7 => [[],[4,31,25680],[4,31],[4,27],[4,31],[4,11,23],[4,2042],[4,31],[4],[4,31],[4,23],[20,31],[20,4],[31],[49],[],[20,27],[20,23],[20,4,27],[20,49],[31]]
  | 8 => [[4,14672],[4],[4,39],[4,39],[4,23],[4,12],[20,4],[49,25808],[31,4],[31,23],[49,27792],[20,4,39],[4,12],[20,56],[20,4],[31,4],[31,23],[39],[31,49],[12],[23,56]]
  | 9 => [[],[4,2043],[4,29],[],[],[4,6],[4,12],[2043],[4],[],[4],[],[4],[],[7,26],[],[],[12],[4],[4],[],[],[4],[23],[4],[23],[],[12]]
  | 10 => [[],[3,26,25744],[11,26,3,95],[2,26,25808],[],[26,6],[6,18],[26],[],[2,26],[26],[],[],[20],[],[],[],[],[12,4],[],[],[],[26,31],[31,21],[4,12],[49],[],[56]]
  | 11 => [[],[4,25872],[4,36],[],[],[4,8],[4,12],[14736],[4],[4],[],[4],[12],[],[31,4],[7,26],[],[],[4],[4],[],[],[4,21],[21],[12],[4],[12],[12]]
  | 12 => [[],[7,26,25936],[26,10,92],[],[2,26,71],[15,25],[26,15],[26],[],[26],[2,26],[],[],[],[26],[],[31],[],[31],[20,4],[],[],[21,26],[31],[],[4,21],[49],[]]
  | 13 => [[],[26000],[21,31,26961],[4,21,8],[],[],[21],[14800],[21],[4],[],[21],[23],[],[31,2045],[65,2034],[],[],[31],[31],[31],[],[],[],[23],[14,21],[23],[12]]
  | 14 => [[],[4,21,26064],[4,21,36,27025],[],[4,21],[4,12],[4,21,14864],[4,21],[],[4,21],[4,12,23],[27600,4],[2065,2045],[21],[23],[2063],[21],[23],[21],[23],[21]]
  | 15 => [[],[31,2012,26128],[31,27089],[31,71],[4,31,71],[],[31],[2045],[],[2045],[4,2034],[],[],[],[31],[],[31],[],[31],[31],[31],[],[],[],[],[14,21],[49],[49]]
  | 16 => [[],[12,26192],[12,33,26769],[12,5],[12],[12],[12],[12],[12],[12],[12],[49],[31,49],[12],[12],[31],[12,49],[12,49,27920],[12,31],[],[]]
  | 17 => [[],[12,2036],[2,11,12,20,27984],[12,20,32],[],[12,5],[6,9],[],[2,12],[12],[12],[],[],[7,26],[20,31],[],[],[12],[],[12],[4,21],[4,12],[12],[20,21],[12],[12,21,49],[12],[]]
  | 18 => [[],[12,26320],[12,28048,28113],[],[12,5],[12],[12],[12],[12],[12],[12],[20,2036],[12],[21],[12],[12],[20,21],[12],[12,21,27920],[12],[12]]
  | 19 => [[],[12,26384],[12,31,26897],[12,5],[12,5],[12],[12],[12],[12],[12],[12],[31],[12],[21],[12],[12],[21],[12,31],[12,14],[12],[12]]
  | 20 => [[4,12],[4],[4,12],[],[4,12],[4,12],[39],[12],[12,22],[31,23],[12],[12],[4,12],[31],[12],[],[12],[12],[12,15],[12],[12]]
  | 21 => [[4,12],[4],[4],[],[4,6],[4,12],[11,4],[12],[12,0],[31,6],[6,12],[4,12],[11,4],[11],[6,4],[12],[12],[6,4],[12,15],[6,12],[6,12]]
  | 22 => [[22],[],[11,18],[2043,52],[63],[4,11,27345],[],[22],[22],[],[],[18],[0,18],[11,2],[49,4],[15,6],[2053,28176],[0,18],[],[],[],[11,18,79],[],[],[2068],[18],[63],[]]
  | 23 => [[22],[11,18,22],[22],[22],[11,18],[18,0],[11,18],[2043,52],[63],[11,28240,18],[18,0],[11,18],[11],[11],[11,18],[63],[11,18],[18],[11,18],[18],[]]
  | 24 => [[7],[10],[7,12],[],[12],[12],[7],[7],[7],[7],[7],[7],[7,10],[10],[10],[],[7],[7],[7,15,84],[7,12],[12]]
  | 25 => [[4,2068],[],[],[4,11],[39],[],[],[],[],[0,18,12],[18,4,12],[15,9],[18],[22],[0,22],[22],[],[],[11,1],[18],[],[],[],[31],[7,18],[31],[],[18]]
  | 26 => [[4,2021],[4,29],[4,29],[4],[4,63],[4,18],[18,22,4],[22,70],[22,4],[22,63],[22,70],[18,4],[4],[18,4],[18],[39],[100],[29],[39],[39],[49,18,70]]
  | 27 => [[],[],[49],[],[56],[4],[],[12],[],[12],[],[12],[0,12],[11,4],[12],[15,6],[2009,28305],[0,12],[],[],[],[2040],[],[],[12,28368],[12],[31,12],[]]
  | 28 => [[4,2040],[],[3,39],[39],[],[],[4],[],[0,11,22,20,28432],[11,22,4,29],[],[15,9],[11,22,9],[0,22],[20],[20],[],[22],[],[20],[20,25],[3,12],[12],[20],[],[],[],[22]]
  | 29 => [[12,22,28368],[12,22],[12,31],[12],[12,31],[12],[],[22,31],[22,9],[22],[22],[22],[22],[22],[22],[31],[31],[22],[31],[12],[22]]
  | 30 => [[7,12],[12],[12],[12],[12],[12],[7,10],[7,12],[7,12],[7,23],[7,12],[10,12],[12,11],[66,10],[12,101],[12],[12],[12],[12,15],[12],[12]]
  | 31 => [[22,26],[11,59,23185],[26,1,13648],[26,20],[26,11],[11,18],[11,22,26],[],[22,20],[22,11],[11,18],[11,70],[11,20],[11],[11],[2000,31,4],[100],[11,18],[100],[11,18],[11,70]]
  | 32 => [[4,12],[4,12],[4,12],[4,12],[4,11],[4,12],[11,20],[12],[12,22],[19],[11,12],[11,4],[],[11],[11,1],[],[12,19],[11,4],[12,15,28496],[11,12],[11,12]]
  | 33 => [[12],[12],[12],[12],[12],[12],[22,26],[12,22],[],[22,26],[12],[12],[12,11],[31],[12],[12,9],[12,102],[12],[12,15],[12],[12]]
  | 34 => [[4,12],[4,12],[4,12],[4,12],[4,12],[4,12],[18,4],[12],[12,22],[19],[12],[12,11],[],[18,4],[12],[],[12,19],[12],[12,15,28561],[12],[12]]
  | 35 => [[12],[12],[12],[],[8],[12],[20],[12],[12,22],[8],[12],[12],[12,11],[8],[12],[],[8,12],[12],[8,12,28497],[12,28560],[8]]
  | 36 => [[12],[12],[12],[],[8],[12],[33],[12],[12,22],[8],[12],[12],[12,11],[8],[12,33],[],[8],[12],[8],[12],[8]]
  | 37 => [[12],[12],[12],[8],[8],[12],[33],[12],[12,0],[8],[12],[12],[12,11],[8],[12,33],[8],[8],[12],[8],[12],[8]]
  | 38 => [[7],[4,0],[],[],[41],[2012],[2043],[0,41],[7,41],[41],[],[],[],[],[11,41],[],[2029,11],[11,18],[20,4],[41],[31,56],[49,80],[],[],[],[28624],[],[]]
  | 39 => [[4,41],[4,31,0],[4],[4,41],[4,31],[4,49],[7,31,2],[7,4],[7],[7,31],[7,49],[20,4,31,1],[],[31],[31,9],[4],[20,4],[20,4],[31],[31],[31]]
  | 40 => [[3],[21,0,24],[],[2022,3,23440],[10],[],[],[0,24],[3,24],[],[],[24],[],[],[],[31,2036,28689],[15,21],[2036,15],[3],[31,10],[31,11],[11,18],[],[],[2069],[],[],[]]
  | 41 => [[25],[],[],[],[11],[],[11],[25],[25],[],[],[0,11],[],[11],[56,61],[11],[],[6,9],[],[],[11,79],[],[],[2070,28752],[],[],[11],[11,28816]]
  | 42 => [[22],[4,0,11],[],[],[],[11],[2053,28240],[0,57],[22,57],[57],[],[],[57],[],[11],[11,4],[11,28880],[],[11],[49,66],[11],[2053,28944],[],[],[11],[],[11],[11]]
  | 43 => [[22,57],[6,0],[11],[49],[6],[6,28176],[6,2],[11],[22,49],[6],[6,57],[6,1],[6,4],[6,5],[],[11],[6],[6],[6],[6],[6]]
  | 44 => [[22],[],[],[],[11],[18],[],[22],[22],[],[],[],[0,18],[11,12],[80,12],[15,9],[2053,28944],[],[],[],[],[11,18,79],[],[],[2068],[18],[63],[]]
  | 45 => [[7],[],[],[4,29008,2003,29072],[27536],[11],[63],[7,41],[41],[0,91],[41],[],[],[11,4],[2029,15,2070,2003,29137],[28624,31,4],[2029,15,5],[6,9],[11,3],[41],[20],[],[],[],[11,18],[],[11],[29200]]
  | 46 => [[7],[],[],[4,2068,29264],[],[11],[11],[7,12],[41],[0,87],[],[],[],[11],[11,2068,12],[31,4],[11],[11],[11],[11],[],[11],[],[11],[],[11],[],[11]]
  | 47 => [[22],[],[],[],[4,63],[11],[11],[22,23],[63],[],[0,63],[],[],[11],[31,12],[11,63],[11],[11],[],[11],[],[],[11,4],[],[],[],[],[11]]
  | 48 => [[22],[],[],[],[11],[18],[4,11],[22],[22],[],[],[18],[0,11],[11],[31,12],[11],[6,18],[2053,29328,5],[],[],[11],[11,79],[29200],[11],[2037,11,29392],[11],[],[]]
  | 49 => [[3,10],[10,12],[10],[10],[12,11],[12],[3,10],[3],[3,7],[3,10],[3,10],[],[],[10,15],[10,18],[3],[10],[10],[10],[10],[18]]
  | 50 => [[3],[3],[7],[3,12],[12],[12],[3],[3],[3],[3],[3],[3],[],[3],[3,12],[],[7,19],[7,12],[3,15,84],[3,12,29456],[12]]
  | 51 => [[4,29008,103,29072],[103],[],[27600],[],[],[],[],[],[31,36],[0,103,2003,29137],[15,8],[49,12],[36],[36],[0,103],[],[],[36],[11,2003],[],[],[11,2003],[],[],[7,11],[11,18],[2071]]
  | 52 => [[],[6,2001],[],[4,2001],[],[],[6],[3,38],[],[3,6],[],[6],[38],[],[],[6,10],[6],[],[9,1],[56],[6],[],[31,4],[6],[1,38],[],[6],[6]]
  | 53 => [[3,38],[11,3],[2000,2,2001,29136],[31,10],[15,6],[6,27665,15],[3],[3,38],[3,10],[3,6,38],[3,15,38],[11,3],[10,29521],[11],[6,3],[31,10],[15,6],[6,15,38],[15,6],[6,31,10],[6,100]]
  | 54 => [[11,29200],[],[],[2071],[49],[63],[],[],[],[11,49,29520],[11,12],[6,11,9],[11],[25],[],[25],[25],[],[],[11],[11],[11,20],[],[11],[],[11],[11],[]]
  | 55 => [[4,2068,29264],[],[],[],[],[],[],[],[],[11,4,12],[0,11,12],[11],[6,11],[39],[],[0,88],[],[],[11],[11],[],[],[18,4],[],[],[11],[7,11],[11]]
  | 56 => [[7,12],[11],[12],[11,12],[11],[11],[7,10],[7],[7,11,12],[7,11],[7,11],[10,11],[11],[11],[11],[11,0],[11],[11],[11],[11],[11]]
  | 57 => [[],[2,0,21,3,29585],[0,3],[3],[7],[15,5],[6,9],[2,21],[3],[3],[7],[],[],[],[3],[3,4],[],[3,12],[],[],[3],[],[],[],[],[21],[],[]]
  | 58 => [[11,2037],[],[],[4,2000],[31,33],[],[],[],[],[0,11,12],[11,12],[11],[6,9],[22],[0,22],[22],[],[],[11],[11],[],[11],[],[7,11],[7,11],[11],[11],[]]
  | 59 => [[11,29392],[22],[11],[31,2037],[11],[11],[],[],[11,12,29649],[11],[11],[11,22],[22],[11],[11],[11],[11],[11],[11],[11],[11]]
  | 60 => [[3,26],[11,79,29713],[26,21],[26,10],[26,11],[11,18],[3,26],[],[3,10],[3,11],[3,18],[],[11,10],[11],[11],[10,20],[31],[11,3],[31],[11,10],[11]]
  | 61 => [[3,26,14928],[11,3],[26,2,13584],[26,10],[15,11],[11,15],[3],[],[3,10],[3,11],[3,15],[11,3],[10],[11],[11],[31,10],[15,11],[11,15],[15,10],[11,10],[11]]
  | 62 => [[3,26],[11,79,29777],[26,12],[26,10],[26,11],[11,18],[3,26],[],[3,10],[3,11],[3,18],[],[11,10],[11],[11],[10,12],[95,15],[11,3],[49,10],[11,10],[11,70]]
  | 63 => [[3,26],[11,3],[6,2001,29840],[26,10],[26,6],[26,4],[3],[3,26],[3,10],[3,6],[],[6,9,3],[10],[11],[11,3],[6,10],[6,9],[],[49,6],[49,10],[63,6]]
  | _ => []
noncomputable def s29_h8_6 : Nat → List (List Nat)
  | 0 => [[3,26,14992],[11,3],[26,2,13648],[26,10],[26,6],[6,18],[3,11],[],[3,10],[3,6],[3,18],[11,3],[10],[11],[6,3],[49,10],[100],[6,18],[49,6],[6,10],[6,70]]
  | 1 => [[21,12944],[11,21,5],[],[21,20],[5],[11,17],[11,61,29713],[37,2002,13584],[37,20],[5],[11,17],[5],[11,20,29905],[5],[11],[2012,31,4],[5],[11,29968,30032,17],[5],[11,17],[5]]
  | 2 => [[3,2020],[11,20,29905],[20],[20,21],[13],[11,18],[3,20],[3,10,20],[3,20],[3,11],[3,18],[11,10],[],[11],[11,19],[],[13],[11,10],[13,20],[11,20,30096],[11]]
  | 3 => [[],[],[4],[],[],[],[4],[],[6,2001],[3,2001],[],[],[2001],[6,4],[11],[],[],[],[],[6,4],[6],[],[31,4],[6],[6],[],[6],[6]]
  | 4 => [[4,2009],[4],[],[4],[4,6],[4,29],[11,4],[40,2001,13648],[39],[40,6],[6,54,29840],[11,4],[4],[11],[6,4],[39],[2001,15,5],[6,29],[39],[6,4],[6,30160]]
  | 5 => [[2009],[],[6,2001],[4,2001],[],[],[6],[11],[3],[],[],[],[26],[6,3],[11],[],[],[],[],[6,10],[6],[],[31,4],[6],[26,6,38],[],[6],[6]]
  | 6 => [[22,2027],[11],[6,30160],[31,33],[6],[6,4],[11],[6,70],[22,33],[6],[6],[6],[11],[6],[6],[6],[6],[],[6,33],[6,31,30224],[]]
  | 7 => [[22,2027],[11,79,30289],[32,12],[31,20],[31,11],[11,18],[11,0,69],[],[22,20],[22,11],[11,18,70],[],[11,20],[11],[11],[31,33],[31,15,5],[11,18],[31,33],[11,31,18],[11]]
  | 8 => [[22,2027],[11,31,32],[2000,2,2001,30352],[31,33],[31,11],[11,18],[11,22,31],[22,69],[22,33],[22,11],[11,18,70],[11,69],[11,31],[11],[11],[31,33],[31,11],[11,18],[31,33],[11,31,18],[11]]
  | 9 => [[22,2021],[11,31],[31,12],[31],[31],[11,18],[11,22],[],[22,31],[22,11],[11,18],[],[11,31],[11],[11,31],[31],[31,30097],[11,31,30224],[31],[11,18],[11]]
  | 10 => [[],[4,0],[],[41],[],[2003],[],[0,24],[3,24],[],[24],[],[],[],[],[31,41],[31,25],[49,12],[3],[31,4],[31,11],[11,18],[],[],[],[],[],[]]
  | 11 => [[],[11,0],[],[2026,3,23824],[],[],[],[0,24],[3,24],[],[],[],[24],[],[],[11,7,30417],[11],[6,11],[3],[49,10],[11],[11],[],[11],[],[],[],[]]
  | 12 => [[],[],[],[],[25],[],[],[25],[],[25],[],[0,25],[],[11,31],[31,8],[25],[],[6,9],[],[],[2033],[],[],[31,25,30480],[],[],[],[49,12]]
  | 13 => [[],[12,0],[],[10],[2009],[],[],[0,55],[7,55],[],[],[],[55],[],[11,3],[],[49,6],[6,12],[49],[7],[31,56],[49],[],[],[],[49],[],[]]
  | 14 => [[7,55],[12,31,0],[12,10],[12,28304],[12,31],[12],[7,31,2],[7,10],[7],[7,31],[7,12],[31],[],[31],[31,2],[10],[31],[31],[31],[12],[31]]
  | 15 => [[],[],[],[],[56],[],[],[12],[],[12],[],[],[0,12],[18,49],[12],[15,9],[12],[],[],[],[],[2033],[],[],[12,30544],[12],[31,12],[]]
  | 16 => [[],[],[4,2009,31,30608],[],[],[25],[],[3,34],[0,34],[],[34],[],[],[31,2009,30672],[11,1],[31],[31],[6,9],[],[31],[],[31,12],[],[],[56],[31],[],[]]
  | 17 => [[],[],[4,2040,30736],[],[],[56],[4],[3,38],[0,38],[],[38],[],[38],[49,2009,30800],[11,1],[31,4],[15,6],[49],[],[31,4],[31,25],[],[12],[56],[],[],[31],[56]]
  | 18 => [[],[],[],[4,2063,31,30864],[31],[25],[],[7,41],[],[0,91],[41],[],[],[11,4],[31,2009,8],[31],[15,5],[6,9],[31],[31],[31],[],[],[],[31,12],[],[31],[12]]
  | 19 => [[],[],[],[4,12],[12],[31],[],[7,12],[],[0,12],[12],[],[],[11,4],[31,12],[31],[15,6],[6,9],[31],[12],[],[31],[],[31],[],[31],[],[12]]
  | 20 => [[],[],[],[],[4,63],[25],[],[22,23],[],[63],[0,63],[],[],[11,31],[31],[31,63],[15,5],[6,9],[],[31],[],[],[31],[],[],[],[],[25]]
  | 21 => [[],[],[],[],[12,25],[12],[4,12],[12],[],[12],[],[12],[0,12],[11,31],[12],[15,5],[6,12],[2021,12,30928],[],[],[56],[2036,12,30992],[12],[12],[12,31056],[25],[],[]]
  | 22 => [[4,2009,30608],[37],[],[],[],[],[],[],[11,4],[0,31,2002,30672],[],[15,5],[11,15],[],[0,37],[36],[],[],[20,3],[],[],[],[31],[3,25],[49,12],[],[],[]]
  | 23 => [[3,34],[20,3],[31,30672],[31],[31],[49,63],[3],[3,31,34],[3,10,34],[3,25],[3,34],[20,3],[10],[20,3],[20,56,3],[31],[31],[31,9],[31],[31],[31]]
  | 24 => [[4,2040,30736],[40],[],[],[],[],[4],[],[11,39],[0,40,2001,30800],[],[40,6],[6,40,12,16],[],[0,40],[39],[],[40],[20,3],[12],[],[],[49],[31,25],[39],[],[],[56]]
  | 25 => [[3,38],[20,3],[49,30800],[31,10],[31,56],[49],[3],[3,38],[3,10,38],[3,38],[3,22],[20,3],[10],[20,3],[20,3],[31,10],[31,49,5],[38],[31],[31,10],[31,22,56]]
  | 26 => [[4,2063,30864],[103],[],[31],[],[],[],[],[31],[],[0,31,8],[15,8],[31,12],[],[36],[0,103],[],[],[31],[20,3],[],[],[25,31],[],[],[7,25],[49],[12]]
  | 27 => [[4,12],[],[],[12],[],[],[],[],[11,4],[],[0,12],[31],[6,12],[],[12],[0,12],[],[],[12],[20,3],[],[],[12,22],[],[],[31],[7,12],[12]]
  | 28 => [[],[2,0,12,3,31121],[0,3],[3],[7],[12,6],[6,9],[2,12],[3],[3],[7],[],[],[],[3],[3,4],[3,21],[],[],[],[],[3],[],[],[],[23],[],[]]
  | 29 => [[12,2036],[],[4,2001],[12,31],[],[],[],[],[0,11,22,20,31184],[20,22,32],[],[15,5],[6,22,9],[0,22],[20,22],[20],[],[22],[],[20],[3,25],[3,12],[20],[20,25],[20,12],[20],[20],[]]
  | 30 => [[12,22,30992],[12,22],[12,2001],[12],[12,25],[12],[],[20,22,31248],[],[22,5],[22,9],[20,22],[12,22],[22],[22],[20],[20,25],[20,12],[25,49],[12,31],[22]]
  | 31 => [[12,22,31056],[12,22],[12,31],[12],[12,25],[12],[],[22,31],[22,5],[22,5],[22],[22],[22],[22],[22],[31],[25],[22,31],[25],[12],[22]]
  | 32 => [[],[4,21,15184],[4,21,27],[4,21,31313,10193],[4,21],[4,6,12],[4,21,15120],[4,21],[4,21],[4,21],[4,12],[27],[46,2012],[21],[23],[27],[21,27],[23],[],[23],[21]]
  | 33 => [[7,12],[12],[12],[12],[12],[12],[7,10],[7,12],[],[7,26],[7,12],[12],[10,12],[31],[12,101],[],[12,46],[12],[12,15],[12],[12]]
  | 34 => [[7,12],[11,10],[12],[12],[12],[6,12],[7,10],[7],[],[7,6],[6,12],[10,12],[11,10],[11],[6,101],[12],[12,102],[6,7],[12,15],[6,12],[6,12]]
  | 35 => [[2001],[12],[],[],[],[],[4],[18,2001],[],[3,2001],[],[],[],[],[],[18,12],[17],[],[9,3],[12],[17],[],[49,10],[15,6],[2001,31312],[],[49],[6]]
  | 36 => [[12,15248,15312],[12,16],[],[12],[12,17],[12,4],[18,96],[40,2001],[40,12],[17],[],[16],[18,12],[17],[16],[2040],[17],[16,31376,10192],[17],[12],[16]]
  | 37 => [[2027],[2001],[],[12,2001],[],[],[2002],[3],[11],[],[],[],[],[],[],[],[63],[],[9,3],[95],[18],[],[49,10],[15,6],[],[],[49],[6]]
  | 38 => [[3,12],[12],[12],[12],[12],[12],[3,95],[3,10,12],[3],[3,19],[],[12,18],[],[18,19],[],[],[12,19],[12,31440],[12,15,31504],[12],[12]]
  | 39 => [[10,15376],[12,49],[12,10],[12,4],[12,31],[9],[10,49],[10],[10,12,101],[10,101],[9],[],[18,12,49],[18,10,49],[9],[18,10,12],[10,31,31440],[9],[],[9],[9]]
  | 40 => [[12,13392],[11,12,16],[],[12],[12,11],[11,12],[11,59,29777],[40,2001,13648],[40,12],[17],[11,12],[11,16],[11,12],[11],[11],[2028,31,4],[17],[11,31568,1,12],[17],[11,12],[11,16]]
  | 41 => [[3,12],[11,12],[12],[12],[12],[11,12],[3,20],[3,10,12],[3,12],[3,11],[3,12],[11,10],[],[11],[11,1],[],[12,19],[11,10],[12,15,31632],[11,12],[11,12]]
  | 42 => [[12],[12],[12],[],[12],[12],[88,31],[12],[12,0],[31,23],[12],[12],[12,11],[31],[12],[12,9],[12],[12],[12,15],[12],[12]]
  | 43 => [[7,12],[12],[12],[12],[12],[12],[7,10],[7,12],[7,12],[7,19],[7,12],[12,11],[],[18,10],[12,31,31440],[],[12,19],[12],[12,15,31697],[12],[12]]
  | 44 => [[12],[12],[12],[12],[12],[12],[20],[12,22],[],[22,25],[12],[12],[12,11],[20],[12],[],[12,71,31505],[12],[12,15,31633],[12,31696],[12]]
  | 45 => [[12],[12],[12],[12],[12],[12],[22,31],[12,0],[],[22,25],[12],[12],[12,11],[31],[12,33],[],[12,14],[12],[12,15],[12],[12]]
  | 46 => [[12],[12],[12],[12],[12],[12],[22,33],[12,22],[12,0],[22,25],[12],[12],[12,11],[33],[12,33],[12,5],[12,71],[12],[12,14],[12],[12]]
  | 47 => [[4,2009,18320],[4],[],[4],[4,15,11],[4,15],[11,4],[2009,0,18448],[31,4],[15,11],[11,15],[11,4],[4,36],[11],[11],[31,4],[15,11],[11,15],[15,4],[11,4],[11]]
  | 48 => [[10,26,18384],[11,10],[26,2,18448],[26,10],[15,11],[11,15],[10],[],[10],[10,15,11],[10,15],[11,10],[10,79],[11],[11],[31,10],[15,11],[11,15],[15,10],[11,10],[11]]
  | 49 => [[4,2009,18512],[4],[],[4],[4,6],[4,6,12],[11,4],[2009,0,18640],[31,4],[31,6],[6,12],[11,4],[4,39],[11],[6,4],[31,4],[31,6],[6,12],[31],[6,4],[6,31760]]
  | 50 => [[10,26,18576],[11,10],[26,2,18640],[26,10],[26,6],[6,18],[10,11],[],[10],[10,6],[6,18],[11,10],[10,79],[11],[6,10],[31,10],[31,6],[6,18],[31],[6,10],[6,31824]]
  | 51 => [[12,2020],[6,31760],[11],[12],[6],[6],[6,31824],[11],[31],[6],[6],[],[],[6],[],[11],[6],[6],[6,31],[6],[]]
  | 52 => [[12,2009],[11,33],[11],[12],[11],[11],[11,33],[11],[31],[11],[11],[],[11,5],[11],[11],[11],[11],[11],[11],[11],[11]]
  | 53 => [[2],[2],[2],[2],[2],[2],[],[3],[3,4],[3,21],[3,12],[41],[41],[2020,15,5],[2021,6,9],[4],[41],[41],[41,31888],[12],[23]]
  | 54 => [[],[4,21,31888],[4,21,27],[4,21,31953,21905],[4,21],[4,6,12],[4,21],[4,21],[4,21,32016,32080],[4,21],[4,12],[27],[31,2045],[21],[23],[27],[21,27],[23],[],[23],[21]]
  | 55 => [[2043],[4],[],[12],[12],[],[4],[20,2040],[3,2032],[12],[],[],[12],[],[11,12,79],[],[20,56],[],[49],[12],[31,11],[29],[],[49],[12,32144],[12,56,32208],[12],[12]]
  | 56 => [[12,18896],[12],[12],[],[12],[8],[2071,49],[12],[2071],[12],[8],[12],[2063],[12,32272],[8],[8],[12],[8],[12,32336],[8],[]]
  | 57 => [[2040],[2040],[4,2032],[20],[],[],[49],[3],[],[20],[20],[],[95],[],[11],[],[56],[],[49],[20],[31,11],[1,95],[],[49],[20,11,32400],[20,56,32464],[20],[56]]
  | 58 => [[12,2057],[6,49,32529],[11,31],[12,49,32272],[12,49],[9],[6,49,32593],[11,31],[15,49],[31,12,33],[9],[],[6,15,33],[6,31,12,33],[],[11,31,33],[11,12,33],[9],[],[],[9]]
  | 59 => [[12],[11,12],[11,12],[12],[11],[11,12],[11],[11,12],[12],[11],[11,12],[11],[],[11],[],[],[11],[],[11,12,32656],[11,12],[11]]
  | 60 => [[12,18960],[11,32144],[11,12],[12],[12,11],[11,32400],[11,12,32720],[27],[31,11],[11],[],[11],[],[11],[27,32784,32848]]
  | 61 => [[12,2053],[11,56],[12],[12,15],[12,11,19],[11,56],[11,56],[27],[15],[15,19],[11,12,15],[11,12],[11,15,19],[11,15,19],[],[15,12],[15,12],[11,27,32784],[],[11,12,15],[11,15,32912]]
  | 62 => [[12,19024],[12,32208],[12],[12,32976],[12,27921],[20,32464],[27],[15,33040],[49,12,31504],[20],[15,33104],[],[15,12],[12,27,32656,32848],[15,33168]]
  | 63 => [[12],[11,12],[12],[12],[12],[12],[11,56],[12],[12],[19],[12],[11,12],[],[11],[],[],[12,19],[12,33232],[12,15,32912],[12,33296],[]]
  | _ => []
noncomputable def s29_h8_7 : Nat → List (List Nat)
  | 0 => [[2001],[6],[],[],[],[6],[4,6,32017],[6,2001],[],[22,2001],[],[],[6],[],[],[6,12],[6],[],[9,11],[12],[6],[6],[31,12],[6],[2001,31952],[49],[49,6,33360],[]]
  | 1 => [[12,19088,19152],[11,16],[],[12],[12,6,17],[12,4,16,32081],[11,109],[2001,19280],[56,12],[17],[16],[11,16],[11,12],[11],[11,16],[56,12],[17],[16,33424,21904],[17,32529],[12,16],[]]
  | 2 => [[2027],[6,2001],[],[12,2001],[],[6],[2040],[6],[11],[],[],[],[6],[],[],[6,56],[6],[],[9,11],[56],[6],[6],[31,12],[2001,33489],[6],[49],[49,6,33552],[]]
  | 3 => [[22,2020,19216],[11,110],[2002,2001,19280],[56,111],[100],[70],[11,70],[],[22,111],[22,6],[22,70],[11,70],[11,110],[11],[11,70],[56,111],[100,33617,84],[70],[56,32593],[56,70],[]]
  | 4 => [[12,2037],[6,49],[11,31],[12,4],[12,31,33],[9],[6,49],[11,31],[31,33680],[31,33],[9],[],[6,12,33],[6,12,33],[6],[11,12],[11,12,31,33232],[9],[],[9],[9]]
  | 5 => [[11280,19344],[6,33360],[11,31],[31,33744],[9],[6,33552],[11,31],[31,33808],[9],[],[6,49],[6],[11,31,33872],[9],[9]]
  | 6 => [[12],[11,12],[12],[],[12],[12],[11,31],[12],[12],[31,6],[12],[11,12],[11,12],[11],[11,12],[12],[12],[12],[12,15],[12],[]]
  | 7 => [[12],[11,12],[12],[12],[12],[12],[11,31],[12],[],[22,6],[12],[11,12],[11,12],[11],[11,33936,12,34000],[12],[12,102,32721],[12],[12,15,84],[12],[]]
  | 8 => [[12],[11,12],[11,12],[12],[11],[11],[11],[11,12],[12],[11],[11],[11],[],[11],[11,34064],[],[11],[],[11,12,34065],[11,12,34128],[]]
  | 9 => [[12,2036],[11],[11,31],[6,11],[12],[9],[11],[11,31],[6,11,33936],[20],[9],[],[6,11],[11],[9],[6,11],[11,12,34064],[9],[],[6],[9,20,32785]]
  | 10 => [[12,19408],[11,34192],[6,12],[12],[9],[11,34256],[6,12,34000],[31,12],[9],[6,11],[11,12,34320],[9],[],[6],[9,32657,32849]]
  | 11 => [[12,2036,19472],[11,12,5],[],[12],[5],[11,12],[11,79,30289],[2001,0,19600],[2001,12],[5],[11,12,16],[5],[11,12],[5],[11],[2012,31,4],[5],[11,34384,1,12],[5],[11,12],[5]]
  | 12 => [[22,26,19536],[11,79,24721],[26,2,19600],[26,20],[26,11],[11,18],[11,22,26],[],[22,20],[22,11],[11,18],[11,69],[11,20],[11],[11],[2000,31,4],[69],[11,18],[69],[11,18],[11]]
  | 13 => [[12],[11,12],[12],[12],[12],[11,12],[11,20],[12],[12,22],[13],[11,12],[11,12],[],[11],[11,1],[],[12,13,32913],[11,12,34064],[12,13,34448],[11,12,34512],[11]]
  | 14 => [[12,2036,19664],[11,12],[],[12],[5],[11,12],[11,79,34577],[2001,22,19792],[2001,12],[5],[11,12,16],[],[11,12],[5],[11],[2036,56,12],[5],[11,34640,24016,12],[5,32977],[11,34192,12],[5]]
  | 15 => [[22,2027,19728],[11,79,34577],[2000,12,2001,19792],[2036],[69],[11,18],[11,22],[],[22,20],[22,11],[11,18,70],[],[11,20],[11],[11],[2000,56,12],[69],[11,18],[69,33041],[11,34256,18],[11]]
  | 16 => [[12],[11,12],[12],[12],[12],[11,12],[11,20],[12],[12,22],[13],[11,12],[11],[],[11],[11,12],[],[12,13,33169],[11,12,34320],[12,13,34448],[11,12,34512],[11]]
  | 17 => [[12],[12],[12],[],[8],[12],[2000],[12],[12,0],[8],[12],[12],[12,11],[8],[12],[8],[8],[12],[8],[12],[8]]
  | 18 => [[12],[12],[12],[12],[12],[12],[22,26],[12,22],[],[22,25],[12],[12],[12,11],[31],[12,33680],[12,5],[12,71],[12],[12,14],[12],[12]]
  | 19 => [[12],[11,12],[12],[12],[12],[11,12],[11,31],[12],[12,22],[13],[11,12],[11,12],[],[11],[11,31,12,33232],[],[12,13],[11,12],[12,13,34513],[11,12,34704],[11]]
  | 20 => [[],[12,34768,34832],[12,31,34897],[],[12,5],[12,9],[12],[12],[12],[12],[12],[31],[12],[21],[12],[12],[21],[12,31],[12,21],[12],[12]]
  | 21 => [[12],[12],[12],[],[8],[12],[2037],[12],[12,22],[8],[12],[12],[12,11],[8],[12,33744],[],[8],[12],[8],[12],[8]]
  | 22 => [[12,22,34960],[12,22],[12,31],[12],[12,25],[12],[],[22,31],[],[22,5],[22,9],[22],[12,22],[22],[22],[31],[25],[22,31],[25],[12],[22]]
  | 23 => [[12],[12],[12],[12],[12],[12],[22,31],[12,22],[],[22,25],[12],[12],[12,11],[31],[12,33808],[],[12,71],[12],[12,15],[12],[12]]
  | 24 => [[12,2009],[11,35024],[11],[12],[11],[11],[11,35088],[11],[31],[11],[11],[],[],[11],[11],[11],[11],[11],[11],[11],[11]]
  | 25 => [[12],[11,12],[12],[12],[12],[11,12],[11,31],[12],[12,22],[13],[11,12],[11],[],[11],[11,31,12,33872],[],[12,13],[11,12],[12,13,34513],[11,12,34704],[11]]
  | 26 => [[12],[11,12],[12],[12],[12],[11,12],[11,31],[12],[12,0],[13],[11,12],[11,12],[11,12,5],[11],[11,32,12,33296],[12,5],[12,13,33297],[11,12,34128],[12,1],[11,12,1],[11,13]]
  | 27 => [[2058,2002,19856],[],[],[4,2002],[],[],[],[],[3,26],[],[],[],[],[11,3],[5,4],[],[],[79],[2002,34,13584],[31,10],[15,11],[11,15],[31,4],[15,5],[11,15],[84],[],[]]
  | 28 => [[4,79,37],[2009,19920],[],[],[],[],[],[],[11,37,4,28],[],[31,37,4,36],[15,37,5],[11,37,15,17],[],[37],[],[],[],[25,3],[],[],[],[2009],[3,25],[2002],[],[],[]]
  | 29 => [[2002],[],[],[],[],[],[],[],[37],[],[],[],[],[45,61],[5,2002],[],[],[],[],[2009],[42,54],[2002],[2002,31,35152],[2002,28],[2002,35153],[],[],[]]
  | 30 => [[2009],[],[4,36],[],[36],[],[],[],[31,2009],[2009],[31],[],[],[11,4,31,28],[20,4],[31],[],[],[],[],[15,5],[11,15],[36],[31],[49,80],[31],[],[]]
  | 31 => [[4,2009],[4],[4,31,36],[4,36],[4,31],[4,49],[20,4],[31,35216],[31],[31],[49],[20,4,31,1],[4,31],[20,4],[20,4],[],[31],[31,9],[31],[31],[31]]
  | 32 => [[2009],[],[],[4,2009,35280],[],[],[],[],[7,2009],[11,2009],[],[],[],[6,4],[11],[11],[],[11],[11,2002,12],[31],[11],[6,9],[],[11],[],[11],[],[11]]
  | 33 => [[],[3,4,11],[2,4,30,34],[4,1],[4,20],[4,5],[4,9],[4],[2,4],[],[],[],[],[30,26],[],[],[],[],[],[4],[],[23],[],[],[23],[4],[],[]]
  | 34 => [[],[3,26,79],[11,26,3,34],[],[26,10,92],[15,26,11,34],[11,26,15,100],[26],[],[26],[],[],[],[],[],[],[],[],[21,4],[],[],[],[2003],[4,21],[2001],[],[],[]]
  | 35 => [[26],[],[26],[],[],[],[],[],[],[],[],[],[],[45,26],[11,26,69],[],[],[],[],[2009,26],[42,26],[2002],[26,31,35344],[26,15,84],[26,11,35345],[],[],[]]
  | 36 => [[2020],[],[26,2021],[2003,2009],[26],[],[],[],[3,26],[],[26],[],[],[11,3],[20,10],[31],[],[],[],[],[15,11],[11,15],[26,10,92],[31],[49,80],[],[],[]]
  | 37 => [[10,2009],[20,10],[31,35408],[31],[31],[49],[10],[10,31,79],[10,92],[10,31],[10,49],[20,10],[10,31],[20,10],[20,10],[],[31],[31,9],[31],[31],[31]]
  | 38 => [[2021],[],[4,2009],[11,2021],[],[],[],[],[],[3,26,11,35472],[],[],[],[6,4],[11],[11],[],[11],[11,26,12],[31],[11],[6,9],[],[11],[],[11],[],[11]]
  | 39 => [[2017,20176],[11,15],[6,20],[15],[20,49],[6,49],[11,15],[6,20],[15],[20],[6,9],[6,9],[11,15,1],[11,15],[6,9],[6,15,20,35536],[6,20],[],[],[6,9],[6,20,35600]]
  | 40 => [[2018,20240],[11],[6],[6],[20],[6],[11],[6],[6,35664],[20],[6],[6,9],[6,11,35728],[11,12,27],[],[6],[6],[6],[],[6],[6,20,35600]]
  | 41 => [[],[4,2009,11,35280],[],[],[],[],[],[11,2021],[],[],[3,2019],[],[],[],[11,4,12],[11,12],[],[6,11,12],[11],[11],[],[6],[9,4],[31],[],[11],[6,9],[11]]
  | 42 => [[20304],[11,2009],[],[],[4,2019],[],[],[7,26,11,35472],[],[],[],[],[],[],[11,7,12],[11,12],[],[6,11,12],[11],[11],[],[11,35664],[9,4],[31,35665],[],[11],[6,9],[11]]
  | 43 => [[12],[11],[12],[11,12],[11],[6,11],[11],[12],[11,12],[11],[6,11],[11],[11],[11],[6,11,35728],[11,4],[11,12,35729],[6,11],[11],[6,11],[6]]
  | 44 => [[2],[2],[2],[2],[2],[2],[],[3],[3,4],[3,21],[3,12],[41],[41],[44],[62],[4],[41],[41],[41],[12],[23]]
  | 45 => [[2040,2001,20368],[],[],[4,2001],[],[],[2040],[11],[3,26],[],[],[],[2001],[11,3],[11,4],[2040],[79],[],[2001,38,13648],[49,10],[2001],[2001,95],[49,4],[2001],[6,2001,16],[],[2040],[2001]]
  | 46 => [[],[4,15],[31],[4,36],[31],[],[],[7,2003],[11],[31,2003],[20],[],[],[],[11,31,36],[11,4,14],[11],[6,9],[11,31,36],[11],[11],[],[],[],[11],[],[11],[11]]
  | 47 => [[2001],[4],[],[4],[],[],[],[6,2001],[],[2001],[3,2001],[],[],[],[],[],[6,4],[6],[],[11],[29],[6],[],[6],[6],[31,4],[6],[]]
  | 48 => [[2043],[4],[],[],[4],[],[],[2040],[],[10,2032],[2043],[],[],[],[],[6,29],[6],[6],[9,4],[6],[11,12,32144],[6],[6],[20],[6],[],[6],[6]]
  | 49 => [[4,79,40],[2016,40,20432],[],[],[],[],[2058],[],[11,40,4,29],[],[40,4,39],[40,6,17],[6,40,12,16],[],[40],[],[40],[40],[22,3],[2043],[],[],[2043],[2001],[2001,3],[],[],[2001]]
  | 50 => [[2001],[],[],[],[],[],[2040],[],[40],[],[],[],[2001],[45,59],[11,2001,16],[2040],[],[],[],[2009],[2001],[2001,14160],[2001,49,35792],[2001,35857],[2001,29],[],[],[2001]]
  | 51 => [[2043],[],[4,39],[],[39],[],[4],[],[40,2043],[2043],[49],[],[2040],[11,4,39],[20,4],[39,32337],[],[],[],[],[49,6],[6,12],[39],[31,56],[39],[49],[],[56]]
  | 52 => [[4,2009],[4],[4,31,39],[4,39],[4,31],[4,12],[20,4],[31,35920],[31],[31],[49],[20,4,31,1],[4,31],[20,4],[20,4],[],[31],[31,2],[31],[12],[31]]
  | 53 => [[2003],[4,36],[36],[2063],[],[],[],[103,2003],[2003],[36],[2003],[],[],[],[31,36],[],[15,8],[49,12],[36],[4,36],[],[],[11,2003],[],[],[20,11],[11,18],[2063]]
  | 54 => [[20560],[4,2063,35984],[],[23],[],[],[4],[49,36049],[],[36],[3,2018],[],[117],[],[31,36],[6,49,2003,36112],[15,49,8],[],[36,32528],[11,1],[15],[],[6,49],[],[31],[15,6],[49],[56,32272]]
  | 55 => [[2043],[],[],[4,12],[],[],[4],[],[7,2009],[6,12],[],[],[12],[9,4],[6,4,12],[11,12],[],[6],[6,12],[12],[6],[6],[],[6],[],[6],[],[6]]
  | 56 => [[],[3,4,6],[2,4,30,38],[4,1],[4,20],[4,6],[4,9],[4],[2,4],[],[],[],[4],[30,26],[],[],[],[12],[],[4],[23],[],[4],[23],[],[],[4],[12]]
  | 57 => [[],[4,2067],[11],[31,2003],[31],[],[],[7,15],[31],[10,92],[20],[],[],[],[11,31,91],[11,4,14],[11],[6,9],[11,31,92],[11,20,33488],[11],[],[],[],[11],[],[11],[11]]
  | 58 => [[2040],[2040],[],[4,2032],[6],[],[],[6],[11],[],[101],[],[],[],[],[6,95],[6],[6],[9,4],[6],[11,20,32400],[6],[6,95],[20],[6],[],[6],[6]]
  | 59 => [[],[3,26,79],[11,26,3,38],[],[26,10,101],[26,6,100],[6,26,18,38],[26],[],[26],[],[],[],[30],[],[],[],[],[12,4],[],[],[],[2000],[2002],[4,12],[],[],[2002]]
  | 60 => [[26],[],[26],[],[],[],[],[45],[],[],[],[],[],[45,26],[11,26,70],[],[],[],[],[2009],[2001],[2001],[26,49,36176],[26,2001,36241],[26,6,95],[],[],[2001]]
  | 61 => [[2009],[],[26,2009],[2000,2009],[26],[],[],[20],[3,26],[],[26],[],[],[11,3],[20,10],[49],[],[],[],[],[49,6],[6,18],[26,10,101],[31,56],[31,49],[],[],[56]]
  | 62 => [[10,2009],[20,10],[31,36304],[31],[31],[49],[10],[10,31,79],[10,101],[10,31],[10,49],[20,10],[10,31],[20,10],[20,10],[],[31],[31,0],[31],[31],[31]]
  | 63 => [[2020],[26,2076],[26],[],[2012,2003],[],[],[7,26],[26],[],[],[31],[],[],[31,92],[],[15,25],[49,15],[92,33616],[10,26,92],[],[],[11,10],[],[],[20,11],[11,18],[]]
  | _ => []
noncomputable def s29_h8_8 : Nat → List (List Nat)
  | 0 => [[2027],[26,36048],[],[],[4,2018],[],[49],[7,26,49,36368],[],[],[],[15],[102],[],[31,49,90],[6,49,26,36432],[15,49,25,71],[],[49,32592],[11,1],[15],[],[6,4],[],[31],[15,6],[6,102],[56]]
  | 1 => [[2009],[],[4,2009],[6,2009],[],[],[70],[11],[],[3,26],[],[],[6],[9,4],[6,3],[11],[],[6],[6,26,12],[31,4],[6],[6],[],[6],[],[6],[],[6]]
  | 2 => [[2001,2061],[11,31],[31,20],[49,36112],[15,6],[6,15],[11,31],[31,20,33],[49,36432],[15,6],[6,15,19],[11,19],[11,19],[11,20,15,35536],[6,11],[19],[15,6],[6,31,36496,15],[15,6],[6,15],[6]]
  | 3 => [[11856,21008],[6],[11],[15,31],[6],[6],[6],[11],[15,31],[6,36560],[6],[],[6,31,36496],[6,14],[6,9],[11,27],[6],[6,11,35600],[6,9],[],[6]]
  | 4 => [[],[4,12],[],[],[],[],[4],[6,2009],[],[],[3,12],[],[12],[],[6,4,12],[6,12],[6],[],[11,12],[11],[6],[],[9,4],[],[6],[6],[6],[6]]
  | 5 => [[12],[6,12],[],[],[4,12],[],[6,12],[6,26],[],[],[],[],[6,12],[],[6,7,12],[6,12],[6],[],[11,12],[11],[6],[10],[9,4],[6],[6,10],[6],[6,12,9],[6]]
  | 6 => [[],[],[],[4],[],[],[],[],[],[12],[],[10,12],[],[],[6,12],[6],[6],[6],[6],[11,12],[11],[6],[],[],[6],[9,4],[6],[6]]
  | 7 => [[12],[],[],[6,12],[],[4,12],[],[],[],[6],[],[],[],[],[6,12],[6],[6],[6],[6,10,12],[11,12],[11],[6],[],[],[6],[9,4],[6],[6]]
  | 8 => [[10,21072,21136],[6,2043],[11,10],[12],[12,4],[12,6],[6,101],[10],[10],[],[10,6],[],[6,10,101],[6,12,95],[6,102],[10,101,32720],[11,10],[11,35664],[12,9],[31,36560],[31,6]]
  | 9 => [[2],[2],[2],[2],[2],[2],[],[7,4],[7],[7,21],[7,12],[41],[31,4],[31,21],[62],[4],[31],[41],[31],[12],[23]]
  | 10 => [[4,12],[4,12],[],[2,12],[],[],[],[],[11],[6,12],[12],[6],[6],[11],[6,12],[12],[6],[6],[6,4],[11],[],[6],[],[6],[],[6],[],[6]]
  | 11 => [[4,12],[4],[4,6,12],[4],[4,6],[4,6],[11],[6,12],[12],[6],[6],[6,4],[4,11],[6],[6],[],[6],[],[6],[4],[6]]
  | 12 => [[4,12],[],[],[],[],[],[],[],[6,4],[],[],[6],[],[],[],[0,12],[],[],[11],[11],[],[],[12],[],[],[6],[6],[6]]
  | 13 => [[],[4,12],[],[],[],[],[],[6,2009],[],[],[10,12],[],[],[],[],[],[6],[],[11],[11],[],[],[12],[],[],[6],[6],[6]]
  | 14 => [[4,12],[12],[],[],[],[],[],[],[11,4],[12],[],[31,6],[6,12],[],[],[12],[],[],[12],[2000,3],[],[],[12],[],[],[2021,12],[7,12],[12]]
  | 15 => [[],[4,12],[12],[],[],[],[],[11,2021],[11],[],[2000,12],[],[],[],[11,4,12],[],[11],[6,11],[11],[4],[],[],[12],[],[],[11],[11],[11]]
  | 16 => [[],[],[10],[6,12],[],[6],[],[7,12],[],[0,12],[],[],[],[11],[6,12],[12],[6],[6],[6,3],[11],[],[6],[],[6],[],[6],[],[6]]
  | 17 => [[12],[6,12],[],[],[4,12],[],[],[6,26],[],[],[],[],[],[],[],[],[6],[],[11],[11],[],[6],[12],[6],[],[6],[6],[6]]
  | 18 => [[12],[11,12],[11],[],[12],[],[],[7,26],[26],[],[],[],[],[],[11,7,12],[],[11],[6,11],[11,12],[10,12],[],[11],[12],[11],[],[11],[11],[11]]
  | 19 => [[2009],[],[],[4,12],[],[6],[6],[],[7,2009],[6,12],[],[],[],[11],[6,4],[11],[],[6],[6,12],[12],[6],[6],[],[6],[],[6],[],[6]]
  | 20 => [[2009],[],[4,2009],[6,2009],[],[],[],[11],[],[6,26],[],[6],[6],[11],[6,10],[11],[],[6],[6,26,12],[31],[6],[6],[],[6],[],[6],[],[6]]
  | 21 => [[2],[2],[2],[2],[2],[2],[],[7,4],[7],[7,21],[7,12],[41],[41],[62],[43],[4],[41],[41],[41],[12],[23]]
  | _ => []
noncomputable def s29_h8 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s29_h8_0 (i % 64)
  | 1 => s29_h8_1 (i % 64)
  | 2 => s29_h8_2 (i % 64)
  | 3 => s29_h8_3 (i % 64)
  | 4 => s29_h8_4 (i % 64)
  | 5 => s29_h8_5 (i % 64)
  | 6 => s29_h8_6 (i % 64)
  | 7 => s29_h8_7 (i % 64)
  | 8 => s29_h8_8 (i % 64)
  | _ => []
noncomputable def s29_chk8 (j : Nat) : Bool := stOKF false s29_T s29_t 7 416 s29_st7 (s29_st8 j) (s29_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_0 : ∀ j, 0 ≤ j → j < 32 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_1 : ∀ j, 32 ≤ j → j < 64 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_2 : ∀ j, 64 ≤ j → j < 96 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_3 : ∀ j, 96 ≤ j → j < 128 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 96 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_4 : ∀ j, 128 ≤ j → j < 160 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 128 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_5 : ∀ j, 160 ≤ j → j < 192 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 160 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_6 : ∀ j, 192 ≤ j → j < 224 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 192 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_7 : ∀ j, 224 ≤ j → j < 256 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 224 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_8 : ∀ j, 256 ≤ j → j < 288 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 256 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_9 : ∀ j, 288 ≤ j → j < 320 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 288 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_10 : ∀ j, 320 ≤ j → j < 352 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 320 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_11 : ∀ j, 352 ≤ j → j < 384 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 352 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_12 : ∀ j, 384 ≤ j → j < 416 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 384 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_13 : ∀ j, 416 ≤ j → j < 448 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 416 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_14 : ∀ j, 448 ≤ j → j < 480 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 448 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_15 : ∀ j, 480 ≤ j → j < 512 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 32 480 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C8_16 : ∀ j, 512 ≤ j → j < 534 → s29_chk8 j = true := span_ok (by decide +kernel : span s29_chk8 22 512 = true)
private theorem s29_C8 : ∀ j, 0 ≤ j → j < 534 → s29_chk8 j = true := (range_split s29_C8_0 (range_split s29_C8_1 (range_split s29_C8_2 (range_split s29_C8_3 (range_split s29_C8_4 (range_split s29_C8_5 (range_split s29_C8_6 (range_split s29_C8_7 (range_split s29_C8_8 (range_split s29_C8_9 (range_split s29_C8_10 (range_split s29_C8_11 (range_split s29_C8_12 (range_split s29_C8_13 (range_split s29_C8_14 (range_split s29_C8_15 s29_C8_16))))))))))))))))
theorem s29_I8 : LevelNF false s29_T 8 534 s29_st8 := levelStepF s29_B s29_W s29_I7 s29_C8
noncomputable def s29_st9_0 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw138,sw33]
  | 1 => [sw0,sw1,sw2,sw3,sw5,sw286]
  | 2 => [sw9,sw0,sw26,sw2,sw3,sw5,sw33]
  | 3 => [sw9,sw0,sw1,sw2,sw144,sw3,sw5,sw33]
  | 4 => [sw9,sw0,sw1,sw2,sw3,sw23,sw5,sw33]
  | 5 => [sw9,sw0,sw1,sw162,sw2,sw3,sw5,sw33]
  | 6 => [sw9,sw0,sw1,sw2,sw3,sw21,sw5,sw33]
  | 7 => [sw9,sw0,sw1,sw70,sw2,sw3,sw5,sw33]
  | 8 => [sw9,sw0,sw1,sw2,sw3,sw5,sw362,sw33]
  | 9 => [sw9,sw0,sw1,sw71,sw2,sw3,sw5,sw33]
  | 10 => [sw9,sw0,sw1,sw2,sw3,sw5,sw363,sw33]
  | 11 => [sw9,sw0,sw1,sw2,sw49,sw3,sw5,sw33]
  | 12 => [sw9,sw0,sw1,sw2,sw3,sw5,sw33,sw364]
  | 13 => [sw11,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 14 => [sw0,sw1,sw26,sw2,sw144,sw3,sw5,sw33]
  | 15 => [sw83,sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 16 => [sw0,sw1,sw26,sw2,sw3,sw23,sw5,sw33]
  | 17 => [sw0,sw1,sw26,sw2,sw19,sw3,sw5,sw33]
  | 18 => [sw0,sw1,sw26,sw2,sw3,sw20,sw5,sw33]
  | 19 => [sw0,sw1,sw29,sw26,sw2,sw3,sw5,sw33]
  | 20 => [sw0,sw1,sw29,sw2,sw3,sw5,sw33]
  | 21 => [sw0,sw1,sw26,sw2,sw24,sw3,sw5,sw33]
  | 22 => [sw0,sw1,sw30,sw26,sw2,sw3,sw5,sw33]
  | 23 => [sw0,sw1,sw30,sw2,sw3,sw5,sw33]
  | 24 => [sw0,sw1,sw26,sw2,sw3,sw292,sw5,sw33]
  | 25 => [sw0,sw1,sw26,sw162,sw2,sw3,sw5,sw33]
  | 26 => [sw0,sw1,sw26,sw2,sw3,sw21,sw5,sw33]
  | 27 => [sw0,sw1,sw26,sw70,sw2,sw3,sw5,sw33]
  | 28 => [sw0,sw1,sw26,sw2,sw3,sw5,sw362,sw33]
  | 29 => [sw0,sw1,sw26,sw71,sw2,sw3,sw5,sw33]
  | 30 => [sw0,sw1,sw26,sw2,sw3,sw5,sw363,sw33]
  | 31 => [sw0,sw1,sw26,sw2,sw49,sw3,sw5,sw33]
  | 32 => [sw0,sw1,sw26,sw2,sw3,sw5,sw33,sw364]
  | 33 => [sw11,sw0,sw1,sw73,sw2,sw3,sw5,sw33]
  | 34 => [sw0,sw1,sw73,sw2,sw3,sw5,sw33]
  | 35 => [sw365,sw0,sw1,sw2,sw3,sw5,sw33]
  | 36 => [sw11,sw0,sw1,sw2,sw196,sw5,sw33]
  | 37 => [sw0,sw1,sw2,sw3,sw5,sw193]
  | 38 => [sw366,sw0,sw1,sw2,sw3,sw5,sw33]
  | 39 => [sw11,sw0,sw1,sw2,sw3,sw5,sw296,sw33]
  | 40 => [sw310,sw0,sw1,sw2,sw3,sw5,sw33]
  | 41 => [sw11,sw0,sw1,sw2,sw3,sw5,sw33,sw297]
  | 42 => [sw11,sw0,sw1,sw144,sw3,sw5,sw33]
  | 43 => [sw11,sw0,sw1,sw2,sw3,sw5,sw151,sw33]
  | 44 => [sw11,sw0,sw1,sw2,sw3,sw5,sw33,sw152]
  | 45 => [sw11,sw0,sw14,sw1,sw2,sw3,sw5,sw33]
  | 46 => [sw11,sw0,sw306,sw1,sw2,sw3,sw5,sw33]
  | 47 => [sw11,sw0,sw1,sw2,sw3,sw5,sw153,sw33]
  | 48 => [sw11,sw0,sw311,sw1,sw2,sw3,sw5,sw33]
  | 49 => [sw11,sw0,sw1,sw2,sw3,sw5,sw33,sw154]
  | 50 => [sw11,sw0,sw1,sw2,sw48,sw3,sw5,sw33]
  | 51 => [sw11,sw0,sw1,sw2,sw49,sw3,sw5,sw33]
  | 52 => [sw11,sw0,sw1,sw2,sw3,sw302,sw5,sw33]
  | 53 => [sw11,sw0,sw1,sw2,sw3,sw5,sw33,sw136]
  | 54 => [sw0,sw1,sw2,sw144,sw3,sw5,sw151,sw33]
  | 55 => [sw83,sw0,sw1,sw2,sw3,sw5,sw151,sw33]
  | 56 => [sw0,sw1,sw2,sw144,sw3,sw5,sw33,sw152]
  | 57 => [sw0,sw199,sw1,sw2,sw3,sw5,sw151,sw33]
  | 58 => [sw0,sw1,sw2,sw144,sw3,sw5,sw153,sw33]
  | 59 => [sw0,sw14,sw1,sw2,sw3,sw5,sw151,sw33]
  | 60 => [sw0,sw1,sw2,sw144,sw3,sw5,sw33,sw154]
  | 61 => [sw0,sw1,sw209,sw2,sw3,sw5,sw33]
  | 62 => [sw0,sw1,sw2,sw97,sw3,sw5,sw33]
  | 63 => [sw0,sw1,sw2,sw97,sw3,sw5]
  | _ => []
noncomputable def s29_st9_1 : Nat → List Nat
  | 0 => [sw0,sw1,sw162,sw2,sw3,sw5,sw151,sw33]
  | 1 => [sw0,sw1,sw2,sw144,sw3,sw5,sw33,sw136]
  | 2 => [sw83,sw0,sw1,sw63,sw2,sw3,sw5,sw33]
  | 3 => [sw0,sw1,sw63,sw2,sw3,sw5,sw33]
  | 4 => [sw83,sw0,sw1,sw219,sw3,sw5,sw33]
  | 5 => [sw0,sw1,sw2,sw3,sw116,sw33]
  | 6 => [sw83,sw0,sw1,sw2,sw3,sw5,sw320,sw33]
  | 7 => [sw327,sw0,sw1,sw2,sw3,sw5,sw33]
  | 8 => [sw83,sw0,sw1,sw2,sw3,sw5,sw33,sw321]
  | 9 => [sw83,sw0,sw1,sw2,sw23,sw5,sw33]
  | 10 => [sw83,sw0,sw1,sw2,sw3,sw5,sw33,sw152]
  | 11 => [sw83,sw0,sw199,sw1,sw2,sw3,sw5,sw33]
  | 12 => [sw83,sw0,sw14,sw1,sw2,sw3,sw5,sw33]
  | 13 => [sw83,sw0,sw306,sw1,sw2,sw3,sw5,sw33]
  | 14 => [sw83,sw0,sw1,sw2,sw3,sw5,sw153,sw33]
  | 15 => [sw83,sw0,sw311,sw1,sw2,sw3,sw5,sw33]
  | 16 => [sw83,sw0,sw1,sw2,sw3,sw5,sw33,sw154]
  | 17 => [sw83,sw0,sw1,sw70,sw2,sw3,sw5,sw33]
  | 18 => [sw83,sw0,sw1,sw71,sw2,sw3,sw5,sw33]
  | 19 => [sw83,sw0,sw1,sw2,sw48,sw3,sw5,sw33]
  | 20 => [sw83,sw0,sw1,sw2,sw48,sw5,sw33]
  | 21 => [sw83,sw0,sw1,sw2,sw49,sw3,sw5,sw33]
  | 22 => [sw83,sw0,sw1,sw2,sw3,sw302,sw5,sw33]
  | 23 => [sw83,sw0,sw1,sw2,sw3,sw5,sw33,sw136]
  | 24 => [sw0,sw1,sw2,sw3,sw23,sw5,sw33,sw152]
  | 25 => [sw0,sw199,sw1,sw2,sw3,sw5,sw33,sw152]
  | 26 => [sw0,sw1,sw2,sw19,sw3,sw5,sw33,sw152]
  | 27 => [sw0,sw14,sw1,sw2,sw3,sw5,sw33,sw152]
  | 28 => [sw0,sw1,sw2,sw3,sw23,sw5,sw33,sw154]
  | 29 => [sw0,sw1,sw242,sw2,sw3,sw5,sw33]
  | 30 => [sw0,sw1,sw2,sw240,sw3,sw5,sw33]
  | 31 => [sw0,sw1,sw162,sw2,sw3,sw5,sw33,sw152]
  | 32 => [sw0,sw1,sw2,sw3,sw23,sw5,sw33,sw136]
  | 33 => [sw0,sw1,sw195,sw2,sw3,sw5,sw33]
  | 34 => [sw0,sw1,sw2,sw3,sw5,sw197]
  | 35 => [sw0,sw199,sw1,sw2,sw48,sw3,sw5,sw33]
  | 36 => [sw0,sw199,sw1,sw2,sw49,sw3,sw5,sw33]
  | 37 => [sw0,sw199,sw1,sw2,sw3,sw302,sw5,sw33]
  | 38 => [sw0,sw199,sw1,sw2,sw3,sw5,sw33,sw136]
  | 39 => [sw367,sw0,sw1,sw2,sw3,sw5,sw33]
  | 40 => [sw0,sw1,sw2,sw19,sw3,sw5,sw153,sw33]
  | 41 => [sw0,sw1,sw2,sw19,sw3,sw5,sw33,sw154]
  | 42 => [sw0,sw1,sw256,sw2,sw3,sw5,sw33]
  | 43 => [sw0,sw1,sw2,sw230,sw3,sw5,sw33]
  | 44 => [sw0,sw1,sw162,sw2,sw3,sw5,sw153,sw33]
  | 45 => [sw0,sw1,sw2,sw19,sw3,sw5,sw33,sw136]
  | 46 => [sw0,sw1,sw17,sw2,sw3,sw5,sw33]
  | 47 => [sw0,sw14,sw1,sw70,sw2,sw3,sw5,sw33]
  | 48 => [sw0,sw14,sw1,sw71,sw2,sw3,sw5,sw33]
  | 49 => [sw0,sw14,sw1,sw2,sw48,sw3,sw5,sw33]
  | 50 => [sw0,sw14,sw1,sw2,sw49,sw3,sw5,sw33]
  | 51 => [sw0,sw14,sw1,sw2,sw3,sw302,sw5,sw33]
  | 52 => [sw0,sw14,sw1,sw2,sw3,sw5,sw33,sw136]
  | 53 => [sw168,sw0,sw1,sw2,sw3,sw5,sw33]
  | 54 => [sw0,sw1,sw2,sw3,sw20,sw5,sw33,sw154]
  | 55 => [sw0,sw1,sw71,sw2,sw3,sw5,sw154]
  | 56 => [sw0,sw1,sw264,sw2,sw3,sw5,sw33]
  | 57 => [sw0,sw1,sw2,sw134,sw3,sw5,sw33]
  | 58 => [sw0,sw1,sw162,sw2,sw3,sw5,sw33,sw154]
  | 59 => [sw0,sw1,sw2,sw3,sw20,sw5,sw33,sw136]
  | 60 => [sw0,sw1,sw287,sw2,sw3,sw5,sw33]
  | 61 => [sw0,sw1,sw288,sw2,sw3,sw5,sw33]
  | 62 => [sw0,sw1,sw162,sw2,sw3,sw302,sw5,sw33]
  | 63 => [sw0,sw1,sw162,sw2,sw3,sw5,sw33,sw136]
  | _ => []
noncomputable def s29_st9_2 : Nat → List Nat
  | 0 => [sw265,sw0,sw1,sw2,sw3,sw5,sw33]
  | 1 => [sw0,sw1,sw71,sw3,sw21,sw5,sw33]
  | 2 => [sw0,sw1,sw71,sw2,sw3,sw5,sw136]
  | 3 => [sw0,sw1,sw2,sw49,sw3,sw5,sw136]
  | 4 => [sw0,sw1,sw126,sw2,sw3,sw5,sw33]
  | 5 => [sw0,sw1,sw126,sw3,sw5,sw33]
  | 6 => [sw0,sw1,sw2,sw99,sw3,sw5,sw33]
  | 7 => [sw0,sw1,sw2,sw99,sw5,sw33]
  | 8 => [sw0,sw1,sw2,sw3,sw21,sw5,sw33,sw136]
  | 9 => [sw0,sw1,sw70,sw2,sw35,sw3,sw5,sw33]
  | 10 => [sw0,sw1,sw2,sw35,sw3,sw5,sw33]
  | 11 => [sw0,sw1,sw70,sw2,sw51,sw3,sw5,sw33]
  | 12 => [sw0,sw1,sw2,sw51,sw3,sw5,sw33]
  | 13 => [sw0,sw1,sw70,sw71,sw3,sw5,sw33]
  | 14 => [sw0,sw1,sw70,sw2,sw49,sw3,sw5,sw33]
  | 15 => [sw368,sw0,sw1,sw2,sw3,sw5,sw33]
  | 16 => [sw0,sw1,sw71,sw2,sw37,sw3,sw5,sw33]
  | 17 => [sw0,sw1,sw2,sw37,sw3,sw5,sw33]
  | 18 => [sw0,sw1,sw71,sw2,sw54,sw3,sw5,sw33]
  | 19 => [sw0,sw1,sw2,sw54,sw3,sw5,sw33]
  | 20 => [sw0,sw1,sw71,sw2,sw48,sw3,sw5,sw33]
  | 21 => [sw0,sw1,sw71,sw2,sw49,sw3,sw5,sw33]
  | 22 => [sw0,sw1,sw71,sw2,sw49,sw3,sw5]
  | 23 => [sw369,sw0,sw1,sw2,sw3,sw5,sw33]
  | 24 => [sw327,sw0,sw1,sw2,sw49,sw3,sw5,sw33]
  | 25 => [sw0,sw1,sw2,sw49,sw3,sw92,sw5,sw33]
  | 26 => [sw0,sw1,sw2,sw3,sw92,sw5,sw33]
  | 27 => [sw0,sw356,sw1,sw2,sw49,sw3,sw5,sw33]
  | 28 => [sw0,sw1,sw2,sw49,sw3,sw93,sw5,sw33]
  | 29 => [sw0,sw1,sw2,sw3,sw93,sw5,sw33]
  | 30 => [sw0,sw1,sw288,sw2,sw49,sw3,sw5,sw33]
  | 31 => [sw370,sw0,sw1,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_st9 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s29_st9_0 (i % 64)
  | 1 => s29_st9_1 (i % 64)
  | 2 => s29_st9_2 (i % 64)
  | _ => []
noncomputable def s29_h9_0 : Nat → List (List Nat)
  | 0 => [[0],[2,10000],[2,10064],[2,5],[2,9],[0],[0],[0],[0],[10128,10192],[9],[9],[9],[9],[9]]
  | 1 => [[0],[2,10256],[2,10320],[2,9],[2,9],[0],[0],[0],[0],[10384,10448],[9],[9],[9],[9],[9]]
  | 2 => [[],[],[0],[0],[0],[0],[],[2,10512],[2],[2,10513],[2],[10576,4],[10640,4],[10577,21],[10641,12],[4],[10704,4],[10768,4],[10769,4],[12],[23]]
  | 3 => [[],[],[2,1],[],[2,4,27],[2,5,10000],[2,16,10256],[2,3,10512],[2],[],[2],[2],[2],[3],[3],[3],[3],[3],[],[3],[3],[3],[3,4],[3,10833],[3,10896,10960],[4],[4],[23]]
  | 4 => [[],[],[2,4,27],[2,4,14],[],[2,8,10064],[2,12,10320],[2],[2],[2],[],[2],[2],[4],[4],[4,0],[7],[7],[4],[4],[4],[4],[],[4],[4],[4,11025],[4,12],[12]]
  | 5 => [[],[],[3,4,0,27],[3,4,1],[3,4,14],[3,4,11,10128],[3,4,18,10384],[4],[4],[4],[4],[4],[4],[3,4],[3],[3,4],[3,10],[3,10],[],[],[4,11088],[4,11152],[3],[4],[4],[4],[4],[2009,12]]
  | 6 => [[],[],[3,1],[3,4,14],[3,0,1],[3,13,10192],[3,12,10448],[3,4],[3],[4],[3,2],[4],[4],[3],[3],[3,0],[3],[3],[3],[],[3],[3,12],[],[4,11217],[4,12],[3,11281,11345],[3,12,11409],[12]]
  | 7 => [[],[],[3,11,0,34,11472,11536],[3,11,34,1],[3,31,4,34,20,27],[3,15,21,34,5,9],[3,11,23,34,9],[34,10704],[4,2002,11600],[4],[4],[4,21],[4,23],[3,34],[3],[3,4],[3,21],[3,23],[],[30,11088,4],[],[30,11089,23],[4],[3],[30,11664,3],[35,11665,4],[2018],[23]]
  | 8 => [[],[],[3,1],[3,4,27],[3,5],[3,0,1],[3,9],[3,4],[3],[4],[4],[3,2],[4],[3],[3],[3],[3,0],[3],[3],[3],[],[3],[4],[3,4],[4],[],[21],[3,23]]
  | 9 => [[],[],[3,6,0,38,11728,11792],[3,11,38,1],[3,38,20,27],[3,38,6,9],[3,6,12,38,9],[38,10768],[4,2001,11856],[4],[4],[4,23],[4,12],[3,38],[3],[3,4],[3,23],[3,12,38],[],[30,11152,4],[30,11089,23],[],[4,12],[30,11664,3],[3],[11920,4],[12,11984],[23,11216]]
  | 10 => [[],[],[4,27],[4,14],[4,5],[4,0,5],[4,9],[4],[4],[4],[4],[4],[4],[4],[4],[7],[4,0],[7],[4],[4],[4],[4],[4],[],[4],[],[12],[4,12]]
  | 11 => [[],[],[4,11,12,27],[4,6,0,12,12048],[4,12,14],[4,12,6,9],[4,6,12,9],[12],[4],[4,12],[4],[4,12],[4,12],[7,4],[7,12],[7],[7,23],[7,12],[12,11152],[4,12],[2018,4],[12,11984],[],[12,11153],[],[12,11985],[4],[12]]
  | 12 => [[],[],[4,27],[4,14],[4,9],[4,9],[4,0,9],[4],[4],[4],[4],[4],[4],[4],[4],[7],[7],[4,0],[4],[4],[4],[4],[4],[4],[],[12],[4,23],[]]
  | 13 => [[],[2,12112],[],[],[2,41,12177],[2,44],[2,43],[2],[],[2],[2],[2],[2],[],[24,4],[24,4],[24,21],[24,12],[45,4],[2020,12240,4],[2020,12304,11],[2021,11,12],[4],[45,4],[45,4],[2020],[12],[23]]
  | 14 => [[2,3,10512],[],[2],[],[2,4],[2,12368,12432],[2,12496,12560],[],[3,41],[3,0,41],[3,4],[3,12624],[3,12688],[41,12752,12816],[41,0],[41],[12881,31,12944,5],[13009,49,13072,16],[],[4,41],[41],[41],[4,41],[41,13137],[41,13200,13264],[41],[41],[13329,13392]]
  | 15 => [[],[2,13456],[],[2,41,13521],[],[2,44],[2,43],[2],[],[2],[2],[2],[2],[],[55,4],[55,4],[55,21],[55,12],[2029,13584,4],[2009,31,4],[2041,31,21],[2009,49,12],[4],[13648,4],[13712,4],[13776,13840,4],[12],[23]]
  | 16 => [[2],[],[2,4],[2],[],[2,12497,12561],[2,12],[],[7,4],[7,41],[7,0,41],[7,2021],[7,12],[41],[41,13904,13968],[41,0],[2033,46,8],[2009,66,12],[4,41],[4,41],[41],[41],[],[41],[12],[41,14033],[12,14097,41],[2009,12]]
  | 17 => [[0],[],[4,41],[4,2,41],[4],[4,12625],[4,2021],[],[0],[],[0],[0,14160],[0,14224],[41,14288,14352],[26,12112,41,14416],[41],[2020,31,69],[2021,49,70],[],[4],[41],[41],[4,41],[41,14481],[41,14544],[41],[41],[2020,2027]]
  | 18 => [[0],[],[4],[4,41],[4,2,41,14608],[4,12689],[4,12],[],[0],[0],[],[0,14225],[0,12],[41],[41,14672,14736],[26,13456,41,14800],[2020,46,71],[2009,66,12],[4,41],[4,41],[41],[41],[],[41,14865],[12],[41,14929],[12,14993,41],[2009,12]]
  | 19 => [[24,10576],[45,2,2029,0],[],[45,41,12752],[2029],[2020,12880],[2029,2027],[24,2020,12112],[],[24,41,14288],[24,41],[24,2020],[24,2027],[],[],[45,15056,41,15120,15185],[45,15248,2020,44],[45,15312,2027,43],[41,15376,15440],[2020,15504,20],[2020,15568,11],[2027,11,18],[41,15632],[45,15696,41],[45,15760,41],[2020],[15824,41],[2020,2027]]
  | 20 => [[24,15888],[11,1,79,0],[11,41,12816],[13584,20],[12305,11],[11,18],[11,0,79,14416],[11,41,14352],[24,20],[24,11],[11,18],[],[11,79,14],[11,79,5],[11,79,9],[11,79],[11,79],[11,79],[15952,11],[11,18],[11]]
  | 21 => [[3,4],[],[4],[],[4],[4,12945],[4,2009],[],[3],[],[3,4],[3,26],[3,26],[41,15376,15440],[],[41],[2020,31,16016],[2009,49,16080],[],[4],[41],[41],[4,41,16144],[41,16209,16273],[41,16336,16400],[41],[41],[2009,2027]]
  | 22 => [[55,10640],[2009,2,0],[],[2020,41],[2009,13904],[2020,13008],[2009],[55,2009,13456],[],[55,41],[55,41,14672],[55,2020],[55,2009],[],[2009,15056,41],[],[2020,15313,44],[2009,16464,43],[2020,15504,31],[41,16528,16592],[2020,31,56],[2009,49,80],[41,16656],[2020],[16720,41],[2020,16784],[2009,16848],[2009,2054]]
  | 23 => [[55,16912],[31,2,16976,0],[12240,31],[31,41,13968],[31,56],[49,80],[31,0,17040,14800],[55,31],[31,41,14736],[31,56],[49,80],[31,79,1],[],[31,84,5],[31,17104,49,9],[31,17168],[31],[49],[31,17232],[31,17296,41],[31,56]]
  | 24 => [[4],[],[4],[4],[],[4,13073],[4,12],[],[7,4],[7],[],[7,26],[7,12],[41],[41,16528,16592],[],[2020,46,16081],[2009,66,12],[4,41],[4,41,17360],[41],[41],[],[41],[12],[41,17425,17489],[12,41,17553,17617],[2009,12]]
  | 25 => [[4],[],[4,2,41],[4],[4],[4,13328],[4,2009],[],[10,0,41],[10],[10],[10,2020],[10,2009],[41,15056,79],[41,15632,79],[41,16656,17168],[2020,31,11],[2009,11,18],[],[],[41,17680],[41,17744],[4,41],[41],[41],[41],[41],[2009,2027]]
  | 26 => [[3,4],[],[4,41],[4,41],[4,2,41],[4,13393],[4,12],[],[3],[3,4,41],[3,0,41],[3,2020],[3,12],[41],[41],[41,17808,17872],[2020,31,13],[2054,49,12],[4,41],[],[41],[41,17936],[],[41,18001],[12,18065],[41,18129,18193],[12,41,18257,18321],[2020,12]]
  | 27 => [[34,10704],[],[42,2,18384,18448,18512,18576],[45,41],[13648,41],[42,44],[13649,62],[],[34,2020,18640,18704,18768],[34,41],[34,41],[34,44],[34,62],[42,15248,79,2020,18832,18896,18960],[45,15696,79,41],[2020,31,20],[42,15697,84,44],[2027,11,9],[],[42,17680,41],[],[42,17681,62],[41],[41],[45,19024,41],[42,19025,41],[19088,41],[42,44]]
  | 28 => [[3,4],[],[4],[4],[4,21],[4,2,41],[4,23],[],[3],[3,4],[3,21],[3,0,41],[3,23],[41],[41],[44],[41,19152,19216],[62],[4],[41],[],[41],[41],[4,41],[41],[],[23],[23,62]]
  | 29 => [[38,10768],[],[45,2,19280,19344,19408,19472],[45,41],[13712,41],[2027,62],[13777,13841,43],[],[38,2027,19536,19600,19664],[38,41],[38,41],[38,62],[38,43,14864],[45,15312,79,2027,19728,19792,19856],[45,15760,79,41],[16720,49,41],[2027,15953,6],[2027,16785,6,17233,9],[],[45,17744,41],[45,17681,62],[],[41,17936],[45,19024,41],[41],[19920,41],[19984,20048,41],[62,18000]]
  | 30 => [[4],[],[4],[4],[4,21],[4,2,41],[4,12],[],[7,4],[7],[7,21],[7,0,41],[7,12],[41],[41],[44],[41,20112,20176],[62],[4],[41],[4,41],[41],[41],[],[12],[],[23],[12,62]]
  | 31 => [[12],[],[12,41],[12,2,20240],[12],[12,62],[12],[],[87,41],[87,12,20304,20368],[87,12],[87,62],[87,12],[15824,11,41],[2009,16464,6,17104,20432,12,20496],[2009,16848,31,17296,12],[15825,31,62],[2009,16849,6,17297,9],[2009,17744,12,41],[41,18065],[19088,41],[19984,20048,12],[],[2009,17745,12,44],[],[19985,20049,12],[12],[62,18064]]
  | 32 => [[4],[],[4],[4],[4,23],[4,12],[4,2,41],[],[7,4],[7],[7,23],[7,12],[7,0,41],[41],[41],[62],[43],[41,20560,20624],[4],[41],[41],[4,41],[41],[12],[],[23],[23,62],[]]
  | 33 => [[],[2],[],[],[2,41,20688],[2,20752],[2,20816],[2],[2],[2],[2],[2],[2],[],[11,4],[24,4],[24,11],[11,12],[11,4],[2000,20880,4],[2000,20944,11],[11,12],[4],[11],[11],[2003],[11,4],[11]]
  | 34 => [[2,12112],[2,12112,0],[2,41,21008],[2,41],[2,21072],[2,21136],[],[24,41],[24,41],[24,21200,21264],[24,21328,21392],[79,41],[21456,21520,41],[21585,84,21648,5],[21712,21776,21840,9],[41],[79,41],[79,41],[21904,41],[21968,41],[22032,22096]]
  | 35 => [[],[2,22160],[],[],[2,5],[2,9],[2],[2],[2],[2],[2],[11,4],[27],[31,11],[11,12],[4],[11],[11],[27],[11,4],[11]]
  | 36 => [[],[2,20688],[],[],[2,22225],[2,22289],[2],[2],[2],[2],[2],[11,4],[27],[22352,11],[11,12],[4],[11],[11],[27],[11,4],[11]]
  | 37 => [[2,12176],[2,22416],[2,22480],[2,9],[2,9],[22544,22608],[22672,22736],[9],[9],[22800,22864],[9],[9],[9],[9],[9]]
  | 38 => [[],[2,22928,22992],[],[2,14],[],[2,9],[2],[2],[2],[2],[2],[11,4],[31,4],[15,11],[11,12],[4],[11],[11],[15,4],[11,4],[11]]
  | 39 => [[],[2,20752],[],[2,36,22225],[2],[],[2,9],[2],[2],[2],[2],[2],[2],[11],[2003],[11],[11,24],[11],[4],[11],[11],[11],[11],[11,23056],[11],[],[11],[11]]
  | 40 => [[],[2,23120,23184],[],[2,14],[2,5,9],[],[2],[2],[2],[2],[2],[11,4],[49,4],[23248,6],[6,12],[4],[11],[6,4],[49,4],[6,4],[6]]
  | 41 => [[],[2,20816],[],[2,12,22289],[2,9],[2],[],[2],[2],[2],[2],[2],[2],[11],[12],[11],[11,12],[11,12],[4],[11],[11],[11],[11],[11],[11,4],[11],[11],[]]
  | 42 => [[],[2,21008],[],[2,27],[2],[2],[2],[],[2],[2],[2],[1],[27],[23312,21],[23376,12],[1],[1],[1],[27],[12],[23]]
  | 43 => [[],[2,21072],[],[2,36,22417],[2,5],[],[2,9],[2],[2],[2],[2],[],[2],[11],[2003],[11],[11,24],[11],[4],[11],[11],[11],[11],[11,23440,23504],[11],[],[11],[11]]
  | 44 => [[],[2,21136],[],[2,12,22481],[2,9],[2,9],[],[2],[2],[2],[2],[2],[],[11,4],[12],[23],[11,12],[12,24],[4],[11],[11],[11,4],[12],[11,4],[12],[11,12],[12,23],[]]
  | 45 => [[],[3,2,24,23568,23632],[3,24],[],[4,27],[4,31,2003,25],[4,49,12,22],[3,2,24,23696],[3,24],[3,27],[4],[4,2003],[4,12],[],[3,11,1],[],[3,24,11],[3,11,12],[3],[4,24],[3,24],[3,12],[4],[20,3],[20,3],[27],[12],[31,12]]
  | 46 => [[],[3,2,24,23760,23825],[3,24],[],[11,31,10,22352,22545],[11,15,5],[11,23248,9],[3,2,24,23888],[3,24],[3,23312],[21,10],[21],[11,23],[],[3,11,1],[3,24,4],[],[3,11,23,24,23952],[3],[3,10],[11,24],[3,23],[10],[11],[11],[31],[11,10],[11]]
  | 47 => [[],[11,21200,21264],[],[11,90,22609],[11,5],[11,2,5],[11],[21],[11,21],[21],[11],[11,2],[11],[11],[24,26],[11,24],[],[11],[11],[11],[11,79],[11],[11],[11,24016],[11],[],[11],[11]]
  | 48 => [[],[3,2,11,24080],[3,11,24],[],[11,7,22673],[11],[11],[3,2,11,24144],[3,24],[3,23376],[12],[11],[11],[],[3,11],[3,11,4],[3,11],[],[3],[3,10],[3,11],[11,24],[10],[11],[11],[11],[11],[11]]
  | 49 => [[],[11,0,12,21328,21392],[],[11,12,22737],[11,12,9],[11,12,9],[11,12,2,9],[12],[12],[12],[12],[11,12],[12],[11,18],[12],[23],[11,24],[],[11,12],[11],[11,18],[11,12,79],[12],[11,12],[12],[11,12],[12,23],[]]
  | 50 => [[],[4,91,2003,21904],[],[4,15,2,2003,24208,24273,24337],[4,27],[4,15,11,5],[4,49,11,9],[4,2020],[4,27],[4,2003,24400],[4,21],[4,11],[4,12],[11,4],[31,24,2003,24464],[27],[31,11],[11,12],[11,4],[4,27],[11,20],[11],[],[],[11,12],[4],[11,4],[11,12]]
  | 51 => [[],[4,11,21968],[],[4,6,2,11,24528],[4,11,12,14],[4,11],[4,6,11],[4,12],[4,12],[4,11,12],[4],[4,11],[4,11],[11],[11,12],[12],[11],[11],[11],[4,11],[11],[11],[],[11],[],[11],[4],[11]]
  | 52 => [[],[11,22032],[],[11,46,22801],[11,2,9],[11],[11],[12,23],[11,23],[12],[11,23],[11],[11],[11],[31,12],[11,23],[11],[11],[11],[11],[11],[11],[11,4],[11],[11],[],[],[11]]
  | 53 => [[],[11,22096],[],[11,12,22865],[11,5],[11,9],[11,2,5],[12],[11,12],[12],[11],[11,12],[11,2],[11],[12],[11],[11,12],[11,24],[11],[11],[11],[11,79],[11,12],[11],[11,12,24592],[11],[],[]]
  | 54 => [[2,12368,12432],[2],[],[2,4],[2],[],[2,17],[11,4,28],[28,25],[31,4],[5],[5,3],[11,17],[],[4,28],[5],[5,28,24656],[11],[4,36],[5,28,24657],[5,28,24720],[11,28,24784],[5],[5,31,24785],[11,4],[],[5],[5,17]]
  | 55 => [[],[2,24848],[2,28,24913],[],[2,5],[],[2,9],[2],[2],[2],[2],[],[2],[2012],[31,4],[21],[21,55],[23],[4],[21],[21,24976],[23],[21],[21,31,25040],[12],[],[21],[21,23]]
  | 56 => [[2,12496,12560],[2],[],[2,4],[2,17],[2],[],[18,4,29],[29,22],[39],[17],[16],[16,3],[],[4,12],[17],[16],[16,29,25104],[4,39],[17],[16,29,25168],[16,29,25232],[17],[12],[12,31,4],[16],[16,17],[]]
  | 57 => [[11,25296,25360],[25],[11],[2012,36],[11,23313],[],[11],[],[],[11,36,25425],[11,5],[11,0,5],[11],[11,25],[25],[11],[11,0],[11],[11],[11],[11,79],[11],[11],[11,25488,25552],[11],[],[11],[11]]
  | 58 => [[3,12624],[11,21],[],[21,10],[5],[5,2],[11,17],[3,92],[3,0,92],[3,10],[3],[],[3,17],[],[10,92],[5],[5,79],[11],[10,56,90],[5],[5,92,25616],[11,92,25680],[5],[5,31],[11,10],[],[5],[5,17]]
  | 59 => [[25,25744,25808],[25],[2003,31],[31,36],[25,23377],[],[56],[],[25,28],[],[25,5],[25,0,5],[25,9],[25],[25],[25],[25],[25],[31],[25],[25,25872],[56],[25],[25,31,25936],[31,36],[],[25],[25,49]]
  | 60 => [[3,12688],[12],[],[12],[12,17],[12,16],[12,2,16],[3,95],[3,0,95],[3,10],[3,17],[3],[],[],[10,12],[17],[16,95],[16,79],[10,80,12],[17],[16,95,26000],[16,95,26064],[17],[12],[12,31,4],[16],[16,17],[]]
  | 61 => [[10832,13136],[11,1,79,24720],[11,28,24656],[24976,20],[9],[9],[11,0,79,26128],[11,79],[25872,20],[9],[9],[],[11,79,14],[9],[9],[11,20],[9],[9],[9],[9],[9]]
  | 62 => [[10896,13200],[1],[6,2,26192,25232],[27],[23441,6],[6,25041,16,25168],[1],[6,0,26256,26320],[27],[25489,6],[6,25937,16,26000],[1],[1],[1],[1],[6,27],[6,84,5],[],[27],[6,27],[6,26385,26448]]
  | 63 => [[10960,13264],[1],[25041,26512],[27],[23505,24784],[1],[26576,26640],[27],[25553,25680],[1],[1],[1],[27],[26705,26768],[27]]
  | _ => []
noncomputable def s29_h9_1 : Nat → List (List Nat)
  | 0 => [[4,13328],[4,2,36],[4],[4],[4],[],[4,11],[11,36],[11],[31,4],[11],[11,10],[11],[],[],[11],[11,79,5],[11],[4,11],[11],[11],[11],[11],[11,31,26384],[11],[],[11],[11]]
  | 1 => [[12,13392],[11,12],[],[12],[5],[11,12,16],[5,2],[11,31,32],[32,22],[31,12],[5],[11,12,16],[5,3],[],[11,12],[5],[11,32],[5,32,26832],[31,33],[5],[11,32,26448],[5,32,26896],[5,33],[11,31,12],[5,31,26960],[5],[],[]]
  | 2 => [[],[2],[],[2,41,27024],[],[2,27088],[2,27152],[2],[2],[2],[2],[2],[2],[],[55,4],[31,4],[31,21],[49,12],[2012,27216,4],[31,4],[31,21],[49,12],[4],[31],[49],[31,27280],[12],[23]]
  | 3 => [[2,13456],[2,13456,0],[2,41],[2,41,27344],[2,24848],[2,27408],[],[55,41],[55,41],[55,27472,27536],[55,27600,27664],[27728,79,41],[17040,27792,41],[27857,84,27920,5],[27985,28049,28112,9],[41],[28176,41],[28240,41],[28304,28368,41],[28432,41],[28496,28560]]
  | 4 => [[],[2,27024],[],[],[2,28625],[2,28689],[2],[2],[2],[2],[2],[27],[27],[31,21],[49,12],[4],[27],[27],[27,28752],[12],[23]]
  | 5 => [[2,13520],[2,24912],[2,28816],[2,5],[2,9],[28880,28944],[29008,29072],[9],[9],[29136,29200],[9],[9,29264],[9],[9],[9]]
  | 6 => [[],[2,27088],[2,31,28625],[],[2],[],[2,9],[2],[2],[2],[2],[2],[2],[31],[31],[21],[21,31],[23],[4],[21],[21,31],[23],[21],[21,31,25040],[12],[],[21],[21,23]]
  | 7 => [[],[2,29328,29392],[2,1],[],[2,5,9],[],[2],[2],[2],[2],[2],[11,4],[31,4],[31,6],[6,12],[4],[11],[6,29456,4],[31,29457],[6,4],[6]]
  | 8 => [[],[2,27152],[2,39,28689],[],[2,9],[2],[],[2],[2],[2],[2],[2],[2],[49],[12],[23],[12],[12,49],[4],[23],[12],[12,49],[12,23],[12],[12],[12],[12,23],[]]
  | 9 => [[],[2,27344],[2,27],[],[2],[2],[2],[2],[],[2],[2],[27],[14],[29520,21],[29584,12],[4],[27],[27],[14,29648],[12],[23]]
  | 10 => [[],[2,27408],[2,29,28817],[],[2,9],[2,9],[],[2],[2],[2],[2],[2],[],[2043],[12],[23],[12],[12,55],[4],[23],[12],[12,29712],[12,23],[12],[12],[12],[12,23],[]]
  | 11 => [[],[4,0,55,29776,29840],[4,0,55],[4,11,27],[],[4,23249,31,11],[4,11,49,18],[4,55,29904],[4,55],[4],[4,27],[4,2012],[4,2043],[],[],[7,27],[7,31,55,21],[7,49,55,12],[4,27],[7],[7,55],[7,55],[4],[20,4],[20,4],[27,29968],[27],[31,2066]]
  | 12 => [[],[4,0,31,27792],[4,0,31,55],[4,27],[],[4,31],[4,31,22],[4,31,30032],[4,55],[4],[4,14],[4,31],[4,12],[],[7,27],[],[7,31],[7,31,12],[7,4],[4,14],[7,31],[7,12],[4,27],[27],[27],[14,31],[12,31],[31]]
  | 13 => [[],[7,2,31,30097],[7,31,55],[21,31,28881],[],[21,15,5],[21,31,9],[7,2,31,30160],[7,55],[21,10],[7,29520],[21],[21,23],[],[7,31],[7,31],[],[7,31,12,30224],[7,10],[7],[21,55],[7,23],[10],[31],[31],[31],[31],[23]]
  | 14 => [[],[21,27472,27536],[21,92,28945],[],[21,5],[21,2,5],[21,9],[21],[21],[21],[21],[21],[21],[55,26],[31,26],[21,55],[],[23],[31],[21],[21,30288],[23],[21],[21,31,30352],[23],[],[21],[21,23]]
  | 15 => [[],[7,2,49,30417],[7,49,55],[12,11,10,49,29009],[],[12,49,6],[12,6,9],[7,2,49,30480],[7,55],[12,10],[7,29584],[12,23],[12],[],[7,49],[7,31,4],[7,31,23],[],[7,10],[7],[7,23],[12,55],[10],[49],[49],[49],[12],[23]]
  | 16 => [[],[12,27600,27664],[12,95,29073],[],[12,9],[12,9],[12,2,9],[12],[12],[12],[12],[12],[12],[55,26],[12],[23],[12,55],[],[12],[23],[12,30544],[12,30608],[12,23],[12],[12,30672],[12],[12,23],[]]
  | 17 => [[],[4,31,28176],[4,11,2,31,30736],[4,11,27],[],[4,15,21,5],[4,11,23,9],[4,13648],[4,31,30800],[4],[4,27],[4,21],[4,23],[20,31,30864],[20,4],[27],[31],[49,23],[],[20,27],[],[20,31,12],[4],[4],[20,56,4],[27,31,30928],[27],[23]]
  | 18 => [[],[4,38,49,28240],[4,6,2,49,30992],[4,11,27],[],[4,49,6],[4,6,29456,12,9],[4,13712],[4,49,31056],[4],[4,27],[4,23],[4,12],[20,49,31120],[20,4],[27],[31,23],[49,30544],[],[20,27],[20,31,23],[],[4,12],[20,56],[4],[27,49],[12,27],[23,56]]
  | 19 => [[],[4,31,28304],[4,27],[4,15,2,31,9],[],[4,15,21,5],[4,31,9],[4,13776],[4],[4,31,31184],[4,14],[4,21],[4,12],[27],[31,31248],[14,31],[31],[49],[27],[4,27],[27],[27],[],[],[31,12],[4,14],[12,31,14],[23,12]]
  | 20 => [[],[21,27280,28368],[21,27,28752,29265],[21,31,25040,9],[21],[21,29457,23],[21,13840],[21,27],[21,31312,31376],[21],[21,23],[29968,27],[31,31440],[31,21],[49,23],[31],[31,30928],[49],[],[31,23],[23,31504]]
  | 21 => [[],[4,12,28432],[4,11,12,27],[4,6,2,12,9],[],[4,12,6],[4,6,12],[4,12],[4],[4,12],[4,12],[4,12],[4,12],[27],[12,31],[12,31],[31],[12],[12,27],[4,12],[27],[12,27],[],[12,31],[],[12,31],[4],[12]]
  | 22 => [[],[12,23,28496],[12,11,23,31,29137],[],[12,6,2,23,9],[12,15,21,5],[12,6,9],[12,23],[12,23],[12,23],[12,23],[12,21],[12],[31],[31],[23,31],[23],[23],[31],[23,31],[23],[23],[23,31],[23],[12],[],[],[12,21]]
  | 23 => [[],[12,28560],[12,32,29201],[],[12,5],[12,9],[12,2,5],[12],[12],[12],[12],[12],[12],[2066,31],[12],[21],[12],[12,55],[12],[21],[12,56],[12,31568,31632],[12,21,31504],[12],[12,31696],[12,21],[],[]]
  | 24 => [[2,12],[2,4],[2],[],[2,12],[2],[],[39],[12],[12,22],[80,23],[12],[12,7],[4,12],[4,18,12],[39],[12],[12,20],[],[12],[12],[12,31760],[12,15],[12,31761],[12,31824,9],[12],[12,46],[]]
  | 25 => [[11,2,18,31888,31952],[22],[11,18],[2043,39],[63],[11,29521],[],[],[],[11,18,12,32017],[11,15,9],[11,18,9],[11,18,0,9],[18,22],[22],[22],[11,18],[18,0],[11,18],[11],[11],[11,18,79],[63],[11,18],[18,32080],[11,18],[18,63],[]]
  | 26 => [[4,2021],[4,29],[4,2,29],[4],[4,63],[4],[],[18,22],[],[22,4],[22,63],[22,70],[22,0,70],[],[4],[18,4],[18],[18,29],[4,39],[29,15],[29,70],[29,70,32144],[39],[39],[39],[49,18,70],[63,31,69],[]]
  | 27 => [[12,22,32208],[12,22],[12,39],[12],[12,56],[12,29585],[],[],[22,29],[],[22,9],[22,9],[22,0,9],[22],[12,22],[22],[22],[22],[39],[63],[22],[22,32272],[49,12],[12],[12,31,22,32336],[22],[22,31],[]]
  | 28 => [[7,12],[12],[12],[],[12],[12],[12],[7,10],[7,12],[7,0,12],[7,23],[7],[],[10,12],[10,18,12],[66,10],[12,101],[12,20],[],[12],[12],[12],[12,15],[12],[12,32400,9],[12],[12,46],[]]
  | 29 => [[11024,14032],[11,1,79,25232],[11,29,25104],[29712,20],[9],[9,29649],[11,0,79,32464],[11,79],[32272,20],[9],[9],[],[11,79,14],[9],[9],[11,20,32528],[9],[9],[9],[9],[9]]
  | 30 => [[12,14096],[12,31],[12,2,31824],[12,31760],[9],[9],[32080,31],[31,0,12,32592],[31,32336,12],[9],[9],[31,79,1],[31,32656],[9],[9],[],[9],[9],[9],[9],[9]]
  | 31 => [[4,2009],[4,2,39],[4],[4],[4,11],[4],[],[11,18,39],[11,4],[39],[80],[11,12,18],[18,10],[],[],[11,15,9],[11,18],[11,18,79,9],[4,18],[11],[11],[11,4],[39],[11,4],[12,31,4],[11,18],[18,31],[]]
  | 32 => [[12],[12],[12],[],[8],[12],[8,2],[33],[12],[12,22],[8],[12],[8,7],[12],[12,11],[8],[12,33],[8,20,32720],[],[8,12],[12],[8,12,32784],[8,12,32529],[12,32657],[8,12,32848],[8],[],[]]
  | 33 => [[0],[],[79,41],[29904,41],[23889,25296,25360],[30161,31888,31952],[0],[0],[0],[0],[0],[79,41],[32912,32976,41],[33041,84,33104,5],[33168,33232,33296,9],[41],[79,41],[79,41],[33360,41],[33424,41],[33488,33552]]
  | 34 => [[0],[23952,25424],[30224,32016],[9],[9],[0],[0],[0],[0],[33616,33680],[9],[9],[9],[9],[9]]
  | 35 => [[7,91,33360],[7,91],[11,10],[31,23249,2003,33744],[27,29968],[31,11],[11,63],[],[],[7,15,0,91,33809,33873],[7,27],[7,15,11,5],[7,49,11,9],[10,27],[7,91],[7,27],[7,11],[7,63],[11,10],[10,27],[11,20],[11],[],[],[11,49,18],[7],[11,7],[11,33936]]
  | 36 => [[7,11,33424],[7,87],[11],[11,34000],[27],[11],[11],[],[],[7,6,0,11,34064],[7,11,12,14],[7,11],[7,6,11],[10,27],[7,11,87],[7],[7,11],[7,11],[11],[10,11],[11],[11],[],[11],[],[11],[7],[11]]
  | 37 => [[11,33488],[22,63],[11],[31,66],[11,63],[11],[11],[],[],[11,46,33617],[11,0,9],[11],[11],[11,63],[22,63],[11,63],[11],[11],[11],[11],[11],[11],[11,7],[11],[11],[],[],[11]]
  | 38 => [[11,33552],[22],[11],[2066,33],[11],[11,18],[11,34129],[],[],[11,12,33681],[11,5],[11,9],[11,0,5],[11,22],[22],[11],[11,18],[11,0],[11],[11],[11],[11,79],[11,33936],[11],[11,34192,34256],[11],[],[]]
  | 39 => [[],[2,14416],[1],[2,14],[2,5],[2,9],[2],[1],[2],[2],[2],[1],[24,4],[24,21],[24,12],[1],[1],[1],[27],[12],[23]]
  | 40 => [[0,14160],[11,3,92],[26,21,92],[26,10],[26,11,69],[26,4,69],[11,63],[0],[],[0],[0],[],[0],[],[10],[11],[11,79,69,34320],[11],[10,56,90],[31,92,69,34321],[26,92,69,34384],[11,3,9],[31],[31,10],[11,10],[],[11],[11,49,69]]
  | 41 => [[0,14224],[18,3,95],[26,12,95],[26,10],[26,63],[26,18,70],[26,4,70],[0],[],[0],[0],[0],[],[],[10],[18,3],[18,95],[18,79,70,34448],[10,80,12],[95,15],[49,95,70,34512],[26,95,70,34576],[49,10],[49],[49,10],[49,18,70],[63,31,69],[]]
  | 42 => [[34,14480],[11,2,79,34640],[11,79],[30288,20],[9],[9],[11,0,79,34384],[11,79,34320],[34,20],[9],[9],[],[11,79,14],[9],[9],[11,20,34704],[9],[9],[9],[9],[9]]
  | 43 => [[38,14544],[1],[6,2,34768,34832],[27],[24017,6],[6,30353,70],[1],[6,0,34896,34576],[27],[38,6],[6,70,34512],[1],[1],[1],[1],[6,27],[6,84,5],[],[27],[6,27],[6,34960]]
  | 44 => [[10,2020],[11,92],[11],[31,10],[11],[11,4],[11],[10,0,92],[10],[10],[10],[],[10,11],[],[],[11],[11,79,5],[11],[10,11],[11],[11],[11],[11],[11,31],[11],[],[11],[11]]
  | 45 => [[22,2027],[11,31,32],[32,12],[31,33],[31,11,69],[11,18,70],[69,4],[11,22],[],[22,33],[22,11],[11,18,70],[22,0,69],[],[11,31],[11],[11,32],[11,32,69,35024],[31,33],[31,32,15,34705],[11,32,34960],[32,69,35088],[31,33],[11,31,18],[31,69,35152],[11,31],[],[]]
  | 46 => [[0],[],[23696,41],[30032,41],[24145,25744,25808],[30481,32208],[0],[0],[0],[0],[0],[35216,79,41],[16976,27792,41],[35281,84,35344,5],[35409,35473,35536,9],[41],[35600,41],[35664,41],[35728,41],[35792,41],[35856,35920]]
  | 47 => [[3,31,35600],[3,34],[20,31,35984],[20,3],[27],[31],[49,63],[],[3,11,0,31,36048],[3,11,1],[],[3,15,25,5],[3,11,31,9],[3,31,34],[3],[10,27],[3,25],[3,34],[],[20,27],[],[20,31,22],[10],[3],[20,56,3],[27],[27],[31]]
  | 48 => [[3,38,35664],[3,38],[20,49,36112],[20,3],[27],[31,56],[49],[],[3,6,0,38,49,36176],[3,11,27],[],[3,38,6],[3,6,22,38,9],[3,38],[3],[10,27],[3,38],[3,22,38],[],[20,27],[20,31,49,25],[],[10,27],[20,56],[3],[27],[27],[31,22,56]]
  | 49 => [[7,31,35728],[7,91],[27],[31,36240],[14,31],[31],[49],[],[7,27],[7,15,0,31,9],[],[7,15,25,5],[7,31,9],[7,10],[7,31,91],[7,14],[7,25],[7,49],[27],[10,14],[27],[27],[],[],[31,22],[7],[14,31],[31,49]]
  | 50 => [[7,12,31,35792],[7,87],[12,10],[12,31,36304],[12,31],[12,31],[12],[],[7,11,10,27],[7,6,0,12,31,9],[],[7,31],[7,6,12],[7,10],[7,12,87],[7,14],[7,31],[7,12],[27],[10,14],[27],[27],[],[31],[],[14,31],[7],[31]]
  | 51 => [[22,23,31,35856],[22,63],[31],[31],[31,63],[31],[49],[],[22,11,31],[],[22,6,0,31,9],[22,15,25,5],[22,6,9],[22,31],[31,63],[22,31,63],[22,25],[22],[31],[31],[31],[31],[31],[31],[31],[],[],[22,25]]
  | 52 => [[12,22,35920],[12,22],[12,31],[12],[12,25],[12,22],[12,36369,22],[],[22,32],[],[22,5],[22,9],[22,0,5],[22],[12,22],[22],[22],[22],[31],[25],[22,56],[22,36432,36496],[25,49],[12,31],[12,31,22,36560],[22,25],[],[]]
  | 53 => [[],[2,14800],[2,1],[2,0],[2,5],[2,9],[2,14608],[2],[2],[2],[2],[27],[14],[55,21],[55,12],[4],[27],[27],[14,36624],[12],[23]]
  | 54 => [[0,12],[12],[12],[12],[12],[12],[12],[0],[0],[],[0],[0],[],[10,12],[10,18,12],[66,10],[12,101],[12,20],[],[12,102],[12],[12,36688],[12,15],[12,36689],[12,36752,9],[12],[12,46],[]]
  | 55 => [[38,14864],[18,36816,36880],[18,95],[30544,101],[9],[9,36625],[18,0,36944],[18,95],[38,101],[9],[],[],[18,101],[9],[],[18,95,37008],[9],[9],[9],[9,37072],[9]]
  | 56 => [[38,14928],[11,2,79,37136],[11,79],[30608,20],[9],[9],[11,0,79,34576],[11,79,34448],[38,20],[9],[9],[],[11,79,14],[9],[9],[11,20,37200],[9],[9],[9],[9],[9]]
  | 57 => [[12,14992],[12,31],[12,2,37264],[12,30672],[9],[9],[87,31],[31,0,12,36752],[31,12,36688],[9],[9],[31,79,1],[31,37328],[9],[9,37072],[],[9],[9],[9],[9],[9]]
  | 58 => [[10,2009],[11,12,10,101],[11,10],[12],[12,11],[11,12,18],[12,4,18],[10,0,101],[10],[10],[10,11],[10],[],[],[],[11,15,9],[11,18],[11,18,79,9],[10,18],[11],[11,18],[11,10],[49,10],[11,10],[12,31,4],[11,18],[18,31],[]]
  | 59 => [[12],[12],[12],[12],[12],[12],[12],[22,33],[12,22],[],[22,25],[12],[12,0],[12],[12,11],[33],[12,33],[12,20,37392],[],[12,71,37009],[12],[12,37456],[12,15,37201],[12,37329],[12,37520,5],[12,46],[],[]]
  | 60 => [[11088,17680],[11,2,79,37584],[11,27],[27],[15,11],[11,15],[11,0,79,37648],[11,27],[27],[15,11],[11,15],[],[],[],[11,79,9],[11,20,27],[11],[11],[15,11],[11,15],[11]]
  | 61 => [[11152,17744],[6,2,79,37712],[11,27],[27],[31,6],[6,18],[6,0,79,37776],[11,27],[27],[31,6],[6,18],[],[],[6,79,5],[],[11,20,27],[11],[6,11],[27],[6,18],[6,37840]]
  | 62 => [[2009],[11,74],[11],[31],[11,107],[11],[11],[11,74],[11],[31],[11,107],[11],[11],[],[],[11,79,9],[11],[11],[11],[11],[11],[11],[11,4],[11],[11],[],[],[11]]
  | 63 => [[12,2027],[11,33],[11],[12],[11],[11,18],[11,4],[11,33],[11],[31,12],[11],[11,18],[11,10],[],[],[11],[11,37840],[11,79,5],[11],[11],[11],[11,79],[11,33],[11],[11,31,37904],[11],[],[]]
  | _ => []
noncomputable def s29_h9_2 : Nat → List (List Nat)
  | 0 => [[],[2,37968],[1],[2,14],[2,5],[2,9],[2],[1],[2],[2],[2],[1],[14],[34128,21],[36368,12],[1],[1],[1],[14,38032],[12],[23]]
  | 1 => [[12,17936],[12,38096,38161],[12,27],[1],[12,19],[12,31505],[20,38224],[27],[1],[33937,19],[49,12,37008],[20,79],[],[20,19],[],[],[27,38289],[12,27,38352,38416],[1,38480,38544],[1],[19,38608]]
  | 2 => [[11216,18000],[6,38672,38736],[11,32],[56,33],[9],[9,38033],[6,38800,38864],[11,32],[56,33],[9],[9],[],[6,37840,33],[6,9],[],[11,32,38608],[9],[9],[9,38288],[9,38928,38992],[]]
  | 3 => [[12,18064],[11,31],[6,12,39056],[12],[9],[9],[11,31],[6,12,39120],[31,12],[9],[9],[6,37840,11],[11,12,39184],[9],[9,39248,39312],[],[6,9],[],[9,38353,38417],[9],[]]
  | 4 => [[11280,18128],[11,2,79,39376],[11,79,26832],[31568,20],[9],[9],[11,0,79,39440],[11,79,35024],[36432,20],[9],[9],[],[11,79,14],[9],[9],[11,79,39504],[9],[9],[9,38481],[9,39248],[9]]
  | 5 => [[11344,18192],[79,39568],[31632,32720],[9],[9],[79,39632],[36496,37392],[9],[9],[79,39696],[9],[9],[9,38545],[9,39312],[9]]
  | 6 => [[12,18256],[12,31],[12,2,39760],[12,31696,32784],[9],[9],[34192,31],[31,0,12,39824],[31,36560,12,37456],[9],[9],[31,79,1],[31,37904,39888],[9],[9,38928],[],[9],[9],[9],[9],[9]]
  | 7 => [[11408,18320],[24592,26960],[39952,40016],[9],[9],[34256,35152],[40080,40144],[9],[9],[40208,40272],[9],[9,38992],[9],[9],[9]]
  | 8 => [[12],[11,12],[12],[12],[12],[11,12],[12],[11,31],[12],[12,22],[13],[11,12],[12,3],[11],[],[11],[11,32,12,38608],[11,20,12,39504],[],[12,13,38609],[11,12,39184],[12,39888],[12,13,39505],[11,12,39889],[12,40336,1],[11,13],[],[]]
  | 9 => [[2002,18384,18512],[11,79],[11,28],[],[31,20],[15,5],[11,15],[11,79,40400],[11,28],[2002,34,18896],[31,20],[15,5],[11,15],[],[],[11,79,36],[],[11,79,17],[11,28],[11,20],[5],[11,79],[31,20],[15,5],[11,15],[15,84],[11,15],[11]]
  | 10 => [[11600,18448,18576],[79,28],[],[30800,36],[84,5],[30801,17],[79,28],[40464,0,40528,18960],[35984,36],[84,5],[35985,17],[79,28],[36],[79,5],[79,17],[40592,40656,36],[84,5],[40593,40657,17],[84,5],[40720,17],[17]]
  | 11 => [[34,2020,18704],[11,79,40400],[11,31],[2001,40784,2002,18896],[31,20],[15,11],[11,15],[11,34],[11,31],[],[31,20],[15,11],[11,15],[],[],[11,79,92],[],[11,79,100],[11,31],[11,20],[11],[11,79],[31,20],[15,11],[11,15],[15,84],[11,15],[11]]
  | 12 => [[34,18640,18768],[79,92],[40848,2,40912,18960],[30864,92],[84,69],[30865,100],[34,92],[],[34,92],[34,69],[34,100],[79,92],[79,92],[79,69],[79,92],[40976,41040,92],[84,69],[40977,41041,100],[84,69],[41104,92],[84,69]]
  | 13 => [[11664,19024],[11,79],[6,79],[56,20],[9],[6,30929,9],[11,79],[6,79],[56,20],[9],[6,9],[6,9],[11,20,27],[],[6,9],[6,20],[6,9],[],[9,41168],[6,41232,9],[6,9]]
  | 14 => [[2018,19088],[11,40720],[11],[6,11,41296],[27],[9],[6,9],[11,41104],[11],[6,11,41360],[27],[9],[6,9],[],[6,11,79,41424],[11,12,14],[],[6,9],[6,11],[11],[6],[6,11,41232],[],[6,9],[],[9,27,41233],[9],[6,9]]
  | 15 => [[],[2,41488],[1],[2,14],[2,5],[2,9],[2],[1],[2],[2],[2],[1],[27],[9],[9],[1],[1],[1],[9],[9],[9]]
  | 16 => [[2001,19280,19408],[6,79],[11,29],[],[49,20],[2001,6],[6,31313,16],[6,79,41552],[11,29],[2001,38,19792],[49,20],[2001],[6,16,36816],[],[],[6,79,39],[6,79,17],[],[11,29],[11,20,38096],[11,79],[11],[49,20],[2001,41617,6],[6,41680,1,16],[49,6],[6,41744,16],[6,38672]]
  | 17 => [[11856,19344,19472],[79,29],[],[31056,39],[24401,17],[31185,31377,16],[79,29],[41808,0,41872,19856],[36112,39],[33745,17],[36241,16,36880],[79,29],[39,38161],[79,17],[79,16],[41936,42000,39],[42065,84,17],[26192,26512,1,16],[42129,17],[42192,16],[17,38736]]
  | 18 => [[38,2027,19600],[6,79,41552],[11,49],[2000,42256,2001,19792],[49,20],[2001,6],[6,31441,18],[6,38],[11,49],[],[38,20],[38,6],[6,18,36944],[],[],[6,79,101],[6,79,100],[],[11,49],[11,20,38224],[11,79],[11],[49,20],[2001,42321,6],[6,18,36944,9],[49,6],[6,42384,18],[6,38800]]
  | 19 => [[38,19536,19664],[79,95],[42448,2,42512,19856],[31120,101],[24465,100],[31249,70],[38,79,95],[],[38,101],[38,100],[38,70],[79,95],[79,95],[79,95],[79,70],[42576,42640,101],[42705,84,100],[34896,1,70],[42769,100],[42832,70],[100,38864]]
  | 20 => [[11920,19920],[6,49,42129],[11,27],[15,49,42128],[27,49],[9],[6,49],[6,49,42769],[11,27],[15,38,49,42768],[27],[9],[6,9],[],[6,15,79,49,42896],[6,27],[6,9],[],[11,27],[11,20,27,38289],[9,20,41168],[9],[],[],[6,9],[6],[6,27,42960],[6,9,38288]]
  | 21 => [[12,19984],[6,42192],[11],[6,43024],[12],[6],[6,9],[6,42832],[11],[6,43088],[27],[6],[6,9],[],[6,27],[6,12,14],[6],[],[6,1],[11,12,38352],[6],[6,9],[],[6],[],[6],[6,9],[6]]
  | 22 => [[11984,20048],[6,41744],[11,27],[6,29456,43152],[27],[31,6],[6,42384],[11,27],[6,43216,43280],[27],[31,6],[],[6,1,14],[6,20,27],[6,9],[6,11,27],[11,20,27,38416],[11,41232],[],[6,9],[27,42960]]
  | 23 => [[],[2,43344],[2,1],[2,14],[2,5],[2,9],[2],[2],[2],[2],[2],[27],[14],[9],[9],[4],[9],[9],[9],[9],[9]]
  | 24 => [[],[4,6,43408,43472],[4,6,11,27],[],[],[4,6,9],[],[4,12],[4],[6,12],[4],[4,6],[4,6],[11],[6,12],[12],[6],[6],[6,4],[4,11],[6],[6],[],[6],[],[6],[4],[6]]
  | 25 => [[12],[11,12],[6,12],[12],[],[12],[6,12],[11,31],[6,43536,12],[12],[12,87],[31,6],[6,12],[6,43600,11,12],[11,12],[11,12],[11],[6,43152,11],[],[],[6,43601,12],[],[12],[12,43153],[12],[12,31],[6,12],[6,12]]
  | 26 => [[12,20240],[12,39],[12],[],[12,117],[12],[34000,39],[36304,12],[43664,0,12,20496],[34001,117],[36305,12],[39,39057],[43728,79,12,1],[41296,39],[43024,12],[12,9,14],[43025,12],[12],[43729,84,12,5],[12,14,9],[117,39056]]
  | 27 => [[6,43792],[7,87],[11],[6,43536],[12],[6],[6],[],[6,11],[],[],[6],[],[7,10],[6,87],[7],[6],[6],[6,3],[10,11],[6],[6],[],[6],[],[6],[6],[6]]
  | 28 => [[12],[11,12],[6,12],[12],[12],[12],[6,12],[11,31],[6,87],[12],[],[31,6],[6,12],[6,43856,11,12],[11,12],[11,12],[11],[6,43216,11],[],[],[6,43857,12],[],[12],[12,43217],[12],[12,31],[6,12],[6,12]]
  | 29 => [[12,20304,20368],[12,101],[12],[12,2,20496],[12,102],[12],[87,101],[87,12],[],[87,102],[87,12],[101,39121],[43920,79,12,1],[41360,101],[43088,43280,12],[12,9,0],[43089,43281,12],[12],[43921,84,12,5],[12,14,0],[102,39120]]
  | 30 => [[12,2009],[6,43984],[11],[6,43600],[12],[6],[6],[6,44048],[11],[6,43856],[27],[6],[6],[],[],[],[6],[],[6,11],[11],[6],[6],[],[6],[],[6],[6],[6]]
  | 31 => [[],[2,44112],[2,1],[2,14],[2,5],[2,9],[2],[2],[2],[2],[2],[27],[14],[9],[9],[4],[9],[9],[9],[9],[9]]
  | _ => []
noncomputable def s29_h9 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s29_h9_0 (i % 64)
  | 1 => s29_h9_1 (i % 64)
  | 2 => s29_h9_2 (i % 64)
  | _ => []
noncomputable def s29_chk9 (j : Nat) : Bool := stOKF false s29_T s29_t 8 534 s29_st8 (s29_st9 j) (s29_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C9_0 : ∀ j, 0 ≤ j → j < 32 → s29_chk9 j = true := span_ok (by decide +kernel : span s29_chk9 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C9_1 : ∀ j, 32 ≤ j → j < 64 → s29_chk9 j = true := span_ok (by decide +kernel : span s29_chk9 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C9_2 : ∀ j, 64 ≤ j → j < 96 → s29_chk9 j = true := span_ok (by decide +kernel : span s29_chk9 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C9_3 : ∀ j, 96 ≤ j → j < 128 → s29_chk9 j = true := span_ok (by decide +kernel : span s29_chk9 32 96 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C9_4 : ∀ j, 128 ≤ j → j < 160 → s29_chk9 j = true := span_ok (by decide +kernel : span s29_chk9 32 128 = true)
private theorem s29_C9 : ∀ j, 0 ≤ j → j < 160 → s29_chk9 j = true := (range_split s29_C9_0 (range_split s29_C9_1 (range_split s29_C9_2 (range_split s29_C9_3 s29_C9_4))))
theorem s29_I9 : LevelNF false s29_T 9 160 s29_st9 := levelStepF s29_B s29_W s29_I8 s29_C9
noncomputable def s29_st10 : Nat → List Nat
  | 0 => [sw9,sw0,sw1,sw2,sw3,sw5,sw33]
  | 1 => [sw0,sw1,sw26,sw2,sw3,sw5,sw33]
  | 2 => [sw11,sw0,sw1,sw2,sw3,sw5,sw33]
  | 3 => [sw0,sw1,sw2,sw144,sw3,sw5,sw33]
  | 4 => [sw83,sw0,sw1,sw2,sw3,sw5,sw33]
  | 5 => [sw0,sw1,sw2,sw3,sw23,sw5,sw33]
  | 6 => [sw0,sw199,sw1,sw2,sw3,sw5,sw33]
  | 7 => [sw0,sw1,sw2,sw19,sw3,sw5,sw33]
  | 8 => [sw0,sw14,sw1,sw2,sw3,sw5,sw33]
  | 9 => [sw0,sw1,sw2,sw3,sw20,sw5,sw33]
  | 10 => [sw0,sw1,sw162,sw2,sw3,sw5,sw33]
  | 11 => [sw0,sw1,sw2,sw3,sw21,sw5,sw33]
  | 12 => [sw0,sw1,sw70,sw2,sw3,sw5,sw33]
  | 13 => [sw0,sw1,sw2,sw3,sw5,sw362,sw33]
  | 14 => [sw0,sw1,sw71,sw2,sw3,sw5,sw33]
  | 15 => [sw0,sw1,sw2,sw3,sw5,sw363,sw33]
  | 16 => [sw0,sw1,sw2,sw49,sw3,sw5,sw33]
  | 17 => [sw0,sw1,sw2,sw3,sw5,sw33,sw364]
  | _ => []
noncomputable def s29_h10 : Nat → List (List Nat)
  | 0 => [[],[],[0,1,10001],[0,14,10065],[0,9,10000],[0,9,10064],[0,10128],[2,10192],[2,10256],[2,10193],[2,10257],[0],[0],[0],[0],[10320,10384],[10448,10512],[10576,10641],[10577,10640],[10704,10768],[10321,10385]]
  | 1 => [[0,10128],[],[10832,10896],[10960,11024],[10833,10897],[10961,11025],[],[0,11088],[0,11152],[0,11089],[0,11153],[11216,11280,11344,1],[11408,11472,11536,14],[11217,11281,11345,9],[11409,11473,11537,9],[11600,11664],[11728,11792],[11856,11921],[11857,11920],[11984,12048],[11601,11665]]
  | 2 => [[],[2,0,12112,12176],[],[2,12240,27,12304,12369],[2,12432,12496,9],[2,12560,12624,9],[2,10832],[1,12688],[2,27],[2,12752],[2,12816],[79,1],[12880,27],[12944,13008],[13072,13136],[27],[79,1],[79,1],[13200,27],[13264,27],[13328,13392]]
  | 3 => [[10192,10896],[1,12688],[],[27],[12753,13456],[13521,13584],[1],[1,0],[27],[13649,13712],[13777,13840],[],[1],[1],[1],[1,27],[1,13905],[1,13968,14032],[27],[27],[14097,14160]]
  | 4 => [[],[2,0,14224,14288],[2,12240,27,14352,14417],[],[2,12561,14480,9],[2,14544,14608,9],[2,10960],[2,27],[14,14672],[2,13520],[2,14736],[14800,27],[14864,14],[14928,14992],[15056,15120],[27],[15184,27],[15248,27],[15312,15376,14],[15440,14],[15504,15568]]
  | 5 => [[10256,11024],[27],[14,14672],[],[12817,13585],[14737,15632],[27],[14],[14,0],[15697,15761],[15825,15888],[14],[14,27],[27],[27],[],[14],[14],[14,15953],[14,16017],[16081,16144]]
  | 6 => [[0,16208],[0],[79,1],[14800,27],[12945,13648],[14929,15696],[],[],[0,14,16273],[0,9],[0,9],[0],[0],[0],[0],[27],[79,1],[79,1],[16336,27],[16400,27],[16464,16528]]
  | 7 => [[0,11088],[1],[1,16592],[27],[13009,13713],[14993,15760],[0],[],[0,27],[0,16656],[0,16720],[],[1],[1],[1],[1,27],[1,16785],[1,16848],[27],[27],[16913,16976]]
  | 8 => [[0,17040],[0],[12880,27],[14864,14],[13073,13776],[15057,15824],[],[0,1],[],[0,9],[0,9],[0],[0],[0],[0],[27],[17104,27],[17168,27],[17232,14],[17296,14],[17360,17424]]
  | 9 => [[0,11152],[27],[14],[14,17488],[13137,13841],[15121,15889],[0,27],[0],[],[0,16721],[0,17552],[14],[14,27],[27],[27],[],[14,17617],[14],[14,17681],[14,17745],[17809,17872]]
  | 10 => [[10320,11600],[27,12240],[27],[27],[13329,14096],[15505,16080],[27,0],[27],[27],[16465,16912],[17361,17808],[],[],[27,17936],[27,18000],[1],[27],[27],[27],[27],[18064,18128]]
  | 11 => [[10384,11664],[1],[14],[1,18192],[13393,14161],[15569,16145],[1],[14],[1,0],[16529,16977],[17425,17873],[1],[],[1],[1,18256],[],[14,18321],[14,18385],[1,18449,18513],[1,18577,18641],[18129,18704]]
  | 12 => [[10448,11728],[79,12432,18768,18832],[79,1],[15184,27],[84,9],[15185,9],[79,0,18896,18960],[79,1],[17104,27],[84,9],[17105,9],[],[79,17936,27],[],[79,17937,9],[27],[1],[79,19024,1],[84,19025,9],[19088,9],[9]]
  | 13 => [[10512,11792],[1],[27],[9],[1,19152],[9],[1],[27],[9],[1,0],[9],[1],[1],[],[1],[9],[1,27],[9],[],[9],[1,9]]
  | 14 => [[10576,11856],[79,12560,19216,19280],[79,1],[15248,27],[13201,9],[15313,15377,9],[79,0,19344,19408],[79,1],[17168,27],[16337,9],[17233,9,17616],[],[79,18000,27],[79,17937,9],[],[27,18256],[79,19024,1],[1],[19472,9],[19536,19600,9],[9,18320]]
  | 15 => [[10640,11920],[27],[14],[9],[9,19664],[9],[27],[14],[9],[9,0],[9],[14],[9],[9,27],[9],[9],[],[9],[],[9],[9]]
  | 16 => [[10704,11984],[13264,27],[19728,14544,19792,19856],[15440,14],[13265,9],[15441,9],[16400,27],[19920,0,19984,20048],[17296,14],[16401,9],[17297,9],[20112,18000,27],[27,18385],[19088,9],[19536,19600,9],[],[20113,18001,9],[],[19537,19601,9],[9],[9,18384]]
  | 17 => [[10768,12048],[27],[14],[9],[9],[9,20176],[27],[14],[9],[9],[9,0],[14],[9],[9],[9,27],[9],[9],[],[9],[9],[]]
  | _ => []
noncomputable def s29_chk10 (j : Nat) : Bool := stOKF false s29_T s29_t 9 160 s29_st9 (s29_st10 j) (s29_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C10 : ∀ j, 0 ≤ j → j < 18 → s29_chk10 j = true := span_ok (by decide +kernel : span s29_chk10 18 0 = true)
theorem s29_I10 : LevelNF false s29_T 10 18 s29_st10 := levelStepF s29_B s29_W s29_I9 s29_C10
noncomputable def s29_st11 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw5,sw33]
  | _ => []
noncomputable def s29_h11 : Nat → List (List Nat)
  | 0 => [[10000,10064],[10128,10192],[10256,10320],[10129,10193],[10257,10321],[10384,10448],[10512,10576],[10385,10449],[10513,10577],[10640,10704],[10768,10832],[10896,10961],[10897,10960],[11024,11088],[10641,10705]]
  | _ => []
noncomputable def s29_chk11 (j : Nat) : Bool := stOKF false s29_T s29_t 10 18 s29_st10 (s29_st11 j) (s29_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C11 : ∀ j, 0 ≤ j → j < 1 → s29_chk11 j = true := span_ok (by decide +kernel : span s29_chk11 1 0 = true)
theorem s29_I11 : LevelNF false s29_T 11 1 s29_st11 := levelStepF s29_B s29_W s29_I10 s29_C11
theorem s29_L : LowN false s29_R s29_T 12 := lowSearchF s29_B s29_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 11 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (18368189366392096904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 12 := s29_L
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79144__k12_aux

theorem PEqualNP.Outside.V_meta_79144__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366392096904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366392096904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79144__k12_aux.upper, PEqualNP.Outside.V_meta_79144__k12_aux.lower⟩
