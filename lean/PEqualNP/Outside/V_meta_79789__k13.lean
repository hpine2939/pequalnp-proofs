import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79789__k13_aux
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
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j, lo ≤ j → j < lo + m → f j = true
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
  else bif Nat.blt i 5000 then
    let j := i - 2000
    !u && Nat.blt j t.nKws && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) (t.kwAt j)
  else
    let code := i - 5000
    let pi := code % t.nPerms
    let nj := code / t.nPerms
    Nat.blt pi t.nPerms && Nat.blt nj nextN && beqL (sortN ((kidN rest a b z ka kb).map (permN (t.permAt pi)))) (nextAt nj)

def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x &&& 4095
    bif Nat.beq v 0 then [] else swAt (v - 1) :: unpackW swAt n (x >>> 12)
def getW (swAt : Nat → Nat) (p : Nat × Nat) : List Nat :=
  unpackW swAt 5 p.1 ++ unpackW swAt 5 p.2
def unpackSh1 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x &&& 4095
    bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x >>> 12)
def takeSh : List Nat → List Nat × List Nat
  | [] => ([], [])
  | w :: ws =>
    let h := unpackSh1 5 w
    bif w.testBit 60 then
      let r := takeSh ws
      (h ++ r.1, r.2)
    else (h, ws)
def unpackSp : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws =>
    let v0 := w &&& 1073741823
    let v1 := (w >>> 30) &&& 1073741823
    let h0 := v0 >>> 6
    let h1 := v1 >>> 6
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 &&& 63, h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 &&& 63, h0 - 1) :: r1
def splitIdx (idx : Nat) : List (Nat × Nat) → List Nat × List (Nat × Nat)
  | [] => ([], [])
  | (p, h) :: xs =>
    bif Nat.beq p idx then
      let r := splitIdx idx xs
      (h :: r.1, r.2)
    else ([], (p, h) :: xs)
def allPairsIdx (f : Nat × Nat × List Nat → List Nat → Bool) :
    Nat → List (Nat × Nat × List Nat) → List (Nat × Nat) → Bool
  | _, [], _ => true
  | idx, p :: ps, sp =>
    let r := splitIdx idx sp
    f p r.1 && allPairsIdx f (idx + 1) ps r.2
theorem allPairsIdx_ok {f idx ps sp} (h : allPairsIdx f idx ps sp = true) :
    ∀ p ∈ ps, ∃ hs, f p hs = true := by
  induction ps generalizing idx sp with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    simp only [allPairsIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, h.1⟩
    · exact ih h.2 p hp

def kidOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (rest : List Nat) (hints : List Nat) (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k nextN nextAt t rest a b z kk.1 kk.2) ||
  shCuts.any (cutEval u k rest a b z kk.1 kk.2) ||
  sepAuto u T t.posRows rest a b z kk.1 kk.2

def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u T k nextN nextAt t shCuts p.2.2 hints p.1 p.2.1 z)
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
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs
  let shCuts := (sh.1.filter (fun i => Nat.blt i t.nCuts)).map t.cutAt
  asc s && !(mem1 T s) && allPairsIdx (pairOK u T k nextN nextAt t shCuts s) 0 (pairs s) (unpackSp sh.2)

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
  obtain ⟨x,hx⟩ := allPairsIdx_ok hz p hp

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
    rcases hk with ((hk | hk) | hk) | hk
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
        cases h2 : Nat.blt i 5000
        · rw [h2,cond_false] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
          rw [←kid_fin]
          apply perm_sound (t.permAt ((i - 5000) % t.nPerms)) (ht.p _ hpi)
          have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 5000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 5000) / t.nPerms)).map W).toFinset := by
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
    · obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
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

theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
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


noncomputable def swAt_0 : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0x2aaa2aaa2aaa2aaa
  | 6 => 0x8888888888888888
  | 7 => 0xa0a0a0a0a0a0a0a0
  | 8 => 0xc0c0c0c0c0c0c0c0
  | 9 => 0x8080808080808080
  | 10 => 0xaaa0aaa0aaa0aaa
  | 11 => 0xfcfcfcfcfcfcfcfc
  | 12 => 0xffccffccffccffcc
  | 13 => 0xfff0fff0fff0fff0
  | 14 => 0xfe00fe00fe00fe
  | 15 => 0xffaaffaaffaaffaa
  | 16 => 0xfefefefefefefefe
  | 17 => 0xee00ee00ee00ee
  | 18 => 0xeeeeeeeeeeeeeeee
  | 19 => 0xaa88aa88aa88aa88
  | 20 => 0xeeeeeeeeaaaaaaaa
  | 21 => 0xffffffff00000000
  | 22 => 0xeaeac8c8eaeac8c8
  | 23 => 0x2222222288888888
  | 24 => 0x33333333cccccccc
  | 25 => 0x1111111144444444
  | 26 => 0xfafafafac8c80000
  | 27 => 0xfefefafacccc0000
  | 28 => 0xaaaaaaaa
  | 29 => 0x3300330033003300
  | 30 => 0xf0f0f0f000000000
  | 31 => 0xa8a8a8a8a8a8a8a8
  | 32 => 0xeeeeaaaaeeeeaaaa
  | 33 => 0x2222888822228888
  | 34 => 0x3333cccc3333cccc
  | 35 => 0x1111111122222222
  | 36 => 0x55555555aaaaaaaa
  | 37 => 0xf8f8f8f8f8f8f8f8
  | 38 => 0xffffffff88888888
  | 39 => 0x6666666666666666
  | 40 => 0x7272727272727272
  | 41 => 0xf0f0f0f0c0c0c0c0
  | 42 => 0xfafafafa
  | 43 => 0xbb88bb88bb88bb88
  | 44 => 0x7474747474747474
  | 45 => 0xb8b8b8b8b8b8b8b8
  | 46 => 0x7770777077707770
  | 47 => 0x3330333033303330
  | 48 => 0x88888888ffff8888
  | 49 => 0xf8f88888f8f88888
  | 50 => 0x7777707077777070
  | 51 => 0x3333303033333030
  | 52 => 0x88888888ff88ff88
  | 53 => 0xffffffff0f0f0000
  | 54 => 0xf0f0f0f000f000f0
  | 55 => 0xf8f8f8f888888888
  | 56 => 0x88888888f8f8f8f8
  | 57 => 0x22222222eeeeeeee
  | 58 => 0xe4e4e4e4e4e4e4e4
  | 59 => 0x2222eeee2222eeee
  | 60 => 0xffffffffcccc0000
  | 61 => 0x3333ffff00000000
  | 62 => 0xe2e2e2e2e2e2e2e2
  | 63 => 0xe0e0e0e0e0e0e0e0
  | _ => 0
noncomputable def swAt_1 : Nat → Nat
  | 0 => 0xee00ee00ee00ee00
  | 1 => 0xeee0eee0eee0eee0
  | 2 => 0xe0eee0eee0eee0ee
  | 3 => 0xcc00cccccccccc
  | 4 => 0xee00eeeeeeeeee
  | 5 => 0xeeeee0e0eeeee0e0
  | 6 => 0xe0e0eeeee0e0eeee
  | 7 => 0xaaaaaa00aaaaaa
  | 8 => 0xeeeeee00eeeeee
  | 9 => 0xe0e0e0e0eeeeeeee
  | 10 => 0x2222222222222222
  | 11 => 0xfafafafa00000000
  | 12 => 0xbbb0bbb0bbb0bbb0
  | 13 => 0xccc0ccc0ccc0ccc0
  | 14 => 0xffffffffffff0000
  | 15 => 0x22222222ffff2222
  | 16 => 0x2222ffff22222222
  | 17 => 0xf2f22222f2f22222
  | 18 => 0xfafaaaaafafaaaaa
  | 19 => 0xbbbbbbbbbb00bb00
  | 20 => 0xccccc0c0ccccc0c0
  | 21 => 0x2222f2f22222f2f2
  | 22 => 0xf0f0ffff00000000
  | 23 => 0xf2f2f2f222222222
  | 24 => 0xfafafafaaaaaaaaa
  | 25 => 0x22222222f2f2f2f2
  | 26 => 0x2222ff222222ff22
  | 27 => 0xf4f44444f4f44444
  | 28 => 0xbbbbb0b0bbbbb0b0
  | 29 => 0x22222222ff22ff22
  | 30 => 0xffff00ffffff0000
  | 31 => 0xecececececececec
  | 32 => 0xffffaaaaffffaaaa
  | 33 => 0x22222222aaaaaaaa
  | 34 => 0x3333000033330000
  | 35 => 0xff000000ff000000
  | 36 => 0x33003300ffccffcc
  | 37 => 0xcccc8888cccc8888
  | 38 => 0xff00aa00ff00aa00
  | 39 => 0xf5f5a0a0f5f5a0a0
  | 40 => 0xeca0eca0eca0eca0
  | 41 => 0xb3a0b3a0b3a0b3a0
  | 42 => 0xeaeac0c0eaeac0c0
  | 43 => 0x33223322ffaaffaa
  | 44 => 0xa0a0ececa0a0ecec
  | 45 => 0xcc00cc00cc00cc00
  | 46 => 0xb3b3a0a0b3b3a0a0
  | 47 => 0xfafaf0f0aaaa0000
  | 48 => 0xcccccccc00000000
  | 49 => 0xcccc00cccccc00cc
  | 50 => 0xa0a0ffa0a0a0ffa0
  | 51 => 0xcccccccc
  | 52 => 0xffcc0000ffcc0000
  | 53 => 0x3232323232323232
  | 54 => 0x3030303030303030
  | 55 => 0xcccc0000cccc0000
  | 56 => 0x2222aaaa2222aaaa
  | 57 => 0xfafafafafafafafa
  | 58 => 0x3232fafa3232fafa
  | 59 => 0xaa00aa00aa00aa00
  | 60 => 0xfafac8c8fafac8c8
  | 61 => 0xf3f3a2a2f3f3a2a2
  | 62 => 0xaa88aa88ffccffcc
  | 63 => 0xfafafafac8c8c8c8
  | _ => 0
noncomputable def swAt_2 : Nat → Nat
  | 0 => 0xf5f5f5f5c4c4c4c4
  | 1 => 0xfafafafafafa0000
  | 2 => 0xaaaaffffaaaaaaaa
  | 3 => 0xf0fff0ffc0ccc0cc
  | 4 => 0xccaaee00ccaaee
  | 5 => 0xaa00aa00eecceecc
  | 6 => 0xeecceecceecceecc
  | 7 => 0xfaf0faf0faf0faf0
  | 8 => 0xf5f5c4c4f5f5c4c4
  | 9 => 0xaa00aacceeccee
  | 10 => 0x3030baba3030baba
  | 11 => 0x5454545454545454
  | 12 => 0xf5f5f5f5f5f50000
  | 13 => 0xccffff00cc00cc
  | 14 => 0xafaaafaaafaaafaa
  | 15 => 0x88888888aaaaaaaa
  | 16 => 0x7350735073507350
  | 17 => 0x5050505050505050
  | 18 => 0xbb33bb33aa00aa00
  | 19 => 0xffffaaaaffff0000
  | 20 => 0xa8a8fcfca8a8fcfc
  | 21 => 0xffffffffaaaaaaaa
  | 22 => 0x33003300bbaabbaa
  | 23 => 0x7373505073735050
  | 24 => 0x3333333300000000
  | 25 => 0xf3f0f3f033003300
  | 26 => 0x33003300f3f0f3f0
  | 27 => 0xaaaaaaaa0a0a0a0a
  | 28 => 0xeaeaeaeaeaeaeaea
  | 29 => 0xffffccccffffcccc
  | 30 => 0x3030fcfc3030fcfc
  | 31 => 0xf3f3c0c0f3f3c0c0
  | 32 => 0xeac0eac0eac0eac0
  | 33 => 0xba30ba30ba30ba30
  | 34 => 0xfaf0faf0aa00aa00
  | 35 => 0xaa00aa00faf0faf0
  | 36 => 0xa0a0a0a0aaaaaaaa
  | 37 => 0x3322332233223322
  | 38 => 0xfcfcfcfca8a8a8a8
  | 39 => 0xf3f3f3f3a2a2a2a2
  | 40 => 0xfcfcfcfcfcfc0000
  | 41 => 0xaaaaaaaaffffaaaa
  | 42 => 0xf0fff0ffa0aaa0aa
  | 43 => 0xaaaaeeeeaaaaeeee
  | 44 => 0xaaccee00aaccee
  | 45 => 0xc0c0c0c0c0c0c0c
  | 46 => 0xf3f3f3f3f3f30000
  | 47 => 0xaaffff00aa00aa
  | 48 => 0xcfcccfcccfcccfcc
  | 49 => 0x7530753075307530
  | 50 => 0xf3f3f0f033330000
  | 51 => 0x3030ff303030ff30
  | 52 => 0xaaaa00aaaaaa00aa
  | 53 => 0xaaa0aaa0aaa0aaa0
  | 54 => 0xfcfcfcfccccccccc
  | 55 => 0xfff0fff0fff00000
  | 56 => 0xfff0f0f0ff000000
  | 57 => 0x7070707070707070
  | 58 => 0xf000f000f000f000
  | 59 => 0xffff0000
  | 60 => 0xf0f00000f0f00000
  | 61 => 0xfffff0f0fffff0f0
  | 62 => 0xff00ff00
  | 63 => 0xffffff00ffffff00
  | _ => 0
noncomputable def swAt_3 : Nat → Nat
  | 0 => 0xf0f0f0f0
  | 1 => 0xeeeeeeee
  | 2 => 0xf2f2f2f2f2f2f2f2
  | 3 => 0xd0d0d0d0d0d0d0d0
  | 4 => 0xff22ff22ff22ff22
  | 5 => 0xdd00dd00dd00dd00
  | 6 => 0x4444444444444444
  | 7 => 0x5500550055005500
  | 8 => 0xff00ff0000000000
  | 9 => 0xffffffffff00ff00
  | 10 => 0xaaaa0000aaaa0000
  | 11 => 0xffffffffcccccccc
  | 12 => 0xaaaaaaaaeeeeeeee
  | 13 => 0xaa22aa22aa22aa22
  | 14 => 0xa0a0a0a0a0a0a0a
  | 15 => 0xcc00cc00cc00cc
  | 16 => 0xf000f000f000f00
  | 17 => 0xbbaabbaabbaabbaa
  | 18 => 0xaaaaaaaa00000000
  | 19 => 0x5555000055550000
  | 20 => 0xa2a2a2a2a2a2a2a2
  | 21 => 0x5555555500000000
  | 22 => 0xbabababababababa
  | 23 => 0x88888888cccccccc
  | 24 => 0xaa0aaa0aaa0aaa0a
  | 25 => 0xa0aaa0aaa0aaa0aa
  | 26 => 0xfcfcccccfcfccccc
  | 27 => 0xaa00aaaaaaaaaa
  | 28 => 0xaaaaa0a0aaaaa0a0
  | 29 => 0x3333333333003300
  | 30 => 0xaaaaaaaaaa00aa00
  | 31 => 0xaaaaaaaaffaaffaa
  | 32 => 0xaa00aa00aaaaaaaa
  | 33 => 0xaaaafafaaaaafafa
  | 34 => 0xa0a0aaaaa0a0aaaa
  | 35 => 0xaaaaaaaafafafafa
  | 36 => 0xaa00aaaaaa00aaaa
  | 37 => 0xaaaaffaaaaaaffaa
  | 38 => 0xffc0eac0ffc0eac0
  | 39 => 0xfcfca8a8fcfca8a8
  | 40 => 0xffc8c8c8ffc8c8c8
  | 41 => 0xeaeaeaeaeaea0000
  | 42 => 0xffc0aa80ffc0aa80
  | 43 => 0xffccccccffcccccc
  | 44 => 0xffaaaaaaffaaaaaa
  | 45 => 0xffaaaaaacc888888
  | 46 => 0xeeecaaa0eeecaaa0
  | 47 => 0xeecceecceeccaa00
  | 48 => 0xeeeaeeeaeeeaeeea
  | 49 => 0xfcf0fcf0ccc0ccc0
  | 50 => 0xfac8c8c8fac8c8c8
  | 51 => 0xfcfcf0f0cccc0000
  | 52 => 0xa8a8a8a888888888
  | 53 => 0xfcfcfcfccccc0000
  | 54 => 0xeaeaeaeaeaeac0c0
  | 55 => 0xaa88aa88aa88aa00
  | 56 => 0xeeeeeeeeeeeeaaaa
  | 57 => 0xeeeaeeeaeeeaccc0
  | 58 => 0xfefeaaaaeeeeaaaa
  | 59 => 0xfca8a8a8cc888888
  | 60 => 0xf0f0f0f080808080
  | 61 => 0xf8f0f8f0f8f0f8f0
  | 62 => 0xf8f0f8f088808880
  | 63 => 0xffffffff88880000
  | _ => 0
noncomputable def swAt_4 : Nat → Nat
  | 0 => 0xf8f8f8f888880000
  | 1 => 0xff88ff88ff88ff88
  | 2 => 0xffffffff88008800
  | 3 => 0xf0f0f0f080008000
  | 4 => 0xff88ff00ff88ff00
  | 5 => 0xffff8888ffff8888
  | 6 => 0xffff8800ffff8800
  | 7 => 0xf8f0f8f088008800
  | 8 => 0xfafafafa88880000
  | 9 => 0xfafafafa88008800
  | 10 => 0xf8f0f8f0c8c0c8c0
  | 11 => 0xf8f8f8f8a8a80000
  | 12 => 0xee00ee00cc00cc00
  | 13 => 0xeeeeeeeecccccccc
  | 14 => 0xee88ee88cc88cc88
  | 15 => 0xf8f8f8f8c8c80000
  | 16 => 0xffffffffaaaa0000
  | 17 => 0xffffffffcc00cc00
  | 18 => 0xf8f8f8f8c8c8c8c8
  | 19 => 0xff888888ff888888
  | 20 => 0xf8f8f8f8c8c88888
  | 21 => 0xf0808080f0808080
  | 22 => 0xfff8f8f8fff8f8f8
  | 23 => 0xaaa8aaa8aa88aa88
  | 24 => 0xffffffffff000000
  | 25 => 0xfff8f8f8ff888888
  | 26 => 0xeeeeeeee00000000
  | 27 => 0xffffffffaa88aa88
  | 28 => 0xeeeeeeeeaa88aa88
  | 29 => 0xeeeeeeeeeeee0000
  | 30 => 0xfef0fef0eec0eec0
  | 31 => 0xeee0eae0eee0eae0
  | 32 => 0xfefefefecccc0000
  | 33 => 0xf0e0f0e0f0e0f0e0
  | 34 => 0xfefeaaaafefe0000
  | 35 => 0xeae0eae0eae0eae0
  | 36 => 0xfef0fef0eea0eea0
  | 37 => 0xf0f0c0c0f0f0c0c0
  | 38 => 0xf0f0f0f0a0a0a0a0
  | 39 => 0xf0f0f0f0e0e0e0e0
  | 40 => 0xfef0fef0fef0fef0
  | 41 => 0xfef0fef0eee0eee0
  | 42 => 0xfe00fe00fe00fe00
  | 43 => 0xfefe0000fefe0000
  | 44 => 0xfffffffffefe0000
  | 45 => 0xfefefefefefe0000
  | 46 => 0xffff0000eeee0000
  | 47 => 0xf0f0e0e0f0f0e0e0
  | 48 => 0xeecceecceecccccc
  | 49 => 0xe0e0e0e0e0e00000
  | 50 => 0xfefefefefefef0f0
  | 51 => 0xeee0eee0eee00000
  | 52 => 0xf0f0f0f0f0f00000
  | 53 => 0xffccffcccccccccc
  | 54 => 0xffffffffcccc8080
  | 55 => 0xece0ece0a8a0a8a0
  | 56 => 0xaaa8aaa8aaa8aaa8
  | 57 => 0xececececececa8a8
  | 58 => 0xeae0eae0aaa0aaa0
  | 59 => 0xecececececec0000
  | 60 => 0xeaeac8c8aaaa8888
  | 61 => 0xfcf0fcf0fcf0fcf0
  | 62 => 0xfcf0fcf0a8a0a8a0
  | 63 => 0xececececa8a0a8a0
  | _ => 0
noncomputable def swAt_5 : Nat → Nat
  | 0 => 0xffccffccaa880000
  | 1 => 0xffffccccffff0000
  | 2 => 0xff00cc00ff00cc00
  | 3 => 0xffa0ffa0ffa0ffa0
  | 4 => 0xfafaf0f0fafaf0f0
  | 5 => 0xeaeaeaeac8c0c8c0
  | 6 => 0xaa88aa88aa00aa00
  | 7 => 0xececececcccccccc
  | 8 => 0xeaeaeaeaaaaaaaaa
  | 9 => 0xeac8c8c8eac8c8c8
  | 10 => 0xeeaaaaaaeeaaaaaa
  | 11 => 0xeca8eca8cc88cc88
  | 12 => 0xeecccccceecccccc
  | 13 => 0xfafafafaaa000000
  | 14 => 0xffa0ffa0ff00ff00
  | 15 => 0xfafafafac8000000
  | 16 => 0xfefafafacc000000
  | 17 => 0xeaeaeac0aaaaaa00
  | 18 => 0xffa0a0a0ffa0a0a0
  | 19 => 0xececececececa0a0
  | 20 => 0xfafafafaaaaa0000
  | 21 => 0xfefefefecccccccc
  | 22 => 0xeeeceeecaaa8aaa8
  | 23 => 0xeca0eca0eca00000
  | 24 => 0xececa0a0ececa0a0
  | 25 => 0xffc0ffc0ffc0ffc0
  | 26 => 0xffa0ffa0ff80ff00
  | 27 => 0xffa0eca0ffa0eca0
  | 28 => 0xeeeceeecaaa0aaa0
  | 29 => 0xecececececa0a0a0
  | 30 => 0xc8c8c8c8c8c8c8c8
  | 31 => 0xfaf8faf8eac8eac8
  | 32 => 0xffccffccffcc0000
  | 33 => 0xfac8eac8fac8eac8
  | 34 => 0xfac8fac8eac8eac8
  | 35 => 0xffffffffffcc0000
  | 36 => 0xeaeaeaeaeaeac8c8
  | 37 => 0xfffaaaaafffa0000
  | 38 => 0xffaaffaaffaa0000
  | 39 => 0xeeeeaaaacccc0000
  | 40 => 0xeeecaaa8eeecaaa8
  | 41 => 0xfca8eca8fca8eca8
  | 42 => 0xfaf0faf0c8c0c8c0
  | 43 => 0xffeeaaaaffcc0000
  | 44 => 0xffaaaaaaff888888
  | 45 => 0xfaf8faf8aa88aa88
  | 46 => 0xeecceecceecc0000
  | 47 => 0xffffffffaa00aa00
  | 48 => 0xffaaffaaff00ff00
  | 49 => 0xffccaa88ffcc0000
  | 50 => 0xaa80aa80aa80aa80
  | 51 => 0xfffafffaccc80000
  | 52 => 0xf0f0a0a0f0f0a0a0
  | 53 => 0xfaf0faf0eac0eac0
  | 54 => 0xcccccccccccc0000
  | 55 => 0xfffeaaaafffc0000
  | 56 => 0xfcf8fcf8ccc8ccc8
  | 57 => 0xfffa0000fffa0000
  | 58 => 0xfca8fca8cc88cc88
  | 59 => 0xfffa0000ffea0000
  | 60 => 0xffccaa88ffccaa88
  | 61 => 0xfffafafaffc8c8c8
  | 62 => 0xffffccc0ffffccc0
  | 63 => 0xeeeceeeceeeceeec
  | _ => 0
noncomputable def swAt_6 : Nat → Nat
  | 0 => 0xffffaaa0ffffaaa0
  | 1 => 0xffa0aaa0ffa0aaa0
  | 2 => 0xff00ff00ff000000
  | 3 => 0xfaaafaaac888c888
  | 4 => 0xfff00000fff00000
  | 5 => 0xfff0aaa0fff0aaa0
  | 6 => 0xfafafafaeaea0000
  | 7 => 0xf0c0c0c0f0c0c0c0
  | 8 => 0xfff0faf0fff0faf0
  | 9 => 0xfff00000ffc00000
  | 10 => 0xfcfca8a8cccc8888
  | 11 => 0xfaaafaaafaaac888
  | 12 => 0xfafafafaeaeaeaea
  | 13 => 0xaaa0aaa0aa80aa80
  | 14 => 0xf0c0e0c0f0c0e0c0
  | 15 => 0xffcceeccffcceecc
  | 16 => 0xfac8fac8fac8aa88
  | 17 => 0xeae0eae0c8c0c8c0
  | 18 => 0xfff0f0f0fff0f0f0
  | 19 => 0xffc00000ffc00000
  | 20 => 0xffffaa80ffffaa80
  | 21 => 0xffc0ccc0ffc0ccc0
  | 22 => 0xfcfcf8f8cccc0000
  | 23 => 0xffeaaaaaffeaaaaa
  | 24 => 0xf0f0f0f0c0c00000
  | 25 => 0xffaaaaaaffaa0000
  | 26 => 0xfafafafafafaf0f0
  | 27 => 0xff00aa00ff000000
  | 28 => 0xfff0faf0fff0f0f0
  | 29 => 0xeac0eac0eac00000
  | 30 => 0xffc0c0c0ffc0c0c0
  | 31 => 0xffa8a8a8ffa8a8a8
  | 32 => 0xfefcfefcaa00aa00
  | 33 => 0xfca8a8a8fca8a8a8
  | 34 => 0xeaeaeaeaeac0c0c0
  | 35 => 0xfffff0f0ffff0000
  | 36 => 0xeaeaeac0eaeaeac0
  | 37 => 0xfc00fc00cc00cc00
  | 38 => 0xffaaaaaa00000000
  | 39 => 0xfe00aa00fe00aa00
  | 40 => 0xfcf8fcf8eca8eca8
  | 41 => 0xfffafcf8ffaacc88
  | 42 => 0xfafaeaeafafaeaea
  | 43 => 0xfca8fca8fca8a8a8
  | 44 => 0xfa00fa00aa00aa00
  | 45 => 0xfffaaaaafffaaaaa
  | 46 => 0xffffffffccc0ccc0
  | 47 => 0xeee0eee0eee0aaa0
  | 48 => 0xfafafafafafaaaaa
  | 49 => 0xfcfc0000cccc0000
  | 50 => 0xaaa0aaa0aa00aa00
  | 51 => 0xfaf8f8f8aa888888
  | 52 => 0xfac8c8c8aa888888
  | 53 => 0xffff8888ffff0000
  | 54 => 0xf0f0f0f080800000
  | 55 => 0xf8f8f0f0f8f8f0f0
  | 56 => 0xffff8080ffff8080
  | 57 => 0xff88ff88ff00ff00
  | 58 => 0xf8f8f8f8f0f0f0f0
  | 59 => 0xffffffff80808080
  | 60 => 0xff008800ff008800
  | 61 => 0xf0f08080f0f08080
  | 62 => 0xe8e8e8e8e8e8e8e8
  | 63 => 0xf8f8f8f8a8a8a8a8
  | _ => 0
noncomputable def swAt_7 : Nat → Nat
  | 0 => 0xf0f0f0f0f0f08080
  | 1 => 0xf888f888f888f888
  | 2 => 0xffffffffeeeeeeee
  | 3 => 0xfcfcfcfcf0f0f0f0
  | 4 => 0xf8f8a8a8f8f8a8a8
  | 5 => 0xfafafafaf0f0f0f0
  | 6 => 0xfcfcf0f0fcfcf0f0
  | 7 => 0xf8f8c8c8f8f8c8c8
  | 8 => 0xffffaaaaaaaaaaaa
  | 9 => 0xffffcccccccccccc
  | 10 => 0xf8f8f8f8f8f80000
  | 11 => 0xf0f0f0f0f0f0a0a0
  | 12 => 0xf0f0f0f0f0f0c0c0
  | 13 => 0xf0f0f0f0f0c0f0c0
  | 14 => 0xe0c0e0c0e0c0e0c0
  | 15 => 0xf8888888f8888888
  | 16 => 0xffffffff88808880
  | 17 => 0x8880888088808880
  | 18 => 0xf8f8f8f8f8f88888
  | 19 => 0xa8a88888a8a88888
  | 20 => 0xfff0fff0ff00ff00
  | 21 => 0xfff8fff8ff88ff88
  | 22 => 0xeea0eea0eea0eea0
  | 23 => 0xece0ece0ece0ece0
  | 24 => 0xeaeae0e0eaeae0e0
  | 25 => 0xffffffffaa000000
  | 26 => 0xffffffffcc000000
  | 27 => 0xff00ee00ff00ee00
  | 28 => 0xff00ff00ee00ee00
  | 29 => 0xeeeeeeeeee00ee00
  | 30 => 0xffffaa88ffffaa88
  | 31 => 0xfa00fa00fa00fa00
  | 32 => 0xfafa0000fafa0000
  | 33 => 0xfff0fff0ffc0ffc0
  | 34 => 0xffffffffc0c00000
  | 35 => 0xecece0e0ecece0e0
  | 36 => 0xffe0ffe0ffe0ffe0
  | 37 => 0xffffeeee00000000
  | 38 => 0xeeee0000eeee0000
  | 39 => 0xfc00fc00fc00fc00
  | 40 => 0xfcfc0000fcfc0000
  | 41 => 0xfefef0f0fefef0f0
  | 42 => 0xffffffffee000000
  | 43 => 0xffee0000ffee0000
  | 44 => 0xeeeeee00eeeeee00
  | 45 => 0xfef0fef0ee00ee00
  | 46 => 0xaaaaaa00aaaaaa00
  | 47 => 0xfff0ffe0fff0ffe0
  | 48 => 0xfff0fff0ffe0ffe0
  | 49 => 0xffffeeeeffffeeee
  | 50 => 0xffff000000000000
  | 51 => 0xffffeee0ffffeee0
  | 52 => 0xfefefefeeeeeeeee
  | 53 => 0xeeeeeee0eeeeeee0
  | 54 => 0xeeeeececeeeeecec
  | 55 => 0xf0e0e0e0f0e0e0e0
  | 56 => 0xeee0e0e0eee0e0e0
  | 57 => 0xa8a0a8a0a8a0a8a0
  | 58 => 0xeeaaeeaaeeaaeeaa
  | 59 => 0xffffffffeeaaeeaa
  | 60 => 0xffffa0a0ffffa0a0
  | 61 => 0xeeeecccceeeecccc
  | 62 => 0xeca8eca8eca8eca8
  | 63 => 0xececa8a8ececa8a8
  | _ => 0
noncomputable def swAt_8 : Nat → Nat
  | 0 => 0xffffa8a8ffffa8a8
  | 1 => 0xffffffffa8a8a8a8
  | 2 => 0xec00ec00ec00ec00
  | 3 => 0xecec0000ecec0000
  | 4 => 0xffffffffffffaaaa
  | 5 => 0xececececa8a8a8a8
  | 6 => 0xffffffffecec0000
  | 7 => 0xececececec00ec00
  | 8 => 0xf0f0f0f0a0a00000
  | 9 => 0xf0f0f0f0c000c000
  | 10 => 0xffa0cc80ffa0cc80
  | 11 => 0xcccccccc88880000
  | 12 => 0xfafac8c8fafa0000
  | 13 => 0xfcf0ccc0fcf0ccc0
  | 14 => 0xfcf0fcf0fcf00000
  | 15 => 0xfafaa0a0fafaa0a0
  | 16 => 0xcccc8080cccc8080
  | 17 => 0xfafaf0f0aaaaa0a0
  | 18 => 0xfafac0c0fafac0c0
  | 19 => 0xfafaf0f0c8c8c0c0
  | 20 => 0xfafaf0f0fafa0000
  | 21 => 0xec00ec00cc00cc00
  | 22 => 0xe0c0c0c0e0c0c0c0
  | 23 => 0xffffc0c0ffff0000
  | 24 => 0xa0a0a0a000000000
  | 25 => 0xcc88cc88cc88cc88
  | 26 => 0xeaeac0c0aaaa0000
  | 27 => 0xeac0c0c0eac0c0c0
  | 28 => 0xfaf0f0f0aa000000
  | 29 => 0xcccccc00cccccc00
  | 30 => 0xffaaff00ffaaff00
  | 31 => 0xee88ee88ee88ee88
  | 32 => 0xfefeccccfefecccc
  | 33 => 0xcccccccc88008800
  | 34 => 0xffaacc88ffaacc88
  | 35 => 0xeecceeccaa88aa88
  | 36 => 0xcccccccccccc8888
  | 37 => 0xff00ff00ff00aa00
  | 38 => 0xffffeca0ffffeca0
  | 39 => 0xfafaf0f0eaeac0c0
  | 40 => 0xeecceeccaa00aa00
  | 41 => 0xffeaffc0ffeaffc0
  | 42 => 0xffffffffeaeac0c0
  | 43 => 0xa0a0a0a080800000
  | 44 => 0xa0a08080a0a08080
  | 45 => 0xfff0ccc0fff0ccc0
  | 46 => 0xfcf0fcf0eca0eca0
  | 47 => 0xff00ff00ff00cc00
  | 48 => 0xfcf0eca0fcf0eca0
  | 49 => 0xfcf0fcf0cc00cc00
  | 50 => 0xfefefcfceeeecccc
  | 51 => 0xfffafff0ffaaff00
  | 52 => 0xcc888888cc888888
  | 53 => 0xcccccccccc000000
  | 54 => 0xecececa0ecececa0
  | 55 => 0xeeaaeca0eeaaeca0
  | 56 => 0xecececececa0eca0
  | 57 => 0xfcf0fcf0fcf0cc00
  | 58 => 0xffffc0c0ffffc0c0
  | 59 => 0xeac8eac8eac8eac8
  | 60 => 0xffccff00ffccff00
  | 61 => 0xfafafafaaa00aa00
  | 62 => 0xfcfcf0f0ccccc0c0
  | 63 => 0xfffffafaffff0000
  | _ => 0
noncomputable def swAt_9 : Nat → Nat
  | 0 => 0xff00ff00cc00cc00
  | 1 => 0xeaeaeaeac8c8c8c8
  | 2 => 0xffffffffffffcccc
  | 3 => 0xfaf0aaa0faf0aaa0
  | 4 => 0xf0c0f0c0f0c0f0c0
  | 5 => 0xfffafffafffafffa
  | 6 => 0xfafaaaaafafa0000
  | 7 => 0xaaaaaaaa88888888
  | 8 => 0xeeccaa88eeccaa88
  | 9 => 0xffaa0000ffaa0000
  | 10 => 0xfcfcececfcfcecec
  | 11 => 0xf0a0f0a0f0a0f0a0
  | 12 => 0xfafafafaf8f8f8f8
  | 13 => 0xffffffffc8c80000
  | 14 => 0xaa00aa0088008800
  | 15 => 0xffaaffaaff88ff88
  | 16 => 0xffeeaaaaffeeaaaa
  | 17 => 0xffffffffc8c8c8c8
  | 18 => 0xffffc8c8ffffc8c8
  | 19 => 0xeecceecc00000000
  | 20 => 0xf0f0a080f0f0a080
  | 21 => 0xf0f0f0f0a080a080
  | 22 => 0xfaf8aa88faf8aa88
  | 23 => 0xff88aa88ff88aa88
  | 24 => 0xffffffffeecceecc
  | 25 => 0xfefefafafefefafa
  | 26 => 0xf0f0f0f0e0c0e0c0
  | 27 => 0xffaaffaacc88cc88
  | 28 => 0xfcfcfcfcfcfca8a8
  | 29 => 0xffccffccaa88aa88
  | 30 => 0xf0c0f0c0a080a080
  | 31 => 0xf0a0f0a0c080c080
  | 32 => 0xfffafffaffeaffea
  | 33 => 0xfafafafafafac8c8
  | 34 => 0xf0c0a080f0c0a080
  | 35 => 0xffffffffaaa0aaa0
  | 36 => 0xfaaafaaafaaafaaa
  | 37 => 0xffffaaa8ffffaaa8
  | 38 => 0xffffffffaaa8aaa8
  | 39 => 0xfff0fff0fff0aaa0
  | 40 => 0xffaaffaaeeaaeeaa
  | 41 => 0xfff0fff0fcf0fcf0
  | 42 => 0xfff0fff0ccc0ccc0
  | 43 => 0xfff0f0f0ffc0c0c0
  | 44 => 0xf0e0a0a0f0e0a0a0
  | 45 => 0xf0a0a0a0f0a0a0a0
  | 46 => 0xfac8fac8aa88aa88
  | 47 => 0xfafafafafa000000
  | 48 => 0xfac8aa88fac8aa88
  | 49 => 0xf0c0f0c0f0c00000
  | 50 => 0xe0e0a0a0e0e0a0a0
  | 51 => 0xffffffffea00ea00
  | 52 => 0xffffffffeaea0000
  | 53 => 0xeaeaeaeaea00ea00
  | 54 => 0xf0f0f0f0a000a000
  | 55 => 0xfaf0faf0aaa0aaa0
  | 56 => 0xa8a8a0a0a8a8a0a0
  | 57 => 0xcccc8888cccc0000
  | 58 => 0xfaf0c8c0faf0c8c0
  | 59 => 0xfaf0faf0faf00000
  | 60 => 0xfcfca8a8fcfc0000
  | 61 => 0xfafafafaf8f8f0f0
  | 62 => 0xfcfcf8f8fcfcf0f0
  | 63 => 0xfcfcfcfcfcfcf0f0
  | _ => 0
noncomputable def swAt_10 : Nat → Nat
  | 0 => 0xfff0aaa0fff00000
  | 1 => 0xfafafafaeaeaaaaa
  | 2 => 0xfff0fff0ffc0ff00
  | 3 => 0xfcfcf0f0a8a8a0a0
  | 4 => 0xfcfcc0c0fcfcc0c0
  | 5 => 0xfcfcf0f0fcfc0000
  | 6 => 0xffaaaaaaff000000
  | 7 => 0xffffeac0ffffeac0
  | 8 => 0xfcfcf0f0ececa0a0
  | 9 => 0xfcfcfcfc00000000
  | 10 => 0xfaf0eac0faf0eac0
  | 11 => 0xeaeaeaeaeac0eac0
  | 12 => 0xfffffaf0ffffaa00
  | 13 => 0xccccc0c0cccc0000
  | 14 => 0xeecceecceac0eac0
  | 15 => 0xccccccccc0c0c0c0
  | 16 => 0xfffffffff0f0f0f0
  | 17 => 0xfaf0faf0faf0aa00
  | 18 => 0xfefeaaaafefeaaaa
  | 19 => 0xfefefefeaaaaaaaa
  | 20 => 0xff00a800ff00a800
  | 21 => 0xcccccccc88888888
  | 22 => 0xfafaf8f8aaaa8888
  | 23 => 0xfcf8cc88fcf8cc88
  | 24 => 0xfcfcfcfcecececec
  | 25 => 0xf0a0c080f0a0c080
  | 26 => 0xf0e0f0e0c0c0c0c0
  | 27 => 0xfff0fff0faf0faf0
  | 28 => 0xfff0fcf0fff0fcf0
  | 29 => 0xfff0f0f0ffa0a0a0
  | 30 => 0xfafac8c8aaaa8888
  | 31 => 0xfcfcfcfcfc000000
  | 32 => 0xfca8cc88fca8cc88
  | 33 => 0xfaaac888faaac888
  | 34 => 0xa8a8a8a8a8a80000
  | 35 => 0xf0a0f0a0f0a00000
  | 36 => 0xfcfcfcfcfcfccccc
  | 37 => 0xfaaafaaafaaa0000
  | 38 => 0xfff0fff000000000
  | 39 => 0xfffcccccfffccccc
  | 40 => 0xa8a8a8a8a8a8a0a0
  | 41 => 0xfff0f0f0fff00000
  | 42 => 0xfff00000ff000000
  | 43 => 0xfff0fff0ff000000
  | 44 => 0xffccffccffcccccc
  | 45 => 0xfff0fff0fff0f0f0
  | 46 => 0xfafaaaaafa00aa00
  | 47 => 0xffaaffaaaaaaaaaa
  | 48 => 0xfcfcccccfc00cc00
  | 49 => 0xfafaaaaafaf0aa00
  | 50 => 0xfcfcccccfcf0cc00
  | 51 => 0xeeeeeeeeeeaaeeaa
  | 52 => 0xaaa0a0a0aaa0a0a0
  | 53 => 0xfaeaeaeafaeaeaea
  | 54 => 0xfefecccceeeecccc
  | 55 => 0xf0f0f0f0f0000000
  | 56 => 0xfafafaf0aaaaaa00
  | 57 => 0xf080f080f080f080
  | 58 => 0xfff8fff8fff8fff8
  | 59 => 0xfffff8f8fffff8f8
  | 60 => 0xffffff88ffffff88
  | 61 => 0xfffffafafffffafa
  | 62 => 0xffffffaaffffffaa
  | 63 => 0xfffffcfcfffffcfc
  | _ => 0
noncomputable def swAt_11 : Nat → Nat
  | 0 => 0xf0000000f0000000
  | 1 => 0xfffff000fffff000
  | 2 => 0xfffffff0fffffff0
  | 3 => 0xfff0ff00fff0ff00
  | 4 => 0x8888808088888080
  | 5 => 0xf0f0f0f0f000f000
  | 6 => 0xf0f0f000f0f0f000
  | 7 => 0xa000a000a000a000
  | 8 => 0xa0a00000a0a00000
  | 9 => 0xaa00aa0000000000
  | 10 => 0xe000e000e000e000
  | 11 => 0xe0e00000e0e00000
  | 12 => 0xe0e0e0e000000000
  | 13 => 0xfefefefef0f0f0f0
  | 14 => 0xffeeffeeffeeffee
  | 15 => 0xfefeeeeefefeeeee
  | 16 => 0xffffececffffecec
  | 17 => 0xe0a0e0a0e0a0e0a0
  | 18 => 0xe0e0c0c0e0e0c0c0
  | 19 => 0xeaaaeaaaeaaaeaaa
  | 20 => 0xcc80cc80cc80cc80
  | 21 => 0xffa00000ffa00000
  | 22 => 0xececccccececcccc
  | 23 => 0xff00a000ff00a000
  | 24 => 0xffffcc00ffffcc00
  | 25 => 0xffffffffa0a0a0a0
  | 26 => 0xffffaa00ffffaa00
  | 27 => 0xff00ff00aa00aa00
  | 28 => 0xffff0000aaaa0000
  | 29 => 0xffff0000cccc0000
  | 30 => 0xcccccccccc00cc00
  | 31 => 0xffff0000ff000000
  | 32 => 0xffffaaaa00000000
  | 33 => 0xffccffcc00000000
  | 34 => 0xfffffffffafa0000
  | 35 => 0xaaaaaaaaaa88aa88
  | 36 => 0xaaaaaa88aaaaaa88
  | 37 => 0xffffff00ffff0000
  | 38 => 0xc8c0c8c0c8c0c8c0
  | 39 => 0xfaf0faf000000000
  | 40 => 0xffffffffc0c0c0c0
  | 41 => 0xeaeaaaaaeaeaaaaa
  | 42 => 0xeecceecccccccccc
  | 43 => 0xffaaffaa00000000
  | 44 => 0xffffcccc00000000
  | 45 => 0xfffff0f000000000
  | 46 => 0xfafaf8f8fafaf8f8
  | 47 => 0xfcfcfcfcf8f8f8f8
  | 48 => 0xfffffffffcfc0000
  | 49 => 0xaaaaa8a8aaaaa8a8
  | 50 => 0xfffffcfcffff0000
  | 51 => 0xa888a888a888a888
  | 52 => 0xfaaaaaaafaaaaaaa
  | 53 => 0xfaaafaaaaaaaaaaa
  | 54 => 0xaaaaaaa0aaaaaaa0
  | 55 => 0xaaaaaaaaaaa0aaa0
  | 56 => 0xaa88aa8888888888
  | 57 => 0xeeeeeaeaeeeeeaea
  | 58 => 0xeeeeeeeeeecceecc
  | 59 => 0xff00f000ff000000
  | 60 => 0xeeeeeeaaeeeeeeaa
  | _ => 0
noncomputable def swAt (i : Nat) : Nat :=
  match i / 64 with
  | 0 => swAt_0 (i % 64)
  | 1 => swAt_1 (i % 64)
  | 2 => swAt_2 (i % 64)
  | 3 => swAt_3 (i % 64)
  | 4 => swAt_4 (i % 64)
  | 5 => swAt_5 (i % 64)
  | 6 => swAt_6 (i % 64)
  | 7 => swAt_7 (i % 64)
  | 8 => swAt_8 (i % 64)
  | 9 => swAt_9 (i % 64)
  | 10 => swAt_10 (i % 64)
  | 11 => swAt_11 (i % 64)
  | _ => 0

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
noncomputable def s10_stB3_0 : List (Nat × Nat) := [(50339841,0)]
noncomputable def s10_st3 (i : Nat) : List Nat := getW swAt (s10_stB3_0.getD i (0,0))
noncomputable def s10_hB3_0 : List (List Nat) := [[]]
noncomputable def s10_h3 (i : Nat) : List Nat := s10_hB3_0.getD i []
noncomputable def s10_chk3 (j : Nat) : Bool := stOKF true s10_T s10_t 2 0 s10_st2 (s10_st3 j) (s10_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s10_C3 : sp s10_chk3 1 0 := span_ok (by decide +kernel)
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
noncomputable def s9_stB4_0 : List (Nat × Nat) := [(0x4003002001,0)]
noncomputable def s9_st4 (i : Nat) : List Nat := getW swAt (s9_stB4_0.getD i (0,0))
noncomputable def s9_hB4_0 : List (List Nat) := [[1]]
noncomputable def s9_h4 (i : Nat) : List Nat := s9_hB4_0.getD i []
noncomputable def s9_chk4 (j : Nat) : Bool := stOKF true s9_T s9_t 3 0 s9_st3 (s9_st4 j) (s9_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s9_C4 : sp s9_chk4 1 0 := span_ok (by decide +kernel)
theorem s9_I4 : LevelNF true s9_T 4 1 s9_st4 := levelStepF s9_B s9_W s9_I3 s9_C4
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchF s9_B s9_I4 (by omega) (by decide +kernel)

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
noncomputable def s12_stB4_0 : List (Nat × Nat) := [(0x4003002001,0)]
noncomputable def s12_st4 (i : Nat) : List Nat := getW swAt (s12_stB4_0.getD i (0,0))
noncomputable def s12_hB4_0 : List (List Nat) := [[1]]
noncomputable def s12_h4 (i : Nat) : List Nat := s12_hB4_0.getD i []
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C4 : sp s12_chk4 1 0 := span_ok (by decide +kernel)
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
noncomputable def s1_stB6_0 : List (Nat × Nat) := [(0x5004003002001,0)]
noncomputable def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stB6_0.getD i (0,0))
noncomputable def s1_hB6_0 : List (List Nat) := [[0x4003002001]]
noncomputable def s1_h6 (i : Nat) : List Nat := s1_hB6_0.getD i []
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 0 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C6 : sp s1_chk6 1 0 := span_ok (by decide +kernel)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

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
noncomputable def s21_stB3_0 : List (Nat × Nat) := [(0x4003002006,0),(0x4009008007,0)]
noncomputable def s21_st3 (i : Nat) : List Nat := getW swAt (s21_stB3_0.getD i (0,0))
noncomputable def s21_hB3_0 : List (List Nat) := [[],[8193]]
noncomputable def s21_h3 (i : Nat) : List Nat := s21_hB3_0.getD i []
noncomputable def s21_chk3 (j : Nat) : Bool := stOKF true s21_T s21_t 2 0 s21_st2 (s21_st3 j) (s21_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C3 : sp s21_chk3 2 0 := span_ok (by decide +kernel)
theorem s21_I3 : LevelNF true s21_T 3 2 s21_st3 := levelStepF s21_B s21_W s21_I2 s21_C3
noncomputable def s21_stB4_0 : List (Nat × Nat) := [(0x400300200100a,0),(0x400300200100b,0),(0x4003002008007,0)]
noncomputable def s21_st4 (i : Nat) : List Nat := getW swAt (s21_stB4_0.getD i (0,0))
noncomputable def s21_hB4_0 : List (List Nat) := [[3,320451],[],[16385,320775]]
noncomputable def s21_h4 (i : Nat) : List Nat := s21_hB4_0.getD i []
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 2 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C4 : sp s21_chk4 3 0 := span_ok (by decide +kernel)
theorem s21_I4 : LevelNF true s21_T 4 3 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
noncomputable def s21_stB5_0 : List (Nat × Nat) := [(0x4003002001007,0)]
noncomputable def s21_st5 (i : Nat) : List Nat := getW swAt (s21_stB5_0.getD i (0,0))
noncomputable def s21_hB5_0 : List (List Nat) := [[0x3004002001,0x139d08004e242,0x139e0c004e283,0x13a018004e7c5,0x13a420004e8c7]]
noncomputable def s21_h5 (i : Nat) : List Nat := s21_hB5_0.getD i []
noncomputable def s21_chk5 (j : Nat) : Bool := stOKF true s21_T s21_t 4 3 s21_st4 (s21_st5 j) (s21_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C5 : sp s21_chk5 1 0 := span_ok (by decide +kernel)
theorem s21_I5 : LevelNF true s21_T 5 1 s21_st5 := levelStepF s21_B s21_W s21_I4 s21_C5
noncomputable def s21_stB6_0 : List (Nat × Nat) := [(0x4003002001,0)]
noncomputable def s21_st6 (i : Nat) : List Nat := getW swAt (s21_stB6_0.getD i (0,0))
noncomputable def s21_hB6_0 : List (List Nat) := [[0x3004002001,0x138b04004e240,0x13900c004e302,0x139214004e444]]
noncomputable def s21_h6 (i : Nat) : List Nat := s21_hB6_0.getD i []
noncomputable def s21_chk6 (j : Nat) : Bool := stOKF true s21_T s21_t 5 1 s21_st5 (s21_st6 j) (s21_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C6 : sp s21_chk6 1 0 := span_ok (by decide +kernel)
theorem s21_I6 : LevelNF true s21_T 6 1 s21_st6 := levelStepF s21_B s21_W s21_I5 s21_C6
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchF s21_B s21_I6 (by omega) (by decide +kernel)

def s19_T : Nat := 0xe8a8e880e8a8e880
def s19_R : List Nat := [0, 1, 2, 3, 4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s19_B s21_B s21_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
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
def s19_t : FTabs := ⟨1, s19_cutAt, [7,11,13,14,19,21,30], 0, s19_kwAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st6 (_ : Nat) : List Nat := []
theorem s19_I6 : LevelNF true s19_T 6 0 s19_st6 := by intro j hj; omega
noncomputable def s19_stB7_0 : List (Nat × Nat) := [(0x5004003002001,0)]
noncomputable def s19_st7 (i : Nat) : List Nat := getW swAt (s19_stB7_0.getD i (0,0))
noncomputable def s19_hB7_0 : List (List Nat) := [[1]]
noncomputable def s19_h7 (i : Nat) : List Nat := s19_hB7_0.getD i []
noncomputable def s19_chk7 (j : Nat) : Bool := stOKF true s19_T s19_t 6 0 s19_st6 (s19_st7 j) (s19_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C7 : sp s19_chk7 1 0 := span_ok (by decide +kernel)
theorem s19_I7 : LevelNF true s19_T 7 1 s19_st7 := levelStepF s19_B s19_W s19_I6 s19_C7
theorem s19_L : LowN true s19_R s19_T 8 := lowSearchF s19_B s19_I7 (by omega) (by decide +kernel)

def s16_T : Nat := 0xeae8eae8eae8eae8
def s16_R : List Nat := [0, 1, 2, 3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_S0 : SliceN true s16_R s16_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s16_B s10_B s10_L (by decide +kernel)
def s16_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s16_Y : ∀ i < 1, SliceN true s16_R s16_T (s16_zAt i) := by
  intro i hi; interval_cases i
  · exact s16_S0
def s16_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s16_cutAt (i : Nat) : CutV := mkCutF true s16_zAt (s16_cAt i)
def s16_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s16_permAt (_ : Nat) : List Nat := []
def s16_t : FTabs := ⟨1, s16_cutAt, [3,5,6,9,14], 0, s16_kwAt, 0, s16_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_W : FTabsP true s16_R s16_T s16_t :=
  ⟨cutsGoodF s16_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s16_T (s16_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s16_T (s16_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s16_st3 (_ : Nat) : List Nat := []
theorem s16_I3 : LevelNF true s16_T 3 0 s16_st3 := by intro j hj; omega
noncomputable def s16_stB4_0 : List (Nat × Nat) := [(0x4003002001,0)]
noncomputable def s16_st4 (i : Nat) : List Nat := getW swAt (s16_stB4_0.getD i (0,0))
noncomputable def s16_hB4_0 : List (List Nat) := [[1]]
noncomputable def s16_h4 (i : Nat) : List Nat := s16_hB4_0.getD i []
noncomputable def s16_chk4 (j : Nat) : Bool := stOKF true s16_T s16_t 3 0 s16_st3 (s16_st4 j) (s16_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C4 : sp s16_chk4 1 0 := span_ok (by decide +kernel)
theorem s16_I4 : LevelNF true s16_T 4 1 s16_st4 := levelStepF s16_B s16_W s16_I3 s16_C4
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchF s16_B s16_I4 (by omega) (by decide +kernel)

def s17_T : Nat := 0xeee8eee8eee8eee8
def s17_R : List Nat := [0, 1, 2, 3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s17_B s10_B s10_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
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
def s17_t : FTabs := ⟨1, s17_cutAt, [3,5,6,9,10], 0, s17_kwAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st3 (_ : Nat) : List Nat := []
theorem s17_I3 : LevelNF true s17_T 3 0 s17_st3 := by intro j hj; omega
noncomputable def s17_stB4_0 : List (Nat × Nat) := [(0x4003002001,0)]
noncomputable def s17_st4 (i : Nat) : List Nat := getW swAt (s17_stB4_0.getD i (0,0))
noncomputable def s17_hB4_0 : List (List Nat) := [[1]]
noncomputable def s17_h4 (i : Nat) : List Nat := s17_hB4_0.getD i []
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 0 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C4 : sp s17_chk4 1 0 := span_ok (by decide +kernel)
theorem s17_I4 : LevelNF true s17_T 4 1 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchF s17_B s17_I4 (by omega) (by decide +kernel)

def s13_T : Nat := 0xfeeefae8feeefae8
def s13_R : List Nat := [0, 1, 2, 3, 4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s13_B s16_B s16_L (by decide +kernel)
theorem s13_S1 : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 4, 3]) := mkSlice (w:=0) s13_B s16_B s16_L (by decide +kernel)
theorem s13_S2 : SliceN true s13_R s13_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s13_B s17_B s17_L (by decide +kernel)
theorem s13_S3 : SliceN true s13_R s13_T (0xffff0000ffff,5,[0, 2, 1, 3]) := mkSlice (w:=0) s13_B s17_B s17_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,5,[0,2,3,4])
  | 1 => (0xf0f0f0f0f0f0f0f,5,[0,1,4,3])
  | 2 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 3 => (0xffff0000ffff,5,[0,2,1,3])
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
def s13_permAt (_ : Nat) : List Nat := []
def s13_t : FTabs := ⟨4, s13_cutAt, [3,5,6,9,12,17,18,26,28], 0, s13_kwAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st5 (_ : Nat) : List Nat := []
theorem s13_I5 : LevelNF true s13_T 5 0 s13_st5 := by intro j hj; omega
noncomputable def s13_stB6_0 : List (Nat × Nat) := [(0x5004003002001,0)]
noncomputable def s13_st6 (i : Nat) : List Nat := getW swAt (s13_stB6_0.getD i (0,0))
noncomputable def s13_hB6_0 : List (List Nat) := [[0x4003002001]]
noncomputable def s13_h6 (i : Nat) : List Nat := s13_hB6_0.getD i []
noncomputable def s13_chk6 (j : Nat) : Bool := stOKF true s13_T s13_t 5 0 s13_st5 (s13_st6 j) (s13_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C6 : sp s13_chk6 1 0 := span_ok (by decide +kernel)
theorem s13_I6 : LevelNF true s13_T 6 1 s13_st6 := levelStepF s13_B s13_W s13_I5 s13_C6
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchF s13_B s13_I6 (by omega) (by decide +kernel)

def s24_T : Nat := 0xfee8fee8fee8fee8
def s24_R : List Nat := [0, 1, 2, 3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s24_B s10_B s10_L (by decide +kernel)
theorem s24_S1 : SliceN true s24_R s24_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s24_B s10_B s10_L (by decide +kernel)
theorem s24_S2 : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s24_B s10_B s10_L (by decide +kernel)
theorem s24_S3 : SliceN true s24_R s24_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s24_B s10_B s10_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 4, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
  · exact s24_S1
  · exact s24_S2
  · exact s24_S3
def s24_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | _ => (0,[])
def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s24_permAt : Nat → List Nat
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
def s24_t : FTabs := ⟨4, s24_cutAt, [3,5,6,7,9,10,12], 0, s24_kwAt, 12, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 12 0 = true) i (Nat.zero_le i) hi⟩
def s24_st2 (_ : Nat) : List Nat := []
theorem s24_I2 : LevelNF true s24_T 2 0 s24_st2 := by intro j hj; omega
noncomputable def s24_stB3_0 : List (Nat × Nat) := [(0xe00d00c001,0),(0x300200100f,0)]
noncomputable def s24_st3 (i : Nat) : List Nat := getW swAt (s24_stB3_0.getD i (0,0))
noncomputable def s24_hB3_0 : List (List Nat) := [[12290],[]]
noncomputable def s24_h3 (i : Nat) : List Nat := s24_hB3_0.getD i []
noncomputable def s24_chk3 (j : Nat) : Bool := stOKF true s24_T s24_t 2 0 s24_st2 (s24_st3 j) (s24_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C3 : sp s24_chk3 2 0 := span_ok (by decide +kernel)
theorem s24_I3 : LevelNF true s24_T 3 2 s24_st3 := levelStepF s24_B s24_W s24_I2 s24_C3
noncomputable def s24_stB4_0 : List (Nat × Nat) := [(0xd010003002001,0),(0x4011003002001,0),(0x4003002001012,0)]
noncomputable def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stB4_0.getD i (0,0))
noncomputable def s24_hB4_0 : List (List Nat) := [[8193,320448],[4,320841],[]]
noncomputable def s24_h4 (i : Nat) : List Nat := s24_hB4_0.getD i []
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 2 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C4 : sp s24_chk4 3 0 := span_ok (by decide +kernel)
theorem s24_I4 : LevelNF true s24_T 4 3 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
noncomputable def s24_stB5_0 : List (Nat × Nat) := [(0x4003013002001,0)]
noncomputable def s24_st5 (i : Nat) : List Nat := getW swAt (s24_stB5_0.getD i (0,0))
noncomputable def s24_hB5_0 : List (List Nat) := [[0x4003002001,0x13940c004e4c2,0x138e18004e345,0x13a21c004e547,0x13a120004e588]]
noncomputable def s24_h5 (i : Nat) : List Nat := s24_hB5_0.getD i []
noncomputable def s24_chk5 (j : Nat) : Bool := stOKF true s24_T s24_t 4 3 s24_st4 (s24_st5 j) (s24_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C5 : sp s24_chk5 1 0 := span_ok (by decide +kernel)
theorem s24_I5 : LevelNF true s24_T 5 1 s24_st5 := levelStepF s24_B s24_W s24_I4 s24_C5
noncomputable def s24_stB6_0 : List (Nat × Nat) := [(0x4003002001,0)]
noncomputable def s24_st6 (i : Nat) : List Nat := getW swAt (s24_stB6_0.getD i (0,0))
noncomputable def s24_hB6_0 : List (List Nat) := [[0x4003002001,0x138b04004e240,0x13900c004e302,0x139214004e444]]
noncomputable def s24_h6 (i : Nat) : List Nat := s24_hB6_0.getD i []
noncomputable def s24_chk6 (j : Nat) : Bool := stOKF true s24_T s24_t 5 1 s24_st5 (s24_st6 j) (s24_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C6 : sp s24_chk6 1 0 := span_ok (by decide +kernel)
theorem s24_I6 : LevelNF true s24_T 6 1 s24_st6 := levelStepF s24_B s24_W s24_I5 s24_C6
theorem s24_L : LowN true s24_R s24_T 7 := lowSearchF s24_B s24_I6 (by omega) (by decide +kernel)

def s22_T : Nat := 0xfee8eae8fee8eae8
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (0xffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s22_B s24_B s24_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 1, SliceN true s22_R s22_T (s22_zAt i) := by
  intro i hi; interval_cases i
  · exact s22_S0
def s22_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s22_permAt (_ : Nat) : List Nat := []
def s22_t : FTabs := ⟨1, s22_cutAt, [3,5,6,9,14,19,21,25,26,28], 0, s22_kwAt, 0, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s22_st6 (_ : Nat) : List Nat := []
theorem s22_I6 : LevelNF true s22_T 6 0 s22_st6 := by intro j hj; omega
noncomputable def s22_stB7_0 : List (Nat × Nat) := [(0x5004003002001,0)]
noncomputable def s22_st7 (i : Nat) : List Nat := getW swAt (s22_stB7_0.getD i (0,0))
noncomputable def s22_hB7_0 : List (List Nat) := [[1]]
noncomputable def s22_h7 (i : Nat) : List Nat := s22_hB7_0.getD i []
noncomputable def s22_chk7 (j : Nat) : Bool := stOKF true s22_T s22_t 6 0 s22_st6 (s22_st7 j) (s22_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C7 : sp s22_chk7 1 0 := span_ok (by decide +kernel)
theorem s22_I7 : LevelNF true s22_T 7 1 s22_st7 := levelStepF s22_B s22_W s22_I6 s22_C7
theorem s22_L : LowN true s22_R s22_T 8 := lowSearchF s22_B s22_I7 (by omega) (by decide +kernel)

def s23_T : Nat := 0xfeeafeeafeeafeea
def s23_R : List Nat := [0, 1, 2, 3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s23_B s10_B s10_L (by decide +kernel)
def s23_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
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
def s23_t : FTabs := ⟨1, s23_cutAt, [1,3,5,6,9,10,12], 0, s23_kwAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st3 (_ : Nat) : List Nat := []
theorem s23_I3 : LevelNF true s23_T 3 0 s23_st3 := by intro j hj; omega
noncomputable def s23_stB4_0 : List (Nat × Nat) := [(0x4003002001,0)]
noncomputable def s23_st4 (i : Nat) : List Nat := getW swAt (s23_stB4_0.getD i (0,0))
noncomputable def s23_hB4_0 : List (List Nat) := [[1]]
noncomputable def s23_h4 (i : Nat) : List Nat := s23_hB4_0.getD i []
noncomputable def s23_chk4 (j : Nat) : Bool := stOKF true s23_T s23_t 3 0 s23_st3 (s23_st4 j) (s23_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C4 : sp s23_chk4 1 0 := span_ok (by decide +kernel)
theorem s23_I4 : LevelNF true s23_T 4 1 s23_st4 := levelStepF s23_B s23_W s23_I3 s23_C4
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchF s23_B s23_I4 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfee8eae8eec88880
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0x3333333333333333,7,[0, 3, 5, 2, 4]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0xc0c0c0c0c0c0c0c,5,[0, 3, 4, 5]) := mkSlice (w:=2) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0x5050505050505050,5,[1, 4, 5, 3]) := mkSlice (w:=4) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xcc00cc00cc00cc,5,[0, 2, 4, 5]) := mkSlice (w:=2) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0x5500550055005500,5,[1, 4, 2, 5]) := mkSlice (w:=8) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xcccc0000cccc,5,[0, 2, 5, 3]) := mkSlice (w:=2) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0x5555000055550000,5,[1, 2, 3, 5]) := mkSlice (w:=16) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,7,[1, 3, 5, 2, 4]) := mkSlice (w:=1) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,8,[1, 0, 5, 4, 3]) := mkSlice (w:=4) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,8,[0, 1, 4, 5, 2]) := mkSlice (w:=8) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0xff00ff00ff00ff,8,[1, 0, 2, 5, 4]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0xffff0000ffff0000,8,[1, 0, 3, 2, 5]) := mkSlice (w:=16) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0xffff0000ffff,8,[0, 1, 5, 2, 3]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xffffffff,8,[1, 0, 4, 3, 2]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xf000f000f000f000,7,[0, 1, 4, 5]) := mkSlice (w:=12) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0xf000f000f000f0,5,[1, 0, 5, 4]) := mkSlice (w:=4) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xf0f00000f0f00000,5,[1, 0, 3, 5]) := mkSlice (w:=20) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0x3030000030300000,4,[0, 3, 5]) := mkSlice (w:=20) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0xf0f0f0f0,5,[1, 0, 4, 3]) := mkSlice (w:=4) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (0xf0f0f0f,7,[0, 1, 3, 4]) := mkSlice (w:=0) s0_B s21_B s21_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0xaaaaaaaa,5,[1, 3, 4, 2]) := mkSlice (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (0xcccccccccccccccc,7,[0, 2, 4, 3, 5]) := mkSlice (w:=2) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0xaa00aa00aa00aa,5,[1, 2, 5, 4]) := mkSlice (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S30 : SliceN true s0_R s0_T (0xaaaa0000aaaa,5,[1, 5, 2, 3]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S31 : SliceN true s0_R s0_T (0xf000f000f000f00,5,[0, 1, 4, 5]) := mkSlice (w:=8) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S32 : SliceN true s0_R s0_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S33 : SliceN true s0_R s0_T (0x3300330033003300,5,[0, 4, 5, 2]) := mkSlice (w:=8) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S34 : SliceN true s0_R s0_T (0xff000000ff0000,5,[1, 0, 2, 5]) := mkSlice (w:=16) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S35 : SliceN true s0_R s0_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S36 : SliceN true s0_R s0_T (0xcccccccc,5,[0, 4, 2, 3]) := mkSlice (w:=2) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S37 : SliceN true s0_R s0_T (0xa0a00000a0a,4,[1, 3, 5]) := mkSlice (w:=1) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S38 : SliceN true s0_R s0_T (0xff00ff0000000000,5,[0, 1, 2, 4]) := mkSlice (w:=40) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S39 : SliceN true s0_R s0_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S40 : SliceN true s0_R s0_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S41 : SliceN true s0_R s0_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S42 : SliceN true s0_R s0_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S43 : SliceN true s0_R s0_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S44 : SliceN true s0_R s0_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S45 : SliceN true s0_R s0_T (0xcc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S46 : SliceN true s0_R s0_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s0_B s21_B s21_L (by decide +kernel)
theorem s0_S47 : SliceN true s0_R s0_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S48 : SliceN true s0_R s0_T (0xc0c0c0c,4,[0, 3, 4]) := mkSlice (w:=2) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S49 : SliceN true s0_R s0_T (0xf0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S50 : SliceN true s0_R s0_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S51 : SliceN true s0_R s0_T (0xff000000000000,4,[0, 1, 2]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S52 : SliceN true s0_R s0_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S53 : SliceN true s0_R s0_T (0xf000f000,4,[0, 1, 4]) := mkSlice (w:=12) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S54 : SliceN true s0_R s0_T (0xf0000000f000,4,[0, 1, 5]) := mkSlice (w:=12) s0_B s10_B s10_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,4,3,5])
  | 1 => (0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5])
  | 2 => (0x3333333333333333,7,[0,3,5,2,4])
  | 3 => (0xc0c0c0c0c0c0c0c,5,[0,3,4,5])
  | 4 => (0x5050505050505050,5,[1,4,5,3])
  | 5 => (0xcc00cc00cc00cc,5,[0,2,4,5])
  | 6 => (0x5500550055005500,5,[1,4,2,5])
  | 7 => (0xcccc0000cccc,5,[0,2,5,3])
  | 8 => (0x5555000055550000,5,[1,2,3,5])
  | 9 => (0xaaaaaaaaaaaaaaaa,7,[1,3,5,2,4])
  | 10 => (0xf0f0f0f0f0f0f0f0,8,[1,0,5,4,3])
  | 11 => (0xff00ff00ff00ff00,8,[0,1,4,5,2])
  | 12 => (0xff00ff00ff00ff,8,[1,0,2,5,4])
  | 13 => (0xffff0000ffff0000,8,[1,0,3,2,5])
  | 14 => (0xffff0000ffff,8,[0,1,5,2,3])
  | 15 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 16 => (0xffffffff,8,[1,0,4,3,2])
  | 17 => (0xf000f000f000f000,7,[0,1,4,5])
  | 18 => (0xf000f000f000f0,5,[1,0,5,4])
  | 19 => (0xf0f00000f0f00000,5,[1,0,3,5])
  | 20 => (0x3030000030300000,4,[0,3,5])
  | 21 => (0x5555555500000000,5,[1,2,3,4])
  | 22 => (0x5000500050005000,4,[1,4,5])
  | 23 => (0xf0f0f0f0,5,[1,0,4,3])
  | 24 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 25 => (0xf0f0f0f,7,[0,1,3,4])
  | 26 => (0xaaaaaaaa,5,[1,3,4,2])
  | 27 => (0xcccccccccccccccc,7,[0,2,4,3,5])
  | 28 => (0xa0a0a0a0a0a0a0a,5,[1,3,4,5])
  | 29 => (0xaa00aa00aa00aa,5,[1,2,5,4])
  | 30 => (0xaaaa0000aaaa,5,[1,5,2,3])
  | 31 => (0xf000f000f000f00,5,[0,1,4,5])
  | 32 => (0xffff000000000000,7,[0,1,2,3])
  | 33 => (0x3300330033003300,5,[0,4,5,2])
  | 34 => (0xff000000ff0000,5,[1,0,2,5])
  | 35 => (0xff00000000,4,[0,1,2])
  | 36 => (0xcccccccc,5,[0,4,2,3])
  | 37 => (0xa0a00000a0a,4,[1,3,5])
  | 38 => (0xff00ff0000000000,5,[0,1,2,4])
  | 39 => (0x5500550000000000,4,[1,2,4])
  | 40 => (0xf0000000f0,4,[0,1,5])
  | 41 => (0xaa000000aa,4,[1,2,5])
  | 42 => (0xf000f00,4,[0,1,4])
  | 43 => (0x3333333300000000,5,[0,2,3,4])
  | 44 => (0x5555000000000000,4,[1,2,3])
  | 45 => (0xcc00cc,4,[0,2,4])
  | 46 => (0xff000000ff,7,[0,1,2,5])
  | 47 => (0xa0a0a0a,4,[1,3,4])
  | 48 => (0xc0c0c0c,4,[0,3,4])
  | 49 => (0xf0f0000,4,[0,1,3])
  | 50 => (0xcc000000cc,4,[0,2,5])
  | 51 => (0xff000000000000,4,[0,1,2])
  | 52 => (0x3333000000000000,4,[0,2,3])
  | 53 => (0xf000f000,4,[0,1,4])
  | 54 => (0xf0000000f000,4,[0,1,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 55, SliceN true s0_R s0_T (s0_zAt i) := by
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
  · exact s0_S36
  · exact s0_S37
  · exact s0_S38
  · exact s0_S39
  · exact s0_S40
  · exact s0_S41
  · exact s0_S42
  · exact s0_S43
  · exact s0_S44
  · exact s0_S45
  · exact s0_S46
  · exact s0_S47
  · exact s0_S48
  · exact s0_S49
  · exact s0_S50
  · exact s0_S51
  · exact s0_S52
  · exact s0_S53
  · exact s0_S54
def s0_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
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
  | 13 => (13,[])
  | 14 => (14,[])
  | 15 => (15,[])
  | 16 => (16,[])
  | 17 => (17,[])
  | 18 => (18,[])
  | 19 => (19,[])
  | 20 => (20,[])
  | 21 => (21,[])
  | 22 => (1,[(0,0,1)])
  | 23 => (22,[])
  | 24 => (16,[(0,0,1)])
  | 25 => (23,[])
  | 26 => (24,[])
  | 27 => (25,[])
  | 28 => (26,[])
  | 29 => (27,[])
  | 30 => (10,[(1,0,1)])
  | 31 => (11,[(1,0,1)])
  | 32 => (13,[(1,0,1)])
  | 33 => (15,[(1,0,1)])
  | 34 => (12,[(0,0,1)])
  | 35 => (14,[(0,0,1)])
  | 36 => (28,[])
  | 37 => (29,[])
  | 38 => (30,[])
  | 39 => (15,[(1,0,2)])
  | 40 => (31,[])
  | 41 => (32,[])
  | 42 => (33,[])
  | 43 => (34,[])
  | 44 => (35,[])
  | 45 => (36,[])
  | 46 => (15,[(1,1,2)])
  | 47 => (37,[])
  | 48 => (38,[])
  | 49 => (39,[])
  | 50 => (40,[])
  | 51 => (41,[])
  | 52 => (42,[])
  | 53 => (43,[])
  | 54 => (44,[])
  | 55 => (45,[])
  | 56 => (46,[])
  | 57 => (12,[(0,1,2)])
  | 58 => (1,[(0,0,2)])
  | 59 => (47,[])
  | 60 => (48,[])
  | 61 => (49,[])
  | 62 => (50,[])
  | 63 => (13,[(1,1,2)])
  | _ => (0,[])
def s0_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (12,[(0,0,2)])
  | 1 => (1,[(0,1,2)])
  | 2 => (17,[(1,0,1)])
  | 3 => (11,[(1,0,2)])
  | 4 => (25,[(0,0,3)])
  | 5 => (16,[(0,0,2)])
  | 6 => (46,[(0,0,2)])
  | 7 => (11,[(1,1,2)])
  | 8 => (25,[(0,1,2)])
  | 9 => (46,[(0,0,1)])
  | 10 => (10,[(1,0,2)])
  | 11 => (17,[(1,1,2)])
  | 12 => (13,[(1,0,2)])
  | 13 => (17,[(1,1,3)])
  | 14 => (32,[(1,0,2)])
  | 15 => (17,[(1,2,3)])
  | 16 => (14,[(0,0,2)])
  | 17 => (10,[(1,1,2)])
  | 18 => (51,[])
  | 19 => (46,[(0,2,3)])
  | 20 => (25,[(0,0,1)])
  | 21 => (46,[(0,1,2)])
  | 22 => (25,[(0,0,2)])
  | 23 => (52,[])
  | 24 => (32,[(1,1,2)])
  | 25 => (32,[(1,2,3)])
  | 26 => (53,[])
  | 27 => (54,[])
  | 28 => (17,[(1,0,3)])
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
  | 2 => [0,2,4]
  | 3 => [0,2,3,4,2,3,2]
  | _ => []
def s0_t : FTabs := ⟨93, s0_cutAt, [7,11,15,19,22,23,25,26,29,30,35,37,38,41,43,45,46,51,53,54,57,58,60], 0, s0_kwAt, 4, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s0_st6 (_ : Nat) : List Nat := []
theorem s0_I6 : LevelNF true s0_T 6 0 s0_st6 := by intro j hj; omega
noncomputable def s0_stB7_0 : List (Nat × Nat) := [(0x4003015002014,90117),(0x4003017002001,90117),(0x3002001019018,20484),(0x300200101901a,20484),(0x401b003002001,5),(0x401c003002001,5),(0x1f00200101e01d,20494),(0x4003021002020,90117),(0x3002001023022,90116),(0x3002001025024,20484)]
noncomputable def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stB7_0.getD i (0,0))
noncomputable def s0_hB7_0 : List (List Nat) := [[0x1015026003004016,0x7001011],[0x1006003015002001,0x10011008007],[0x100301d015004016,0x3c02e00802b006],[0x100301500401d016,0x2e00802b006],[0x33030027016015],[0x33030027015],[0x3601503802d018],[0x101500102b008003,24581],[0x1014003004008009,0x2e02a02b006],[0x101b00a00102e016,0x9027007026005,3530]]
noncomputable def s0_h7 (i : Nat) : List Nat := s0_hB7_0.getD i []
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 0 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7 : sp s0_chk7 10 0 := span_ok (by decide +kernel)
theorem s0_I7 : LevelNF true s0_T 7 10 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_stB8_0 : List (Nat × Nat) := [(0x4026003002001,0x27016005),(0x4003002001028,90117),(0x5004003001028,22),(0x4003002001029,90117),(0x402a002001007,90117),(0x300200100702b,20484),(0x400300202c001,90117),(0x400300200102d,90117),(0x400300202e001,90117),(0x400300200102f,90117),(0x4003001007030,90117),(0x4003002001031,90117),(0x4032003002001,90117),(0x4003002001033,90117),(0x4003001007034,90117),(0x4003002001035,90117),(0x4003002001007,221189),(0x4037002001007,90117),(0x38003002001007,0x16005004),(0x4038003002001,90117),(0x4003002001039,90117),(0x400300200103a,90117),(0x400303b002001,90117),(0x400300200103c,90117),(0x4003013002001,249861),(0x301300200103e,20484),(0x400303f002001,90117),(0x3041040002001,0x16005004),(0x3013042002001,0x16005004),(0x4003042002001,90117),(0x4003043002001,90117),(0x4003013001044,90117),(0x4003002001045,90117),(0x4003046002001,90117),(0x4003047002001,90117),(0x4003013002001,221189),(0x4037013002001,90117),(0x4003013002048,90117),(0x4003002001049,90117),(0x400304a002001,90117),(0x4c00300200104b,20484),(0x300200104b02b,20484),(0x400300200104b,249861),(0x300200103e04b,20484),(0x400300204d001,90117),(0x400304e00104b,90117),(0x301f00200104b,0x4f005004),(0x4003002001050,90117),(0x4003002001051,90117),(0x4052003002001,90117),(0x405300300204b,90117),(0x4003002054001,90117),(0x400305500104b,90117),(0x4003002001056,90117),(0x400300200104b,221189),(0x5700300200104b,20484),(0x4058003002001,90117),(0x405900300204b,90117),(0x400300200105a,90117),(0x400300200105b,90117),(0x405c003002001,90117),(0x400300205d001,90117),(0x400300200105e,90117),(0x400300200104b,90207)]
noncomputable def s0_stB8_1 : List (Nat × Nat) := [(0x403700200104b,90117),(0x4003060002001,0x16061005),(0x300200101e062,0x16005004),(0x3002001063062,0x16005004),(0x64003002001062,0x16005004),(0x4003002001019,5),(0x4003002001065,90117),(0x3002066001008,0x16005004),(0x67003002001008,90117),(0x4068003002001,90117),(0x4003069002001,90117),(0x400300206a001,90117),(0x400306b002001,90117),(0x4003002001008,249861),(0x400300200106c,90117),(0x400300200106d,90117),(0x1f00206e00101d,83902467),(0x400300206f001,90117),(0x4070003002001,90117),(0x3002071001048,0x16005004),(0x3002072001008,0x16005004),(0x4003002001073,90117),(0x4003002001074,90229),(0x300200107601d,0x16005004),(0x4003066001077,90117),(0x4003078001076,90117),(0x407a003002079,90117),(0x407a003002001,249861),(0x400300200107b,90117),(0x402a00200107c,90117),(0x407d003002001,90117),(0x1000402a002001,90117),(0x407e003002001,90117),(0x400300200101d,90229),(0x400300200107f,90117),(0x67003002001077,90117),(0x4080003002001,90117),(0x4081003002001,90117),(0x4082003002001,90117),(0x4003002083001,0x1600500d),(0x4084003002001,90117),(0x4003002001085,90117),(0x4003002001086,90117),(0x4003087001074,90117),(0x4088002001074,90117),(0x4089003002001,90117),(0x400300200108a,90117),(0x400300200108b,90117),(0x300200108c074,0x16005004),(0x408d003002001,90117),(0x400300200108e,90117),(0x300208f001074,0x16005004),(0x64003002001090,0x16005004),(0x4003002001091,90117),(0xe00200109201e,90117),(0x4003002093001,90117),(0x400300200101e,90260),(0x4003002001095,90117),(0xe00300200101e,0x96016005),(0x4003002001097,90117),(0x300200101e01d,0x1600500e),(0x1f00200101e01d,83902467),(0x4003002001098,90117),(0x3002001099079,0x16005004)]
noncomputable def s0_stB8_2 : List (Nat × Nat) := [(0xe01f00200101e,90117),(0x409a003002001,90117),(0x3002001099048,0x16005004),(0x400300200109b,90117),(0x300200109c01e,0x16005004),(0x400309d002001,0x1609e005),(0x400c003002001,249861),(0x4003002001077,249861),(0x4003002001023,22),(0x400300200109f,90117),(0x3002078001020,0x16005004),(0x40a0003002001,90117),(0x40030a1002001,90117),(0x40030020a2001,90117),(0x40a3003002001,90117),(0x40030020010a4,90117),(0x30020780010a5,0x16005004),(0x30020010a601d,0x16005004),(0x40030020010a6,0x4f016005),(0x40a7003002001,90117),(0x40a8003002001,90117),(0x4003002001030,0x96016005),(0x40a9003002001,90117),(0xc0030020aa001,0x16005004),(0x40ab003002001,90117),(0x40030020ac001,0x1600500e),(0x40030020010ad,90117),(0x1f0020010ae01d,20484),(0x40af003002001,90117),(0x300200103001d,0x16005004),(0x401f00200101d,20494),(0x40030020010b0,90117),(0x30b100200101d,0x16005004),(0x40030020010b2,90117),(0x40b3003002001,90117),(0x40030020010b4,90117),(0x30020010b5077,0x16005004),(0x640030020010b6,90117),(0x40b7003002001,323589),(0xe00401f002001,323589),(0x6400301f002001,323588),(0xb8004003002001,90117),(0xb9004003002001,90117)]
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s0_stB8_0
  | 1 => s0_stB8_1
  | 2 => s0_stB8_2
  | _ => []).getD (i % 64) (0,0))
noncomputable def s0_hB8_0 : List (List Nat) := [[0x1007016003005001,0x18004015017009,0x13600000654],[0x1007004005003001,0x801e00900600a,0x16140000745,0x1d38000058e],[0x100700501601d001,0x18027009026025],[0x18015005001004],[0x1006008015004016,0x2a02901e017],[0x101200a016015005,81939],[0x1006004003007015,0x1102b02601e008,1034],[0x1008006004003005,0x10011009007015,1555],[0x1006004003015005,0x7025002008018,0x1028000044a],[0x1004003015007005,0x11009008002001,1029],[0x1007006015004005,8],[0x1005015016008009,0x30006007002],[0x1008014009004005,0x3025018002015,0x73c000018f,0x10440000451,3347],[0x1004003015009005,0x11002001007006,0x184c0000405],[0x1015009006004005,98312],[0x100402b006007016,0x8009002005003,0x18400000d10,3408],[0x1012016008015005,0x1000f02a014013],[0x1025017006004016,0x3002d02a012013,0x18480000d8d],[0x1001016015004005,0x601700301801d,0x85c00001d6,599],[0x101d019015004005,0x36030016018017,0x383c0000c8c],[0x1007015016004005,0x30008009006],[0x1006016004003015,28680],[0x1007015005004001,0x600902501601d,0x2648000020d],[0x1009006004003008,0x2b007005015],[0x1015022016003008,0x3002b02d01b027,3346],[0x101c01101d003008,0x3002b02d015],[0x1015005008003004,0x9007025018006,0x1138000040e,2001],[0x101d00800a006004,0x2c02000501f002,0x15500000b51,0x1c5400006d5],[0x1003001006005004,0x1d00900801501f,0x30500000591,0x20640000e15],[0x1007006015004005,0x2603802501f030,3214],[0x1025015004005006,0x10011009008003,0x30500000a52],[0x101100101d003006,21],[0x100200300101d006,0xa007009008005,3344],[0x1009008015004005,0x702501f030018,0x1038000018c,0x344c000044e],[0x1018003004005008,0x10011007006025,3347],[0x1016015018005008,0x1001a01201301b,0x224c00007d1],[0x102d025016006004,0x2201001c02a],[0x30003008001006],[0x1003001026008006,0x10011007005002,3089],[0x100301b015005004,0x900600701d018,0x3048000020d],[0x102e00a018015005,0x1d014013012027],[0x101800a015016005,0x27014013012],[0x101b015016003008,0x3203001002d02b],[0x102b01d015003008,0x1c01102a03002e,0x34340000b44],[0x1004007026005015,0x10011002003025],[0x1032007003004005,6],[0x100503002e016015,0x2d03101b011008],[0x1032001009016008,0x600700200500a,3087],[0x101d016015008009,0x7002005003004,0x1140000183,2895],[0x1018001008005004,0x10006007025002,0x344c0000451],[0x101801d00a008004,38],[0x101802b01601d007,0x9008005002026,0x37400000d10],[0x1008009003004005,24],[0x1008001005009004,0x11010006007002,3283],[0x1013012016008005,16],[0x101201102d008005,98323],[0x100101600501d004,0x6007032002018,0x8400000250,0x37480000c12],[0x101101601d00a004,0x18026032],[0x1002001005016004,0x30008009006007,0x32480000612],[0x1005008007009006,0x37011010001002,3220],[0x1025015008004014,0x700600200100a,0x10440000451,3347],[0x1009004018005015,0x10011007006025,3347],[0x100a001007016006,0x34008009002005,0x35400000610],[0x101d018015009007,0x2e01102a012]]
noncomputable def s0_hB8_1 : List (List Nat) := [[0x102d02a006016004,16],[0x1005015009001008,0x1d02600a016007,0x138e40004e30b,0x65c0000094,0x1c6c00010d7],[0x101502b004003007,0x800601202e001,0x18240000986,0x1130000024b,1420],[0x1001004003015009,0x802b00601402e,0x72800009c6,0x1630000044c],[0x1018015006009007,0x1203201d038001,0x3380000986,0x2b400000b8e,0x16600000458],[0x1008006004003015,188459,0x139500004e440],[0x102b008004003015,0x2d01e00a001006],[0x1008003001015009,0x2a02602b01d00a,0x138c08004e381,0x538000008e,0x73c00004cf,0x16440000110,1681],[0x101501301d007009,0x2a03203a00a006,0x30500000951],[0x1007015014001009,0x5002004003016,0x1144000018f,0x1d4c0000411],[0x1026015013004007,0x32035033],[0x1013001026007004,0x1000800900300a,0x3350000044a,0x35500000c94],[0x1018025005015008,0x11010006007030,0x334c0001151],[0x103201b008015016,0x3002702d02b],[0x100200400302b01d,0x35009008001005],[0x1014003009004008,0x37007006001],[0x101d03800502d018,0x3601b011015012],[0x1015027001009004,0x1000300600700a,0x334c000044a,0x3d4c0000dd3],[0x101802d01601d005,0x32003004030025],[0x1003001008016006,0x1d015004026038,0x10180000446,0x5380000c0e,0x94000001cf],[0x1003001013006009,0x2a00802b004015,0x2380000dc6,0x740000014e,0x1a440000591],[0x1032015013007009,0x1002005003004,0x10140000183,0x35380000445,2641],[0x100800600402b015,0x1e01202700702d],[0x100a015001004005,0x14006012027018,0x92c0000205,0x1030000044c],[0x1025014015003008,0x3c00501d00900a],[0x1027014006004008,0x3300500a],[0x1002007015001005,0x18008003],[0x101b028027016015,0x2b02d030,321105],[0x1002001014027015,0x30010011007006,3283],[0x102a03b02d016006,0x25010008,321538],[0x1027015009004014,0x700604c003002,0x10440000451,0x374c0000cd3,3923],[0x103002d016006025,0x8031004036029,0x1c4c0000a92,1043],[0x1018001005014004,0x300600702500a,0x11440000411,3283],[0x100402701802d007,73771],[0x102602e003007016,0x6002005004018,0x8100000244,0x35400000d10],[0x102500a009015006,0x30014013],[0x101a01d016004015,0x4b04f03202804e],[0x1005002015016004,0x30009008007006],[0x101601d015009014,0x6032004003002,0xa4400001cf,0x50480000211,1683],[0x100a00702d009015,0x1200302602e004,0x8300000189,0x144c0000713,0x1668000045a],[0x101b01a015004006,0x500202d00a001,0x9400000210,0x34400002d1,2642],[0x1001003015007006,20482],[0x100100302b006016,0x2d008009002005],[0x102b008006004016,0x2d00901e],[0x7016006015],[0x1001014015004009,0x10011007006005,0x374c0000cd3],[0x100102b003026016,0x8009007002005,0x34400000b50],[0x1002014008005015,0x18010011007006,0x344c000094a],[0x1006005003004015,0x2b01401200800a,0x1030000044c,1685],[0x1004003015014009,0x1007006005002,0x164c0000211],[0x100102d003015006,0xf00900500200a],[0x100300a005006015,0x11008016007004,0x1a540000411,2902],[0x1032008001007006,0x402601d018012,0x16600000152,0x96c0000458],[0x1002018013005004,0x34033003],[0x1026015007012004,0x33038030],[0x100a00101d016006,0x3008009002005,0x37400000b50,0x38500000d94],[0x101802e02c007015,0x1601c00501d02d,0x3d440000445],[0x1003002009005008,0x33025018007006],[0x103100400702d026,0x1201503602b01b],[0x102602b01800701d,0x1003005002004,0x9100000204,2896],[0x101501800402d007,0x3602601202b,321624],[0x101200502e02d018,0x1b011015,321625],[0x1003002015005004,24],[0x1016001004003008,0x1100602b015027,0x5240000406,0x7280000c09,2890]]
noncomputable def s0_hB8_2 : List (List Nat) := [[0x103001502d012004,0x38032026,321610],[0x100a02d029013004,0x300202e053001,0x8400000250,0x5440000351],[0x1001004008016006,0x10011015003026,0x30240000149],[0x100a02901301a004,0x8009003002001,0xd140000145,2889],[0x100102502d007004,0x301a010009002,0x152c000018a,0x1230000020b,2444],[0x1005015027003004,0x802b00603600a,0x93c004e985,0x2e44004e350,0x2500000a91,0x185c0000997,0x1b6c000071b],[0x101602f015003008,0x2b02d033027],[0x101001b003015008,48],[0x1006008015004003,176170,0x13af00004ea40],[0x1014006004003008,0x1100700a00102b,0x2e280000405,0x36280000c0a],[0x1009003006008004,0x1402e02a02b001,0x13a51c004e381,0x73c000014e,0x1a440000591,0x15480001551],[0x102b014006003004,0x3002e00100a008,0x104400001cf,1105],[0x102b018025006005,0x3503b041056030,0x133c00015ce,3601],[0x1025002015005006,0x11010008009001],[0x101301801601d005,0x103702d038025,0x30480000c8c,5396],[0x100201a013005016,0x900100300402d,0x18300000204],[0x1003001004015009,0x2b00601d02e014,0x27180000205,0x73c00004cf,0x16440000451,3097],[0x100101801d004007,0x902700601200a,0x1030000044c],[0x100400903101d008,0x1b01403000702b,0x10140000543,0xa300000445,0x12540000b94,408],[0x102501a01801b005,0x2f03802e030036,5648],[0x101a01b018005004,0x600702500a001,0x8400000250,0x304800000d1,5650],[0x103100a004007005,0x2601b00101a015,0x91000009c4,0x10140000445,0x6600000b86,0x1468000021a],[0x101b01a015008014,0x305003300a001,0x63c0000087,0xb4400001cf,3602],[0x100900501b00a008,0x6016002004003,0x1430000048a,0x26580000952,0x1d600000c56,1048],[0x101802601a01b005,0x802d004003025,0x29480000250],[0x1008009015025014,0x700600200a005,0x1a30000010b,0x33c00006cc,0x2a68000075a],[0x1001026003009008,0x37007005002],[0x101401a01801c005,0x3602e03001b],[0x100301b01a014004,0x705003300100a,0x940000018f,977],[0x1015001007004005,0x902702e008014,0x1030000044c,1681],[0x101401a01801c005,0x3005303802d036,321612],[0x100402601d016009,0x6007002005003,0x8140000045,3403],[0x1018001015004005,0x26008014006012,0x2750000068c,0x11540000254,1045],[0x2005015007006],[0x100100a02d015004,0x200600702e030,0xf4400000d0,337],[0x1015002014008006,0x1000700500100a,0x35280000445,0x38280000c0a,1232],[0x1001002015006005,0x8012004003009,0x1a3000006cc,1296],[0x1015012030007009,0x3703200d013],[0x103f030038015008,0x1101001c],[0x103101a01c015014,0x1b00503203002d],[0x101402a01502d030,0x38008031],[0x102c01b01a015014,0x400300a001031,0x23c000018f,0x84c00002d3],[0x100402d030029013,0x500d035003]]
noncomputable def s0_h8 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s0_hB8_0
  | 1 => s0_hB8_1
  | 2 => s0_hB8_2
  | _ => []).getD (i % 64) []
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 10 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_0 : sp s0_chk8 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_1 : sp s0_chk8 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_2 : sp s0_chk8 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_3 : sp s0_chk8 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_4 : sp s0_chk8 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_5 : sp s0_chk8 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_6 : sp s0_chk8 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_7 : sp s0_chk8 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_8 : sp s0_chk8 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_9 : sp s0_chk8 16 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8_10 : sp s0_chk8 11 160 := span_ok (by decide +kernel)
private theorem s0_C8 : sp s0_chk8 171 0 := (range_split s0_C8_0 (range_split s0_C8_1 (range_split s0_C8_2 (range_split s0_C8_3 (range_split s0_C8_4 (range_split s0_C8_5 (range_split s0_C8_6 (range_split s0_C8_7 (range_split s0_C8_8 (range_split s0_C8_9 s0_C8_10))))))))))
theorem s0_I8 : LevelNF true s0_T 8 171 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stB9_0 : List (Nat × Nat) := [(0x400300200704b,90117),(0x400300200104b,90117),(0x26003002001007,0x16005004),(0x30020010070ba,0x16005004),(0x3013002001007,0x16005004),(0x4003013001007,90117),(0x7a003002001007,0x16005004),(0x300200100701e,0x16005004),(0xc003002001007,0x16005004),(0x3002001007077,0x16005004),(0x30bb002001007,0x16005004),(0x4003002001007,0x1600500e),(0x30020010070bc,0x16005004),(0x30bd002001007,0x16005004),(0x4003002001007,0x160be005),(0x30020010070bf,0x16005004),(0x301f002001007,0x16005004),(0x4003002001007,0x160c0005),(0x30020010070c1,0x16005004),(0x400301300104b,90117),(0x3013002001008,0x16005004),(0x3013002001074,0x16005004),(0x301300200107c,0x16005004),(0x301300200101d,0x16005004),(0x3013040002001,0x16005004),(0x30130020010c2,0x16005004),(0x30bb013002001,0x16005004),(0x4003013002001,0x1600500e),(0x30130020010bc,0x16005004),(0x30bd013002001,0x16005004),(0x4003013002001,0x160be005),(0x30130020010bf,0x16005004),(0x301f013002001,0x16005004),(0x4003013002001,0x160c0005),(0x30130020010c1,0x16005004),(0x4003002001007,90117),(0x4003013002001,90117),(0xc300300200104b,0x16005004),(0x30c400200104b,0x16005004),(0x400300200104b,0x160050c5),(0x30c600200104b,0x16005004),(0x30020010c704b,0x16005004),(0x40030010c704b,90117),(0x7a00300200104b,0x16005004),(0x300200109204b,0x16005004),(0x400300200104b,0x16005010),(0x30020010c804b,0x16005004),(0x300200900104b,0x16005004),(0x30020010c701d,0x16005004),(0x300206e00104b,0x16005004),(0x300200104b074,0x16005004),(0x30bb00200104b,0x16005004),(0x400300200104b,0x1600500e),(0x300200104b0bc,0x16005004),(0x30020010c70bc,0x16005004),(0x30bd00200104b,0x16005004),(0x400300200104b,0x160be005),(0x30020010c70bf,0x16005004),(0x301f00200104b,0x16005004),(0x400300200104b,0x160c0005),(0x300200104b0c1,0x16005004),(0x30020010c70c1,0x16005004),(0xc900300200104b,0x16005004),(0x400300200104b,0xca016005)]
noncomputable def s0_stB9_1 : List (Nat × Nat) := [(0x300200104b0bf,0x16005004),(0x4003060002001,90117),(0x4003002001062,90117),(0x407a002001008,90117),(0x300206e001077,0x16005004),(0x4003002001008,0x16061005),(0x300207100101e,0x16005004),(0x300206e001008,0x16005004),(0x300200100801e,0x16005004),(0x3002078001008,0x16005004),(0x4003002001008,0x1609e005),(0x300206e00101d,0x16005004),(0x30020010cb077,0x16005004),(0x64003002001008,0x16005004),(0x300206e0010c1,0x16005004),(0x4003002001074,0x1600500d),(0x7a00300200101d,0x16005004),(0x4003002001014,90117),(0x4003002001076,90117),(0x400300200107c,0xcc016005),(0x407a003002001,0x1609e005),(0x400300200101d,0x1600500d),(0x4003002001077,0x16061005),(0x407a003002001,0xcc016005),(0x7a003002001074,0x16005004),(0x500402a002001,22),(0x400300200102b,5),(0x407a003002001,0x4f016005),(0x7a0030020010bc,0x16005004),(0x40030020cd001,90117),(0x40030020010ce,90117),(0x30020010cf074,0x16005004),(0x300200107c074,0x16005004),(0x4003002001074,0x16005010),(0x30020010d001d,0x16005004),(0x30020010c8074,0x16005004),(0xc003002001074,0x16005004),(0x300200101e074,0x16005004),(0x3002001099074,20484),(0x4003002001074,0x1600500e),(0x30020010d1074,0x16005004),(0x40030020d2001,90117),(0x4003002001090,90117),(0x300200109201e,0x16005004),(0x30020010d301e,0x16005004),(0x400300200101e,0x96016005),(0x300200101e01d,0x16005004),(0x30020010d4077,0x16005004),(0x300200900101e,0x16005004),(0xe00300200101e,90117),(0x301f00200101e,0x16005004),(0x300200101e0c1,0x16005004),(0x400309d002001,90117),(0x4003002001079,90117),(0x5004003002001,61),(0x400300200103e,5),(0x1000300200107c,90117),(0x400300200107c,0x96016005),(0x3002078001077,0x16005004),(0x300200900107c,0x16005004),(0x300200107c077,0x16005004),(0x301f00200107c,0x16005004),(0x300200107c0c1,0x16005004),(0x4003002001020,90117)]
noncomputable def s0_stB9_2 : List (Nat × Nat) := [(0x40030020010a6,90117),(0x400c003002001,0x96016005),(0xc00300200101d,0x16005004),(0x400300200101d,0x16005010),(0x400c003002001,0x4f016005),(0xc0030020010bc,0x16005004),(0x40030020ac001,90117),(0x40030020010d5,90117),(0x30020010c801d,0x16005004),(0x30020010d601d,20484),(0x30020010ae01d,0x16005004),(0x400300200101d,0x1600500e),(0x30020010d101d,0x16005004),(0x301f00200101d,20484),(0x40030020d7001,90117),(0x40030020010d8,90117),(0x30020010c8077,0x16005004),(0x64003002001077,0x16005004),(0x30020010c80c1,0x16005004),(0x40030020010b6,90117),(0x4003002001030,90117),(0x400301f002001,323589),(0xe004003002001,0x4f016005),(0x40030020aa001,90117),(0x40030020010d9,90117),(0x4003002083001,90117),(0x40030020010da,90117),(0x4053003002001,90117),(0x4003002001044,90117),(0x40db003002001,90117),(0x40030020010dc,90117),(0x40030020010dd,90117),(0x40030020010de,90117),(0x40030020010df,90117),(0x4003002001034,90117),(0x40030020e0001,90117),(0x40030020010e1,90117),(0x40030020e2001,90117),(0x40030020010e3,90117),(0x5004003002001,54),(0x5004037002001,22),(0x4059003002001,90117),(0x4003002001048,90117),(0x6400301f002001,0x16005004),(0x40030020e4001,90117),(0x40030020010e5,90117),(0x40030020e6001,90117),(0x40030020010a5,90117)]
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s0_stB9_0
  | 1 => s0_stB9_1
  | 2 => s0_stB9_2
  | _ => []).getD (i % 64) (0,0))
noncomputable def s0_hB9_0 : List (List Nat) := [[0x1006005004003001,0x9008002007],[0x1006005003004001,0xc00200b00a007,0xe100000343,0x101400003c4,0x8500000445,596],[0x1016015003005001,0x14013012002018,0x1a18004e246,0x95000001d3,1624],[0x1015004003005001,0x1c01b00b018017,0x95c00001d6,1432],[0x100500400a003001,0x901e008007006,0x1f0c004e342,0x21140000804,0x1d180000886,0x1d440000591,0x234c00005d2,0x19540000914,1429],[0x100501601d00a001,0x26025018003007,0x950004e441],[0x101800a015005001,0x1a028014013012,0x338004e543,0x196000001d3,0x1660004e718,321368],[0x101501e007004003,0x1700a001008006,0x50c004e840,0x24140000245,0x16180000646,0xc280000489,0x2d300000b0b,0x26440000b8c],[0x1015006004003005,0x2f014012018008,0x1a18004e943,0x16600000658],[0x1006005004015003,0xa00101801e017,0x710004ea40,0x22400002c9,0x1b30000048a,0x2544000070c,539],[0x1015007018005004,0x12025001006017,0xc1000002c3,0x2d140000b05,0x1c1800006c6,0x3340000288,0x16540000254,3099],[0x100100b007015005,0x3101400d00c002,0x1a18004eb44,0x33c004ecca,0x3254004ec4f,0x1668000065a],[0x1001015009008016,0x1700501e00300f,0x710004ed40,0x191400008c4,0x332400009c8,0x312800006c9,0xe2c0000b4a,0x3058000044c,0x32640000919],[0x1008009015005004,0x2017018025001,0xb0c004ee42,0x2d100000484,0x1b180000385,0xa200000706,0x74c00000cd,3354],[0x101800b015009005,0xf00e013012002,0x13bd140000045,0x1a180000a86,0x13c14000000d0,0x166c000065b],[0x100d001007006016,0x1700501e00302b,0x13cc0c004f140,0x1910004f343,0x24140000245,0x12240000988,0xc2800006c9,0x2d2c0000a8b,0x345c000044c,0x375c0000617],[0x1016017015005004,0x1903001800101d,0x13d508004f442,0x381000002c3,0x2a140000484,0x10180000446,0x3340000288,0x3638000078d,0x234c00001d3,0x24500000254,3222],[0x101200c009015007,0x3900100f00e00d,0x32180000a86,0x196c00000d0,1435],[0x1001015005004016,0x1701e00302d002,0x710004f640,0x91400008c4,0x25200000905,0x122800002c9,0x11300000a8b,3097],[0x100500600a004001,0x9002007008],[0x101600701d001004,0x22008021006020,0x3a4c004f802,0x1c540000c14,0x96c0000999],[0x1008006004015003,0xa02d01d01e016,0x13e4080000040,0x201000007c3,0x1b480000845,0x11540000ad3,1045],[0x100400501d001006,0x2101f003016009,0x13ec0c004fa02,0x814004fc03,0x3b480000886,0x38540000b54,0x27640000957],[0x100700501d00a001,0x402d009026025,0x13f40800000c1,0x1b4800009d0,0x10540000455,0x22600000616],[0x103000800600a004,0x2202102000b01d,0x294c004fd53,0x1b540000715,3610],[0x101600601d00400a,0x1100303202d008,0x201000007c3,0x1e1c0000845,0x3c4800006d2,0x2a500000c53,3095],[0x100a025018006004,0xd00b012001002,0x2d40000030f,0x1c440000b10,0x215000006d1,0x22540000214,0x306c0000755],[0x101f006015005004,0x3802500a030007,0x1100000982,0x23400000ca,0x13f93c000034e,0x3340004ff4f,0x1a440000510,0x8640000c51,0x1d680000859,2202],[0x103000a01d016008,0x2000401f00f001,0x6100050102,0x27200000846,0x2d4c00006d2,0x11540000c53,0x34640000415],[0x100200a025008004,0x1202d00b001015,0x140b3400501c2,0xe4000003d0,0x1b440000711,0x64c0000813,0x1d540000895,3354],[0x1009015008004005,0x100a01f030018,0x32c0000946,0x1338000008d,0xf3c000048e,0x1a440050350,0x65c0000a91,0x34600000817,0x226c000075b],[0x100100a01d016006,0x802100401f00d,0x14180c0050502,0x20180050643,0x1b480000988,0x2d500000492,0x11540000a94,0x345c0000415],[0x100200a03001d004,0x1100b01e001038,0x141f200050782,0x1044005088d,0x64c0000813,0x8500000854],[0x1009008015006007,0x18034020030004,0xa140000045,0x32c0000986,0x12340000a4d,0xf3c000034e,0x35440000e50,0x1f500000a91,0x226c000075b],[0x102500a01d016004,0x2000200103002d,0x6100050a02,0x8140000845,0x124c00007c6,0x11540000a94,0x226c0000415],[0x1007005017003001,0xc00200b016019,0xe100000343,0x101400003c4,0x15400000445,0x95000008d2],[0x100600300100400a,0xb00202000801f,0xc30000034c,0xe3400003cd,0x1038000044e,2132],[0x1007006005001004,0x33014013012002,0x86c0000f46,603],[0x1007006005001004,0x1b03003e01800b,0x86c0000706,603],[0x1007005004006001,0x3103f00d018012,0x86c0000c86,603],[0x102d005004006001,0x2c01801300c007,0x86c0000c86,603],[0x100400a005003001,0x1501e009006007,0x250c004e340,0x26100000ac4,0x361800009c5,0x82c0000746,0x2e30000058c,0x1d540000595,539],[0x100700500300a001,0x2501800901601d,0x2648004e440],[0x101500a004005001,0x12018016009007,0x1310004e8c3,0x27140000505,0x1a180000a06,0x65800000ce,0x2e600000217,0x142d600050a58,1883],[0x1012018005001004,0x1d01c01b02703e,0x96c004e540,1435],[0x100a018006007001,0x402701600901d,0x13ab100000482,0x31180001005,0x54800000cf,0x8640000153,2970],[0x100701d018001006,0x502d02702c012,0x424004e9c0,0x166c000025b],[0x1005008015003004,0x4101202e018006,0x3014004fc41,0x1c1800006c6,0x11c0000287,0x73c000094c,0x14363c0050c8f,0x16440000250],[0x100700501d00a001,0x2600902d015025,0x1b24004f9c0,0x1130000040c,0x185800009d4],[0x1008015004006003,0x3804201200702d,0xa1c004f8c1,0x26300000047,0x940000014e,0x2e440000591],[0x1006015004016003,0x500100a02d008,0x710004f740,0x1b240000245,0x11300000aca],[0x1001005018006004,0x2d02c002012017,0x1c1800006c6,0x9500000288,0x16540000214,0x326c0000c1b,3611],[0x1015007006004005,0x100201f03200b,0x14140050ec4,0x31180000cc5,0x33c0000686,0x1e3c0050f4f,0x8640051097,0x2e680000259,1434],[0x100f001009016008,0x700400500a032,0x6100051140,0x1b240000cc9,0x2d280000c4a,0x1030000038b,0x3058000044c],[0x102701d016015008,0xa00100f030003,0x1e0800512c0,0x26100000943,0x1b240000ac4,0x2d280000c4a,0x1130000038b,3353],[0x1025001005008004,0x2d012002015018,0x1b180051342,0xa200000706,0x74c0051448,0x16540000193,0x34680000b95],[0x1015009008004005,0x101301200201f,0x14571400002c5,0x1a180000a86,0x14594000000d0,0x65c0000790,0x186000001d7,0x166c0000b9b],[0x102b02601d016006,0xa00100d015003,0x1e0800517c0,0x14640c0000943,0x27140051a03,0x122400006c9,0x2d2c0000a8b,0x1030000044c,3351],[0x100101600501d004,0xb017018030002,0x12100051a42,0x2a140000e04,0x11180000406,0x146d200000288,0x64c00001d3,0x8500000254,0x37640000c96,0x2e6c005105b],[0x1015009008006007,0x1012020004018,0x39140000305,0x32180000a86,0x55000000d0,0x166c0000b9b],[0x102d001005016004,0x900600700a002,0x8140051c40,0x2a2c000048a,0x1130000040c,0x18640000c19,0x376c0000c99],[0x101d025016004015,0xa00100202d003,0x1e080051dc0,0x26100000ac4,0xb2400009c5,0x2a2c000048a,0x1030000044c,3097],[0x100101600701d006,0xd01c012019018,0x2a140051ec3,0x10180000b45,0xa240000446,0x4480000152,0x37500000d14,0x85c0000257],[0x102b018016006007,0x2d02a012020004,0x11140000405,0xc180000046,0x3440051fc6,0x8680000155,602]]
noncomputable def s0_hB9_1 : List (List Nat) := [[0x100d001007016006,0x800900400500a,0x14860c0052040,0x12240052243,0x2a2c00006c9,0x10300000b4b,0x345c000044c,0x375c0000617],[0x100801c006002001,0xd04300a01e004,0xc300052344,0xe3400003cd,4050],[0x100a01c011003001,0xc00200b009007,0xe100000343,0x52c00003c4,0x149534005244c,0x149948000060f],[0x100201c01200a001,36903,337922],[0x1012015004006003,0xb03602e025008,0x2380052587,0x1c4400006d1],[0x101d015016009001,0x4400502600a007,0x14a4140052341,0x14a5400000a86,0x18480000110,0x3a5c0000094,0x125c0052a57,1819],[0x102b01e015004003,0x1101c01d008006,0x10180052c01,0x14911c0000987,0x12380000b8c,0x2c40000030f],[0x1026015012007004,0x3203302d006003,0x42040000e81,0xc100052c41,0xa1c0000e06,0x304000004d0,0x13440000250,0x35440000711],[0x100d001007012004,0x1603000900a026,0x1c180052d40,0x628000030a,0x82c0000b0b,0x2e300000b4c,0x326c0000cdb,3419],[0x1030027015009004,0x2b02d001008003,0xe140052e81,0x46180000a86,0x5380000287,0x3a3c00001cf,0x16440000711,0x47640052f51,0x37680000cda,3930],[0x104800100e009004,0x202e02a00f006,0xb500053105,0x75c0000e97,0x1c6c0000dd8,1435],[0x100301802602d007,0x12001038036006,0x420c00531c1,0xa1c0000304,0x114400006ce,340568],[0x1002025018005008,0x2d00703000a001,0x16180053380,0x151c0001146,0xb2400000c8,0x1228000018a,0x1c3000006cc,3290],[0x1026009030012007,0x3202701300d006,0x10c0052701,0x8140053483,0xf140000385,0x38180000a86,0x4380000289,0x14cb40005360e,0x1c600000d51,1432],[0x101501302d012004,0x16002026006003,0x14df0400536c0,0x49300000947,0x10440000451],[0x100600401e015003,0x701202b02e008,0x16280052c04,0x1b4c0000c8a,0x14e1640000b59,0x11680000a99,1050],[0x100900a018005001,0x1201c01601a01d,0x141400004c4,0x14e5380000d8e,0x74c00009d0,0x11600000b57,1048],[0x100d01e01200c001,0xf00e00200b003,0x11140000405,0x4a340053b0a,0x14a838000024d,0x3750000058e],[0x100600b01500a004,0xd002001012008,0xf100000303,0x11140000384,0x2e280000405,0x14ed34005394a,1933],[0x100101002d016006,0x2a01c00404b01e,0x14f8080053d01,0x11140000204,0xa300053f06,0x3b540053c0c,0x5540053f55,0xd600000495,792],[0x1027015009004014,0x204c00300100a,0x6480000150,0x1501500001212,0x2e540000394,0x2a540054215,0x125c00004d7,0x37600000cd8,0x1a6c0000f58,2587],[0x100402e02d018007,0xc001012003036,0x4d140054304,0x31180000205,0x9640054359,0x11680000a99,1050],[0x100a025014008015,0x1d00900f001002,0x14e9400054505,0xb500000790,0x15155c0000197,0x3c600000497,0x1c6c0000c1a,1755],[0x102801a016004015,0xa00104b01c01d,0x323800000c8,0xb440000091,0x31480000192,0x2a4c0000213,0x4e580054655,0x126000004d8,0x146800009da],[0x101a01c00a016015,0x1b013012003001,0x1d280054803,0x2b580000b56,0x10600000458],[0x1c01e02a010002,0x142c00004e640,0x1505080053f42,0x1517080054382,0x14e2180052ac6],[0xa02a01201000b,0x142d14004e745],[0x101601d015009014,0x101b01a01c00a,0x31480000b12,0x10500000454,0xe540054855,0x13600001416,1176],[0x101a027015014016,0x3200800a01b01d,0x1527040000040,0xb080000082,0x152c0c00003c3,0x121000004c4,0x333c0000d8e,0x31580000b56,0x1c600000397,0x33640000418],[0x100102a01000300a,0xb00202602502e,0xc200000348,0xe2400003c9,3215],[0x100c007003006001,0x200b00a012005,0xf100000384,0x11140000405,3540],[0x100a003001016015,0x1002d02b013007,0x11300054b80],[0x100302b02d006016,0x7005001015038,0x9140054c40,0x1535200000788,0x1b240054e49,0x11300000709],[0x100a02d01d02b016,0xd012025001015,0x15401000000c4,0x401400009c5,0x1b4c0000c46,0x11680000dd4,1050],[0x100303102d018007,0x15012006001036,0x39140055080,0x92c0000149,0x1130000040c],[0x102d02b01d016006,0x1202500100a003,0x71000551c0,0x1e2000009c5,0x152400006c9,1100],[0x1008004006015003,0x502e01b02b01a,0x1c0c0000082,0x14140000484,0x16240000787,0x2d580055249,0x10600000458],[0x100601e015004003,0x1202e02602b008,0xc100052840,0x161c0000b05,0x113000006c9,0x2d44000040c],[0x1008006015004003,0x2b01002a011,337728],[0x103201b01a01c015,0xd00c00700200b,0x15501000000c4,0x16280000ac9,0x1068000045a],[0x100301a01b006015,0xd00c00502600b,0x15551c0055480,0x11300000587,0x2b3c000040c,1814],[0x101d02b01e00d00a,0xb00200c001025,0xe2400003c9,0x1028000044a,0x304000009cd,0x39500000f11],[0x103601c01e011001,0xb003010009007,0xc0c0000082,0xe100000343,0xa1400003c4,0x155948000060f],[0x103400d002012004,0xb00100a026018,0x1b180055740,0xc280000706,0x2c2c000018a,0x2d30000020b,0x1561580000b8c,3291],[0x101802d02602e007,0xa00103d00d004,0x1c0c0055980,0x9140000e04,0x11180001445,0x3200000406,0x6280000489,0x82c000030a,0x15692c0000b0b,0x355c0000e4b],[0x103100403602d026,0x1002702a01b052,0xd180000445,0x1570180000286,0x3440000b8d,0x12540055c52,0x2c68000021a],[0x100401802600702d,0x300d00103602e,0x120c0055d40,0xc100000184,0xa1c0000205,0x113000006c9,0x157d600055e56],[0x103c00a002025008,0x1501d02a03f001,0xb240056080,0x628000048a,0x1c3000006cc,3290],[0x1015006012003004,0x1b02502e02b008,0x261c0000706,0x36300056187,0xd3c000030f,0x2d440000b10],[0x101201500d00c004,0x303d039002033,0x1571280055847,0x1589440055e4a],[0x102d00d002012004,0x1003002a00b01d,0x158d080055680,0x26200000446,0x532c0056488,0x157d300000b8c,0x64c0000313,0x8500000b14,0x546c0056256],[0x100200d02d012004,0x802c00600c026,0x1599040056540,0x161c0000947,0x10300000a8b,0x3d44000044c],[0x102601c00300200a,0xc00d027043001,0x159d240054dc4,0xe3400003cd,0x1038000044e,3346],[0x100500a00f003001,0xd00c00200b030,0x11140000405,0x39200053c47,0x343000001cc,0x1638000024d,0x183c005614e,3219],[0x2a03901000f003,0x143100004fa40,0x14f5040052f41,0x156b040054f01,0x15a5140056845],[0x3901c01100f003,0x143514004fb45],[0x101d00901200a001,0x39027016,355075],[0x100502701600a001,0x52036006026025,0x15a40800567c1,0x1c0800006c2,0x10140000a84,0x15b0180000445,0x15b444000024f,0x3b540000612,0x2d6800001d8],[0x1006015004008003,0xb02e02502b030,0x2380056d81,0x1b44000048f,0x1c440056951],[0x1030025012006005,0x4102b00203803b,0x3080056e41,0x33140000102,0x1c180000545,0xa1c00006c6,0x2d40000034f,0x35440000250,0x566c0000591],[0x1038002012005006,0x2d00900a001025,0x16180056f40,0xb2400000c8,0x82c000054b,0x1c3000006cc,3099],[0x103801601d012005,0x2a00100202d030,0x11180057042,0xa200000406,0x9500000dd0,5403],[0x100202d005012016,0x400900d006001,0x15cc080057140,0x2a2c0000d88,1100],[0x100201e01200b001,0xf00e00d00c003,0x11140000405,0x9340056c4d,0x1638000154e,3540]]
noncomputable def s0_hB9_2 : List (List Nat) := [[0x100801e00c00a004,0x200102e006012,0xf1000002c2,0x11140000384,0x154b240000405,0x15d150005734a],[0x103601801b01a005,0x2e01c02503002f,0xa080000042,0x43000000cc,0x26480000091,0x2a4c0000c52,0x11500001493,0x52540000414,0x38580057555,0x12600000198,0x1468000021a],[0x101c01b01a018005,0x1200b001003004,0x6100057703,0x8140000505,0x2e400000d90,0x95c0000b57,0x10600000458],[0x100a01d018007001,0x2d027036012009,0x15cd3c0056e04,0x1068000045a],[0x101b01a015008014,0x505003300900e,0x15741000574c2,0x3300057806,0x2c48000010c,0xf4c0000c52,0x10500000454,0xb540057855,0x6600000e16,1176],[0x100501401a01b008,0x1200b00203300f,0x15ec0c0057940,0x16240000184,0x592c00009c9,0x2d580000712,0xe5c0000c56,0x10600000458],[0x100e00300a009008,0xb00202a01d001,0xc200000348,0x1028000044a,0x15ed3c000094f,2447],[0x100b005003004001,0xd00c00200a012,0xf100000384,0x11140000405,3540],[0x101801d00a007001,0x9027012006,355264],[0x100702601c00a001,0x18009027,355008],[0x101a01b01c018005,0x200b004001003,0x12100057c80,0x141400004c4,0x7280000cc5,0x2d2c000024b,0x1130000040c,0x15f5600000d94],[0x101c00b01a007005,0x100201501b02d,0x15fc100057bc1,0x33140000505,0x363c0055e4e,0x53400057f4f,0x5a5c0058055,0x11680000259,1050],[0x100601a01802d005,0xc01500b00101b,0x14140058180,0x1609200000706,0x92c0000d88,0x1130000040c,470],[0x101802a011010005,0xa00b01c01b01d,0x14c9340057d4c,0x1601480055f4d],[0x101e01c01500200a,0xf00c00d00b001,0x11280000389,0x2648000040a,2514],[0x101501600a011003,0xd00c00200b001,0xf100000384,0x1c3c0000405,0x2b480000e12],[0x101800a002012006,0x2d02702c001025,0x1d180058340,0x152c00002c9,0x1b30000020b,0x306c000070c],[0x1002030008012006,0xe00c02603800d,0xf140058483,0x25240000a86,0x1b6000002d2,1816],[0x102501301d016012,0x1a00200a02d018,0x10400585c0,0x161b080000182,0x27140000b05,0x32200000108,0x11300000a8b,1036],[0x100301e00c00b001,0x1000f00e00a002,0x143f180000445,0x93400011cd,0x163800015ce,0x37500058752],[0x100800c01500b004,0xf00200a001006,0x11140000384,0x13b1180000405,0x2e280000786,0x15fd28005774a],[0x1030014015011010,0x1c02a05005401b,0x158c100051040,0x1621180058785,0xf340058107,0xb44005894f,363090],[0x101a03201c015014,0x2c00e00b03101b,0x5180000243,0x2440058950,0xd540058993,0xc5400001d5,0x115c00003d6,0x162d600000417],[0x102602501000f00a,0xb00201e003032,0xc200000348,0xe28000004a,0x160c2c005794b],[0x101e01c00c002001,0xf00e00a00b003,0x11140000405,0x9340000c0d],[0x100101100e00a009,0xb00201e00301c,0xc200000348,0x263000003ca,0x155630005494c],[0x100903400d00b001,0xe00200a00301e,0x101400003c4,0x35380000445,0x1248000058e],[0x101c01500f00200a,0xc00d03901e003,0xb400051440,0x11440000050,1041],[0x100c01100600d003,0x200b00100a015,0xf100000384,0x1405180000405,0x32240000707,3657],[0x101c00f008006002,0xa00101e004015,0xd3c0000e43,0xb40000030f,912],[0x101c00a01100d001,0xe00200b00301e,0xc1400003c4,0x9340000d0d],[0x101e01200e00b001,0xa00200d00c003,0x11140000405,2702],[0x100600801000c004,0x200a00101201e,0xf1000002c2,0x2a240000384],[0x101e01201000c001,0xf00e00200b003,0xa140000345,0x2a3400516c6],[0x101500e00600b004,0x200a001012008,0xc0c0000343,0x10140000445,0x1e18004f046,2698],[0x102a02501000d00a,0xf00b00201e003,0x1280000389,0x5b2c000030a,2509],[0x101e01201100c001,0xf00e00200b003,0xd140000285,0x9340000b4d],[0x101c00e00200a009,0x100c00d01e003,0x112800002c9,0x2630000040a,5900],[0x101e01200f00b001,0x200a00d00c003,0x11140000405,0x16380000f8e],[0x1201000f00b,0x141500004f240,0x1487000051840],[0x2a01000d002,0x141900004f340,0x1468000052240],[0x100302601100200a,0xd04f02705d01e,0x1624300051b40,0xf40000030f,0xb440000390,0x34480000051],[0x103000a00f00d001,0x200b00301e005,0x10140000304,0x141d180000445,0x1638005354e,353358],[0x102901302a030012,0x400600d002038,0x8400058c4e,0x162a4c00003d0,0x16296c0000458],[0x102a02601000200a,0xf00c00d01e003,0x1280000389,0x323000002ca,2509],[0x101e01200f00c001,0xd00a00200b003,0x11140000405,0x1638005370e,353934],[0x102a00e00d00a009,0xb00201e00301d,0xc240000049,0x1028000044a,0x5c2c000094b],[0x101e01201100b001,0xf00e00d00c003,0x2140000285,0x934005724d,362125]]
noncomputable def s0_h9 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s0_hB9_0
  | 1 => s0_hB9_1
  | 2 => s0_hB9_2
  | _ => []).getD (i % 64) []
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 171 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_0 : sp s0_chk9 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_1 : sp s0_chk9 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_2 : sp s0_chk9 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_3 : sp s0_chk9 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_4 : sp s0_chk9 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_5 : sp s0_chk9 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_6 : sp s0_chk9 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_7 : sp s0_chk9 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_8 : sp s0_chk9 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_9 : sp s0_chk9 16 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_10 : sp s0_chk9 16 160 := span_ok (by decide +kernel)
private theorem s0_C9 : sp s0_chk9 176 0 := (range_split s0_C9_0 (range_split s0_C9_1 (range_split s0_C9_2 (range_split s0_C9_3 (range_split s0_C9_4 (range_split s0_C9_5 (range_split s0_C9_6 (range_split s0_C9_7 (range_split s0_C9_8 (range_split s0_C9_9 s0_C9_10))))))))))
theorem s0_I9 : LevelNF true s0_T 9 176 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stB10_0 : List (Nat × Nat) := [(0x4003002001007,90117),(0x4003013002001,90117),(0x400300200104b,90117),(0x4003002001008,90117),(0x407a003002001,90117),(0x4003002001074,90117),(0x400300200101e,90117),(0x400300200107c,90117),(0x400c003002001,90117),(0x400300200101d,90117),(0x4003002001077,90117),(0x40030bb002001,90117),(0xe004003002001,90117),(0x40030020010bc,90117),(0x40030bd002001,90117),(0x5004003002001,90302),(0x40030020010bf,90117),(0x400301f002001,90117),(0x5004003002001,90304),(0x40030020010c1,90117)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stB10_0.getD i (0,0))
noncomputable def s0_hB10_0 : List (List Nat) := [[0x100d00b002003001,0x1001100e00f00c,0x138d00004e240,0x138f04004e2c1,0x139508004e442,0x13970c004e4c3,0x139610004e484,0x139814004e505,0x139d18004e646,0x138918004e7c6,0x13a11c004e2c6,0x13ab20004e9c7,0x13a224004ebc8,0x13ac28004ea09,0x13a92c004ec0a,0x13a330004eb4b,0x13aa34004e94c,0x13a438004eb8d,0x13b13c004e98e,0x13ba3c004ed4f,0x13bd40004ef0f,0x13c740004f050,0x13c944004f210,0x13d144004f391,0x13ca48004f511,0x13d348004f352,0x13bf4c004f492,0x13c54c004f0d3,0x13b250004f193,0x13b950004ed94,323284],[0x100d00b00201e00a,0x1001100e00f00c,0x139d00004e640,0x13d500004e7c0,0x138f04004f5c0,0x13d908004f5c1,0x13e10c004f802,0x13da10004f983,0x13e214004f7c4,0x138d18004f945,0x13e31c004f546,0x13db20004fa07,0x13e424004f788,0x13dc28004f9c9,0x13e92c004f74a,0x13eb30004fc0b,0x13ea34004fb8c,0x13ec38004fbcd,0x13f13c004fb4e,0x13fa3c004fd4f,0x13fd40004ff0f,0x1407400050050,0x1409440050210,0x1411440050391,0x140a480050511,0x1413480050352,0x13ff4c0050492,0x14054c00500d3,0x13f2500050193,0x13f950004fd94,327380],[0x100d00b00201e001,0x1001100e00f00c,0x141500004e240,0x141904004f541,0x1421080050742,0x14290c0050943,0x1422100050784,0x142a140050985,0x13d518004e246,0x1431180050b46,0x14351c0050cc6,0x143d200050e47,0x1436240051048,0x143e280050e89,0x14452c005108a,0x144d30005130b,0x144634005148c,0x144e3800512cd,0x14553c005144e,0x145e3c005164f,0x146540005190f,0x146f400051a50,0x1471440051c10,0x1479440051d91,0x1472480052011,0x147f480051d52,0x14814c0051e92,0x14894c0052153,0x1456500052293,0x145d500051694,334036],[0x100b01201c001002,0x1000f00e00d00c,0x1494040052341,0x13d9180000445,0x14951c00513c6,0x149d2400526c8,0x14a5300052909,0x14ad340052a4c,0x14b7340052c4d,0x14bd480052e8d,340178],[0x101c00a01200200b,0x1100e00f00c00d,0x143500004e840,0x149e100052541,0x14c91400531c4,0x14d11c00533c7,0x14d9240053609,0x14e22400537c9,0x14e928005394a,0x10440053c11,0x14f5500053c51,343636],[0x101102a01c003010,0xf00c00d00b002,0x1502000053f40,0x13dd180000384,0x14e91c0051446,0x1509200054147,0x1512200054348,0x15192c0054548,0x151d30005314c,0x15253c005484e,346703],[0x100c01201e03900d,0x1000f00e00200b,0x1532000054b40,0x13a5180000445,0x14a91c0050ec6,0x1539280054d47,0x1541280054f4a,0x15492c005520a,0x14a138005488c,0x154d3c005474e,0x1555440055451],[0x100c01203900100d,0x1000f00e00b002,0x15600400556c1,0x1568080055902,0x13e1180000445,0x154b1c00511c6,0x156d280055a48,0x15752c0055d0a,0x14b0380055e4b,0x150938005354e,0x157d440054e8e,352337],[0x101c01e01200200b,0x1100e00f00c00d,0x143f00004ea40,0x158b080056142,0x14da100052c84,0x15401000543c4,0x1591140056345,0x1570240055ac6,0x15192800565c9,0x1599500000411,354132],[0x101102a01c001010,0xf00c00d00b002,0x15a80400568c1,0x13e5180000384,0x14c91c0051246,0x15a9200056548,0x15912c0056b4a,0x14b5300056c4b,0x151130005374c,0x15b53c005504c,0x15bd440056e4f],[0x100b01201e01c002,0x1000f00e00d00c,0x15c8000057040,0x13ad180000445,0x15792000510c6,0x14b9240057248,0x1517240053849,0x15b02c0055149,0x157134005264c,0x15cd480056acd,357586],[0x103901201c00d002,0x1101000f00e00b,0x13f100004ec40,0x1457000051540,783],[0x101c03900c00200b,0x1001100e00f,0x13f500004ed40,0x145b000051640,0x15d50c00553c1,0x14f61000576c3,0x159c1400549c4,0x154d1c0056d45,0x15d92000575c8,0x15b7240056689,0x1525280053e0a,0x15de40005780e,358484],[0x102a03901c01000f,0xe00d00c00200b,0x15ea000057940,0x15f4040057bc1,0x13f918004ee46,0x1461180051746,0x152c1c0053e47,0x15bc2c005674b],[0x100c03901c00f002,0xe01101000b00d,0x13fd00004ef40,0x1483000051940,0x15fb040057d41,0x1603180057f46],[0x101c01200e00200b,0x1001100c00d02a,0x140100004f040,0x1487000051a40,0x160b100058144,0x16112400583c9],[0x102a01201c01000d,0xc00f00e00200b,0x161a000058540,0x16240400587c1,0x1629080058a02,0x140518004f146,0x146d180052246],[0x100c02a012011002,0x1000b00f00e00d,0x140900004f240,0x1474000051c40,0x1632040058b41,0x15cf0c0055f43,0x1554100052f84,0x1630180056f45,0x15c01c0058cc6,0x1551200052fc8,0x15ce240056009,0x163548005780f,358228],[0x102a03901200e00c,0x1001100d00b002,0x140d00004f340,0x1478000051d40],[0x101c01202a010002,0xb00f00e00d00c,0x163e000058e40,0x16480400590c1,0x141118004f446,0x147d180051e46,0x15d1200056048,0x155530005304c]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hB10_0.getD i []
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 176 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10_0 : sp s0_chk10 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10_1 : sp s0_chk10 4 16 := span_ok (by decide +kernel)
private theorem s0_C10 : sp s0_chk10 20 0 := (range_split s0_C10_0 s0_C10_1)
theorem s0_I10 : LevelNF true s0_T 10 20 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
noncomputable def s0_stB11_0 : List (Nat × Nat) := [(0x5004003002001,22)]
noncomputable def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stB11_0.getD i (0,0))
noncomputable def s0_hB11_0 : List (List Nat) := [[0,0x138d00004e240,0x139300004e440,0x139904004e541,0x13a304004e801,0x13ab08004e942,0x13b308004eb82,0x139a0c004e583,0x13a40c004e7c3,0x13ac10004e984,0x13b410004eb44,0x13a914004e9c5,0x13b114004ec05,0x139b18004e5c6,0x13a118004e786,0x13aa1c004ea07,0x13b21c004ebc7,0x139c20004e608,0x13a220004e748,0x13b924004ed49,0x13c024004ef89,0x13c528004f04a,0x13cc28004f2ca,0x13d22c004f34b,0x13d82c004f54b,0x13d130004f38c,0x13d630004f5cc,0x13c734004f0cd,0x13ca34004f24d,0x13ba38004ed8e,0x13bf38004ef4e]]
noncomputable def s0_h11 (i : Nat) : List Nat := s0_hB11_0.getD i []
noncomputable def s0_chk11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 20 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C11 : sp s0_chk11 1 0 := span_ok (by decide +kernel)
theorem s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
theorem s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def s26_T : Nat := 0xe888a080e888a080
def s26_R : List Nat := [0, 1, 2, 3, 4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_L : LowN false s26_R s26_T 7 := lower_down s1_L

def s47_T : Nat := 0xfee8eae8fee8eae8
def s47_R : List Nat := [0, 1, 2, 3, 4]
def s47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_L : LowN false s47_R s47_T 8 := lower_down s22_L

def s49_T : Nat := 0xfee8fee8fee8fee8
def s49_R : List Nat := [0, 1, 2, 3]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_L : LowN false s49_R s49_T 7 := lower_down s24_L

def s48_T : Nat := 0xfeeafeeafeeafeea
def s48_R : List Nat := [0, 1, 2, 3]
def s48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_L : LowN false s48_R s48_T 5 := lower_down s23_L

def s35_T : Nat := 0xe8e8e8e8e8e8e8e8
def s35_R : List Nat := [0, 1, 2]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_L : LowN false s35_R s35_T 4 := lower_down s10_L

def s37_T : Nat := 0xe888e888e888e888
def s37_R : List Nat := [0, 1, 2, 3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_L : LowN false s37_R s37_T 5 := lower_down s12_L

def s44_T : Nat := 0xe8a8e880e8a8e880
def s44_R : List Nat := [0, 1, 2, 3, 4]
def s44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_L : LowN false s44_R s44_T 8 := lower_down s19_L

def s46_T : Nat := 0xe880e880e880e880
def s46_R : List Nat := [0, 1, 2, 3]
def s46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 7 := lower_down s21_L

def s34_T : Nat := 0xe8a8e8a8e8a8e8a8
def s34_R : List Nat := [0, 1, 2, 3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_L : LowN false s34_R s34_T 5 := lower_down s9_L

def s41_T : Nat := 0xeae8eae8eae8eae8
def s41_R : List Nat := [0, 1, 2, 3]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
theorem s41_L : LowN false s41_R s41_T 5 := lower_down s16_L

def s38_T : Nat := 0xfeeefae8feeefae8
def s38_R : List Nat := [0, 1, 2, 3, 4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 7 := lower_down s13_L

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
noncomputable def s5_stB3_0 : List (Nat × Nat) := [(0x4003002001,0)]
noncomputable def s5_st3 (i : Nat) : List Nat := getW swAt (s5_stB3_0.getD i (0,0))
noncomputable def s5_hB3_0 : List (List Nat) := [[]]
noncomputable def s5_h3 (i : Nat) : List Nat := s5_hB3_0.getD i []
noncomputable def s5_chk3 (j : Nat) : Bool := stOKF true s5_T s5_t 2 0 s5_st2 (s5_st3 j) (s5_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s5_C3 : sp s5_chk3 1 0 := span_ok (by decide +kernel)
theorem s5_I3 : LevelNF true s5_T 3 1 s5_st3 := levelStepF s5_B s5_W s5_I2 s5_C3
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchF s5_B s5_I3 (by omega) (by decide +kernel)

def s30_T : Nat := 0xeac8eac8eac8eac8
def s30_R : List Nat := [0, 1, 2, 3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_L : LowN false s30_R s30_T 4 := lower_down s5_L

def s25_T : Nat := 0xfee8eae8eec88880
def s25_R : List Nat := [0, 1, 2, 3, 4, 5]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN false s25_R s25_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s25_B s26_B s26_L (by decide +kernel)
theorem s25_S1 : SliceN false s25_R s25_T (0xf0f0f0f0f0f0f0f0,8,[1, 0, 5, 4, 3]) := mkSlice (w:=4) s25_B s47_B s47_L (by decide +kernel)
theorem s25_S2 : SliceN false s25_R s25_T (0xf000f000f000f000,7,[0, 1, 4, 5]) := mkSlice (w:=12) s25_B s49_B s49_L (by decide +kernel)
theorem s25_S3 : SliceN false s25_R s25_T (0xf0f00000f0f00000,5,[1, 0, 3, 5]) := mkSlice (w:=20) s25_B s48_B s48_L (by decide +kernel)
theorem s25_S4 : SliceN false s25_R s25_T (0x3333333333333333,7,[0, 3, 5, 2, 4]) := mkSlice (w:=0) s25_B s26_B s26_L (by decide +kernel)
theorem s25_S5 : SliceN false s25_R s25_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S6 : SliceN false s25_R s25_T (0x3030000030300000,4,[0, 3, 5]) := mkSlice (w:=20) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S7 : SliceN false s25_R s25_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s25_B s37_B s37_L (by decide +kernel)
theorem s25_S8 : SliceN false s25_R s25_T (0xa0a00000a0a,4,[1, 3, 5]) := mkSlice (w:=1) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S9 : SliceN false s25_R s25_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s25_B s49_B s49_L (by decide +kernel)
theorem s25_S10 : SliceN false s25_R s25_T (0xffffffff,8,[1, 0, 4, 3, 2]) := mkSlice (w:=0) s25_B s44_B s44_L (by decide +kernel)
theorem s25_S11 : SliceN false s25_R s25_T (0xffff0000ffff,8,[0, 1, 5, 2, 3]) := mkSlice (w:=0) s25_B s44_B s44_L (by decide +kernel)
theorem s25_S12 : SliceN false s25_R s25_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S13 : SliceN false s25_R s25_T (0xcc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S14 : SliceN false s25_R s25_T (0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s25_B s44_B s44_L (by decide +kernel)
theorem s25_S15 : SliceN false s25_R s25_T (0xf0f0f0f,7,[0, 1, 3, 4]) := mkSlice (w:=0) s25_B s46_B s46_L (by decide +kernel)
theorem s25_S16 : SliceN false s25_R s25_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S17 : SliceN false s25_R s25_T (0xff00ff00ff00ff,8,[1, 0, 2, 5, 4]) := mkSlice (w:=0) s25_B s44_B s44_L (by decide +kernel)
theorem s25_S18 : SliceN false s25_R s25_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s25_B s46_B s46_L (by decide +kernel)
theorem s25_S19 : SliceN false s25_R s25_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s25_B s47_B s47_L (by decide +kernel)
theorem s25_S20 : SliceN false s25_R s25_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S21 : SliceN false s25_R s25_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S22 : SliceN false s25_R s25_T (0xff00ff00ff00ff00,8,[0, 1, 4, 5, 2]) := mkSlice (w:=8) s25_B s47_B s47_L (by decide +kernel)
theorem s25_S23 : SliceN false s25_R s25_T (0xff000000ff0000,5,[1, 0, 2, 5]) := mkSlice (w:=16) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S24 : SliceN false s25_R s25_T (0xffff0000ffff0000,8,[1, 0, 3, 2, 5]) := mkSlice (w:=16) s25_B s47_B s47_L (by decide +kernel)
theorem s25_S25 : SliceN false s25_R s25_T (0xc0c0c0c0c0c0c0c,5,[0, 3, 4, 5]) := mkSlice (w:=2) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S26 : SliceN false s25_R s25_T (0xffff0000,5,[1, 0, 3, 2]) := mkSlice (w:=16) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S27 : SliceN false s25_R s25_T (0xf000f000f000f0,5,[1, 0, 5, 4]) := mkSlice (w:=4) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S28 : SliceN false s25_R s25_T (0xf000f000f000f00,5,[0, 1, 4, 5]) := mkSlice (w:=8) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S29 : SliceN false s25_R s25_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S30 : SliceN false s25_R s25_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S31 : SliceN false s25_R s25_T (0xf0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S32 : SliceN false s25_R s25_T (0xaaaaaaaaaaaaaaaa,7,[1, 3, 5, 2, 4]) := mkSlice (w:=1) s25_B s38_B s38_L (by decide +kernel)
theorem s25_S33 : SliceN false s25_R s25_T (0xcccccccccccccccc,7,[0, 2, 4, 3, 5]) := mkSlice (w:=2) s25_B s38_B s38_L (by decide +kernel)
theorem s25_S34 : SliceN false s25_R s25_T (0x3000300030003000,4,[0, 4, 5]) := mkSlice (w:=12) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S35 : SliceN false s25_R s25_T (0xf0f000000000000,4,[0, 1, 3]) := mkSlice (w:=48) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S36 : SliceN false s25_R s25_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S37 : SliceN false s25_R s25_T (0xcccc0000cccc,5,[0, 2, 5, 3]) := mkSlice (w:=2) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S38 : SliceN false s25_R s25_T (0xaa00aa00aa00aa,5,[1, 2, 5, 4]) := mkSlice (w:=1) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S39 : SliceN false s25_R s25_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S40 : SliceN false s25_R s25_T (0xc0c0c0c,4,[0, 3, 4]) := mkSlice (w:=2) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S41 : SliceN false s25_R s25_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S42 : SliceN false s25_R s25_T (0xff000000ff00,5,[0, 1, 5, 2]) := mkSlice (w:=8) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S43 : SliceN false s25_R s25_T (0xf0f0f0f0,5,[1, 0, 4, 3]) := mkSlice (w:=4) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S44 : SliceN false s25_R s25_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S45 : SliceN false s25_R s25_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S46 : SliceN false s25_R s25_T (0xf000f000,4,[0, 1, 4]) := mkSlice (w:=12) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S47 : SliceN false s25_R s25_T (0xf0000000f000,4,[0, 1, 5]) := mkSlice (w:=12) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S48 : SliceN false s25_R s25_T (0x2222222222222222,4,[3, 5, 2, 4]) := mkSlice (w:=1) s25_B s30_B s30_L (by decide +kernel)
theorem s25_S49 : SliceN false s25_R s25_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) s25_B s30_B s30_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,4,3,5])
  | 1 => (0xf0f0f0f0f0f0f0f0,8,[1,0,5,4,3])
  | 2 => (0xf000f000f000f000,7,[0,1,4,5])
  | 3 => (0xf0f00000f0f00000,5,[1,0,3,5])
  | 4 => (0x3333333333333333,7,[0,3,5,2,4])
  | 5 => (0x5000500050005000,4,[1,4,5])
  | 6 => (0x3030000030300000,4,[0,3,5])
  | 7 => (0x5555555500000000,5,[1,2,3,4])
  | 8 => (0xa0a00000a0a,4,[1,3,5])
  | 9 => (0xffff000000000000,7,[0,1,2,3])
  | 10 => (0xffffffff,8,[1,0,4,3,2])
  | 11 => (0xffff0000ffff,8,[0,1,5,2,3])
  | 12 => (0x5500550000000000,4,[1,2,4])
  | 13 => (0xcc00cc,4,[0,2,4])
  | 14 => (0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5])
  | 15 => (0xf0f0f0f,7,[0,1,3,4])
  | 16 => (0x5555000000000000,4,[1,2,3])
  | 17 => (0xff00ff00ff00ff,8,[1,0,2,5,4])
  | 18 => (0xff000000ff,7,[0,1,2,5])
  | 19 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 20 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 21 => (0xff00000000,4,[0,1,2])
  | 22 => (0xff00ff00ff00ff00,8,[0,1,4,5,2])
  | 23 => (0xff000000ff0000,5,[1,0,2,5])
  | 24 => (0xffff0000ffff0000,8,[1,0,3,2,5])
  | 25 => (0xc0c0c0c0c0c0c0c,5,[0,3,4,5])
  | 26 => (0xffff0000,5,[1,0,3,2])
  | 27 => (0xf000f000f000f0,5,[1,0,5,4])
  | 28 => (0xf000f000f000f00,5,[0,1,4,5])
  | 29 => (0xf0000000f0,4,[0,1,5])
  | 30 => (0x3333333300000000,5,[0,2,3,4])
  | 31 => (0xf0f0000,4,[0,1,3])
  | 32 => (0xaaaaaaaaaaaaaaaa,7,[1,3,5,2,4])
  | 33 => (0xcccccccccccccccc,7,[0,2,4,3,5])
  | 34 => (0x3000300030003000,4,[0,4,5])
  | 35 => (0xf0f000000000000,4,[0,1,3])
  | 36 => (0xa0a0a0a,4,[1,3,4])
  | 37 => (0xcccc0000cccc,5,[0,2,5,3])
  | 38 => (0xaa00aa00aa00aa,5,[1,2,5,4])
  | 39 => (0xaa000000aa,4,[1,2,5])
  | 40 => (0xc0c0c0c,4,[0,3,4])
  | 41 => (0x3333000000000000,4,[0,2,3])
  | 42 => (0xff000000ff00,5,[0,1,5,2])
  | 43 => (0xf0f0f0f0,5,[1,0,4,3])
  | 44 => (0xcc000000cc,4,[0,2,5])
  | 45 => (0xf000f00,4,[0,1,4])
  | 46 => (0xf000f000,4,[0,1,4])
  | 47 => (0xf0000000f000,4,[0,1,5])
  | 48 => (0x2222222222222222,4,[3,5,2,4])
  | 49 => (0x4444444444444444,4,[2,4,3,5])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 50, SliceN false s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
  · exact s25_S3
  · exact s25_S4
  · exact s25_S5
  · exact s25_S6
  · exact s25_S7
  · exact s25_S8
  · exact s25_S9
  · exact s25_S10
  · exact s25_S11
  · exact s25_S12
  · exact s25_S13
  · exact s25_S14
  · exact s25_S15
  · exact s25_S16
  · exact s25_S17
  · exact s25_S18
  · exact s25_S19
  · exact s25_S20
  · exact s25_S21
  · exact s25_S22
  · exact s25_S23
  · exact s25_S24
  · exact s25_S25
  · exact s25_S26
  · exact s25_S27
  · exact s25_S28
  · exact s25_S29
  · exact s25_S30
  · exact s25_S31
  · exact s25_S32
  · exact s25_S33
  · exact s25_S34
  · exact s25_S35
  · exact s25_S36
  · exact s25_S37
  · exact s25_S38
  · exact s25_S39
  · exact s25_S40
  · exact s25_S41
  · exact s25_S42
  · exact s25_S43
  · exact s25_S44
  · exact s25_S45
  · exact s25_S46
  · exact s25_S47
  · exact s25_S48
  · exact s25_S49
def s25_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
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
  | 10 => (10,[(0,0,1)])
  | 11 => (11,[(0,0,1)])
  | 12 => (12,[])
  | 13 => (13,[])
  | 14 => (14,[(0,0,1)])
  | 15 => (15,[])
  | 16 => (15,[(0,0,1)])
  | 17 => (16,[])
  | 18 => (17,[(0,0,1)])
  | 19 => (18,[(0,0,1)])
  | 20 => (17,[(0,0,1),(0,5,2)])
  | 21 => (19,[(1,0,1)])
  | 22 => (19,[(1,0,2)])
  | 23 => (18,[])
  | 24 => (19,[(1,1,2)])
  | 25 => (20,[])
  | 26 => (21,[])
  | 27 => (22,[(1,0,1)])
  | 28 => (23,[])
  | 29 => (22,[(1,0,2)])
  | 30 => (24,[(1,0,2)])
  | 31 => (22,[(1,1,2)])
  | 32 => (25,[])
  | 33 => (26,[])
  | 34 => (27,[])
  | 35 => (1,[(1,1,2)])
  | 36 => (1,[(1,0,2)])
  | 37 => (28,[])
  | 38 => (29,[])
  | 39 => (30,[])
  | 40 => (31,[])
  | 41 => (32,[])
  | 42 => (33,[])
  | 43 => (34,[])
  | 44 => (35,[])
  | 45 => (1,[(1,0,1)])
  | 46 => (36,[])
  | 47 => (2,[(1,0,1)])
  | 48 => (9,[(1,0,2)])
  | 49 => (37,[])
  | 50 => (10,[(0,1,2)])
  | 51 => (17,[(0,1,2)])
  | 52 => (38,[])
  | 53 => (14,[(0,0,2)])
  | 54 => (39,[])
  | 55 => (40,[])
  | 56 => (10,[(0,0,2)])
  | 57 => (2,[(1,1,3)])
  | 58 => (2,[(1,2,3)])
  | 59 => (24,[(1,0,1)])
  | 60 => (2,[(1,0,2)])
  | 61 => (9,[(1,1,3)])
  | 62 => (9,[(1,1,2)])
  | 63 => (2,[(1,0,3)])
  | _ => (0,[])
def s25_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (2,[(1,1,2)])
  | 1 => (14,[(0,0,1),(0,5,2)])
  | 2 => (14,[(0,0,2),(0,0,1)])
  | 3 => (17,[(0,1,2),(0,0,1)])
  | 4 => (41,[])
  | 5 => (18,[(0,0,3),(0,0,1)])
  | 6 => (42,[])
  | 7 => (9,[(1,2,3)])
  | 8 => (18,[(0,2,3)])
  | 9 => (43,[])
  | 10 => (14,[(0,1,2)])
  | 11 => (18,[(0,0,2)])
  | 12 => (44,[])
  | 13 => (9,[(1,0,1)])
  | 14 => (15,[(0,0,3)])
  | 15 => (15,[(0,0,2)])
  | 16 => (15,[(0,1,3)])
  | 17 => (18,[(0,1,2)])
  | 18 => (1,[(1,0,1),(1,5,2)])
  | 19 => (15,[(0,2,3)])
  | 20 => (19,[(1,1,2),(1,0,1)])
  | 21 => (1,[(1,0,2),(1,0,1)])
  | 22 => (2,[(1,1,3),(1,0,1)])
  | 23 => (18,[(0,0,3)])
  | 24 => (24,[(1,1,2)])
  | 25 => (15,[(0,1,2)])
  | 26 => (2,[(1,1,3),(1,0,3)])
  | 27 => (18,[(0,1,3)])
  | 28 => (18,[(0,0,2),(0,4,3)])
  | 29 => (18,[(0,1,2),(0,0,2)])
  | 30 => (45,[])
  | 31 => (15,[(0,0,1),(0,0,2)])
  | 32 => (15,[(0,1,2),(0,0,2)])
  | 33 => (9,[(1,0,3)])
  | 34 => (9,[(1,0,2),(1,4,3)])
  | 35 => (2,[(1,1,2),(1,4,3)])
  | 36 => (22,[(1,0,1),(1,1,2)])
  | 37 => (46,[])
  | 38 => (2,[(1,2,3),(1,1,3)])
  | 39 => (15,[(0,0,2),(0,2,3)])
  | 40 => (15,[(0,0,2),(0,4,3)])
  | 41 => (18,[(0,1,2),(0,4,3)])
  | 42 => (14,[(0,1,2),(0,0,1)])
  | 43 => (47,[])
  | 44 => (9,[(1,1,3),(1,2,3)])
  | 45 => (48,[])
  | 46 => (49,[])
  | _ => (0,[])
def s25_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) :=
  match i / 64 with
  | 0 => s25_cAt_0 (i % 64)
  | 1 => s25_cAt_1 (i % 64)
  | _ => (0,[])
def s25_cutAt (i : Nat) : CutV := mkCutF false s25_zAt (s25_cAt i)
def s25_kwAt_0 : Nat → KwD
  | 0 => (26,21,24,7,18,25)
  | 1 => (25,3,17,11,9,19)
  | 2 => (22,3,18,7,6,19)
  | 3 => (25,42,24,11,9,26)
  | 4 => (19,42,50,35,3,26)
  | 5 => (35,21,49,19,3,37)
  | 6 => (60,3,44,19,28,35)
  | 7 => (22,44,52,38,6,60)
  | 8 => (26,21,24,22,18,25)
  | 9 => (37,28,36,25,3,60)
  | 10 => (37,28,36,25,21,60)
  | 11 => (22,56,20,26,18,60)
  | 12 => (35,28,50,25,3,60)
  | 13 => (11,52,14,37,3,60)
  | 14 => (41,14,40,7,9,38)
  | 15 => (11,17,9,19,3,25)
  | 16 => (60,21,52,25,28,37)
  | 17 => (22,9,21,7,6,25)
  | 18 => (22,44,20,38,42,60)
  | 19 => (7,50,6,35,3,22)
  | 20 => (41,6,44,7,9,38)
  | 21 => (22,9,28,11,6,25)
  | 22 => (11,18,10,19,3,26)
  | 23 => (19,14,18,11,3,22)
  | 24 => (35,13,17,7,3,41)
  | 25 => (41,28,40,25,9,60)
  | 26 => (60,3,52,11,28,35)
  | 27 => (60,3,56,7,44,19)
  | 28 => (7,56,13,26,3,60)
  | 29 => (37,3,33,7,5,35)
  | 30 => (7,49,5,19,3,37)
  | 31 => (26,33,56,35,18,41)
  | 32 => (11,52,9,38,3,60)
  | 33 => (7,56,6,25,3,60)
  | 34 => (35,28,33,26,3,60)
  | 35 => (19,13,21,7,3,25)
  | 36 => (19,44,18,37,3,60)
  | 37 => (26,3,18,11,10,19)
  | 38 => (7,49,21,19,3,37)
  | 39 => (60,9,6,25,28,11)
  | 40 => (60,9,14,25,28,11)
  | 41 => (26,44,24,38,42,60)
  | 42 => (37,50,36,19,33,38)
  | 43 => (38,13,36,7,6,37)
  | 44 => (35,52,44,37,33,60)
  | 45 => (19,56,28,26,18,60)
  | 46 => (38,3,42,7,14,19)
  | 47 => (22,33,52,35,18,37)
  | 48 => (37,3,49,7,21,35)
  | 49 => (37,42,36,35,33,38)
  | 50 => (11,21,9,7,3,25)
  | 51 => (11,21,13,7,3,25)
  | 52 => (26,9,24,7,14,25)
  | 53 => (26,9,24,11,14,25)
  | 54 => (37,6,36,7,13,38)
  | 55 => (38,3,34,7,6,35)
  | 56 => (7,42,6,11,3,38)
  | 57 => (60,6,24,38,44,22)
  | 58 => (60,9,36,25,28,41)
  | 59 => (11,33,9,19,3,41)
  | 60 => (60,6,44,22,28,38)
  | 61 => (60,9,44,25,28,41)
  | 62 => (7,42,14,11,3,38)
  | 63 => (19,42,18,35,3,22)
  | _ => (0,0,0,0,0,0)
def s25_kwAt_1 : Nat → KwD
  | 0 => (35,9,33,7,3,41)
  | 1 => (35,28,56,19,3,60)
  | 2 => (60,18,56,22,36,26)
  | 3 => (60,18,56,22,52,26)
  | 4 => (7,56,6,26,3,60)
  | 5 => (60,33,56,37,52,41)
  | 6 => (22,44,50,37,6,60)
  | 7 => (41,52,44,37,33,60)
  | 8 => (41,28,49,25,5,60)
  | 9 => (22,56,28,26,18,60)
  | 10 => (11,28,3,25,9,7)
  | 11 => (38,21,36,22,6,37)
  | 12 => (41,28,56,25,5,60)
  | 13 => (25,42,24,41,9,26)
  | 14 => (22,44,52,38,42,60)
  | 15 => (41,3,17,11,9,35)
  | 16 => (25,44,24,37,13,60)
  | 17 => (7,33,13,35,3,37)
  | 18 => (25,52,28,37,49,60)
  | 19 => (22,44,52,38,14,60)
  | 20 => (41,3,33,11,9,35)
  | _ => (0,0,0,0,0,0)
def s25_kwAt (i : Nat) : KwD :=
  match i / 64 with
  | 0 => s25_kwAt_0 (i % 64)
  | 1 => s25_kwAt_1 (i % 64)
  | _ => (0,0,0,0,0,0)
def s25_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | 2 => [0,2,4]
  | 3 => [0,2,3,4,2,3,2]
  | _ => []
def s25_t : FTabs := ⟨111, s25_cutAt, [7,11,19,22,25,26,35,37,38,41,60], 85, s25_kwAt, 4, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP false s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 85 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s25_st4 (_ : Nat) : List Nat := []
theorem s25_I4 : LevelNF false s25_T 4 0 s25_st4 := by intro j hj; omega
noncomputable def s25_stB5_0 : List (Nat × Nat) := [(0x6401b0020b6,0),(0x4f0e70b7001,0)]
noncomputable def s25_st5 (i : Nat) : List Nat := getW swAt (s25_stB5_0.getD i (0,0))
noncomputable def s25_hB5_0 : List (List Nat) := [[0xd009007],[0xe009007]]
noncomputable def s25_h5 (i : Nat) : List Nat := s25_hB5_0.getD i []
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF false s25_T s25_t 4 0 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5 : sp s25_chk5 2 0 := span_ok (by decide +kernel)
theorem s25_I5 : LevelNF false s25_T 5 2 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_stB6_0 : List (Nat × Nat) := [(0x40e806b002001,22),(0xe900300200107c,323606),(0x640030ea002001,835588),(0x500401b0020b6,0),(0x3d06407a0020b6,0),(0x4f0eb01f002001,0),(0x4f0e701f002001,0),(0xec00401c003001,0),(0x4f0ed02a00207c,0),(0xed0ee00300207c,79),(0x4f0ee00300207c,0),(0x6407a0ef0020b6,22),(0xcc0640030f0001,0),(0xd0f201f0f1001,90117),(0x50640f30020b6,22),(0x160640820020b6,0),(0x1600e0ec0f4001,0),(0x40f60090010f5,323589),(0x50040b70f7001,79),(0x640030f90020f8,22),(0x401f0fa002001,5),(0x40fb0030020f5,79),(0x40fc003002001,79)]
noncomputable def s25_st6 (i : Nat) : List Nat := getW swAt (s25_stB6_0.getD i (0,0))
noncomputable def s25_hB6_0 : List (List Nat) := [[],[28716],[36911],[0xd008007,320073],[0xd009007,320072],[0x6009007,320131],[36871,320324],[57353,320389],[53257,320449],[0x2f00900e00d],[0x2f00e00d,128135],[0x1006004012009007,13],[57357,130564],[0xd00600e,130881],[36871,0x7d104001ff80,130946],[0x900d007004],[57353],[36871,131658],[36871,0x7df14001f641,131275],[0x2600700d,0x7d4280020547],[28678,0x7d81800205c2,128521],[0x4700e009,0x80320001f7c4],[57353,0x803200020244,128973]]
noncomputable def s25_h6 (i : Nat) : List Nat := s25_hB6_0.getD i []
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF false s25_T s25_t 5 2 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_0 : sp s25_chk6 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_1 : sp s25_chk6 7 16 := span_ok (by decide +kernel)
private theorem s25_C6 : sp s25_chk6 23 0 := (range_split s25_C6_0 s25_C6_1)
theorem s25_I6 : LevelNF false s25_T 6 23 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
noncomputable def s25_stB7_0 : List (Nat × Nat) := [(0x40fe0fd002001,90117),(0x40ff003002001,90117),(0x4038003002001,1048581),(0x4101003002001,1048581),(0x10200301f002001,1060869),(0x4038003002001,1060869),(0x102003104002001,1060869),(0x10500301f002001,90374),(0x4038003002001,90375),(0x102108003002001,90117),(0x4109003002001,5),(0x410a003002001,5),(0x510502a002001,22),(0x410b02a002001,90117),(0x400306b002001,90374),(0x4026021002008,90117),(0x4003017002001,90117),(0x4003021002020,90117),(0x4003015002014,90117),(0x410c003002001,90117),(0x402606b002001,90117),(0x10200310e10d001,90117),(0x400310e10f001,90117),(0x4110003002001,90117),(0x4110003002001,249861),(0x4080003013007,90117),(0x40030130a1007,90117),(0x4038003002001,1118213),(0x4038003002001,1122309),(0x411302a002001,323589),(0x11400402a002001,90117),(0x400308709d007,90117),(0x4038003087001,90117),(0x4038003002001,249861),(0x4115003002001,249861),(0x4038003002001,148),(0x40380030020b6,90117),(0x1140040030020b6,90117),(0x1140640030020b6,90117),(0x51140030020b6,22),(0x400301f002001,323860),(0x40320030020df,90117),(0x117004116002001,90117),(0x4038003002118,90117),(0x4038003002001,1150981),(0x11a004003002001,90117),(0x4003013066014,90117),(0x400311b002014,614405),(0x400311b002014,1163269),(0x400311d002014,90117),(0x400311e002014,90117),(0x407d040002001,90117),(0x40e8040002001,90117),(0x411f003002001,90117),(0x411f02a002001,90117),(0x75003042002001,22),(0x402a042002001,90117),(0x67003120002001,90117),(0x4121003002001,249861),(0x4121003002001,5),(0x5004122002001,61),(0x4123003002001,22),(0x64088124002001,90117),(0x4003042002001,249861)]
noncomputable def s25_stB7_1 : List (Nat × Nat) := [(0x4125003002001,90117),(0x4126042002001,90117),(0x4127042002001,90117),(0x4129128002001,90117),(0x412a003002001,90117),(0x512b040002001,323606),(0x412c040002001,323606),(0x412c040002001,1232918),(0x412e040002001,90117),(0x412a128002001,90117),(0x4003042002001,90415),(0x4130042002001,90117),(0x4128042002001,90117),(0xe0ec003042001,90117),(0x400311e131001,90117),(0x4133132002001,90117),(0xec004003042001,90117),(0x40b7003042001,90117),(0x50ec003042001,22),(0x401f042002001,323589),(0x4003134002001,90117),(0x4135042002001,90117),(0x136004003046001,90117),(0x4003060002001,1273861),(0x4003138002001,90117),(0x4003015002014,90229),(0x4c003017002001,20484),(0x4003015002139,90117),(0x400313a002001,90117),(0x408813b002001,90117),(0x500400313c001,204),(0x400313d002001,90117),(0x413e127002001,1122309),(0x413f003002001,1122309),(0x4003140002001,90117),(0x400301f002001,20801),(0x413e01f002001,148),(0x1420ed00300207c,22),(0x144143126002001,90117),(0x414501f002001,148),(0x4003146002001,90117),(0x50ed003002147,22),(0x5004003148001,61),(0x4003149002014,90117),(0x400314a002001,90117),(0x400314b002020,90117),(0x400314814c001,90117),(0x400314d14a001,90117),(0x5067003148001,22),(0x414e003002001,5),(0x514f003002001,61),(0x4150003002001,5),(0x4151003002001,5),(0x4003152002001,90117),(0x515307a00207c,22),(0x400c06b002001,90209),(0x401b002001008,5),(0x7d002078001008,90116),(0x4c07d002001008,20484),(0x40f3002001008,90117),(0x407a154002001,90117),(0x156155003002001,20484),(0x40f202a002001,323589),(0x4003157002139,90117)]
noncomputable def s25_stB7_2 : List (Nat × Nat) := [(0x4003158002001,90117),(0x4003159002014,90117),(0x15a00c06b002001,90117),(0x50040b706b001,22),(0x515b003002001,61),(0x4003154002001,249861),(0x15c004126002001,90117),(0x4003154002001,835589),(0x407a15d0020b6,90117),(0x5004003154001,204),(0x400315e002001,90117),(0x64003154002001,90116),(0x4080003087001,90117),(0x407d003087001,90117),(0xe900300200107c,90117),(0x300215f00107c,0x4f016064),(0x401c003002001,835589),(0x8200300200107c,90212),(0x4160003002001,90117),(0x416002a002001,90117),(0x506707a0020b6,22),(0x7500402a002001,79),(0x400302a002001,20833),(0x16100402a002001,5),(0x4162003002001,90117),(0x416302a002001,90117),(0x7500402a002001,356),(0x6400309d002001,0x4f0cc004),(0x40030ea002001,835589),(0x4003021002139,90117),(0x4003165002001,90117),(0x5004003002139,61),(0x166004003002001,22),(0x6116700300207c,22),(0x4003168002014,90117),(0xeb00300200107c,90117),(0x40a3003002001,323681),(0x4003169002139,90117),(0xe075126002001,22),(0x416a003002001,90117),(0x401b003002001,5),(0x416b02a002001,90117),(0x16c004003002014,90117),(0x75004003002014,90476),(0x16c004003002014,22),(0x516d00300207c,22),(0x416e003002001,323589),(0x40030f9002014,90117),(0x416b003087001,90117),(0x408816b087001,90117),(0x500416b087001,22),(0x500400316f001,204),(0x416b003002001,1507333),(0x401c003002001,249861),(0x172171003002001,90260),(0x172171003002001,22),(0x401c003002001,5),(0x1c01b003002001,20484),(0x400301f002001,20850),(0xeb003002001173,90117),(0x500407a0020b6,61),(0x6115a01f002001,79),(0x160eb003002001,79),(0x174004003002001,5)]
noncomputable def s25_stB7_3 : List (Nat × Nat) := [(0x400301f002001,606578),(0x15601b003002001,20484),(0x400301f002001,370),(0x401c003002001,158),(0xe7004175002001,90117),(0x4176003002001,323589),(0xe7067175002001,90117),(0x50e7175002001,22),(0x15601c003002001,20484),(0x417602a002001,323589),(0xe7003002001173,90117),(0x160e7003002001,79),(0x400301f002001,364),(0x50ed02a00207c,22),(0x6402a00200107c,79),(0xed0ee00300207c,90117),(0x50ee00300207c,22),(0xcc0ed00300207c,79),(0x6400317700107c,204),(0x407a0ef0020b6,90117),(0x50040030f0001,204),(0x178004003002001,22),(0x417902a002001,90117),(0x500407d0020b6,22),(0x514307a0020b6,22),(0xe075127002001,22),(0x5067003002139,22),(0x17a00402a002001,22),(0x417b02a002001,90117),(0x17c00402a002001,22),(0x50040800020b6,22),(0x408202a002001,5),(0x8001b003002001,20484),(0x400301f002001,323965),(0x400301f002001,397665),(0x17e004003002001,90117),(0x500d0030f1001,90495),(0x6407a1800020b6,90117),(0x18106407a0020b6,22),(0x18206407a0020b6,90117),(0xec06407a0020b6,90117),(0x1606407a0020b6,79),(0x50040820020b6,22),(0x518307a0020b6,22),(0x4184003002001,323589),(0x18500402a002001,79),(0x18600401f002001,79),(0x418702a002001,5),(0xe075188002001,22),(0x18906701f002001,79),(0x18a00402a002001,79),(0xed00402a002001,79),(0x18b00301f002001,323588),(0xb718b003002001,323588),(0x418b003002001,79),(0x418c003002001,90117),(0x500418d0020b6,22),(0x500418d00218e,22),(0x18919018f002001,90117),(0x4191003002001,90117),(0x4003021002020,249861),(0x15a003017002001,90117),(0x4003192002001,90117),(0x4088192002001,90117)]
noncomputable def s25_stB7_4 : List (Nat × Nat) := [(0x40030210020f5,90117),(0x640030ea002001,90116),(0x408801f002001,148),(0x40a3003002001,606213),(0x940ed00300207c,22),(0x40f4003002001,148),(0x50ed003002173,22),(0x19300401f002001,148),(0x194003002001173,90517),(0x4088146002001,90117),(0x196003002001173,90117),(0x4197003002001,148),(0x5198003002173,22),(0x515a199002001,61),(0x40a3003002001,148),(0x400301f002001,606618),(0x419b01f002001,148),(0x640030020010b6,61),(0xe19c01f002001,148),(0x19d00401f002001,148),(0x17b00300200107c,90117),(0x400c0f7002001,90117),(0x50040b70a1001,22),(0xe70030a1002001,90117),(0x401f0a1002001,323589),(0x400319e002001,90117),(0x19f00300200107c,323606),(0x51a000300207c,22),(0x41a1003002001,323589),(0x1a200300200107c,90117),(0xed1a200300207c,90117),(0x51a200300207c,22),(0xec0040f4003001,22),(0x19f00401f002001,79),(0x40031a3002001,90117),(0x1a40ed00300207c,22),(0xed00301f00207c,79),(0x401f1a5002001,90117),(0x41a60090010f5,90117),(0x40b70090010f5,323589),(0xed1a700300207c,79),(0xed00300217707c,323606),(0xed19a00300207c,323606),(0x401f0f7002001,323589),(0x30ef0020010b6,90212),(0x401f0f7002001,5),(0x1a8003002001020,90117),(0x41a9003002001,90117),(0x1aa004003002001,90117),(0x50041ab0020b6,22),(0x41a2003002001,323606),(0x41ac003002001,90117),(0x1960030020010b6,90117),(0xec00304e0010b6,90117),(0xe196188002001,90117),(0x400301f002001,323994),(0xb70031770010f5,0x4f005004),(0xe0591ad0020b6,90117),(0xe0640590020b6,90117),(0x1ae00401f0020b6,90117),(0x40030f90020f8,90117),(0x301f0f1002001,0x1af005004),(0x401f0f1002001,1765381),(0xf201f0f1002001,0x16005004)]
noncomputable def s25_stB7_5 : List (Nat × Nat) := [(0x640031800020b6,0x160050ed),(0x40031b0002001,90117),(0x30021770010f8,90212),(0x19b15501f002001,20484),(0xed0640030020b6,90497),(0xb7155003002001,20484),(0x415501f002001,20494),(0xec0ed0030020b6,90117),(0xed0640030020b6,323606),(0x30021770010b6,90212),(0x40030fa002001,90117),(0x50041b10020b6,22),(0x1b20030020010f5,0x4f016004),(0x40590030021b3,323589),(0x1b20030020010f5,323588),(0xf60030020010f5,0x4f005004),(0xfb0b7003002001,323588),(0x40b7003002001,323821),(0x40fb0030020f5,90117),(0x41b4003002001,90117),(0x41b5003002001,90117),(0x50ed0030021b3,22)]
noncomputable def s25_st7 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s25_stB7_0
  | 1 => s25_stB7_1
  | 2 => s25_stB7_2
  | 3 => s25_stB7_3
  | 4 => s25_stB7_4
  | 5 => s25_stB7_5
  | _ => []).getD (i % 64) (0,0))
noncomputable def s25_hB7_0 : List (List Nat) := [[0x2005001007006],[0x2005001007006],[0x5001007006],[0x5001007006],[0x5001007006],[0x5001007006],[0x5001007006],[0x5001007006],[0x4005001007006],[0x5001007006],[28678],[28678],[0xd009007008],[0x100e00d009007008,18],[0x1008004001007006,9],[0x23012027005007],[0x1007002005006001,32779],[0xe027005],[0x8021001007],[0x1005028009001006,33570824],[0x1004003002001006,167944],[0x8012001006],[24577],[0x100400100d008007,2],[0x500d008007],[0x8006021007],[36870],[0x7001009006],[0x5006008007],[0x900d008007],[0xa00d007008009],[0x900e038037],[0x801200600100e],[0x100d005006008007,9],[0x900d005008007],[28678],[16801799],[0xd002006007],[0x1009003006012007,13],[0xd012006007],[67145735],[163846],[28678],[0x100301200e001006,8],[0x700600d009008],[0x1003004002008009,20481],[0x1202c008007],[0x1200d021038008],[0x1200d021038008],[0x802100102c],[0xd00e021001008],[0x2c00400e007],[0x2900400600e007],[0x100800200e009],[0x700800e009],[0xd00e007006009],[0xd007008009],[0xe004009007],[0x100500800e009007,159757],[0x2700e009007],[53257],[0x7006004],[0xe003009007],[0xd005009007]]
noncomputable def s25_hB7_1 : List (List Nat) := [[0x1003001002008009,135182],[0xe009004007],[0xe00d006009],[0x100d00800200e009,4],[0x100800e002009],[0xe006009007],[0xe006009007],[0xe006009007],[0xe009007],[0xd00800e009],[0x800d009],[0xe009004007],[0x800d009],[0xe021009007],[0x102100100e00d008,6],[36871],[57353],[0x700e009],[0x703802100e009],[0x4006007009],[0x100d004005007001,32779],[0x8009007004],[0x1d02102f],[0x900d008007],[0xb00d005007001],[0x102100e00600700d,55],[0x101700b002004006,7],[0x800d007],[0x1004005001008007,13],[0x300e001007],[0x701201a00d008],[0xb00e005007001],[0x100603500e00700d,0x1b028005],[0x102800600e035007,32773],[0x800d005001007],[0x400d032028006],[0x7006004],[0x2f01200e],[0x2100e009004012],[0x7006004],[0x1002009005001006,57348],[0x2f00d01200600e],[0xd009008],[0x100b00700500900e,135169],[0x1002005009001006,32779],[83943431],[0x800b009001006],[0x800e001009006],[0xd00e006009],[0xe009006],[0xd009008],[0xe009008007],[0xe009007],[0xb009005007001],[0xd012006009],[0x2902d006007,320080],[0x900d007008,128265],[0x2101202c009007,320129],[0x100701202c002004,3],[0x2304102c009],[0xd003001008007],[0x4f00902f007006,0x7d834001f603,128531],[0x1b00800e009007,129345],[0x800d007]]
noncomputable def s25_hB7_2 : List (List Nat) := [[0x100b00d007005001,8],[0x2c00e021001012],[0x100902d003005006,41],[0x3202d029009],[0xd009008],[0x500d008007],[0xe021009004012],[0x500d008007],[0xd008007],[0x701201a00d008],[0x800d005001007],[0x905f00700d,129544],[0x100d021006001008,229394],[0x1027021006001012,8],[0x7023009,320340],[0xd02f02c004,320335],[0x500900e007,129733],[0x2c00400900d],[0x1002021001009008,0x400301200d00e,3601],[0x102100900d007008,0x3801200e],[0xd012007006004],[0xd007009],[28685],[0x1b00e00700d],[0x1001021003004007,0x800b002009],[0x100e00700800900d,229409],[53257],[0xe02c00902f,320593],[0x900501a007,320594],[0x100402700500e007,0x8003001],[0x100201a007001006,32777],[0xd008007],[0x7006004],[0x2f01200d009008],[0x2100101200e],[0x300900d007006,129729],[0x100e03200d009008,6],[0x100100402700e007,32771],[36871],[0x100b004003001009,8],[0x27009008007],[0x101200d00e008007,9],[0xd00e006],[0xd00e006],[0xd00e006],[0xd01200600e,130249],[0xd00600e008,320454],[0x21007008],[0x100600101200e008,13],[0x100600101200e008,13],[0x1200d00e008],[0x3801200d008,128901],[0x100d00100700e008,0x600a012],[0x100500800e009007,159757],[0xd00700100e006],[0xe00700d006],[0x2700e009007],[0xe008027009007],[0xe007006],[0x300900d007006,129729],[0xd008007,0x139930004e54b],[0x1000d006009007,0x139d30004e684],[0x600d007,0x139d28004e584],[0xd009007]]
noncomputable def s25_hB7_3 : List (List Nat) := [[0x900e004007006],[0x100d027008009007,44,0x7d430001f501],[0x700e006,321548],[57351,130498],[0x10029004009007],[0xd00e009008],[0x22029004009007],[0x29009007],[0x900e007,129731],[0xd00700e009008],[0x100302d00e007009,47,0x7f42c001f582],[0x2900902f00e007,321610],[0xe009006,0x13a430004e9c1],[0xe00d009,0x13a938004ea01],[0xa00d009,0x13a91c004e8c2],[0x102f00601200900e,13,322388],[0x2f01200d00e,0x13b138001f489],[0x902f00e00d,0x13ad30004ea4a,322636],[0x2c00a00700e00d,0x13b904004ee01,321282],[0x1001004027012007,12323,322898],[0x1200d008,0x13b930001fe45],[0x7006004],[0xd00e008007009],[0x12007004],[0x12007004],[0xd006009],[0xd00e007006004],[0xd007009],[0x700800e009],[53257],[0x1202500d007008],[0x8009007],[0x1027017009008007,180237],[0x400d009006007,128720],[0xe00600d007],[0x1008002001064063,4],[0x45047006007065,128392],[0xd009012007,0x7fe20004efc3,0x7e134001f44c],[0x101200d006007004,9],[0x100700600d012009,3,0x7fe1c004efc0,128072],[0xd066006009007,0x7fe08001ff80,0x7db30001f443,323660],[0x900d007004,323915],[0xd008007004,323916],[0x8007004],[0x2c00b00900d],[36871],[0x600d009007004,323972],[0xd008009,0x7e51c001f786,130700],[0xe007009],[0xe009007004],[53257],[0xa00d009,322114],[0xe007009,0x7ff34004f085],[0x100e03f032009007,77,0x13af18001f483],[0x904d007,0x13b314001f482,131020],[0x100e00d004003001,32777],[0x1203500900d008],[0x5001200900d008,129349],[0x903500e007,129410],[0x100100d003004007,32777],[0x100e007012027005,9],[0x100d00e007003006,9],[0x100200e005001006,0x4d00b004009],[0x100900200100e006,315396]]
noncomputable def s25_hB7_4 : List (List Nat) := [[0xe02c009005],[0x2f007009,320586],[0x7006004],[0xe009006],[0x1200d00900600e],[36871],[0xd012006009],[0x7006004],[0x102c003009007006,13,130753],[0x100900200100e006,4],[0x100e007041021009,12332,0x7d510001f541,128337],[57351,0x8030c001fc42,129292],[0x2f03d00d006009,130752],[0xd007009],[57350],[0xe007004009006,131274],[0x7006004],[0x1400d007009,321094],[0xe006007004],[0x7006004],[36878],[0x102801a002007006,79],[0x4d03600900e],[0x102d05200700e009,47],[0x100400604d00e009,8,129613],[0x100500900106a069,0xb00e004],[0x700900e],[0x1200d00900e006],[0x800602f00e],[0xe003009006],[0x600900e],[0x2700900600e],[57353,324166],[0xe007009,324229],[0x2005001009006],[0xd00e009],[0xd00e009,324353],[0x104d009045002006,0x7003008],[0x4d02600e00906b,128195],[0x4d00e007009,0x7df14001ffc4,0x13cd44002024a],[0x2f00d00900e],[0x2700e00900d,0x13d300001f900,0x80330001f988,131283],[0x2700e02f00900d,0x13cf20001f987,131274],[0x1008004006009007,13,0x80a4c004f447],[0x100604c012007009,13,0x13b520001f841],[0x7006009,0x7e114004eec4,131722],[0x900e007006004],[0x1003001002008009,14],[0x1004002008009003,1],[0x12007004],[0x6600400900e,131333],[0x1005003004001009,8],[0x300e021007,0x7d544001f54f],[0x2000e009007,0x7d53c001f548,128337],[0x1a00e007,0x7d508001f581,128323],[67526665,0x7d4280020246],[0x8009007,0x8035c002024c],[0x3500d00e009,0x7d51c001f546,128328],[0xe00d009,0x7d620001f547],[0xd007004],[0x1200d026007008,324946],[0xd06e00e007006],[0xe01b00600700d,0x13d61400205c2,0x7d82c001f607,131726],[0x2500d00e,0x13bd280020602]]
noncomputable def s25_hB7_5 : List (List Nat) := [[0x700e009,0x812240020645],[0x1004005009001007,32779],[0x102c00400e00700d,38,0x81b24004f546,0x81a40001fb4d],[16390,0x7d81c001f606,128904],[0x400700601200d,0x8121c0020640,132681],[0x7006009,0x7d834001f60b],[0x27004006,0x81824001f606],[0xd006034007009,0x812100020480,132756],[0x400700900d,0x819280020687],[0x900d007,0x81d10004f681,0x81a340020649,132752],[0x1009002001007006,53256,325201],[0x8007004],[0x6f02f00e009007],[0x600d00e009008],[0xe047007009,0x7df14001f483,0x80928004f748,131278],[0x901a007,0x13cd34002024c],[0x700e032009,0x80914004f742,0x7f14400200ca],[0x700e009,0x803280020245,0x80344004f850,131668],[0x2f00e047009,325460],[0x1002005001009006,8],[0xb00500100e009,325772],[0xd00e006009]]
noncomputable def s25_h7 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s25_hB7_0
  | 1 => s25_hB7_1
  | 2 => s25_hB7_2
  | 3 => s25_hB7_3
  | 4 => s25_hB7_4
  | 5 => s25_hB7_5
  | _ => []).getD (i % 64) []
noncomputable def s25_chk7 (j : Nat) : Bool := stOKF false s25_T s25_t 6 23 s25_st6 (s25_st7 j) (s25_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_0 : sp s25_chk7 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_1 : sp s25_chk7 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_2 : sp s25_chk7 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_3 : sp s25_chk7 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_4 : sp s25_chk7 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_5 : sp s25_chk7 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_6 : sp s25_chk7 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_7 : sp s25_chk7 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_8 : sp s25_chk7 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_9 : sp s25_chk7 16 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_10 : sp s25_chk7 16 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_11 : sp s25_chk7 16 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_12 : sp s25_chk7 16 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_13 : sp s25_chk7 16 208 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_14 : sp s25_chk7 16 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_15 : sp s25_chk7 16 240 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_16 : sp s25_chk7 16 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_17 : sp s25_chk7 16 272 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_18 : sp s25_chk7 16 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_19 : sp s25_chk7 16 304 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_20 : sp s25_chk7 16 320 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_21 : sp s25_chk7 6 336 := span_ok (by decide +kernel)
private theorem s25_C7 : sp s25_chk7 342 0 := (range_split s25_C7_0 (range_split s25_C7_1 (range_split s25_C7_2 (range_split s25_C7_3 (range_split s25_C7_4 (range_split s25_C7_5 (range_split s25_C7_6 (range_split s25_C7_7 (range_split s25_C7_8 (range_split s25_C7_9 (range_split s25_C7_10 (range_split s25_C7_11 (range_split s25_C7_12 (range_split s25_C7_13 (range_split s25_C7_14 (range_split s25_C7_15 (range_split s25_C7_16 (range_split s25_C7_17 (range_split s25_C7_18 (range_split s25_C7_19 (range_split s25_C7_20 s25_C7_21)))))))))))))))))))))
theorem s25_I7 : LevelNF false s25_T 7 342 s25_st7 := levelStepF s25_B s25_W s25_I6 s25_C7
noncomputable def s25_stB8_0 : List (Nat × Nat) := [(0x40fe003002001,0x27016005),(0x301f002001007,0x100005004),(0x4026003002001,1048581),(0x4026003002001,90550),(0x31b7002001007,0x100005004),(0x41b8003002001,90374),(0x41b8003002001,0x27016005),(0x301f002001007,0x103005004),(0x4026003002001,1060869),(0x4026003002001,90553),(0x51ba003002001,39),(0x3104002001007,0x103005004),(0x41bb003002001,159749),(0x4026003002001,1818629),(0x106105003002001,22),(0x4026003002001,90375),(0x301f002001007,0x16107004),(0x6402600200100a,0x16005004),(0x1bd00300200100a,0x16005004),(0x108003002001007,0x16005004),(0x400300200100a,0x16005114),(0x4003013002001,1048581),(0x407a003002001,1048581),(0x400c003002001,1048581),(0x4003013002001,1060869),(0x407a003002001,1060869),(0x400c003002001,1060869),(0x4003013002001,1818629),(0x400c003002001,90375),(0x407a003002001,90375),(0x304100200100a,0x16005004),(0x6700300200100a,0x16005004),(0x6700300200100a,90117),(0x400300200100a,90229),(0x14300300200100a,0x16005004),(0x4108003002001,90117),(0x5102003002001,827431),(0x40261be002001,90117),(0x4032003002001,90117),(0x260fd002001007,0x16005004),(0x38003002001007,0x16005004),(0x106102003002001,90304),(0x40260fd002001,0x27016005),(0x40260fd002001,90117),(0x26038003002001,0x16005004),(0x4038003002001,90117),(0x400301f002001,0x16106005102),(0x26040002001007,0x16005004),(0x31bf002001007,0x16005004),(0x402a002001007,90117),(0x26127002001007,0x16005004),(0x1c0003002001007,0x16005004),(0x2602a002001007,0x16005004),(0x7a0fd002001007,0x16005004),(0x113003002001007,0x16005004),(0x41c1002001007,90117),(0x4038003002001,0x16005102),(0x4032003002001,0x16005102),(0x41c2003002001,0x16106005),(0x4026003002001,0x27016005),(0x4026003013001,0xcc016005),(0x26013040002001,0x16005004),(0x4026040002001,90117),(0x30131bf002001,0x16005004)]
noncomputable def s25_stB8_1 : List (Nat × Nat) := [(0x40031bf002001,90117),(0x4026003002001,0x1c3016005),(0x4145003002001,90374),(0x41c4003002001,159749),(0x26002078001008,0x16005004),(0x3002078001020,0x16005004),(0x4003060002001,0x16106005),(0x4026003002001,0x111016005),(0x3002078001008,0x16106004),(0x3002066001008,0x16005004),(0x4026175002001,90117),(0x41c5003002001,90117),(0x10200402a002001,90117),(0x400309d002001,0x27016005),(0x5004003087001,90374),(0x4026003002001,90260),(0x4026127002001,0x96016005),(0x4026127002001,90117),(0x41c0003002001,0x96016005),(0x41c0003002001,90117),(0x41c6003002001,159749),(0x41c7003002001,90374),(0x400309d002001,0x16106005),(0x5004003087001,159766),(0x4026003002001,0x3d016005),(0x4026003002001,249861),(0x4026126002001,90117),(0x41c8003002001,90117),(0x4003060002001,0x27016005),(0x402602a002001,0xcc016005),(0x402602a002001,90117),(0x4113003002001,0xcc016005),(0x4113003002001,90117),(0x4026003002001,0x161c9005),(0x4026003002001,0x161ca005),(0x41cb003002001,90117),(0x407a003013007,0xcc016005),(0x402a013001007,90117),(0x4003013001007,249861),(0x301300907c007,0x16005004),(0x304000207c007,0x16005004),(0x4122002001007,90117),(0x4130002001007,90117),(0x4128002001007,90117),(0x3042002001007,0x16005004),(0x32003013002001,0x16005004),(0x3046002001007,0x16005004),(0x38003013002001,0x16005004),(0x301500207c007,0x16005004),(0x301f002001007,0x111005004),(0x301f002001007,0x112005004),(0x3069002001007,0x16005004),(0x306b002001007,0x16005004),(0x3021002008007,0x16005004),(0x4003002001008,0x16005114),(0x70003002001007,0x16005004),(0x7a02a002001007,0x16005004),(0x80003002001007,0x16005004),(0x402a002001007,323589),(0x7a038003002001,0x16005004),(0x41cc002001007,90117),(0x41cd002001007,90117),(0x41ce002001007,90117),(0x411302a002001,0xcc016005)]
noncomputable def s25_stB8_2 : List (Nat × Nat) := [(0x11302a002001007,0x16005004),(0x411302a002001,90117),(0x18d02a002001007,0x16005004),(0x301f002001007,0x16005067),(0x4038003002001,0x1600500d),(0x4032003002001,0x1600500d),(0x309d00207c007,0x16005004),(0x30871cf001007,0x16005004),(0x310e10d001007,0x16005004),(0x301f087001007,0x16005004),(0x301f002001007,0x3d005004),(0x3199002001007,0x3d005004),(0x301f002001007,606212),(0x30a1002001007,0x16005004),(0x3800300200107c,0x16005004),(0xa3003002001007,0x16005004),(0x11400300200107c,90117),(0xed00300207c007,90117),(0xa7003002001007,0x16005004),(0xc038003002001,0x16005004),(0x4038003002001,0x16005010),(0x4032003002001,0x16005010),(0x1d0003002001007,0x16005004),(0x41d0003002001,90117),(0xe004003002001,1904645),(0x301f0020011d2,0x16005004),(0x400304e0b6007,90117),(0x301f0020b6007,0x16005004),(0x640030020b6007,0x16005004),(0x640030020b6007,90117),(0x4038003002001,0x1600500e),(0x3800301f002001,0x4f005004),(0x4038003002001,323589),(0x301f002001007,0x4f004064),(0x41d3003002001,90117),(0x320030020011d4,0x16005004),(0x4032003002001,0xca016005),(0x30bd0020df007,0x16005004),(0x4038003002001,0x160be005),(0x59038003002001,0x16005004),(0x4038003002001,0x160051d5),(0x380030020010f5,0x16005004),(0x4003116002001,0x16005114),(0x4038003002001,0x160051d6),(0x400301f002001,0x16005114),(0x4038003002001,0x160c0005),(0x301f002001007,0x119005004),(0x4003002001007,0x160050b9),(0x3041002001008,0x16005144),(0x31d7002001008,0x16005004),(0x13e013040002001,0x16005004),(0x413e040002001,90117),(0x30131d8002001,0x16005004),(0x40031d8002001,90117),(0x413e003002001,0x1c3016005),(0x4145040002001,90117),(0x40031d9002001,90117),(0x4003013002001,1941509),(0x4003013002001,1945605),(0x3013069002001,0x16005004),(0x1dc003002001008,90117),(0x1dd003002001008,90117),(0x4003002001008,90415),(0x3042002001008,0x16005004)]
noncomputable def s25_stB8_3 : List (Nat × Nat) := [(0x31de002001008,0x16005004),(0x311e002001008,0x16005004),(0x4003013002014,0x16061005),(0x4003013002014,0x96016005),(0x3040002001014,0x16005004),(0x311b002001014,0x16005004),(0x4003013002014,0x161df005),(0x4003013002014,0x11c016005),(0x4003040002014,90117),(0x400311b002014,90117),(0x4003013002014,0x4f016005),(0x4003013002020,0x16061005),(0x407a040002001,0x1609e005),(0x400309d002001,0x1609e005),(0x400c040002001,0x16061005),(0x4003060002001,0x16061005),(0x7d003013002001,0x16005004),(0x80003013002001,0x16005004),(0x41e0040002001,90117),(0x41e1040002001,90117),(0x4003040002001,90229),(0x67003040002001,0x16005004),(0x67003040002001,90117),(0x407a0130020b6,90117),(0xd003042002001,90117),(0x402a013002001,323589),(0x4003013002001,249861),(0x402a013002001,0x1600500e),(0x402a013002001,0x160051e2),(0x4003042002001,0x16061005),(0x82003013002001,0x16005004),(0x8804000200107c,0x16005004),(0x312400200107c,0x16005004),(0x8812400200107c,0x16005004),(0x301300200107c,0x1600515a),(0x88013040002001,0x16005004),(0x4088040002001,90117),(0x3013124002001,0x16005004),(0x4003124002001,90117),(0x4088003002001,0x1c3016005),(0x3013002001173,0x1600515a),(0x4003040002001,249861),(0x4011003002001,249861),(0x4011003002001,90260),(0x88013124002001,0x16005004),(0x4088124002001,90117),(0x4003013002001,0x3d00500e),(0x301f013002001,606212),(0x4003013002001,1978373),(0x41c7040002001,90117),(0x40031e4002001,90117),(0x30130a1002001,0x16005004),(0x301300200107c,0x160051e5),(0x413000200107c,90117),(0x400300200107c,1990661),(0x412800200107c,90117),(0x304200200107c,0x16005004),(0x304600200107c,0x16005004),(0x311e00200107c,0x16005004),(0x3041002001020,0x16005004),(0x31e7002001020,0x16005004),(0xa7003013002001,0x16005004),(0x41e8040002001,90117),(0x41e9040002001,90117)]
noncomputable def s25_stB8_4 : List (Nat × Nat) := [(0x143003040002001,0x16005004),(0x4126013002001,0x1600500e),(0x4127013002001,0x1600500e),(0x4003042002001,0x1609e005),(0xa9003013002001,0x16005004),(0x3041040002001,0x160051e5),(0x3042040002001,0x16005004),(0x129013040002001,0x16005004),(0x4129040002001,90117),(0x3013042002001,0x16005004),(0x4003042002001,90117),(0x4129003002001,0x1c3016005),(0x41ea040002001,90117),(0x4003046002001,90117),(0x4003013002001,2011141),(0x12b003040002001,90117),(0x12c003040002001,90116),(0x412b040002001,90117),(0x512b040002001,22),(0x412c040002001,90117),(0x412c040002001,22),(0x4011040002001,0x4f016005),(0xbb041040002001,90117),(0x3041040002001,0x4f016005004),(0x4003040002001,90604),(0xbd1e7040002001,90116),(0x1dc003040002001,0x16005004),(0x1dc003040002001,90117),(0x1dd003040002001,0x16005004),(0x1dd003040002001,90117),(0x4003040002001,90415),(0x31ed040002001,0x16005004),(0x31de040002001,0x16005004),(0x311e040002001,0x16005004),(0x3041040002001,0x16005004),(0x41ee003002001,90117),(0x30400020011ef,0x16005004),(0x311b0020011ef,0x16005004),(0x4122013002001,0x4f016005),(0x4130013002001,0x1600500e),(0x4130013002001,0x160051f0),(0x4128013002001,0x1600500e),(0x4128013002001,0x160051f1),(0x4003042002001,0x161f2005),(0x12e003013002001,0x16005004),(0x412e003002001,90117),(0x4003042002001,0x160051f3),(0x30420020010b6,0x16005004),(0x401f042002001,0x1600500e),(0x4003042002001,0x16005185),(0x30f1042002001,0x16005004),(0x311e132002001,0x16005004),(0x4003042002001,0x161f4005),(0x30bd042002001,0x16005004),(0x301f042002001,0x16005004),(0x401f042002001,90117),(0x4003042002001,0x4f016005),(0x40b7003013001,0x4f016005),(0x40b7003013001,0x1600500e),(0x41f5003002001,0x1600500e),(0x40b7003013001,323589),(0x401f013002001,0x4f00500e),(0x4135013002001,0x1600500e),(0x30131f6002001,0x16005004)]
noncomputable def s25_stB8_5 : List (Nat × Nat) := [(0x40031f6002001,90117),(0x4003013002001,0x160050b8),(0x136004003013001,0x160be005),(0xc9003046002001,0x16005004),(0x31f7046002001,0x16005004),(0x40b7059003013,90117),(0x40641f8002001,90117),(0x40031f9002001,90117),(0x31fb0020011fa,0x16005004),(0x3060069002001,0x16005004),(0x4003069002001,90117),(0x413e003002001,0x1fc016005),(0x64003060002001,0x16005144),(0x407a060002001,0x161fd005),(0x3015002001147,0x16005004),(0x31fe06b002001,0x16005004),(0x400306b002001,90117),(0x64003060002001,0x161fd004),(0x7a06015f001008,0x16005004),(0x7a1bf002001008,0x16005004),(0x31ff002001008,0x16005004),(0x3060066001008,0x16005004),(0x3200002001008,0x16005004),(0x3060002001008,0x16005067),(0x3060002001008,0x3d005004),(0x4003060002001,0x16005153),(0x4003060002001,0x16201005),(0x4003060002001,0x202016005),(0x3203002001020,0x16005004),(0x3204002001020,0x16005004),(0x31fb002001014,0x16005004),(0x40031fb002014,90117),(0x30601bf002001,0x16005004),(0x4088060002001,90117),(0x31fb002001020,0x16005004),(0x30601ff002001,0x16005004),(0x40031ff002001,90117),(0x4003060002001,0x111016005),(0x4145060002001,90117),(0x3015002001014,0x16005004),(0x4003015002014,0x1600500d),(0x4003015002014,90117),(0x31fe017002001,0x16005004),(0x7a003017002001,0x16005004),(0x4003017002001,90117),(0x67003060002001,0x16061005),(0x67003060002001,90117),(0x4003060002001,0x4f016061),(0x4003060002001,0x205016005),(0x3015002001020,0x16005004),(0x3060206002001,0x16005004),(0xc003206002001,0x16005004),(0x4003206002001,90117),(0x31fb060002001,0x16005004),(0x31fe09d002001,0x16005004),(0x4003060002001,0x3d016005),(0x4003060002001,249861),(0x5004003060001,323788),(0x4003060002001,0x207016005),(0x31fb0020010b6,0x16005004),(0x30601d8002001,0x16005004),(0x64003060002001,0x1600500e),(0x31fb0020010df,0x16005004),(0x30601e4002001,0x16005004)]
noncomputable def s25_stB8_6 : List (Nat × Nat) := [(0x4003060002001,0x160050ed),(0x4003208002001,90117),(0x30150020010b6,0x16005004),(0x306013c002001,0x16005004),(0x400313c002001,0x4f016005),(0x400313c002001,90117),(0x413e003002001,0x112096005),(0x414501f002001,1118213),(0x4145209002001,90117),(0x413e20a002001,90117),(0x4070003002001,90117),(0x67003002001008,0x16005144),(0x4003002001008,0x16005182),(0x30690020011fa,0x16005004),(0x400306b002001,0x111016005),(0x143003002001008,0x16005144),(0x4003002001008,0x1600520b),(0x300220c001008,0x16005004),(0x420d003002001,90117),(0x400301f002001,0x11100500d),(0x400309d002001,0x111016005),(0x413e003002001,90260),(0x6400300200107c,90434),(0xc00301f002001,0x111005004),(0x413e127002001,0x96016005),(0x413e127002001,90117),(0x413f003002001,0x96016005),(0x413f003002001,90117),(0x144004126002001,0x1609e005),(0x413e09d002001,90117),(0x41c7003002001,90434),(0x640030020010b6,90117),(0x413e126002001,90117),(0x420e003002001,90117),(0x413e02a002001,0xcc016005),(0x413e02a002001,90117),(0x7a155003002001,0x16005004),(0x4155003002001,90117),(0xb700301f002001,0x111005004),(0x40b7003002001,1118213),(0x400301f002001,0x1110051d5),(0x193004003002001,90434),(0x400301f002001,0x11100500e),(0x413e01f002001,323589),(0x413e135002001,90117),(0x420f003002001,90117),(0x67003002001008,90117),(0x4003069002001,0x161fd005),(0x143003002001008,0x161fd004),(0x4003002001008,1273861),(0x4145175002001,90117),(0x4210003002001,90117),(0x400309d002001,0x112016005),(0x4145003002001,90260),(0x300221100107c,0x16005004),(0x6400300200107c,90621),(0x4145127002001,90117),(0x4212003002001,90117),(0x64003002001147,90117),(0x4213003002001,90117),(0x414502a002001,90117),(0x4214003002001,90117),(0x5900301f002001,0x112005004),(0x4059003002001,1122309)]
noncomputable def s25_stB8_7 : List (Nat × Nat) := [(0x414501f002001,323589),(0x4145135002001,90117),(0x4215003002001,90117),(0x400314900207c,90117),(0x400314b002008,90117),(0x4003149002001,0x1600500d),(0x4003149002001,0x1609e005),(0x10004003148001,90117),(0x5004003148001,90209),(0x4003148216001,90117),(0x400314d217001,90117),(0x4064003148001,90117),(0x5004003148001,90304),(0x407a003002001,1941509),(0x400300200107c,90648),(0x400c003002001,1941509),(0x4003002001008,1945605),(0x407a003002001,1945605),(0x400c003002001,1945605),(0x300221a001219,0x16005004),(0x3002066001219,0x16005004),(0x67003002001219,90117),(0x400321b002001,90117),(0x4003002001219,90229),(0x400321c002001,90117),(0x4003002001219,249861),(0x421d003002001,90117),(0x300221e001219,0x16005004),(0x21f00402a002001,90117),(0x41c4003002001,249861),(0x3220002001014,0x16005004),(0x7d003002001008,0x16005004),(0x6407a00207c008,90117),(0x1e100215f001008,0x16005004),(0x4c00215f001008,20484),(0x7a069002001008,0x16005004),(0xd003069002001,90117),(0x400306b002001,90209),(0x407a002001008,249861),(0x7a002078001008,0x1609e004),(0x7a07d002001008,0x16005004),(0x407d002001008,90117),(0x7a04c002001008,0x9e005004),(0x7a080002001008,0x16005004),(0x4080002001008,90117),(0x22107a002001008,0x16005004),(0x4c1e1002001008,20484),(0x4070003002001,90209),(0x407a002001008,0x160050ec),(0x7a002177001008,0x16005004),(0x7a082002001008,0x16005004),(0x4082002001008,90117),(0x64088002001008,90117),(0x3002222001008,0x16005004),(0x15300300200107c,90117),(0xed00300207c008,90117),(0x31ff002001020,0x16005004),(0x4003002001008,0x16005223),(0xe8003002001008,0x16005004),(0xc003002001008,0x16005067),(0x4003069002001,0x16061005),(0x67003002001008,0x1600500d),(0x4003002001008,0x1600517d),(0x3002066001008,0x16005067)]
noncomputable def s25_stB8_8 : List (Nat × Nat) := [(0x3224002001014,0x16005004),(0x67003002001008,0x1600500e),(0x4003002001008,0x16005186),(0x40f202a002001,0xcc016005),(0x67003002001008,0x16005182),(0x40f202a002001,90117),(0x67003002001008,0x16005190),(0x67003002001008,0x16005189),(0x67003002001008,323606),(0x3002225001008,0x16005004),(0x4003225001008,90117),(0x226003002001008,90117),(0x4003069002001,0x1609e005),(0x3206002001020,0x16005004),(0x400306b002001,0x1609e005),(0xc003002001008,0x3d005004),(0x4003069002001,0x16227005),(0x4003069002001,0x4f016005),(0x3002078014008,0x16005004),(0x400306b002001,0xcc016005),(0x4228003002001,90117),(0x422802a002001,90117),(0x400306b002001,0x1600515a),(0x15a00306b002001,90117),(0x322900200107c,0x16005010),(0xc00306b002001,0x16005004),(0x400c06b002001,90117),(0x400306b002001,0x1600500d),(0x400306b002001,0x1600522a),(0x400306b002001,0x22b016005),(0x400306b002001,0x1600500e),(0x401f06b002001,90117),(0x400306b002001,0xca016005),(0x400306b002001,0x4f016005),(0x3002078001008,0x3d09e004),(0x400300200122c,249861),(0x3002177001008,0x3d005004),(0x4199002001008,249861),(0x64003002001008,249860),(0x4003078001008,90348),(0x14300300200122d,0x16005004),(0x143003002001008,0x1600500e),(0x4003002001008,0x1600522e),(0x143126002001008,0x16005004),(0xc070003002001,0x16005004),(0x422f003002001,0x96016005),(0x4003002001008,0x1600515c),(0x422f003002001,90117),(0x230003002001008,90117),(0x4070003002001,0x1600500d),(0x4231003002001,90117),(0x3002177001008,0xcc005004),(0x4003177001008,835589),(0x4003002001008,249861),(0x31d70020010b6,0x16005004),(0xb7070003002001,0x16005004),(0x4070003002001,0x160051d5),(0x23200301f002001,0x4f005004),(0x233070003002001,0x16005004),(0x4070003002001,0x1600500e),(0x4232003002001,323589),(0x4070003002001,0x16005234),(0x3002235001008,0x16005004),(0x3002236001008,0x16005004)]
noncomputable def s25_stB8_9 : List (Nat × Nat) := [(0x3002177001008,0x16004064),(0x3237002001008,0x16005004),(0x4003237002001,90117),(0x32380020010dd,0x16005004),(0x4003239002001,90117),(0x4003154002001,0x4f016005),(0x315d0020010b6,0x16005004),(0x4003154002001,90117),(0x423a003002001,90117),(0x400309d002001,0x1623b00500d),(0x308715f00107c,0x16005004),(0x323c00200107c,0x16005004),(0x309d002001014,0x16005004),(0x400309d002014,90117),(0x407a003087001,0xcc016005),(0x407a003087001,0x1609e005),(0x309d23c002001,0x16005004),(0x400323c002001,90117),(0x400309d002001,90229),(0x23d00402a002001,90117),(0x41c702a002001,90117),(0x423e003002001,90117),(0x323c002001014,0x16005004),(0x300215f00107c,0x16005064),(0x300215f00107c,0x4f016005004),(0x7d00300200107c,0x16005004),(0x7a02a00200107c,0x16005004),(0x8000300200107c,0x16005004),(0x4c00300200107c,0x4f005004),(0x423f02a002001,90117),(0x4c00300200107c,0x240005004),(0x4c00300200107c,20580),(0x7a00300200107c,0x4f016064),(0x8200300200107c,0x16005004),(0x302a002001014,0x16005004),(0x402a002001014,90117),(0x241003002001014,90117),(0x500407a0020b6,90209),(0xe00d02a002001,90117),(0x4082003002001,90209),(0x400302a002001,0x4f00500d),(0xd00402a002001,323589),(0x418d003002001,0x1600500d),(0x400302a002001,90229),(0x418d02a002001,0x1600500d),(0x1e200d02a002001,90117),(0x7500402a002001,22),(0x3021002001014,0x16005004),(0x4003021002014,0x1600500d),(0x4003021002014,90117),(0x309d242002001,0x16005004),(0x7a003242002001,0x16005004),(0x4003242002001,90117),(0x6400309d002001,0xcc016005004),(0x400309d002001,0x4f0cc005),(0x400309d002001,0x243016005),(0x4088175002001,90117),(0x400301f002001,0x3d00500d),(0x4244003002001,90117),(0x4003002001014,249861),(0x515a003002001,323788),(0x4003245002001,249861),(0x246004003002001,90260),(0x4247003002001,90260)]
noncomputable def s25_stB8_10 : List (Nat × Nat) := [(0x4003199002001,0x3d00500d),(0x6101000300207c,323606),(0x40030a1002001,0x16061005),(0x15a00300200107c,0x16061005),(0x300200924807c,0x16005004),(0xe800300200107c,0x16005004),(0x17500206600107c,0x16005004003),(0x3249002001014,0x16005004),(0x40a3003002001,0x16061005),(0x301f00200107c,0x4f061004),(0x300222500107c,0x16005004),(0x400322500107c,90117),(0x41cc00200107c,90117),(0x3126002001014,0x16005004),(0x143003002001014,90117),(0x402a002001020,90117),(0x500407a0020b6,614422),(0x400c02a002001,323589),(0xe00d126002001,90117),(0x40b7003002001,323589),(0x40a9003002001,835589),(0x400c003002001,249861),(0x4003175002001,90698),(0x424b003002001,0x16005010),(0x6700324c002001,90117),(0x4003126002001,90229),(0x41ab003002001,0x1600500d),(0x67003002001014,0x1600500d),(0x4003002001014,0x161df075),(0x4003002001014,0x1600517d),(0x424d02a002001,90117),(0x4080003002001,90117),(0x407a003002001,2416645),(0x302a00200124f,0x16005004),(0x402a00200124f,90117),(0x407d003002001,90117),(0x25000402a002001,90117),(0x4003002001014,0x16061075),(0x302a00224807c,0x16005004),(0x402a00224807c,90117),(0x24100300224807c,90117),(0x4003002001014,0x16005251),(0x251004003002014,90117),(0x4003002001014,0x1617d075),(0x408002a002001,90117),(0x4003002001014,0x16251075),(0x75004003002014,90705),(0x400309d002001,0x252016005),(0x400309d002001,0x16253005),(0x31cf002001014,0x16005004),(0x3254002001014,0x16005004),(0x3002066001014,0x16005004),(0x3255002001014,0x16005004),(0x67003002001014,90117),(0x3002066001020,0x16005004),(0x3256002001014,0x16005004),(0x3175002001014,0x16005004),(0x500400310e014,22),(0x6400300224807c,90117),(0x3127002001014,0x16005004),(0x257003002001014,0x16005004),(0x4257003002001,90117),(0x53003002001014,0x16005004),(0x16e003002001014,0x16005004)]
noncomputable def s25_stB8_11 : List (Nat × Nat) := [(0x16e00301f002001,0x16005004),(0x416e003002001,90117),(0x59003002001014,0x16005004),(0x301f002001014,0x4f005004),(0x4003002001014,0x16005258),(0x4003002001014,0x160050ed),(0xed004003002014,90117),(0x3002177001014,0x16005004),(0x3135002001014,0x16005004),(0x4088003087001,0xcc016005),(0x5004088087001,835606),(0x5004003087001,835952),(0x5004003087001,323788),(0x4088003002001,0xcc170005),(0x4088003002001,0x259016005),(0x8802a00200107c,0x16005004),(0x16b00300200107c,0x16005004),(0xd171003002001,90260),(0x425a003002001,249861),(0x8816b00200107c,0x16005004),(0x416b00200107c,90117),(0x408802a002001,0xcc016005),(0x408802a002001,90117),(0x416b003002001,0xcc016005),(0x416b003002001,90117),(0x400301f002001,0x9400500d),(0x15a003002001173,0x16061005),(0x6115a003002001,323606),(0x246004003002001,249861),(0x7a01b003002001,0x3d005004),(0x7a01b003002001,20484),(0x401b003002001,249861),(0x401b003002001,5),(0x400301f002001,606221),(0x425b00200107c,90117),(0x1002a00200107c,90117),(0x25c00300200107c,90117),(0x4176003002001,0xcc016005),(0x302a00200107c,0x16005241),(0x17600300200107c,0x16005004),(0x4176003002001,90117),(0x302a00200107c,0x4f005004),(0x417602a002001,0xcc016005),(0x1c07a003002001,20484),(0x24102a00200107c,90117),(0x17602a00200107c,0x16005004),(0x417600200107c,90117),(0x417602a002001,90117),(0x401c003002001,5),(0x18d02a00200107c,0x16005004),(0x6402a00200107c,90117),(0x402a00200107c,323589),(0x50ed00300207c,835606),(0x6400300200107c,323788),(0x400317700107c,835589),(0x41cd00200107c,90117),(0xe8003002001020,0x16005004),(0xc003002001020,0x16005067),(0x67003002001020,0x16005004),(0x67003002001020,90117),(0x500407a0020b6,90270),(0x40e8003002001,323606),(0xe00d127002001,90117),(0x1000402a002001,323589)]
noncomputable def s25_stB8_12 : List (Nat × Nat) := [(0x7d00301f002001,0x16005004),(0x5004003002139,614422),(0x425d003002001,90117),(0x100041cd002001,90117),(0x400302a002001,0x1600525c),(0x25c00402a002001,90117),(0x4003127002001,0x1600525e),(0x400325f002001,0x1600525e),(0x4003260002001,0x1600525c),(0xe800301f002001,0x16005004),(0x40030bd002001,0x1600525c),(0x24600402a002001,90117),(0x40b702a002001,0x16005010),(0x1e201002a002001,90117),(0x26100402a002001,90117),(0x4003127002001,90229),(0x5004003002139,90209),(0x4262003002001,90117),(0xd0041cc002001,90117),(0x500407a0020b6,835606),(0x407a02a002001,323589),(0x4080003002001,323589),(0x4082003002001,835589),(0x400301f002001,0x4f06100d),(0x407a003002001,249861),(0x7a08002a002001,0x16005004),(0x67003175002001,0x1600500d),(0x67003245002001,90117),(0x4003175002001,90229),(0x4003175002001,0x1600517d),(0x18d080003002001,0x16005004),(0x4003263002001,0x1600517d),(0x400301f002001,0x1600517d),(0x6407a0020010b6,90117),(0x407a1800020b6,90117),(0x500407a0020b6,90497),(0x500407a0020b6,2506774),(0x506407a0020b6,22),(0x1f300407a0020b6,90117),(0x500407a0020b6,323606),(0x4265003002001,0x4f0cc005),(0xe00402a002001,323589),(0xe00401f002001,323681),(0xe00d135002001,90117),(0x186004003002001,323606),(0x6700301f002001,323588),(0x418d02a002001,323589),(0x40b702a002001,323589),(0x1e200402a002001,323589),(0x6700301f002001,79),(0xb700301f002001,0x4f061004),(0x40b7003002001,323681),(0x400301f002001,0x4f0611d5),(0xb7113003002001,0x16005004),(0x193004175002001,90117),(0x8200301f002001,20484),(0x5004003002139,90726),(0x5004003002139,2519062),(0x1f3004003002139,90117),(0x5004003002139,323606),(0x4265003002001,0x243016005),(0x268004003002001,90117),(0x26900402a002001,90117),(0x26a00402a002001,90117)]
noncomputable def s25_stB8_13 : List (Nat × Nat) := [(0x4082003002001,90117),(0x189004175002001,90117),(0x67003175002001,0x16005190),(0x26b00402a002001,90117),(0x189067175002001,90117),(0x18d08002a002001,0x16005004),(0x4156003002001,323589),(0x402a0020010b6,90117),(0x670030020010b6,0x1600500e),(0x670030020010b6,90117),(0x6700301f002001,0x1600500e),(0x400301f002001,323701),(0x18500402a002001,0x1600500e),(0x18500402a002001,90117),(0x26c004003002001,90117),(0x19300402a002001,90117),(0x67003002001014,0x16005190),(0x4156003002001,2359301),(0x6700318f002001,0x16005190),(0x6700318f002001,90117),(0x400326d002001,90229),(0x402a0020010f5,90117),(0x6700326e002001,90117),(0x4003188002001,90229),(0x402a00200118e,90117),(0x670030020010b6,0x16005189),(0x6700301f002001,0x16005189),(0x400301f002001,1458293),(0x18a00402a002001,0x160051e2),(0x18a00402a002001,90117),(0xed00402a002001,90117),(0x26c00402a002001,90117),(0x26f00301f002001,0x16005004),(0x40f3003002001,0x160050ec),(0x40f3003002001,90117),(0x4270003002001,90117),(0x400301f002001,0x16005161),(0x400301f002001,0x4f005161),(0x400301f002001,20833),(0x53271003002001,0x16005004),(0x4271003002001,90117),(0x4184003002001,0xcc016005),(0x4184003002001,90117),(0x40030020010b6,0x16005186),(0x40030f1002001,0xcc016005),(0x4003135002001,0x16005161),(0x4003272002001,0x16005161),(0x41b1003002001,0x1600500d),(0x309d00200107c,0x1600515a),(0x309d002001173,0x16005004),(0x400309d002173,90117),(0x880871cf002001,0x16005004),(0x40881cf002001,90117),(0x309d0a1002001,0x16005004),(0x40030a1002001,90117),(0x309d002001173,0x1600515a),(0x15a00309d002173,90117),(0x15a00c09d002001,90117),(0x15a00309d002001,0x1609e005),(0x309d0a1002001,0x1600515a),(0x15a0030a1002001,90117),(0x4003273002001,249861),(0x400c09d002001,0x1623b005),(0xc09d002009020,0x16005004)]
noncomputable def s25_stB8_14 : List (Nat × Nat) := [(0x322000200107c,0x16005010),(0x3021002078020,0x16005004),(0x322400200107c,0x16005004),(0x308700200107c,0x1600515a),(0x308709d002001,0x16005004),(0x408809d002001,90117),(0x400309d002001,0x170016005),(0x309d002001020,0x16005004),(0x400309d002020,90117),(0x309d1bf002001,0x16005004),(0x400309d002001,0x3d016005),(0x400309d002001,249861),(0x41c709d002001,90117),(0x3021002001020,0x16005004),(0xc003021002020,0x16005004),(0x4003021002020,90117),(0x309d017002001,0x16005004),(0x4003017002001,0x1609e005),(0x400309d002001,0x274016005),(0x400309d002001,0x275016005),(0x309d0020010b6,0x16005004),(0x400309d0020b6,90117),(0x309d124002001,0x16005004),(0x400309d002001,0x160050ec),(0x400309d002001,0x119016005),(0x6400309d002001,0x4f016004),(0x309d0020010df,0x16005004),(0x309d276002001,0x16005004),(0x4003276002001,90117),(0x30210020010b6,0x16005004),(0x309d0ea002001,0x16005004),(0x40030ea002001,0x4f016005),(0x40030ea002001,90117),(0x15a00300200107c,0x1623b005),(0x4088277002001,90117),(0x41c7199002001,90117),(0x40a3003002001,90117),(0x8812700200107c,0x16005004),(0x27800300200107c,0x16005004),(0x30a100200107c,0x1600515a),(0x30a1002001173,0x16005004),(0x40f4003002001,249861),(0x4003002001279,249861),(0x15a003002001173,0x1623b005),(0x41c7003002001,250014),(0x41c7199002001,249861),(0x3002078001020,0x3d005004),(0x8827800200107c,0x16005004),(0x30a1002001173,0x1600515a),(0x4088003002001,90260),(0x300227a00107c,0x16005004),(0x301f00200107c,0x94005004),(0x6400300200107c,90260),(0x15a00300200107c,0x1609e005),(0xc00301f002001,0x3d005004),(0x4088127002001,0x96016005),(0x4088127002001,90117),(0x4278003002001,0x96016005),(0x4278003002001,90117),(0x41c6003002001,249861),(0x41c7003002001,90260),(0x15a01f00200107c,90117),(0x64003002001173,90117),(0x4088126002001,90117)]
noncomputable def s25_stB8_15 : List (Nat × Nat) := [(0x427b003002001,90117),(0x4059003002001,249861),(0xb700301f002001,0x3d005004),(0x40b7003002001,249861),(0x400301f002001,0x3d0051d5),(0x193004003002001,90260),(0x400301f002001,0x3d00500e),(0x408801f002001,323589),(0x6400301f002001,606212),(0x15a00401f002001,323589),(0x4088135002001,90117),(0x427c003002001,90117),(0x400324c002001,249861),(0x427d003002001,90260),(0x3087002001173,0x1600515a),(0x15a003002001173,0x16195005),(0x427e003002001,249861),(0x427f003002001,90260),(0x300227a00107c,0x16094004),(0x15a003002001173,0x1609e005),(0x15a01f002001173,90117),(0x194003002001173,90117),(0x515a003002001,61),(0x301f00200107c,606212),(0x19c00300200107c,90260),(0xc003002001020,0x3d005004),(0x4003002001020,249861),(0xc003199002001,0x3d005004),(0xc0f6003002001,0x3d005004),(0x40f6003002001,249861),(0x400301f002001,606224),(0x15a0030f1002001,90117),(0x419b003002001,90260),(0x4280003002001,249861),(0x640880020010b6,90117),(0x40030020010b6,249861),(0x4003199002001,0x3d00500e),(0xe004199002001,249861),(0xe00401f002001,148),(0x281004003002001,90260),(0x4282003002001,249861),(0xb7003199002001,0x3d005004),(0x4003199002001,0x3d005283),(0x19d004003002001,90260),(0x19c00301f002001,606212),(0x402a00200107c,90117),(0x1000402a002001,90117),(0x3002078001279,0x1609e004),(0x40030a1002001,0x1623b005),(0x4284003002001,90117),(0x41c7126002001,90117),(0x4285003002001,90117),(0x41c7135002001,90117),(0x4286003002001,90117),(0x31bf002001020,0x16005004),(0x30a100200107c,0x16005010),(0x100030a1002001,90117),(0x1e9002009001020,0x16005004),(0x22300300200107c,0x16005010),(0x22300300200107c,90117),(0xa300300200107c,0x16005010),(0x100a3003002001,90117),(0xb700300200107c,0x16005010),(0x300217700107c,0x16005010)]
noncomputable def s25_stB8_16 : List (Nat × Nat) := [(0x16700300200107c,90117),(0x28700300200107c,90117),(0x590030020d307c,20484),(0x40030a1002001,0x1609e005),(0xa700300200107c,0x16005004),(0x3200002001020,0x16005004),(0x3002078001020,0x16004064),(0x40a3003002001,0x96016005),(0x40030a1002001,0x16288005),(0x401f0a1002001,90117),(0x40030a1002001,0x4f016005),(0x19f00300200107c,90117),(0x40b700900107c,90117),(0x1f00200900107c,0x4f005004),(0x6400300207c020,90117),(0x4289003002001,90117),(0x28a00300200107c,0x4f005004),(0xc00300200107c,0x160050ed),(0xed00c00300207c,90117),(0xa900300200107c,0x16005004),(0x428b003002001,90117),(0x31240020010b6,0x16005004),(0x40f4003002001,323589),(0x328c0020010df,0x16005004),(0x400328c002001,90117),(0x590a3003002001,0x16005004),(0x40a3003002001,0x161a4005),(0xa300301f002001,0x4f005004),(0x40a3003002001,0x1628d005),(0x400301f002001,21127),(0x40a3003002001,0x4f016005),(0x40a3003002001,323589),(0x30020780010f5,0x16005004),(0x300228e00107c,0x16005004),(0x6400300200107c,90532),(0xed00301f00207c,90117),(0x301f00200107c,323684),(0x328f00200107c,0x16005004),(0x40031a5002001,90117),(0x300229000107c,0x16005064),(0x50ed00300207c,2691094),(0xed00300200107c,323606),(0x40b70090010f5,90117),(0xed00326e00207c,90117),(0xed1a700300207c,90117),(0x160ed00300207c,79),(0x300217700107c,0x4f016064),(0x300217700107c,90212),(0x313500200107c,0x4f016064),(0x40030f7002001,0x4f016005),(0x30ef0020010b6,0x16005004),(0x40030f7002001,90117),(0x4292003002001,90117),(0xa7003002001020,0x16005004),(0x40a7003002001,90117),(0x293003002001020,0x16005004),(0x1e9003002001020,0x4f016004),(0x294003002001020,0x16005004),(0x28a003002001020,0x4f005004),(0xa9003002001020,0x16005004),(0x295003002001020,0x16005004),(0x3002296001020,0x16005004),(0x4126002001020,90117),(0x143003002001020,0x16005004)]
noncomputable def s25_stB8_17 : List (Nat × Nat) := [(0x1c5003002001020,0x16005004),(0x53003002001020,0x16005004),(0x1c0003002001020,0x16005004),(0x59003002001020,0x16005004),(0x301f002001020,0x4f005004),(0x4003002001020,0x160051a0),(0x29700301f002001,0x16005004),(0x4297003002001,90117),(0x4003002001020,0x160050ed),(0x4298003002001,90117),(0x3002177001020,0x16005004),(0x4003126002001,0x16005223),(0x2990a7003002001,0x16005004),(0x400329a002001,0x16005223),(0x400301f002001,0x16005223),(0x4299003002001,0x16005010),(0x591c0003002001,0x16005004),(0x193004126002001,90117),(0xe064126002001,90117),(0x1000429b002001,90117),(0x29c004127002001,90117),(0x40a9003002001,90117),(0xe143126002001,90117),(0x29d004126002001,90117),(0x4293003002001,323606),(0x41260020010b6,0x1600500e),(0x41260020010b6,90117),(0x1430030020010b6,0x1600500e),(0x1430030020010b6,90117),(0x14300301f002001,0x1600500e),(0x400301f002001,324170),(0x185004127002001,0x1600500e),(0x185004127002001,90117),(0x29e004003002001,90117),(0x193004127002001,90117),(0x29f00301f002001,0x16005004),(0x40b7003002001,0x4f005010),(0x5929f003002001,0x16005004),(0x429f003002001,90117),(0x42a0003002001,90117),(0x400301f002001,0x16005167),(0x400301f002001,0x4f005167),(0x400301f002001,20839),(0xdb2a1003002001,0x16005004),(0x42a1003002001,90117),(0x42a2003002001,0x1609e005),(0x42a2003002001,90117),(0x40030020010b6,0x1600522e),(0x40030f1002001,0x1609e005),(0x4003135002001,0x16005167),(0xa90030020012a3,0x16005004),(0x40032a4002001,0x16005167),(0x42a5003002001,0x16005010),(0x42a6003002001,0x4f016005),(0x42a6003002001,90117),(0x30f10020010b6,0x16005004),(0x401f0f1002001,0x1600500e),(0x640030020010b6,0x1618100e),(0x40030020010b6,0x16181185),(0x419b01f002001,323589),(0x419b135002001,90117),(0x4280135002001,90117),(0x1f00204e0010b6,0x16005004),(0xf600301f002001,0x4f005004)]
noncomputable def s25_stB8_18 : List (Nat × Nat) := [(0x40f6003002001,323589),(0x405901f0020b6,0x1600500e),(0xe0040590020b6,90117),(0x6401f0020010b6,0x1600500e),(0x401f0020010b6,0x16005185),(0x15500301f002001,0x4f005004),(0xed0640030020b6,0x1600500e),(0x640030020010b6,0x1600500e0ec),(0xec0030020010b6,0x1600500e),(0x640030020010b6,0x160052a7),(0x40030020010b6,0x160051ae),(0x1ae0040030020b6,90117),(0x40030020010b6,0x160052a8),(0x40030f1002001,0x1af016005),(0x40030f1002001,0x1617f005),(0x31800020010b6,0x16005004064),(0x31800020010b6,0x16005064),(0x40030f1002001,0x4f016005),(0x30021770010f8,0x16005004),(0x640030020010b6,0x16181004),(0x640030020010b6,90497),(0x30021770012a9,0x16005004),(0x2440030020010b6,0x16005004),(0x530030020010b6,0x16005004),(0x40530030020b6,90117),(0xdb0030020010b6,0x16005004),(0x2780030020010b6,0x16005004),(0x590030020010b6,0x16005004),(0x40590030020b6,90117),(0xb70030020010b6,0x16005004),(0x301f0020010b6,0x4f005004),(0x40030020010b6,0x16005182),(0x40030020010b6,0x160050ed),(0xed0040030020b6,90117),(0x40030020010b6,0x160050ec),(0x640030020010b6,0x16005182),(0x15500301f002001,20484),(0xed0640030020b6,90117),(0x640030020010b6,0x160050ec),(0x640030020010b6,323606),(0x30021770010b6,0x16005004),(0x41350020010b6,90117),(0x1830030020010b6,90117),(0xb70030020010f5,0x4f016005004),(0xec004188002001,0x1600500e),(0x59278003002001,0x16005004),(0x59155003002001,0x16005004),(0x400301f002001,0x4f0050ec),(0x19300401f002001,323589),(0x193004135002001,90117),(0x2aa004003002001,90117),(0x400301f002001,323973),(0xb7059003002001,0x4f005004),(0x4059003002001,0x4f0051d5),(0x405901f002001,0x4f00500e),(0x301f0020010f5,0x4f005004),(0x40b7003002001,0x4f0051d5),(0xec064188002001,0x1600500e),(0xe064188002001,90117),(0xb70030020010f5,0x4f005004),(0xe0ec188002001,90117),(0xb70f6003002001,0x4f005004),(0x400301f002001,323821),(0x301f0020011b3,0x4f005004)]
noncomputable def s25_stB8_19 : List (Nat × Nat) := [(0xe00401f002001,323589),(0x6400301f002001,324053),(0x18300301f002001,0x4f0051d5),(0x400301f002001,324267),(0x400301f002001,0x4f0052ac),(0xe18301f002001,323589),(0x400301f002001,0x4f0052ad),(0x2ae00401f002001,323589),(0x6400301f002001,323588),(0x2ae004135002001,90117),(0xb8004003002001,90117),(0xe183135002001,90117),(0x1ae004003002001,323606),(0x530030020011d4,0x16005004),(0x40530030020dd,90117),(0x530030020010df,0x16005004),(0x40530030020df,90117),(0x532af003002001,0x16005004),(0x42af003002001,90117),(0xdb0030020010dd,0x16005004),(0x2b00040030020df,90117),(0x42b1003002001,90117),(0x2b20030020010df,0x16005004),(0x42b2003002001,90117),(0x42b3003002001,90117),(0x32b40020010df,0x16005004),(0xb70030020010dd,0x16005004),(0x590030020010df,0x16005004),(0x40590030020df,90117),(0x5923e003002001,0x16005004),(0x590030020010f5,0x16005004),(0x590030020011b3,0x16005004),(0x40590030021b3,90117),(0x40030020012b5,0x160050ec),(0xec004188002001,0x16005193),(0x193004188002001,90117),(0x19300426e002001,90117),(0x1a60030020010f5,0x16005004),(0x1b20030020010f5,0x16005004),(0x640030020010f5,0x16005004),(0x42b6003002001,0x160050ec),(0x2b7059003002001,0x16005004),(0x4059003002001,0x160050ec),(0x4059003002001,1150981),(0x40b7003002001,1150981),(0x19300401f002001,1150981),(0x1930042b8002001,90117),(0xb9004003002001,90117),(0x640030020011b3,90117),(0x2b900301f002001,0x16005004),(0x42b9003002001,90117)]
noncomputable def s25_st8 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s25_stB8_0
  | 1 => s25_stB8_1
  | 2 => s25_stB8_2
  | 3 => s25_stB8_3
  | 4 => s25_stB8_4
  | 5 => s25_stB8_5
  | 6 => s25_stB8_6
  | 7 => s25_stB8_7
  | 8 => s25_stB8_8
  | 9 => s25_stB8_9
  | 10 => s25_stB8_10
  | 11 => s25_stB8_11
  | 12 => s25_stB8_12
  | 13 => s25_stB8_13
  | 14 => s25_stB8_14
  | 15 => s25_stB8_15
  | 16 => s25_stB8_16
  | 17 => s25_stB8_17
  | 18 => s25_stB8_18
  | 19 => s25_stB8_19
  | _ => []).getD (i % 64) (0,0))
noncomputable def s25_hB8_0 : List (List Nat) := [[0x8007005001006,0x138d54004e251],[0x100a009001007006,20488,320578],[0x7005001006,320849],[0xb006005001004],[0x100a009001007006,20488,320578],[0x6005001004,321294],[0x1008007005001006,9],[0x100800e001007006,5,0x139910004e742],[0xe007005001006],[0x100f006005001004,16],[0x1011007006005001,73741,321676],[0x100800e001007006,5,0x13a110004e742],[0x11007005001006],[0x100f007005001006,16],[0x1014007006005001,73741,321867],[0xe006005001004],[0x100400e001007006,20488,0x13a810004ea42],[0x1003009001007006,0x800500d004,0x139b14004ebc3,321926],[0x100d00a001007006,83902485,0x138b10004e3c3],[0x100b00e001007006,20488,322372],[0x500100d007006,0x139f14004e483,322246],[0x1016014005001009,0xd007006],[0x17005007001006,322641],[0x19007005006],[0x101401a00500100e,0xd007006],[0xe005007001006,322897],[0xe007005006],[0x101001b005001009,0xd007006],[0xe001006005004],[0x1007005006001004,14,323345],[0x101c00d009001006,0x1b01d015005],[0x100a01e001007006,0x500401500d],[0x1200900a006007,0x13b20c004efc3],[0x300700d009006,0x13ba14004edc4],[0x100a020015001007,0x10006009005012,536],[0x100100800700600e,67145741],[0x12008001006],[0x1009001007006004,0x11010005],[0x1009001007006004,0x1100b00e005],[0x100800f001007006,5],[0x5001008007006],[16805894],[0x100d011008007006,0x900f012005001],[0x100f008007009006,0x1100100400d],[0x100f005001007006,45058],[0x100800b009007006,0xe00d00f],[0x102600e009006007,139267],[0x101100f001007006,0xe008005],[0x1011005001007006,32779],[0x100f00900d007008,57354],[0x100801200f001006,0x9007005],[0x100f001008012006,0x700900e005],[0x100500d001008007,24591],[0x1008009007006],[0x100100500d008007,6],[0xd008007],[0x102800b001007006,0x1401300d00e005,0x354001f4d2,601],[0x100500c001007006,0x1100e003013],[0x100500c001007006,0xe022004],[0x1007008005001006,61451],[0x100100d007021008,0x902f012],[0x100500100e007009,0x3000f008006021,1109],[0x100f011007009006,0x800400e],[0x100700100e005009,0x11030008006021]]
noncomputable def s25_hB8_1 : List (List Nat) := [[0x100f011009007006,48],[0x102300f00d008009,39],[0x1007005006001004,49],[0x7011005006],[0x1005012001009007,0x8003004027,0x13c51c004f081],[0x100900500100e007,0x800300a027012,0x13cd1c004f281],[0x100c032001006007,0x1201400800e,324875],[0x1009028008001006,67317765,324949],[0x100a02c005009007,0x27008006004001,325249],[0x102c005001009007,0x800300a,0x13d408004f281],[0x1009001006007004,0x11010005],[0x1009001006007004,0x1100b00e005],[0x100902602800800d,14],[0x1009007005006011,0x3501b00e02d02c,128323],[0xd006014001012,128390],[0xb006007001004],[0x100d008001006009,61457],[0x101100f008006009,0x401202800500d],[0x100600100d008009,17],[0x100f00800e009006,73741],[0x5011007001006],[0x1006005004],[0x100c009005006007,0x14001004029037,0x13ce14004f184,0x8440000891,0x106c0000d57],[0x103801200d001008,6,0x13e228004f789],[0x100100d005008007,233476,325973],[0x1014009008005007,53287,326225],[0x100f001011007004,0xe002009012],[0x100100f011007004,0xb00e002009012],[0x1011008001007006,0x900b00e00d012],[0x101100500d007008,0x900f012],[0x100f00d008009007,0x1100a00e025004],[0x101201100d007008,0xf00b005009],[0x100d00f008009007,0x1103a012],[0x100500f00d008009,0x400302300b00e,91],[0x100100e009011007,0x500400302300b],[0x100d001008007004,0x3b00200e005],[0x1001005021008007,0x600e00d009,326485],[36872],[0x7005009008],[0x8007009006,326727],[0x100702100e009006,225281],[0xe02900900d006],[0xa02600900e007],[0x100f00e00d009008,10],[0x101c00100d007006,0x800b00502e],[0x100e00c006009007,0x1200502f037001,0x143c00003cd,1105],[0x102e009001007006,0x803c005012],[0x100b00600700e009,0xd00f008005001],[0x100900702c008,324672],[0x100100800a009006,28712,326978],[0x103a00d00e008007,20486,327234],[0x1005007030001006,0x800b00d],[0x1005009001007006,32813,0x13d90c004f242,323653],[0x1200502c009007,0x13c50c004f340],[0x100900700d001006,0x301203d00e,0x7d310004fd83,327365],[0x1008031001009006,57349],[0x100100d009008007,69638],[0x500100d008007,326471],[0x900a00800d007,327490],[0x1002009001007006,11],[0xd008007],[0xd008007],[0xe00900a008006],[0x901200d011008]]
noncomputable def s25_hB8_2 : List (List Nat) := [[0x100e01200d007008,9],[0x100f01200d008009,0xe028011,0x13fd50001f60f],[0x1100700d009008],[0xa00e009006007,327874],[0x100b00500e007006,0x900301400f00d,327833],[0x100300c005007006,69646],[0x1030009007005006,0xe001028021037,0x14051c001f546],[0x102103800e001006,0x9008012014,0x14051c001f585],[0x100b01200100e006,8,0x13dd10004f841],[0x801200100e006,328258],[0x100d005008009007,24586,328514],[0x100d005009008007,10,328770],[0x400b007006,329026],[0x100e009030001006,0x800b00702c005,0x7d518001f585,326727],[0x100900800100e006,0x3012007040,0x1410080050241,128195],[0x100804000100e006,0x7005012009],[0x100d00e012009006,0x14007013,329090],[0x100d01200e006009,77859],[0x100500102d011006,0x700900e],[0xb002005007006],[0x100700b001009006,3],[0x100700c009001006,0x1100800e003],[0x1005001011007006,32779],[0x100c00e009007006,17],[0x500d007006],[0x104200a001007006,0x5008004003002,320322],[0xd007006],[0x43001002007006,329282],[0x100d001003007006,68,329539],[0x101200d003006007,9,0x14250c0050843],[0xb00200d007006,0x141f280050644,0x138d4c001f613],[0x100600d008009007,14,329862],[0xd006009008007,0x7d93c0050985,330450],[0xd009007,0x1429100050ac2],[0x1009001008007004,0xd00200e00a005],[0xe011007006004],[0x100b003007011006,0x400900e008,0x7d1540050b46],[0x104600300e001006,32808,330562],[0x2009007006],[0x100700e00b006009,13],[0x100d00900b00e006,50470919],[0x100f00700800b006,73737],[0x100d00c007006009,0x1a010015,0x139f40004e48e,0x14314c001f693,128731],[0x100304700702c006,0xd00b009,0x7d3480050d44,0x7d7500050cd2],[0x100300d007006009,0x800b00400a00e,0x7d33c0050e8e,0x143b400050f4f,0x14296c0050b12],[0xb003014007006,128532],[0x100e00600d009008,7,331330],[0x100800100e006009,20487,0x143d10001f4c4],[0x102100100d009006,32796],[0x102100900100d006,12295],[0x102e00700500900e,55],[0x102100900700e006,0x3803502e],[0x102e00900100500e,0x37021007],[0x102e00d00e007006,225313],[0x100803504b00900e,0x1300a02101b00d,1306],[0x100e001007006009,0x2900302d],[0x102e001007006009,0x2900800302d],[0xd00600e001009],[0x100e007008005009,13],[0x100e009021005001,0x6023008030007,0x385400009d4],[0x100e012004007009,0x2100a034],[0xe00d009008],[0xe00d009008],[0x100e00100d009006,8199]]
noncomputable def s25_hB8_3 : List (List Nat) := [[0x101600e008001006,0x400900301201c],[0x100d001007009008,0x3c01600e],[0x1006007001008012,0x2101402c00e032,0x7dd34005104b],[0x100602100803800e,73741,0x13d1440051150],[0x102e02100100e006,0x303801a007030,0x1450001f74b,0x8540000494],[0x100101200d00e008,50561046,0x144530004f448],[0x1032007001008012,0x602102c00e,0x7dd34005104b],[0x100602103800e008,73741,0x144d440051250],[0x3803002100e006,128836],[0x103801200d00800e,135169,0x1449140051341],[0x103800100d00e008,24609,332881],[0x104d00100e009007,0x6027008,324432],[0x102c00400e006007,0x10035009,333140],[0x100e006005009007,0x10035004,0x13c940004f385],[0x100400600e029007,217097,0x145950005120b],[0x101400800e001007,0x12032006,0x13ca40004f50b],[0x100500100e009007,0x6029027021,0x13c938005154d,333456],[0x101100d02f007021,0xe005001009008,0x7d83c004fb40,0x658001f790],[0x3000e006009],[0x103000e02d007009,41],[0xd00300e006009],[0x101e00700600e009,10,333774],[0x2900a00e007009,334028],[0x100602e009001007,0x2f004027030008,0xd4c000128e],[0x100d00e01c007006,0x904d030021,334162],[0x101b00d008007009,22,334222],[0x1014007008005009,53270],[0x101000e00800d009,7,334415],[0x1000e00800d009,334799],[0x100e004001009007,0x802204c006,0x7d640005150b,334551],[0x100104f008009007,0x600e029027005],[0x102e00900100e006,0x12014003007],[0x102e00900100e006,0x36012003007],[0x100300700100e006,0x37012014],[0x100e00500d009006,28720],[0x100600100700e009,188424],[0x102e00e007009006,0x802f004014],[0x700500100e009],[0x102e00e009007006,221264],[0x103600d00e008009,0x14013002],[0x100e00500d009006,28720],[0x102c01a032007009,32781],[0x100e00c014009007,39,0x1475440051c51],[0xb007006004,0x147d400051ecf],[0x100600100700900e,55],[0x103702e00700e006,32821,0x148148001f44e],[0x500800d009007,336207],[0x1000e007006009,336014],[0x1014007008005009,53264],[0x102100e007006009,167939],[0x1012001007006009,0x29008003],[0x600500100e009,326720],[0xe00d009006],[67145742,335746],[67145742,335618],[0x103600d00e009008,10,335362],[0x100e00900100d006,0x1200300702e],[0x102102e001009006,0x8003012007],[0x100100e007009008,0x303c00d016,336387],[0x101c00e00d001006,0x400302701d009],[0x100701200100e009,0x800302703c,324424],[0x100600101100e009,5],[0x103500903000600e,225313],[0x5100e007009]]
noncomputable def s25_hB8_4 : List (List Nat) := [[0x103502100700900e,0x4014020012006,336590],[0x5200e009007,336719],[0x102100600e00d009,16,336975],[0x100600500400e007,335905,0x148d50001f550,337111],[0x100500105100e007,50],[0x101c02100600e009,0x1a03000d],[0x102100700600e009,0x1a02e00d],[0x2e00700e009],[0x102e00e007009006,0x2a02f004021],[0x500100e009],[0x100d00e009007006,114734],[0x105300d00800e009,81939,0x1499540052551],[0x102100e007006009,0x2f02a003],[0x1012001007006009,0x2f008003],[0xd00e008009],[0x102e00e007006009,110595],[0x102e00e007006009,110595],[0x3000e006009],[0x2f02a03000e009,337742],[0x3000e007009,338004],[0x2f02a03000e009,338253],[0x1000600900e007,0x14a14c0052752,338517],[0x2a00e009],[0x101d00e00d007009,26],[0xd00300e006009],[0x2f02102a009],[0xa00600700e009,0x14973c00526ce],[0xa00e007009,338892],[0x100600800d00e009,7],[0x800d00e009],[0x800d00e009],[0x101c00700600e009,0x1a03000d],[0x100700602f00900e,0x1201c02e],[0x100700600800e009,0x2e03c00d016032,129042],[0x100701c00600e009,188429],[0x100401300200900e,73],[0x100e02e001009006,0x800301a007],[0x100e00d001009008,0x4003007029016],[0xe00600d009,0x14b24400527ce],[0xe009007,0x14a2400052d4f],[0xe009007,0x14a6400052d4f],[0x1000e00800d009,339535],[0x1000e00800d009,339535],[0x900400e007,0x14bb5c0052d54,339163],[0x100500100e009007,22,338509],[0x100200900700e004,20481],[0x100700600800e009,45066,128335],[0x100e00902e00d006,0x4001002007],[0x100600200e00900d,28676,339906],[0x1029002006009007,13],[0x100e00700601c009,192517],[0x102100e007008009,0x2603c00d038,0x7e04800530c1,0x7d54c0053152],[0x101d00600e004007,0xa022029,0x14c63c001f58f,0x7e2540052d54,339671],[0x1010006002009007,10],[0x100700200600e009,0x800b00d,0x14cd2000532c2,0x149934001f54d],[0x3500d00e009,0x7e23400534c2,341332],[0x100b00600400d007,8,0x14d944001f551,0x14dd540053554,0x14df6000535d6],[0x100b00801000e009,85,340620],[0x105600600f00e009,7,340810],[0x105301300d00e009,8212,337491],[0x3200e010007009,0x14d2280052f8a],[0xd006009007,0x14d844005354f],[0x800900d007,341839],[0x100800e005001009,319516]]
noncomputable def s25_hB8_5 : List (List Nat) := [[0x100d01c009007006,78],[0x400500100d007,0x14d93c001f54f],[0x100602f00e00d021,356368,342091],[0x100602f00e009003,0xa02100b00700d,0x7d6380053849,529],[0x1008007001006009,0x1202f030],[57353],[57353],[0x100100e007006009,0x8003002],[0x100900d007005006,0x4027001003030],[0x1001007021006009,0x2300800d03000e,0x385400009d4],[0x103000d021007006,0x38027023],[0x102800801b00900e,0x2100300d03504b,0x13600000293,0x468000051a],[0x102100100300d009,0x8007029030],[0x1008009006001007,16],[0x100d00700e005008,0x1200302602f02c,342531],[0x1032007001006009,0x2d029027008],[0x1032001007006009,0x2700800302d],[0x102100100d006009,0x800700a02201d],[0x8007009011006],[0x1007009001011006,0x8010002],[0x100700e00100d006,36867],[0x802c007012009,128129],[0x102c032001007009,0x8010003023012],[0x100600700d012009,35,0x7d14c001f744],[0xd007009008],[0x100e00100600d009,0x8029023007],[0x100800e006001007,0x1203201d,0x13ca40004f50b],[0x100d011007001008,0x600e012009],[0x103000d00e001006,0x400900301d],[0x101200700100e009,0x8003027,0x13cd20004f282],[0x100501400e00d006,16789511],[0x101300d01400e006,196652],[0x1011001007006009,0x3000800f00e],[0x100800600700100e,0xd01402e],[0x100500d007009006,4099],[0x100100700600e009,13],[0xd00e009007006],[0x1007006008001009,0x3300a03200d,342801],[0x1008009006001007,0xd04a032030],[0x100d00700e005008,0x302102c012],[0x102100e00600700d,225324,0x14ed64001f4cf],[0x101200d02c00800e,229431],[0x100e001007006009,0x21029027008,0x13d31c001f587],[0x1010002001007006,167944,343128],[0x1027021009007006,184361],[0x100900404d012007,57364,0x14f2400053c0b],[0x1200e009007],[0x100400d008001007,14],[0x100f00d008004007,14,0x7d2440053e0c,343633],[0x100d005009007008,1],[0x100100800e007009,6],[0x100800200500e007,6],[0xd00e008009007],[0x100500600700900e,0x3000d001],[0x100e021007006009,0x1a010035008,0x13d31c004f382,324173],[0x100e00d009007008,0x6005001039],[0x100e00d008009007,204820,344078],[0x101201000700d008,50,344138],[0x100700d00e009008,0x600a001051],[0x100500900d007006,0x100303001300e],[0x100100600700900e,0x3702100d02e],[0x100d021003009007,14],[0x100700e00500d006,0xa01b00100302f],[0x1007001012006009,0x29030008]]
noncomputable def s25_hB8_6 : List (List Nat) := [[0x700600d00e009,344463],[0x100801200500600e,0xd01a004002],[0x1005035009007008,0xd00100e],[0x103200100700900e,0x1a006008],[0x400d008007],[0x103200d00800e007,106501,0x150128001f841],[0x100600803500e01b,0x5b05a00500d028,0x150d500054250,473],[0x103200800d006009,200731],[0x103200d008006009,50499611],[0x101b03a03500700e,4],[0x100e00d008006009,0x100302201b],[0x100101e00900d006,0x8003007021,128833],[0x100700100d009006,12321,128833],[0x100703002100d006,0x4027001003],[0x100802d001006009,0x27007032],[0x1009001034021012,0x8003004,344773],[0x1003001009021012,0x10004002034020,0x150f14001f544,538],[0x100d005001008007,3,345345],[0x1001005012007004,0x2900b00e02c,345554],[0x103200d028009006,7,345434],[0x103302801a006009,0x3501400502d],[0x100e001007006004,11,345678],[0xa00401200e,0x151d200054682],[0x9019004006],[0x100602401b028009,57357,346328],[0x102802402101b006,0x2045005035009,847],[0x1028001024006009,0xa00e00800d01b,724],[0x103502802401b006,57413,128263],[0x104100e021004012,65545,346196],[0x100703002e006005,0x3700e028035],[0x102c028029005004,14],[0x100d007003009006,16402],[0x102601200700e004,8261],[0x102600100700e004,0xb002045],[0x100801b02500700e,0x4b00d005,0x7d818001f601],[0x100802101b00700e,0x2802503504b026,0x940000034f,656],[0x1007001009017006,208929,128905],[0x1012027008009006,0xe00502f00d017,0x7d81c001f447,3281],[0x701901b006009,0x7d84c001f60f],[0x104d028032019009,0x3f00102d,346054],[0x2800d009006,128519],[0x102d02c00700e004,40965],[0x104d00d004009006,40],[0x603b00e007004,129217],[0x102600801b007004,33574968],[0x103b00101b007004,0x200e00504a],[0x1034004007006009,0x1200a00e00d],[0x103401d001006007,0x3802304c008010],[0x100100704c021012,0x8006004009,344772],[0x900d007008,342337],[0x1001009007006004,39],[0x1001007006009004,159749],[0x103500900e005007,0x1400d00601a],[0x1031007006001004,11,346446],[0x1021005001012009,0x8003007,346817],[0x400d012006009,346498],[0x103200d008006009,50499611],[0x100e00d008006009,0x100302201b],[0x1200d00300600e,0x152d20004ed83],[0x1002001007009004,73767],[0x102500d008007009,12302],[0x102500d008007009,0x500300a00b],[0x101200600800700e,0x1701b00d00a],[0x101201700d00800e,0x500603103501a,0x13b5440054b85]]
noncomputable def s25_hB8_7 : List (List Nat) := [[0x6008009007004],[0x1001009008007004,53250],[0x1001009008007004,0xd002005],[0x700900e,347394],[0x101b00e02c007009,143407],[0x103502100700500e,0xb014037009,0x153b3c0054d44],[0xb00900500e007,0x1505400054f85],[0xb00d009001006,348232],[0x100601204d001009,0xb00800d00e,0x1549400055189],[0x104d00900d00600e,135186],[0x800e006009,347272],[0x800d00e006009],[0x104d00e00d009006,11],[0x1017028009001006,14,349009],[67145742,349442],[0xc00900e006],[0xe00900d007008],[0xd00900e008007,349521],[0x800e005007],[0x100300e005001006,0x800b009007,0x150804001f481,348098],[0x102c032005001009,0x800b00600e007,0x153a04001f481,0x12540054e02],[0x100a00700e006009,13,0x154e0c0055241],[0x102d001005007009,139267,129288],[0x100302b00e009006,13,349892],[0x100300100e006009,8],[0x100703200d009008,10,0x15510c0054c41],[0x100d00100e006009,12296],[0x105d00e005001006,0x900700400304d,0xb440055801,529],[0x101b02600800d009,18],[0x1008027019005007,20],[0x101300d01400e006,4099],[0x1012001007009004,0x1000302302c002],[0xd012003006009,350275],[0x12003009007],[0x11009003007006],[0x100703000100d006,67145731],[0x103000d007006021,311352],[0x102d029007006009,8,350535],[0xd009007008,350801],[0x102101202c009007,39,0x156d5c0055981],[0x1007002012001004,0x3701000302302c,351320],[0x1041004007009012,225313,351053],[0x101202c007006004,50475024,351320],[0x100700101100d008,0x4009021010002,1175],[0x1201100d008],[0x102702c007001004,0x10002003023012],[0x1007004003006009,79],[0x100d008022006009,4169,350341],[0x102304102c001009,0x8010003012021,351571],[0x100900d001008007,3,351809],[0x100800100700d004,0x904f002],[0x104f00400d007008,9],[0x100d007003006009,67182606,346500],[0x100d005001008007,3,345153],[0x1300d012006009,350279],[0xe00d012006009],[0x100300700e00d006,67145729],[0x1003012059001009,0x801000402000e],[0x1029001007006004,65538],[0x29023007006004],[0x1014006034001007,0x38023008022],[0x100700e00d009006,50405406],[0x100101e00d007006,0x9021032,128854],[0xd00a006009007,0x14f0080053c81,0x7dd3c001f744,128851]]
noncomputable def s25_hB8_8 : List (List Nat) := [[0x102c01200d00e008,12321,0x13d120001f4c8],[0x101e00d007004006,12297],[0x100100d007006004,8201],[0xd02f00801b00e,0x7d818001f601],[0x700d006012009,0x7dd38001f741,128079],[0x102602102801b00e,0x900804b045,0x7d5080056001,0x158150001f602],[0x101400900600e007,0x2904c01203501b,0x157e0c001f743,0x7d110001f6c4,0x7dd4c001f74a,0x7e66c000035a],[0x1023009007006004,0x2900301b],[0xe00400900700d,0x7e63000560c3],[0x100500d001008007,3,0x14f8080053e41],[0x900d004007008,352769],[0x100900d004007008,14],[0x104b00e006005007,0x3802300a012004],[0x100e00900d007008,67117057],[0x1005006004009007,0x2902700a020],[0x1019005027009007,106504],[0x101201d004006007,0x3802300a022],[0x100b00600400d007,0x3404b008,0x158944001f511],[0x100700e00102c012,33,353089],[0x100900700500802d,0x1b00d03200e006,0xb400056386,2520],[0x100e03200d008009,0x300a02901b],[0x100e03200d008009,167963],[0x1029007003009006,13],[0x102d021007006009,0x2900d003,353351],[0x100e00d009012008,50335788,353475],[0x1004002007009006,0x2901900e02d005],[0x1045032007009006,159823,350532],[0x1052007003009006,0x2900d00e005014,129301],[0x100d007003009006,41],[0x1007045006008009,0x2700d02d],[0x1004002009007006,167949],[0x104503202d029009,3,0x7e4200056547],[0x1014007003009006,0x2d00800b00a],[0x100d006004009007,159752],[0x100a02c005009007,39,353409],[0x100703200d009008,10,0x15990c0054c41],[0x500d008007,354113],[0xa00d009008],[0xa00e00d009,345796],[0x101b00e02102c009,39,0x15200c0056581],[0x100100400900e012,0x702100600a020,0x8600000418],[0x101b02300e004007,0x29003021012],[0x100200100e007004,0x12021009029020,0x106800000d6],[0x102100e009004012,0x1000704105e00a,0x1521100056843],[0x1005004002009006,139278],[0x100803502800901b,0xe02100d001006,0xb500000293,0x2454001f515,354520],[0x1034003021009012,0x8010004002001],[0x102603502802101b,0x4b001045038,128322],[0x100e00400d007008,10],[0x100e00500900d006,0x3007014049],[0x100102601d007004,0xe04b003035038,721],[0x3200500d008007,354625],[0xd007008,0x15ad040056b01],[0x3200900d007008],[0x101c00900d030006,0x4001003007],[0x102500700e006009,0x802201b019026,128527],[0xe00300d009006,128394],[0x400900800e007,0x7d818001fa41],[0x102201b032006009,8,0x7d64c001f58f],[0x100400200d009006,50388999,128394],[0x4900e007,129602],[0xd003009006,0x7e428001f588],[0x102c005001009007,0x8002028,344449],[0x100d005001008007,3,355393]]
noncomputable def s25_hB8_9 : List (List Nat) := [[0x5f00e02c00700d,0x7e8100056d41,129555],[0x100703000100d006,67145731],[0x102700d030007006,0x12029026],[0x100703000100d006,67145731],[0x101a008030007006,0x1200d038004009,128973],[0x5100400d008007],[0x100900100d007008,0x12004002,0x15a00c001f541,354889],[0x103801a00d008007,0x2905100300e005,0x157908001f841,0x15ad28005694a,0x7ea48001f50c,0x12500056d52],[0x102600101b007004,0x200e003038],[0x5006007009,0x7de44001fac4],[0x1012001027030006,0x23009008,129798],[0x1027030021001006,0x800e012009003,0x2364001fb06],[0x1007005035021006,0x1201400100301a,0x8540000395],[0x103703002c021006,0x3503801a007005,0x7ec14001fac4,129876],[0x101200d021001008,356408,355925],[0x100e021001027012,32777,356180],[0x102c009021035006,0x1a010007030005,0x275000008d3,3605],[0x1035027023021006,0x803800403002c,0x7de38001f78d,128916],[0x100300e02c006009,196641],[0x100a01b00e00900d,43],[0x102100e01b007009,0x800d003],[0x101200900d00600e,0x200401a001008,1492],[0x1001003030021006,0x800e012014,0x7ec18001fac5],[0x1007006003023009,0xd00e02a,0x15c13c001fb8f,356699],[0x102800702c008004,0x2301200d006,0x7de08001f781,356702],[0x1003001004009012,0x802100702700e,356161],[0x1001021007009008,0xe00d003,0x7ec380057302],[0x100d017001007008,0xe003025021012,0x2c440056e41,0x3a600000257],[0x100600d00400e008,0x3017007009],[0x102802100e01b009,0x800d03a],[0x100700600400900e,0x302701203100b],[0x2a00300e006009],[0x102c02f00400900d,14,0x15cd60005714e],[0x100e00100d004008,0x302c017007009,0x2760001f781,357209],[0x100100d00e007008,0x25012003021,357442],[0x100a01200e00d008,33,357698],[0x2101200e00d008],[0x100d023007001004,18,357968],[0x100f00e02100700d,9,0x15de4000576c8],[0x1009001008007004,13,0x15e74800578d2],[0x800900d007,358490],[0x1b00e00900700d,0x15e54c0057752],[0x100803500300900d,0x701402100e,359123],[0x300d00e009,358287],[0x101b00802100900d,0x1003803e,0x15ed4c001f953],[0x1000f00902100d,0x15f24000576c8],[0xe00d009,0x15f1380057c89],[0x1007014005009012,0x2102c03200e003,533],[0x100600700502c014,57377,129818],[0x103200502c012014,57377,0x7ec38001f5cb,130129],[0x102d005009006011,0x7035021010,0x7eb50001f5d3],[0x1002009001011006,28676,129751],[0x102d028021006011,0x400900300e,0x7eb34001f5cc,130194],[0x101b01a02f00900e,53,0x7f250001fcc7,359777],[0x100d00e00501a007,16,0x15f944001f851,359766],[0x100601a00e004007,0x3500900800d,0x7d1440057f86,360529],[0x100100e006007004,0x1d010009],[0x100800e00700900d,0x39005006],[0x1009001007006004,0x1d00b00e036005],[0x101401200700d008,0x2c032005],[0x1000500d007],[0x102c01400d007009,32773],[0xb007006004,0x16094800581c8],[0x1012001006007004,0x2905800b00e]]
noncomputable def s25_hB8_10 : List (List Nat) := [[0x100500800700900d,0x5102c01402800e],[0x102f01200d009008,4120,361297],[0x100e036052001009,0x2c04d004006007,0x2244005850b,0x2f680000211],[0x2c00700d009006,0x16155c001fac1],[0x106000300100e006,0x1201b021,361601],[0x103200e001004006,0x2701204d03d02d,0x86000000d7,0x7f46c0000259],[67133449,0x7eb08001fac1],[0x102c00e003014012,0x8021032],[0x100700600100e009,0x403600d012032,0x868001fd4b,362074],[0x100700d006009008,0xe04d004,0x1619080057dc1],[0x100400102c009008,0x300700501200d,0x16000800580c1],[0x102c00400d009008,18,0x1608080058801],[0x102100400d009008,73782,361090],[0x100300400901200e,0x2600800a001007],[0x102100401300e012,20],[0x100f00e00d009008,10],[0x100d009024001008,0x7006012],[0x101000800e009007,27,362640],[0x3800e021007,362576],[0x1003200900e007],[0x104d03201900e007,5,361414],[0x100801900e005007,81929],[0xd02f026006009],[0x300700100e009,362835],[0x1023029034006009,40974],[0x100c00300e007009,155661,362575],[0x101200e003021007,65545,358995],[0x100300700d00e006,20],[0x103200d001014006,32771],[0x103200700d014006,57362],[0x100900d008011007,0x2500300f02100e,0x31480000290],[0x103100d008011007,237601],[0x1017014009008007,13,363089],[0x102500100700e008,0x1001200d00600a],[0x101000a00d00e008,18,0x162c080058b42],[0x1009001012007004,0x2700b00e002],[0x100a00901b00800d,0x1200e028026],[0x103200d001014006,32782],[0x100d00600100e008,0x6002100a012,363650],[0x102b00a00d00e008,18,0x163a080058d82],[0x1200d00e008],[0x101203200d014006,14],[0x103203d00d006014,57374,0x7ed4c001fb4a],[0x3200d014006],[0x102103100d008011,0x1700e012,0x7d83c001f608],[0xe03200d014006],[0x103203d00d006014,57374,0x7ed50001fb4a],[0x101b006007005011,0x3500d009],[0x1004006009005007,0x1003502201d,0x13c940004f385],[0x102103000100e006,0x1201400301a029,533],[0x101200d00100e008,12344,0x13d120004f2c2],[0x1009001014005012,0x2100e00302c004,0x8440051048],[0x100a004001021006,0x1200800e003],[0x100900d01200e006,0xa004007013,129739],[0x1009005001012007,0x800302c,0x13d408004f281,324423],[0x1008040001021006,50372626],[0x100a004001021006,0x1200800e003],[0x102b02100600e001,32781],[0x300d01200600e,364360],[0x1012024001021006,50364426],[0x1012004001014006,0x800e003021],[0x1012001007006004,0x1400b00e005],[0x101200400e014006,0x8001003021],[0x100100801200e006,44,128205]]
noncomputable def s25_hB8_11 : List (List Nat) := [[0x104000300600900e,0x400d002012007,130139],[0x100804002100e006,0x400900501200d,0x15c3180058f85,0x7f124001f4c7,0x164150001fc50],[0x2c00801200e006],[0x100600400e007008,204813,0x164108001fc42,356814],[0x101200e01300d006,16789511],[0x101300e00d012006,16789513],[0x100d01301200600e,0x1e03d014],[0x100e02c005001008,0x302101200d004,0x16451c00580c1],[0x1001007004021008,0x1200300d],[0x101200d00100e008,87,365141],[0x1200100d00e008,0x165138005934e],[0x1200d00e008],[0x1203200d008,365898],[0x100d00100700e008,372754,366165],[0x100901200d00e008,0x14013001036],[0x100300100700e008,0x3600901200d,366594],[0x100300100700e008,0x903602501200d,0x7d50c0059241,366150],[0xe00700d001006,0x1665480059852],[0x100c014005009007,39,0x1669440059751],[0x100300100700e008,73741,0x7d5080059341,0x1662180059802],[0x1200d00e008,0x1670080059441,0x1666140059b02],[0x101200d00e007008,36901,363349],[0x100d00e008009007,0x2004014028035,656],[0x100700e01200d008,0x2500b005,363345],[0x102500d00800e007,0x1200a00901b,0x161718001f602,0x1672480058b4b],[0xe009007006,367706],[0x2c00700d009006,0x16755c001fac1],[0x1000600d007,0x167d340059e85,368719],[0xc00500d009007,368979],[0x8027009007],[0x27009007],[0x101700d008009007,204839,0x7d41c0059d85,369362],[0x2c027009007,0x1676080055a41,0x168228005a346,369870],[0x1000900e007006,0x168950005a00f,369748],[0x103600d00e009008,10,367362],[36872,370178],[0x100e02f00d012008,9,351246],[0x100901200d00e008,0x25036005,0x7d5540058c86,370392],[0x102101200d00e008,0x900a061,370370],[0x100d00301200e008,16998409,366594],[0x103600d00e008009,0x1b001002012,0x7d51c0057301,0x169d50005980b],[0x103200e007009008,13,370498],[0x901200d00e008,0x7d5540058d86,0x16a3600058b55],[0x27009007,0x166d3c0058ec7,0x16a6440058a4f],[0x100a02b00d00e008,36882,0x16a708005a8c2],[0x900d01200e008],[0x1200d00e008],[0x101200d00e008009,0x1b028036,0x7d51c005ab01,371540],[0x2c027009007,0x16a918005ac82,0x16b628005a548,372430],[0xe02100d009008,0x7ec38005ab02],[0xa00d00e009,0x16bd20005ae82,372820],[0x103200e00d009008,40967,0x16b708005ab42,372818],[0x2f00901200d00e,0x16c544005af4e,0x16cd48005b251],[0x100900a00700e00d,20,0x16cd200059fc2,0x16c140005b44e],[0x2c00701200d008,0x16d904005b601,0x16d1480059f02],[0x400d00e009008,374658],[0x100202d007004006,57345],[0x700e006004],[0x101e00d00100e006,0x900300a007004],[0x100700e004009006,0xa01200d,374979],[0x23001012007004,0x16e940005b94d],[0x100602d029007004,14,0x16e614001fd03],[0x900f02100600d,0x16ed40005bac8],[0x700d008009,375698]]
noncomputable def s25_hB8_12 : List (List Nat) := [[0x1006002007009004,0xb00300e02c],[0x102401200d001008,0x21006007],[0x1009001019007004,0x200e00a005,128323],[0x700d008009],[0x100e02c00900800d,0xa02f01201b007],[0x100901b00e00800d,0x1202802f,351498],[0x101b02800600900d,0xa03e00e],[0x100e02800900600d,0x3e01b038],[0x100e00802c00900d,0x1201b02f],[0x1002007009006004,0xb00300e],[0x100d00300e01b009,0x1000601202f008,0x24c0000b0c,0x4640000296,474],[0x1002800d007009,0x16f548005bcc8],[0x800e009,376403],[0xf00d009],[0x1002800d009,0x16fd48005bcc8],[0x101b00e00d006009,12321,375631],[0xd00e007001004,375888],[0x100200d008007004,0xe00a001],[0x900700d,376210],[0x1202500d007008,376910],[0x1b008009007,377169],[0xd017008007,0x7fa3c005c10a,0x162944005c251,377810],[0xd017008007,0x162944005c14e,378066],[0x100800600900d007,14,0x171168005c359],[0x1017014009008007,13,363089],[0x103a009008011007,0x3100d021010],[0x100e03d006009007,0xa02203e012],[0x103d00e007006009,167946],[0x102100e007006009,0x2600d003],[0x103e03d004006007,0xa010014009],[0x101000d008009011,0x31012035021007,0x176c001f616],[0x103d009014006007,0x1a01000d021,0x7fb54001fb91,0x7db6c001f6d6],[0x103d014006009007,0x3200303500d03e,0xe280001148,0x7f13c001fb8f,0x17163c001f74f,0x7fb4c005c412,0x7fc680000093,0x86800002da,377691],[0x1012003007009006,16397],[0x100800602e001007,0xd04a004027030,0x7e134005c6c5,0x171d48001f54e,1172],[0x102303d007001004,73741,0x15d940005c84f],[0x100d024012001008,24583,378560],[0x4012003009007,0x172508005c740,0x172918005c843,0x172d38005b507],[0x100400d012008007,0x23009027],[0x100d008007004,0x172d3c005cc4e,380241],[0x102c00e00900700d,0x6701b008,380500],[0x800900d007,380754],[0x100600d009007004,16,0x174148005cb85],[0xf00300d007,0x173e40005cdc8],[0xa00600700d004,0x174134005cc85],[0x100a00d00700e009,4],[0x100700d017008009,27,0x174544001f948],[0x103201900e007009,0xd01b03f008010,381584],[0x2900701000900d,0x175148005d3d0],[0x400a00e007009,0x16c318005d5c5,381772],[0x100d049008009007,45070,0x7ff3c005ca86,0x17595c001f497],[0xe03f04d009007,0x16cf18001f482,0x176140005d750,382418],[0x100800e00600d009,45063,131015],[0x100b01100700f009,0x3a02600e008025],[0x1d009007006004],[0x6007009004],[0xd00e007001004,375888],[0x102401200d001008,0x21006007],[0x100d00400800700e,8210],[0x100d008007004],[0x100900e00700600d,0x1306401b008004,383317],[0x100100a00700d004,8197],[0xa02800d008009],[0x101a02800e00700d,0xa009048]]
noncomputable def s25_hB8_13 : List (List Nat) := [[0x1009001008007004,0xd03b00200e005],[0x100900e007006004,65565],[0x103400e04c009007,0xa02203e012,0x7dd4c001f6cf],[0x101b02800e01a00d,0x904802d05a],[0x100e00901d007004,0x2202d02904c],[0x1021010009008011,0x1703101200d,0x7d858001f613],[0x1004d00e032007,0x147544005db0a],[0x100e03600d009008,73738,0x17691c0051e02],[0x101e00d007006004,3],[0x1012007004009006,0xa01300d03400e,357959],[0x100e006007009004,3],[0x3200d007009],[0x200d009007],[0x100800e00d007009,10,380756],[0x800300a00e009],[0x800d00e007009],[0x701400e,0x7dd20001f6c2,0x7e64c001f992],[0x1006700e007,0x1770280020002,0x16a944005dc90,367185],[0x901403500700e,0x7dd08001f6c1,0x7db38001f984,0x177148005aa8e],[0x100a05200e007009,41,367244],[0x100300e021006009,155661],[0x100f00e00d009008,10],[0x100e023029034009,10],[0x100d00300c00e009,38,381519],[0x100e03600d009008,0x1200a00f,0x176d1c0059b02],[0x101b023007006004,192515,129173],[0x100e006007004009,3],[0xe03200d009,0x17503c001f90a],[0x304d00e00d009],[0x100800e01b00d009,10,382036],[0xa02800d00e009,0x175550005af42],[0x800d00e009],[0x104000600300900e,0xd021002007035,0x175c4c0020050,0x7fa6c0000117],[0x104100c021007009,0x3802301b02000e,0x16c82c001fb84,382862],[0x102c021023009007,0x8041001038,0x7ee080055d41,0x176230005b309,130449],[0x100100d00800e009,8196],[0x100900300e00700d,0xa002006],[0x800400900d007],[0x100603b00e00d007,229426,0x171114001fe81,0x17443c00573c7],[0x1010009004006007,0x38014012],[0x1035021014007006,32824,130449],[0x100801b00b00500d,69646],[0x1b02d01100e00d,380500],[0x101200700d006004,4098],[0x100902f00500700d,0xb01b00e006,0x1604440059186],[0x100800400900d007,59],[0x103801b00e00700d,9],[0x100800300900d007,5,384339],[0x1030021005009006,0xe00301a007],[0x102e021005009006,0x2f00100301a007],[0x102c050030009006,0x3600700502f,0x7d524001f584],[0x100100900603000e,73748],[0x100202e00e006009,0x2f00401403002c,0x5050000020e],[0x100600e02c030009,0x1a010021005],[0x105003000e006009,335916],[0x1030021005009006,0x2f00301a007],[0x102c050030006009,0x3600700502f,0x7d524001f584],[0x1007030010005006,9],[0x100e006005009007,16,0x177a14001f543,0x177d40001f54e,128407],[0x100500602c030009,0x2f01a010021],[0x105003002c006009,0x3600702f,0x7d634001f549],[0x103200501a007009,0x800d02c],[0x1010006009005007,204804],[0x1030005006011007,180238]]
noncomputable def s25_hB8_14 : List (List Nat) := [[0x103000100d014006,0x12009003],[0x100e012027005007,9,0x177930001f480],[0x102c00901200e008,0xd003001,384963],[0x104d03000e00d006,0x14009003],[0x100900e030006021,0x8012014001035,0x54c0050140,0x105400001d4,1685],[0x102f02e009007006,0x4014030001035,0xe38001fb0a,526],[0x102800e00900601a,0x1400100502d02f,0x768000028f],[0x1011005007009006,0x800e001002],[0x1005011009007006,196623],[0x1006011030007009,0x1000500f],[0x100700e006005009,0x3503701a039,385297],[0x37007014005009,385550],[0x30007006005009],[0x100500e007012009,0x800300102c],[0x2f00e027005007,128142],[0x102702c012009007,192562],[0x1035005006007009,0x2902701a010,0x13ce04001f441],[0x100500e006004007,0x2902700a020],[0x102800601a00e009,0xd00800502d02f,0xa3c000050f,474],[0x104f00602801a009,0x3501400502d],[0x100500702e009006,0x2f00100201a021],[0x105002e009007006,0x503602f030],[0x100e00600702e009,0x1a010021005],[0x100e035021007009,0x1a010006,0x15393c005e284],[0x103501a02800e009,20486],[0x2c00e02f007009,0x7ed440057d4b,385873],[0x100702100501a006,0xa01b00100302d,0x8540000395],[0x102801a00900e006,0x3700702102d005],[0x100102d00500600e,106500],[0x1032005007012009,0x3023001035014],[0x102f005006007009,0x29037035021,129100],[0x100d00e04f004007,0x3700800b,129878],[0x104f01a029009007,0x300102f037,0x7e11800595c4,0x15f928001fb48,0x178d48001fb4c],[0x1006007052041009,0x1a010021005003,0x50680000390,859],[0x100d00800e006009,0x49002004007024],[0x100302101b007009,32781],[0x100d00800e006009,0x49004001],[0x1024009012001006,0x300e02c008,0x7d538001f541],[0x1024009001012006,0x300e02c036008,128321],[0x1009003052030006,0xd05000e],[0x105000e009030006,0x802f012001003,0x3660001f585],[0x102c01901b007009,0xd04903f],[0x103200900d007008,5],[0x1003006007041009,0x2001a010021005,0x7d614001f584,0xd6c000141a],[0x101803f014005007,57353],[0x103f01b02c007009,32781],[0x1027005009012007,13,0x17791c005df81],[0x102c008001012006,12302,0x7d538001f541],[0x1003050009030006,0x3600d02f,0x7d650001f585],[0x100e007006001004,11,386126],[0x100400500100900e,0x300702c012,346753],[0x400e009006,386370],[0x100400d00900e006,73738,0x179920005e482],[0x100500600700900e,0x52020003021],[0x100600800e009007,67211269],[0x100e001006008009,0xd024028,128332],[0x100e024008006009,0x1b02803600700d,0x2f280000489,0x434000050d,142],[0x100600100d008009,57384,128332],[0x101b008024009006,0xe00503600d012,0x2f28001f547],[0x1014009017008007,0xd027010],[0xb001007006004],[0x100e00300d006009,41,387074],[0xd012003006009,0x17a120004ec83],[0x100100900700e004,8210]]
noncomputable def s25_hB8_15 : List (List Nat) := [[0x100101200700e004,0xb00202c],[0x100600d017008009,0x14037005,0x13b144005e885],[0x801900700e009],[0x103201900e009007,0xd014028008,386758],[0x100e00600800d009,7],[0x100e001007006004,11,387406],[0x100600800d009007,4],[0x1006008009007004,57357],[0x100e004007006009,10,387407],[0xe00700900d],[0x1009001008007004,0xd00200e],[0x100d001008007004,33611781],[0x101a02702c00d009,8],[0x100100e006007004,45101],[0x900303000d006,0x7d5400020085,0x7fb64001f554],[0x102c00300700d006,9,0x7d53c0020081,0x17a958001f550,0x16755c001f597],[0x1014009017008007,53287,363089],[0xb001007006004],[0x100400101200700e,0x602f00a,0x17ae04001f901],[0x1021005006007009,0x302c02800e041,0x7d510001f541,0x7d554001f545,0x7d55c0000817,0x2f6c005ec57,859],[0x103600300d006009,167950,0x7d534005ee02],[0x6800d003006009,0x16750c001fec1,0x17a9100058a83,388680],[0xd007005009,0x17be30005ef4b],[0x400900e006,0x17910c005f042],[0x100401200a00600e,28685,0x179920005efc2],[0x502700e007,0x80460001f506],[0x103200900d007008,5],[0x1027005008009007,102427],[0x500902700e007,0x8040c001f502,128262],[0x101a02c027019007,0x28009008032,0x7f108001f502,0x17c748005ec85],[0xe007009006,0x17c55000200ca],[0x101c007006005009,53264],[0x1031007006001004,11,389710],[0x1008027019005007,20],[0x1012003007009006,0x4c00e00403400d,389764],[0x103200900d007008,20,0x17cd480059e47],[0x800d009007],[0x2800900700d,0x17d340001f506],[0x1000700400e006,0x17cf1c005a006,390221],[0x100100d006007004,45066],[0x100500d017008009,0x1400a037,0x162944005ee85],[0x102c008007019009,53275,128275],[0x702c00800d009],[0x100e001007006004,11,390478],[0x100900700400600e,10,0x17d140005f54f],[0x103600d00e009008,10,367362],[0x2800d008009],[0x102102c005009007,159754],[0x1004050052006009,0xa01000e04d012],[0x102800e01b006009,16789540],[0x1027002007009004,44],[0x1002001007009004,180263],[0x1005008009007004,27],[0x1005001009007004,57346],[0x100201100700f006,0x800e004009001],[0x102f001030009006,0x800e003],[0x2f02c030006009],[0x102b00600e003007,9],[0x100e003001012009,32788],[0x4101400e012009],[0x100100800e009006,12352],[0x4000800e006009],[0x300800100e009,390742],[0x100900101200d008,0x5c00302c,391105]]
noncomputable def s25_hB8_16 : List (List Nat) := [[0x3b01200d009008,361289],[0x1300d00900e006,0x17c208005e582],[0x2200900e006,386690],[0x100400600500900e,73810,128334],[0x100902400100e006,0x301200802d],[0x100e001012007009,0x800300202c032,0x13cd20001f488],[0x100d00300700e009,43],[0x100100d00e008009,6],[0x100600701200e009,0x1d02c04d004052,0x2244001f58e,0x805540000291,0x8066c002019a],[0x3600900e,0x17e72c005f847,0x805340059b0b,391764],[0x105200400800e009,0x4d00602f007050,0x8063c0000b0c,0x8074000002d0,0x7de44001f551,0x80644005fb51,0x17eb58005fa54],[0x5200e009,0x166a0c005e782,392276],[0x4d02903600900e,391233],[0x100600400700e009,0x4d00d008,0x17f30c005fa41],[0x100900d00300e006,18,392515],[0x102800e02101b009,0x800300a,392972],[0x100702f00600400e,32779,392771],[0x301200e009006,393046],[0x600900e,0x18053c006004f],[0x100100300800400e,0x3b009007],[0x100900100700e004,0xb002012],[0x100e03600902e006,0x4001002050007,0x8540000bd5],[36871],[0x100302d00100e006,40987],[0x102f02801a00e006,67145773,130061],[0x100d02400600e009,32779],[0x100700600400e009,0x4900800a],[0x100400d00800e009,28678],[0x100700400600900e,73738],[0xa00e006009,0x18103c00602c1],[0x100400900d00e008,28678],[0x100d04900e008009,0x12027032006,0x17f3180058644,0x180f48001f90a],[0x100101200500e009,0x800600702c,0x17891c0054e81],[0x100700500100e009,32771,394433],[0xd00a00e009,0x181520005e982],[57353,0x1815340060301,394836],[0xa00d00e009,0x18192400603c2],[0x100100801200e006,0x9003030],[0x102d030009007006,167975,395089],[0x101200300600900e,0xd02f007068,395201],[0x102f00e012006009,13],[0xe02f00900d],[0x102601100f00e009,315433,0x80810001f4c3,0x182550006084f],[0x100e02302f034009,172050,395464],[0x5801202300900e,0x182950005e650],[0x1802f00e00d,0x16cd1c00609c6,0x1819280060b48,0x1831340060a4c],[0x100400900700e00d,39,0x183704001f901,0x80b600060b4a],[0x5c00702c00d00e,0x183f040060f01,0x80b18005f403,373841],[0xe02f00400d009,131793],[0x100e04f006004007,0x1a00800b00d,0x80c580060d54,131928],[0x104c001009012007,0x302300202c,0x16d524001f841,396889],[0x102901a009007006,0x4f00300e00102f,0x7e118005b6c4,0x80d30005f747,397137],[0x1009001008007004,0xd00200e005],[0x100702d01100e006,0x1002004009],[0x2d01100e006009],[0x100901b007006004,57346,397398],[0x101b03b00700e004,6],[0x7011009006],[0x101100b00700e004,24635],[0x100200100700e004,50434107],[0x103d00d00100e006,0x300700a004],[0x1011005001008007,12301],[0x101200700400e009,69670],[0x100900100401200e,0x2020007003,397763]]
noncomputable def s25_hB8_17 : List (List Nat) := [[0x1002011007004006,57345],[0x1009011007004006,0xe001002],[0x100f00801200e006,0x1002004009007],[0x7008009006],[0x100d009008007004,6],[0x100101200e00d006,12295],[0x100d00700e006009,32770],[0x100d00800e009006,73733,0x7d31c005fd85],[0x100701200d009006,4099],[0x102f001014007004,0xb00e003],[0x100500d001008007,3,343617],[0x100702000400e009,0xa026041012],[0x2900601100900e],[0x102101202000e009,0x1a010026],[0x102000600300e009,0x800b00400a059,0x18493c001f4cf],[0x800300100e009,362963],[0x100f01100e006009,0x800b00d],[0xe007009004],[0x7009004],[53257,397512],[0x102805000d006009,8237],[0x103b00100700e004,33574937],[0x101205200700e004,45],[0x101202c00700e004,45],[0x1009018014007004,0xe00602f,0x147d440061385],[0x101a00f00e007004,192550],[0x100e007004009012,155663,0x184d1c0051f82],[0x101b02300e007004,3,0x7d168001f555],[0x100e034004007012,0x2304c013,375367],[0x102103500700400e,12306],[0x1b03200d009,128714],[0x202100d006009,128394],[0x1b00d009],[0x102900e02601b009,32771],[0x102900e01b006009,13],[0x100700603100e009,32779],[0x3206c04d007009,0x18534c00200cc,131674],[0x100b03700600e009,8,0x7d3240060086,376600],[0x100c00501200e009,12337,0x180614005ff85,0x17dc24001f4c7,0x185230001f58c,128207],[0x102700902301a00e,67117101],[0x100600800300d009,0x400a02f007,128519],[0x700800400d009,0x803300020247],[0x3b00d009,128521],[0x100701400400900e,12],[0x802c00e014009,128145],[0x100501400400900e,12],[0x102902c00e014009,45],[0x100200100e007004,0x2f02d020012,128341],[0x100e005006009007,0x2f03500c037004,343696],[0x700400800d009,128519],[0x101903b00e007004,6,0x7d464001f516],[0x800d009,0x7d4280020247],[0x100700100300e009,8,398803],[0x100e00700400900d,167944,131276],[0x101d01b03b00900d,0xe00502f029,0x7f71c001f447],[0x100d00702e009006,33669125],[0x103500e00700d009,0x28002006],[0x1e00d007006004],[0x100d001007006004,73730],[0x1006008009007004,0x2303b00d],[0x1009001008007004,0xd03b002],[0x100801903b007004,20519],[0x100900e00300700d,6,0x185b0c001f543,0x185f24001f549,0x7d548001f54e,132121],[0x100900801a00e007,0x3900d06c004,0x7f118001fc41]]
noncomputable def s25_hB8_18 : List (List Nat) := [[0x6c027007,0x185a14001fc42,0x1867480061890],[0x100600e02600900d,0x24036007,0x7d528001f547,128400],[0x103500e03700600d,36,0x185f200061b06,0x186d2c001f549,400464],[0x104800e00700d009,24579,0x1871200061982,0x8103c001f54e],[0x100700400300d009,0x3701b006048,400714],[0x100800e00600d009,0x27017007004,0x7de30001f787],[0x102300e00d01e009,0x12003007006,0x7d6280020488,128794],[0x300600e009007,0x81228001f743,0x7d678001f592],[0x100906d00e021007,32,0x7d50c001f541,0x185d3c001f549,0x7d5480060c10,0x7d558001f555,398934],[0x100600900300700d,0x48022029004,0x81340001f709],[0x100900d007004006,8210],[0xd006007004,400718],[0x101200100e007004,0x2f00201b020],[0x100905a00700500d,0x1b01a006,0x816400061e86,0x187d500020351,401492],[0x1052004006005007,0xa02202001d065,0x7d63c005c649,0x4554001f590,0x2f6c0000d57],[0x100106f00300e009,196636,0x187f18001fd04,130315],[0x100d003009007012,14,0x18831400621c4,0x188928005c749,0x7e140002068f,0x7e150001f453],[0x100400600900d007,0x800b005,402321],[0x100402c001005008,0x700e05c01200d,0x26380061e47,0x18916400000ce],[0x100d01200101e006,0x706f03d00a01d,0x2c400061fc1,536],[0x1007004009012006,13,0x17ca0800620c1,0x17211c0062583,0x81a300062648,402701],[0x100d005001008007,12369],[0x1001012007006004,2],[0x1009012007004006,8193],[0x1001012006007004,159798],[0x100f00e001007004,0x200302301201a,3032],[0x1008009012024006,0x200406f007036,0x160001f541],[0x100e008024009006,7],[0x1012008024009006,0xb00e00d035036,0x7d91c001f540,0x2f2800001c7,75],[0x102500e06f007009,0xb00f008036001,0x23580000646,0x45c00000d6,152],[0x6008009007004],[0x103d03400d012006,0x300906f00701e,0x164001fd01],[0x100e01200d009006,0x1003007035013],[0x100e00d012009006,0x701302f01e034,0x81c20001fd00,140],[0x103400e06f007009,0x3501b01f001020,0x2c400001048,0x364c0001310,0x2f680000496,538],[0x103400d006012009,12295,0x18961400621c1,0x81a38005c948,128079],[0x27006009,0x7d1200062746,0x18953c001f608,403536],[0x7034012009,0x1899100062240,0x7dc280062947,404052],[0x1012034006007009,53352,0x81a0c0020681,0x7d1100062783,0x1729200020685,0x81a280062949,132763],[0x1800400700900d,0x172d1c0062883,0x81a300062a48,404302],[0x100500d001008007,3,0x18ad640062c81],[0x900d004007008,0x18b51c0058282],[0x101300d004007008,12298,380231],[0x1106f00800700b,0x18b96c0020794,133021],[0x105204100700900e,0x2606f035021,405123],[0x105002f006024009,0x800b00d00e06e,0x1b58001f649],[0x100e033017006009,0x2700d06e,128585],[0x4032008009007],[0x6007009004],[0x1002008009007004,27],[0x1005001009007004,8219],[0x6007009004],[0xd00e008007009,0x18a6180020606,0x81f3c00200cc,0x189d54001f795,130136],[0x804900600d009,405316],[0x4900700600d009,0x81f1c0062a86,0x18a154002060a],[0x100d004007009008,204806],[0x100d01000700900e,0x6c047049,0x7e430001ffc5],[0x5200700e009],[0x101a02100e007009,84],[0x104d00e032007009,8,0x7df18001ffc5,0x80930001f48b,0x186944006094d,0x18c5600063057],[0x1a02100e009007,0x18c2080063281,0x186f20001f543,0x18613c0060b09,381520],[0x101900900e032007,159821,0x18c50c001f7c2,0x18331c0020246,399511],[0xa00d00e009,0x1872140060643,0x803280063346,399700],[0x100700400e009008,0xd006049,405320]]
noncomputable def s25_hB8_19 : List (List Nat) := [[0x600d009007004],[0xd00e009],[0x100800400e00900d,7],[0xd00e009],[0x100800400e00900d,7],[0xd007004],[0x100400800900d007,59,400908],[0x600d007004],[0x100400d00e007009,10],[0x200800d007004],[0x100500100d007004,8202],[0x800d007004],[0xa00600d007004,0x16094c0062d85],[0xe011007006004],[0x27009007006004],[0x100402100e012006,0x800100302802f],[0x102f01a01b012006,163873,0x8231c0020880],[0x100e009012004006,0x1a02100703102f,0x1b5c00208c9],[0x101200900100600e,26],[0x1026007009001004,0x2200200301d01a],[0x1b00800e00600d],[0x101b00902c01a00e,67117101],[0x101200400e001006,0x8003028031,133249],[0x1012001007006004,0x1b00b00e005],[0x102600101b007004,0xb00e00301a038],[0x100700e005008006,0x12001003],[0x100800100e007009,0x301d019026025,152],[0x1200e008006],[0x100b00d01700600e,0x3101a008],[0x101201700900600e,159757],[0xb008009006],[0x2400e008009006],[0x100d00800900600e,11,405332],[0x100c00100e007009,0x301201b01f020,0x868000129a],[0x2100700c00e009],[0x100f00c00e007009,84],[0x102900e023006009,344109],[0x103a00100600900e,0x6b01d014023021,0x7d310001f483,0xb38006084d,0x8600000497,4955],[0x100703f00100e009,0x800600b01b047,0x80814001f483,0x18b96c0063449,405595],[0x100400e001009006,0xd00800a,406915],[0x100703502100e009,0x1a010041,0x18ca380063484],[0x100b03100600e009,8],[0x100b00700600e009,8,0x18d94c006338e],[0x600d00e008009,0x154d440063785],[0x700c00a00900e,394694],[0xd00e009],[0xd00e009],[0x800300e009],[0xd00e003006009,0x18dd200055383],[0x100e007003006009,0x800200d031,128519],[0x101201b008009006,0xe00500d022,0x7d61c001f447]]
noncomputable def s25_h8 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s25_hB8_0
  | 1 => s25_hB8_1
  | 2 => s25_hB8_2
  | 3 => s25_hB8_3
  | 4 => s25_hB8_4
  | 5 => s25_hB8_5
  | 6 => s25_hB8_6
  | 7 => s25_hB8_7
  | 8 => s25_hB8_8
  | 9 => s25_hB8_9
  | 10 => s25_hB8_10
  | 11 => s25_hB8_11
  | 12 => s25_hB8_12
  | 13 => s25_hB8_13
  | 14 => s25_hB8_14
  | 15 => s25_hB8_15
  | 16 => s25_hB8_16
  | 17 => s25_hB8_17
  | 18 => s25_hB8_18
  | 19 => s25_hB8_19
  | _ => []).getD (i % 64) []
noncomputable def s25_chk8 (j : Nat) : Bool := stOKF false s25_T s25_t 7 342 s25_st7 (s25_st8 j) (s25_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_0 : sp s25_chk8 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_1 : sp s25_chk8 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_2 : sp s25_chk8 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_3 : sp s25_chk8 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_4 : sp s25_chk8 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_5 : sp s25_chk8 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_6 : sp s25_chk8 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_7 : sp s25_chk8 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_8 : sp s25_chk8 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_9 : sp s25_chk8 16 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_10 : sp s25_chk8 16 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_11 : sp s25_chk8 16 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_12 : sp s25_chk8 16 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_13 : sp s25_chk8 16 208 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_14 : sp s25_chk8 16 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_15 : sp s25_chk8 16 240 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_16 : sp s25_chk8 16 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_17 : sp s25_chk8 16 272 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_18 : sp s25_chk8 16 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_19 : sp s25_chk8 16 304 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_20 : sp s25_chk8 16 320 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_21 : sp s25_chk8 16 336 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_22 : sp s25_chk8 16 352 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_23 : sp s25_chk8 16 368 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_24 : sp s25_chk8 16 384 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_25 : sp s25_chk8 16 400 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_26 : sp s25_chk8 16 416 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_27 : sp s25_chk8 16 432 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_28 : sp s25_chk8 16 448 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_29 : sp s25_chk8 16 464 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_30 : sp s25_chk8 16 480 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_31 : sp s25_chk8 16 496 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_32 : sp s25_chk8 16 512 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_33 : sp s25_chk8 16 528 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_34 : sp s25_chk8 16 544 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_35 : sp s25_chk8 16 560 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_36 : sp s25_chk8 16 576 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_37 : sp s25_chk8 16 592 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_38 : sp s25_chk8 16 608 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_39 : sp s25_chk8 16 624 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_40 : sp s25_chk8 16 640 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_41 : sp s25_chk8 16 656 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_42 : sp s25_chk8 16 672 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_43 : sp s25_chk8 16 688 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_44 : sp s25_chk8 16 704 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_45 : sp s25_chk8 16 720 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_46 : sp s25_chk8 16 736 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_47 : sp s25_chk8 16 752 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_48 : sp s25_chk8 16 768 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_49 : sp s25_chk8 16 784 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_50 : sp s25_chk8 16 800 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_51 : sp s25_chk8 16 816 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_52 : sp s25_chk8 16 832 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_53 : sp s25_chk8 16 848 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_54 : sp s25_chk8 16 864 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_55 : sp s25_chk8 16 880 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_56 : sp s25_chk8 16 896 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_57 : sp s25_chk8 16 912 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_58 : sp s25_chk8 16 928 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_59 : sp s25_chk8 16 944 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_60 : sp s25_chk8 16 960 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_61 : sp s25_chk8 16 976 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_62 : sp s25_chk8 16 992 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_63 : sp s25_chk8 16 1008 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_64 : sp s25_chk8 16 1024 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_65 : sp s25_chk8 16 1040 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_66 : sp s25_chk8 16 1056 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_67 : sp s25_chk8 16 1072 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_68 : sp s25_chk8 16 1088 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_69 : sp s25_chk8 16 1104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_70 : sp s25_chk8 16 1120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_71 : sp s25_chk8 16 1136 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_72 : sp s25_chk8 16 1152 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_73 : sp s25_chk8 16 1168 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_74 : sp s25_chk8 16 1184 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_75 : sp s25_chk8 16 1200 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_76 : sp s25_chk8 16 1216 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_77 : sp s25_chk8 16 1232 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_78 : sp s25_chk8 16 1248 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8_79 : sp s25_chk8 3 1264 := span_ok (by decide +kernel)
private theorem s25_C8 : sp s25_chk8 1267 0 := (range_split s25_C8_0 (range_split s25_C8_1 (range_split s25_C8_2 (range_split s25_C8_3 (range_split s25_C8_4 (range_split s25_C8_5 (range_split s25_C8_6 (range_split s25_C8_7 (range_split s25_C8_8 (range_split s25_C8_9 (range_split s25_C8_10 (range_split s25_C8_11 (range_split s25_C8_12 (range_split s25_C8_13 (range_split s25_C8_14 (range_split s25_C8_15 (range_split s25_C8_16 (range_split s25_C8_17 (range_split s25_C8_18 (range_split s25_C8_19 (range_split s25_C8_20 (range_split s25_C8_21 (range_split s25_C8_22 (range_split s25_C8_23 (range_split s25_C8_24 (range_split s25_C8_25 (range_split s25_C8_26 (range_split s25_C8_27 (range_split s25_C8_28 (range_split s25_C8_29 (range_split s25_C8_30 (range_split s25_C8_31 (range_split s25_C8_32 (range_split s25_C8_33 (range_split s25_C8_34 (range_split s25_C8_35 (range_split s25_C8_36 (range_split s25_C8_37 (range_split s25_C8_38 (range_split s25_C8_39 (range_split s25_C8_40 (range_split s25_C8_41 (range_split s25_C8_42 (range_split s25_C8_43 (range_split s25_C8_44 (range_split s25_C8_45 (range_split s25_C8_46 (range_split s25_C8_47 (range_split s25_C8_48 (range_split s25_C8_49 (range_split s25_C8_50 (range_split s25_C8_51 (range_split s25_C8_52 (range_split s25_C8_53 (range_split s25_C8_54 (range_split s25_C8_55 (range_split s25_C8_56 (range_split s25_C8_57 (range_split s25_C8_58 (range_split s25_C8_59 (range_split s25_C8_60 (range_split s25_C8_61 (range_split s25_C8_62 (range_split s25_C8_63 (range_split s25_C8_64 (range_split s25_C8_65 (range_split s25_C8_66 (range_split s25_C8_67 (range_split s25_C8_68 (range_split s25_C8_69 (range_split s25_C8_70 (range_split s25_C8_71 (range_split s25_C8_72 (range_split s25_C8_73 (range_split s25_C8_74 (range_split s25_C8_75 (range_split s25_C8_76 (range_split s25_C8_77 (range_split s25_C8_78 s25_C8_79)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem s25_I8 : LevelNF false s25_T 8 1267 s25_st8 := levelStepF s25_B s25_W s25_I7 s25_C8
noncomputable def s25_stB9_0 : List (Nat × Nat) := [(0xfe003002001007,0x16005004),(0x4003002001007,1048581),(0x1b8003002001007,0x16005004),(0x4003002001007,1060869),(0x1bb003002001007,0x16005004),(0x4003002001007,1818629),(0x2600300200100a,0x16005004),(0x402600200100a,90117),(0x400300200100a,0x16005102),(0x400300200100a,0x16106005),(0x400300200100a,0x27016005),(0x300200100700a,0x16005004064),(0x5004003002001,256),(0x5004003002001,259),(0x5004003002001,444),(0x301300200100a,0x16005004),(0x400300200100a,0x16005010),(0x400300200100a,0x16061005),(0x400300200100a,0x1600500d),(0x400300200100a,0x1609e005),(0x6400300200100a,0x16005004),(0x400300200100a,0x160c0005),(0x4026003002001,0x16106005),(0x26003002001007,0x27016005004),(0x4026003002001,0x27016005),(0x3013002001007,0x16005004026),(0x7a003002001007,0x16005004),(0x26003002001007,0x96016005004),(0xc003002001007,0x16005004),(0x26003002001007,0xcc016005004),(0x4003002001007,0x4f027005),(0x4003002001007,0xca027005),(0x301f002001007,0x16005004026),(0x4003002001007,0x291027005),(0x32ba002001007,0x16005004),(0x4003002001007,0x160052bb),(0x31be002001007,0x16005004),(0x4003002001007,0x162bc005),(0x30fd002001007,0x27016005004),(0x30fd002001007,0x16005004),(0x4003002001007,0x162bd005),(0x301f002001007,0x16005102004),(0x30bd002001007,0x16005102004),(0x30bb002001007,0x16106005004),(0x26003002001007,0x16005004),(0x26003013002001,0x16005004),(0x4026002001008,90117),(0x4003002001020,90117),(0x4003002001008,0x16106005),(0x4026003002001,0x16061005),(0x400300200107c,0x16106005),(0x4026003002001,0x96016005),(0x10200300200107c,90117),(0x4003002001014,90117),(0x400300200107c,0x27016005),(0x4026003002001,0x1609e005),(0x4003002001008,0x27016005),(0x4026003002001,0xcc016005),(0x40030bb002001,0x16106005),(0x4026003002001,0x4f016005),(0x4003013001007,0x1600500d),(0x301300207c007,0x16005004),(0x13040002001007,0x16005004003),(0x3040002001007,0x16005004)]
noncomputable def s25_stB9_1 : List (Nat × Nat) := [(0x11003002001007,0x16005004),(0xbb013002001007,0x16005004003),(0x3013002001007,0x1600500e004),(0xbd013002001007,0x16005004003),(0x3013002001007,0x160be005004),(0x1f013002001007,0x16005004003),(0x3013002001007,0x160c0005004),(0x3060002001007,0x16005004),(0x13e003002001007,0x16005004),(0x145003002001007,0x16005004),(0x1c4003002001007,0x16005004),(0x206e001008007,0x16005004003),(0x2078001008007,0x16005004003),(0x3002001008007,0x16005004064),(0x7a003002001007,0xcc016005004),(0x4003002001007,0x4f0cc005),(0x301f002001007,0x1600500407a),(0x3245002001007,0x16005004),(0x4003002001007,0x16005246),(0x3175002001007,0x16005004),(0x4003002001007,0x162be005),(0x302a002001007,0xcc016005004),(0x402a002001007,0xcc016005),(0x302a002001007,0x16005004),(0x402a002001007,90117),(0x4003002001007,0x162bf005),(0x301f002001007,0x1600500d004),(0x30bd002001007,0x1600500d004),(0x30bb002001007,0x16061005004),(0x309d002001007,0x16005004),(0x4003087001007,90117),(0x88003002001007,0x16005004),(0x4003002001007,249861),(0x1c6003002001007,0x16005004),(0x1c7003002001007,0x16005004),(0x200900107c007,0x16005004003),(0x1f00200107c007,0x16005004003),(0x300200107c007,0x16005064),(0xc003002001007,0x96016005004),(0x301f002001007,0x1600500400c),(0x324c002001007,0x16005004),(0x3126002001007,0x16005004),(0x4003002001007,0x162c0005),(0x3127002001007,0x96016005004),(0x3127002001007,0x16005004),(0x301f002001007,0x16005010004),(0x30bd002001007,0x16005010004),(0x30bb002001007,0x1609e005004),(0x1c2003002001007,0x16005004),(0x265003002001007,0x16005004),(0x32c1002001007,0x16005004),(0x4003002001007,0x162c2005),(0x30bb002001007,0x4f016005004),(0x40030020011d2,0x1600500e),(0x40030020011d2,90117),(0x40030020b6007,0x1600500e),(0x40030020b6007,90117),(0x301f002001007,0x1600500e004),(0x301f002001007,0x4f005004),(0x3135002001007,0x16005004),(0x4003002001007,0x162c3005),(0x32003002001007,0x16005004),(0x320030bd002001,0x16005004),(0x4032003002001,90117)]
noncomputable def s25_stB9_2 : List (Nat × Nat) := [(0x53003002001007,0x16005004),(0xdb003002001007,0x16005004),(0x4003002001007,0x160052c4),(0x30bd002001007,0xca016005004),(0x40030020012c5,0x160be005),(0x40030020012c5,90117),(0x40030020df007,0xca016005),(0x40030020df007,90117),(0x301f002001007,0x160be005004),(0x32c6002001007,0x16005004),(0x301f002001007,0x16005004038),(0x38003002001007,0x16005004),(0x3800301f002001,0x16005004),(0x4038003002001,90117),(0x301f002001007,0x16005004059),(0x59003002001007,0x16005004),(0x301f002001007,0x160051d5004),(0x4003002001007,0x16005193),(0x301f002001007,0x16005004064),(0x301f002001007,0x160c0005004),(0x32c7002001007,0x16005004),(0x30130020012c8,0x16005004),(0x3013002001008,0x16005144004),(0x13e003013002001,0x16005004),(0x30130020012c9,0x16005004),(0x145003013002001,0x16005004),(0x3013002001219,0x16005004),(0x1c4003013002001,0x16005004),(0x1300206e001008,0x16005004003),(0x13041002001008,0x16005004003),(0x3041002001008,0x16005004),(0x31e7002001008,0x16005004),(0x4003002001008,0x161f2005),(0x4003002001008,0x1c3016005),(0x3013002001008,0x1600500e004),(0x3013002001008,0x160c0005004),(0x3013002001008,0xca016005004),(0x3013002001008,0x4f016005004),(0x3013002001014,0x16005004),(0x4003013002014,90117),(0x7a003013002001,0x1609e005004),(0x7a003013002001,0xcc016005004),(0x407a040002001,90117),(0x400309d002001,90117),(0x4003040002001,0x1600500d),(0x4003040002001,0x16061005),(0x4003013002001,0x4f0cc005),(0x3245013002001,0x16005004),(0x3175013002001,0x16005004),(0x302a013002001,0x16005004),(0x402a013002001,90117),(0x7a003013002001,0x4f016005004),(0x301300200107c,0x16005004088),(0x8801300200107c,0x16005004),(0x88003013002001,0x16005004),(0x4003013002001,249861),(0x1c6003013002001,0x16005004),(0x30130020012ca,0x16005004),(0x1c7003013002001,0x16005004),(0x1300200900107c,0x16005004003),(0x1304000200107c,0x16005004003),(0x304000200107c,0x16005004),(0x400300200107c,0x161f2005),(0x311b00200107c,0x16005004)]
noncomputable def s25_stB9_3 : List (Nat × Nat) := [(0x400300200107c,0x1c3016005),(0x301300200107c,0x1600500e004),(0x301300200107c,0x160be005004),(0x301300200107c,0x291016005004),(0x301300200107c,0x16005064),(0x301300200107c,0x4f016005004),(0x3013002001020,0x16005004),(0xc003013002001,0x96016005004),(0x400c040002001,90117),(0x4003060002001,90117),(0x4003040002001,0x16005010),(0x4003040002001,0x1609e005),(0x324c013002001,0x16005004),(0x3126013002001,0x16005004),(0x3127013002001,0x16005004),(0xc003013002001,0x4f016005004),(0x3013002001008,0x16005004),(0x301300200107c,0x16005004),(0x30132cb002001,0x16005004),(0x3013040002001,0x160051e5004),(0x129003013002001,0x16005004),(0x30132cc002001,0x16005004),(0x1ea003013002001,0x16005004),(0x30132cd002001,0x16005004),(0x2ce003013002001,0x16005004),(0x11003040002001,0x16005004),(0x4011040002001,90117),(0x13041040002001,0x16005004003),(0x3041040002001,0x16005004),(0x4003040002001,0x160052cf),(0x31e7040002001,0x16005004),(0x4003040002001,0x161f2005),(0x4003040002001,0x1c3016005),(0xbb013040002001,0x16005004),(0x3013040002001,0x1600500e004),(0xbd013040002001,0x16005004),(0x1f013040002001,0x16005004),(0x3013040002001,0x160c0005004),(0x3013040002001,0xca016005004),(0x3013040002001,0x4f016005004),(0x3013040002001,0x16005004),(0x64003040002001,0x16005004),(0x4003040002001,0x160c0005),(0x3122013002001,0x16005004),(0x4122013002001,90117),(0x3130013002001,0x16005004),(0x4130013002001,90117),(0x3128013002001,0x16005004),(0x4128013002001,90117),(0x11003013002001,0x4f016005004),(0x5004122002001,22),(0x5004130002001,22),(0x5004128002001,22),(0x40030bb002001,0x161f2005),(0x4011003002001,0x4f016005),(0x32c1013002001,0x16005004),(0x4003013002001,0x162c2005),(0x30bb013002001,0x4f016005004),(0x30130020010b6,0x1600500e004),(0x30130020010b6,0x16005004),(0x3013042002001,0x1600500e004),(0x3013042002001,0x16005004),(0x4003042002001,0x1600500e),(0x4003042002001,90117)]
noncomputable def s25_stB9_4 : List (Nat × Nat) := [(0x30bd013002001,0x1600500e004),(0x301f013002001,0x1600500e004),(0x301f013002001,0x4f005004),(0x3135013002001,0x4f016005004),(0x3135013002001,0x16005004),(0x4003013002001,0x162c3005),(0x4003013002001,0x4f01600500e),(0x40c9003013001,0x16005136),(0x136004003013001,90117),(0x2d00030bd002001,0x16005004),(0x42d0003002001,90117),(0x4003013002001,0x160052c4),(0x30bd013002001,0xca016005004),(0x30130020010dd,0x16005004),(0x30130020010df,0x16005004),(0x3013046002001,0x16005004),(0x4003046002001,0x160be005),(0x4003046002001,90117),(0x32c6013002001,0x16005004),(0xb700301f013001,0x16005004),(0x40b7003013001,90117),(0x1f500301f002001,0x16005004),(0x41f5003002001,90117),(0x4003013002001,0x16005193),(0x301f013002001,0x160c0005004),(0x30130020011ef,0x16005004),(0x30131ed002001,0x16005004),(0x32c7013002001,0x16005004),(0x4003060002001,0x16005144),(0x4003060002001,0x161fd005),(0x7a060002001008,0x16005004),(0x3060002001008,0x16005010004),(0x3060002001008,0x16061005004),(0x6000206e001008,0x16005004003),(0x60002078001008,0x16005004003),(0x60203002001008,0x16005004003),(0x3203002001008,0x16005004),(0x60204002001008,0x16005004003),(0x3204002001008,0x16005004),(0x4003002001008,0x162d1005),(0x3060002001008,0x16005004064),(0x3060002001008,0x160c0005004),(0x3060002001020,0x16005004),(0x4003013002001,90117),(0x7a003060002001,0x16005004),(0x306000200107c,0x16005004),(0x4003060002001,0x16005010),(0x31fe002001008,0x16005004),(0x4003060002001,0x16061005),(0x4003060002001,0x96016005),(0x31fb002001008,0x16005004),(0x301500200107c,0x16005004),(0x5004003060001,835606),(0x31fb2d2002001,0x16005004),(0x31fe2d3002001,0x16005004),(0x4003060002001,0x1600500e),(0x4003060002001,0x160be005),(0x64003060002001,0x16005004),(0x4003060002001,0x160c0005),(0x4003060002001,0xca016005),(0x4003060002001,0x4f016005),(0x40032d4002001,90117),(0x4145003002001,0x111016005),(0x4003002001008,0x16061005144)]
noncomputable def s25_stB9_5 : List (Nat × Nat) := [(0x30022d5001008,0x16005004),(0x3002078001008,0x16005144004),(0x4003002001008,0x1609e005144),(0x64003002001008,0x16005144),(0x4003002001008,0x160052d6),(0x40030020011fa,90117),(0x407a003002001,0x16142005),(0x400300200107c,0x16142005),(0x413e003002001,0x96016005),(0x14400300200107c,90117),(0x40030020010b6,90117),(0x413e003002001,0x1609e005),(0x4003002001008,0x111016005),(0x407a003002001,0x111016005),(0x400301f002001,1118213),(0x413e003002001,0x4f016005),(0x40032d7002001,90117),(0x407a002001008,0x161fd005),(0x4003002001008,0x16061005),(0x300206e001008,0x161fd005004),(0x4003002001008,0x161fd00500d),(0x4003002001008,0x1609e1fd),(0x3002211001008,0x16005004),(0x64003002001008,0x161fd004),(0x2d8003002001008,0x16005004),(0x4145002001008,90117),(0x40030020010dd,90117),(0x4145003002001,0x16061005),(0x400300200107c,0x161fd005),(0x4145003002001,0x96016005),(0x4003002001147,90117),(0x4145003002001,0x1609e005),(0x4003002001008,0x112016005),(0x4145003002001,0xcc016005),(0x400301f002001,1122309),(0x4145003002001,0x4f016005),(0x4003149002001,90117),(0x5004003148001,22),(0x5004003002001,474),(0x5004003002001,475),(0x4003002001219,0x16005010),(0x4003002001219,0x16061005),(0x300206e001219,0x16005004),(0x4003002001219,0x1600500d),(0x3002078001219,0x16005004),(0x4003002001219,0x1609e005),(0x64003002001219,0x16005004),(0x4003002001219,0x160c0005),(0x4003002001008,0x162d9005),(0x407a003002001,0x162d9005),(0x400300200107c,0x2da016005),(0x41c4003002001,0x1609e005),(0x300215f001008,0x16005004),(0x7a003002001008,0x1609e005004),(0x1e1003002001008,0x16005004),(0x407a00207c008,90117),(0x7a00215f001008,0x16005004),(0x300206e001008,0x1600500d),(0x7a002078001008,0x16005004),(0x407a002001008,0x1609e005),(0x407a002001008,0xcc016005),(0x7a1e1002001008,0x16005004),(0x7a04c002001008,20484),(0x6407a002001008,0x16005004)]
noncomputable def s25_stB9_6 : List (Nat × Nat) := [(0x407a002001008,0x4f016005),(0x3087002001008,0x16005004),(0x4088002001008,90117),(0x4003002001008,0x162db005),(0x4003002001008,0x170016005),(0x300200107c008,0x16005064),(0x300221a001008,0x16005004),(0x4003002001008,0x1609e005010),(0x4003002001008,0x1600524a),(0xc003002001008,0x16061005004),(0x300206e001008,0x16061005004),(0x4003002001008,0x1606100500d),(0x3002066001008,0x16061005004),(0x3002066001008,0x16005004),(0x4003002001008,0x1606100500e),(0x67003002001008,0x16061005004),(0x67003002001008,0x16005004),(0x67003002001008,0x16061005),(0x67003002001008,90117),(0x4003002001008,0x4f016061),(0x4003002001008,0x205016005),(0x300206e001008,0x1609e005004),(0x3002296001008,0x96016005004),(0x3002296001008,0x16005004),(0x2dc003002001008,0x16005004),(0x4003002001008,0x160052dd),(0x3002078001008,0x1600500400c),(0x1e9003002001008,0x16005004),(0x6900206e001008,0x16005004003),(0x3069002001008,0x16005004),(0x4003069002001,90117),(0x300206e001008,0x4f016005004),(0x4003002014008,90117),(0x3002078001008,0x1600500d004),(0x4003002001008,0x16005075),(0x4003002001008,90229),(0x3159002001008,0x16005004),(0x322900200107c,0x16005004),(0x400306b002001,90117),(0x3021002001008,0x16005004),(0x3002078001008,0x3d016005004),(0x3002078001008,0x3d005004),(0x4003002001008,0x3d016005),(0x4003002001008,249861),(0x3002078001008,0x1609e005004),(0x3002078001008,0x1609e004),(0x3002078001008,0xcc016005004),(0x3002078001008,0x1600500e004),(0x3002078001008,0x16004064),(0x3002078001008,0xca016005004),(0x3002078001008,0x4f016005004),(0x400300200122d,0x1609e005),(0x4003002001008,0x1609e00500e),(0x4126002001008,0x1609e005),(0x64003002001008,0x1609e005004),(0x143003002001008,0x1609e005004),(0x143003002001008,0x16005004),(0x4003002001008,0x243016005),(0x64003002001008,0xcc016005004),(0x241003002001008,0x16005004),(0x4003002001008,0x4f0cc005),(0x4003002001008,0x160052de),(0x300204e001008,0x16005004),(0x64003002001008,0x1600500e)]
noncomputable def s25_stB9_7 : List (Nat × Nat) := [(0x4003002001008,0x16005185),(0x3002055001008,0x16005004),(0x4003002001008,0x16005153),(0x7000301f002001,0x16005004),(0x4070003002001,90117),(0x4003002001008,0x160050ed),(0x64003002001008,0x160050ec004),(0x4003002001008,0x160050ec),(0x64003002001008,0x119016005004),(0x4003002001008,0x119016005),(0x64003002001008,0x4f016005004),(0x64003002001008,0x4f016004),(0x300221e001008,0x16005004),(0x30022df001008,0x16005004),(0x4003002001008,0x160052e0),(0x3002177001008,0x4f016005004),(0x3002177001008,0x16005004),(0x183003002001008,0x16005004),(0x308700200107c,0x1600500407a),(0x400309d002001,0x1600500d),(0x41c6003002001,0x16061005),(0x7a00300200107c,0x170016005004),(0x407a003002001,0x170016005),(0x300215f00107c,0x16005004),(0x7a00300200107c,0x1609e005004),(0x7a00300200107c,0xcc016005004),(0x4c00300200107c,0x16005004),(0x4c00300200107c,20484),(0x7a00300200107c,0x16005064),(0x7a00300200107c,0x4f016005004),(0x4003002001014,0xcc016005),(0x407a003002001,0x4f016061),(0x407a175002001,90117),(0x4053003002001,90117),(0x400302a002001,0x1600500d),(0xd00402a002001,90117),(0x400309d002001,0xcc016005),(0x4088003002001,0x16061005),(0x407a003002001,90260),(0x501000300207c,90209),(0x300200900107c,0x16061005004),(0xc00300200107c,0x16061005004),(0x300206600107c,0x16061005004),(0x300206600107c,0x16005004),(0x317500200107c,0x16061005004),(0x317500200107c,0x16005004),(0x301f00200107c,0x16061005004),(0x400300200107c,0x4f016061),(0x400300200107c,0x162e1005),(0x400300200107c,0x205016005),(0x4003002001014,0x1609e005),(0x4003002001020,0xcc016005),(0x400c003002001,0x4f0cc005),(0x407a127002001,90117),(0x4003245002001,0x1609e005),(0x4003175002001,0x16005010),(0x400c02a002001,90117),(0x4059003002001,90117),(0x4003126002001,0x1600500d),(0x400324c002001,0x16061005),(0x407a003002001,0x1623b005),(0x400300200107c,0x160052e2),(0x4003002001014,0x161df00500d),(0x424d003002001,0xcc016005)]
noncomputable def s25_stB9_8 : List (Nat × Nat) := [(0x400300200124f,0xcc016005),(0x407a003002001,0x16253005),(0x4003002001014,0x1606100500d),(0x400300224807c,0xcc016005),(0x4003002001014,0x16005075),(0x4003002001014,90229),(0x4003002001014,0x160052e2),(0x4003002001014,0x160051f300d),(0x4003002001007,90117),(0x3087002001014,0x16005004),(0x4003002001014,0x161df005),(0x4003002001014,0x11c016005),(0x4003002001014,0x16061005),(0x400300224807c,90117),(0x4003002001014,0x96016005),(0x30bd002001014,0x16005004),(0x301f002001014,0x16005004),(0x64003002001014,0x16005004),(0xc9003002001014,0x16005004),(0x4003002001014,0x160051f3),(0x4003002001014,0x4f016005),(0x400308700107c,0xcc016005),(0x5004003087001,835606),(0x8800300200107c,0xcc016005004),(0x408800200107c,0xcc016005),(0x4088003002001,0xcc016005),(0x407a003002001,249861),(0x400300200107c,0xcc170005),(0x400300200107c,0x259016005),(0x1000300200107c,0xcc016005),(0x302a00200107c,0xcc016005004),(0x302a00200107c,0x16005004),(0x402a00200107c,0xcc016005),(0x402a00200107c,90117),(0x6400300200107c,0xcc016005),(0x24100300200107c,0xcc016005),(0x400300200107c,0x4f0cc005),(0x400300200107c,0x243016005),(0xc003002001020,0x16061005004),(0x4003002001020,0x16061005),(0x400c003002001,0x4f016061),(0x7a00301f002001,0x1609e005004),(0x400c003002001,0x205016005),(0x7a07d003002001,0x16005004),(0x407d003002001,0x1609e005),(0x407d003002001,90117),(0x400302a002001,0xcc016005010),(0x1000402a002001,0xcc016005),(0x400302a002001,0x16005010),(0x1000402a002001,90117),(0xc00301f002001,0x16061005004),(0x4003127002001,0x9601600500d),(0x4003127002001,0x1600500d),(0x40030bd002001,0xcc016005010),(0x407a003002001,0x243016005),(0x407a003002001,0x4f0cc005),(0x407a02a002001,0xcc016005),(0x407a02a002001,90117),(0x4003245002001,0x16061005),(0x4003175002001,0x1606100500d),(0x4003175002001,0x1600500d),(0x7a080003002001,0xcc016005004),(0x7a080003002001,0x16005004),(0x4080003002001,90117)]
noncomputable def s25_stB9_9 : List (Nat × Nat) := [(0x400301f002001,0x1606100500d),(0x407a0020010b6,90117),(0x500407a0020b6,22),(0x40030bb002001,0x4f0cc005),(0xe004003002001,0x4f0cc005),(0x400302a002001,323589),(0x500402a002001,79),(0x400301f002001,323681),(0x5004003002001,61),(0xdb07a003002001,0x16005004),(0x4059003002001,0xcc016005),(0x407a003002001,0x161a4005),(0x64003175002001,0x16005004),(0x7a00301f002001,0x4f005004),(0x4003002001139,90117),(0x5004003002139,22),(0x50041cc002001,22),(0x50041cd002001,22),(0x40030bb002001,0x205016005),(0xe004003002001,0x205016005),(0x22107a003002001,0x16005004),(0x407a003002001,0x2e3016005),(0x67003175002001,0x16005004),(0x67003175002001,90117),(0x424b003002001,90117),(0x40030020012e4,90117),(0x50040030022e4,22),(0x50041ce002001,22),(0x418d003002001,0xcc016005),(0x407a003002001,0x16240005),(0xe00402a002001,0xcc016005),(0x418d02a002001,0xcc016005),(0x1e200402a002001,0xcc016005),(0x418d003002001,90117),(0xe00402a002001,90117),(0x6700301f002001,0x16005004),(0x418d02a002001,90117),(0x40b702a002001,90117),(0x1e200402a002001,90117),(0x6700301f002001,90117),(0x40030020012e5,90117),(0x5900301f002001,0x1600500d004),(0x4059003002001,0x1600500d),(0x400301f002001,0x161a400500d),(0x407a003002001,0x119016005),(0x400301f002001,0x4f01600500d),(0x400301f002001,0x4f00500d),(0x4053003002001,0x1600500d),(0x407a003002001,0x162e6005),(0x4265003002001,0xcc016005),(0x40030020010b6,0x1606100500e),(0x40030020010b6,0x16061005),(0x40030020010b6,0xcc016005),(0x7a082003002001,0x16005004),(0x4082003002001,0x4f016005),(0x4082003002001,90117),(0x4003135002001,0x4f01600500d),(0x4003135002001,0x1600500d),(0x400309d002001,0x1600515a),(0x15a00309d002001,90117),(0x400309d002001,0x1623b005),(0x308700200107c,0x16005010),(0x308700200107c,0x96016005004),(0x9d00200900107c,0x16005004003)]
noncomputable def s25_stB9_10 : List (Nat × Nat) := [(0x871cf00200107c,0x16005004003),(0x31cf00200107c,0x16005004),(0x325400200107c,0x16005004),(0x308700200107c,0x291016005004),(0x309d00200107c,0x16005004),(0x5004003087001,90270),(0xc00309d002001,0x16005004),(0x310e00200107c,0x16005004),(0x400309d002001,0x1609e005),(0x30871cf002001,0x16005004),(0x3021273002001,0x16005004),(0x400309d002001,0x1600500e),(0x400309d002001,0x160be005),(0x6400309d002001,0x16005004),(0x400309d002001,0x160c0005),(0x400309d002001,0xca016005),(0x400309d002001,0x4f016005),(0x4088003002001,0x170016005),(0x8800300200107c,0x96016005004),(0x300200900107c,0x1600515a),(0x30022e700107c,0x16005004),(0x8801f00200107c,0x16005004),(0x2e800300200107c,0x16005004),(0x41c7003002001,249861),(0x1008800200107c,90117),(0x408800200107c,0x96016005),(0x880022e700107c,0x16005004),(0x882e800200107c,0x16005004),(0x400300200107c,0x16094005),(0x4088003002001,0x96016005),(0x15a00300200107c,90117),(0x4003002001173,90117),(0x4088003002001,0x1609e005),(0x400301f002001,249861),(0x400301f002001,606213),(0x4088003002001,0x4f016005),(0x400c003002001,90260),(0x15a003002001173,90117),(0x400300200107c,90260),(0x400c003002001,249861),(0x40880020010b6,90117),(0xe004003002001,249861),(0x4003199002001,249861),(0x400301f002001,148),(0x400300200107c,0x2e9016005),(0x41c6003002001,0x1609e005),(0x500402a002001,22),(0x40032ea002001,90117),(0x50040032eb001,22),(0x5004003002001,483),(0x1000300200107c,0x170016005),(0x400300200107c,0x96016005),(0x300200900107c,0x1623b005004),(0x3002078001279,0x16005004),(0x327700200107c,0x16005004),(0x4003002001279,90117),(0x400300200107c,0x1623b005),(0x41c7003002001,0x96016005),(0x17100300200107c,90117),(0x40030020010df,90117),(0x41c7003002001,0x1609e005),(0x41c7003002001,0x4f016005),(0x3002009001020,0x16005004),(0x400300200107c,0x160052ec)]
noncomputable def s25_stB9_11 : List (Nat × Nat) := [(0x300200900107c,0x16005010),(0xc002009001020,0x16005004),(0x1000300200107c,0x1609e005),(0x301f00200107c,0x16005010),(0x2ec00300200107c,0x16005010),(0x1000300200107c,0x4f016005),(0x1f0020010d307c,83902467),(0x300200900107c,0x1609e005004),(0xc00300200107c,0x96016005004),(0x3002078001020,0x1600500400c),(0x3002078001020,0x16005004),(0x301f00200107c,0x96016005004),(0x312700200107c,0x96016005004),(0x312700200107c,0x16005004),(0x6400300200107c,0x96016005),(0xa100200900107c,0x16005004003),(0x30a100200107c,0x16005004),(0x40030a1002001,90117),(0x1f00200900107c,0x16005004),(0x300200900107c,0x4f016005004),(0x400300207c020,90117),(0x28a00300200107c,0x16005004),(0xc00300200107c,0x16005064),(0xc00300200107c,0x4f016005004),(0x312600200107c,0x1609e005004),(0x312600200107c,0x16005004),(0x400300200107c,0x162ed005),(0x300204e00107c,0x16005004),(0x401f00200107c,0x1600500e),(0x400300200107c,0x160052a7),(0x300205500107c,0x16005004),(0x400300200107c,0x162ee005),(0xa300300200107c,0x16005004),(0xa300301f002001,0x16005004),(0x40a3003002001,90117),(0x301f00200107c,0x16005004059),(0x5900300200107c,0x16005004),(0xb700300200107c,0x16005004),(0x301f00200107c,0x161a4005004),(0x400300200107c,0x161a4005),(0x301f00200107c,0x16005064),(0x301f00200107c,0x4f016005004),(0x301f00200107c,0x4f005004),(0x300229000107c,0x16005004),(0x6400300200107c,0x291016005),(0xed00300200107c,90117),(0x50ed00300207c,22),(0x6400300200107c,323606),(0x30022df00107c,0x16005004),(0x300217700107c,0x4f016005004),(0x300217700107c,0x16005004),(0x313500200107c,0x4f016005004),(0x313500200107c,0x16005004),(0xc003002001020,0x16201005004),(0x42ef003002001,0x1609e005),(0xc003002001020,0x202016005004),(0x42f0003002001,0x96016005),(0xc003002001020,0x96016005004),(0x1e9003002001020,0x16005004),(0x28a003002001020,0x16005004),(0xc003002001020,0x160051f3004),(0xc003002001020,0x4f016005004),(0x4003002001020,0x16201005),(0x4003002001020,0x202016005)]
noncomputable def s25_stB9_12 : List (Nat × Nat) := [(0x4003002001020,0x96016005),(0x4003002001020,0x1609e005),(0x30bd002001020,0x16005004),(0x301f002001020,0x16005004),(0x64003002001020,0x16005004),(0xc9003002001020,0x16005004),(0x4003002001020,0x160051f3),(0x4003002001020,0x4f016005),(0x400324c002001,0x1609e005),(0x4003126002001,0x1609e005010),(0x4003126002001,0x16005010),(0xc0a7003002001,0x96016005004),(0xc0a7003002001,0x16005004),(0x40a7003002001,90117),(0x400301f002001,0x1609e005010),(0x400c126002001,90117),(0x40db003002001,90117),(0x4003127002001,0x16005010),(0xc053003002001,0x16005004),(0xc059003002001,0x16005004),(0x400c003002001,0x161a4005),(0x64003126002001,0x16005004),(0xc00301f002001,0x4f005004),(0x41ab003002001,0x1609e005),(0x400c003002001,0x2f1016005),(0xe004126002001,0x1609e005),(0x143003126002001,0x16005004),(0x41ab003002001,90117),(0xe004126002001,90117),(0x40030020012f2,90117),(0x4299003002001,0x96016005),(0x400c003002001,0x162f3005),(0xe004127002001,0x96016005),(0x4299003002001,90117),(0xe004127002001,90117),(0x14300301f002001,0x16005004),(0x5900301f002001,0x1609e005004),(0x4059003002001,0x1609e005),(0x400c003002001,0x119016005),(0x400301f002001,0x4f016005010),(0x400301f002001,0x4f005010),(0x40db003002001,0x16005010),(0x400c003002001,0x162e6005),(0x4265003002001,0x1609e005),(0x40030020010b6,0x1609e00500e),(0x40030020010b6,0x1609e005),(0x40030020010b6,0x96016005),(0xc0a9003002001,0x16005004),(0x40a9003002001,0x4f016005),(0x40a9003002001,90117),(0x4003135002001,0x4f016005010),(0x4003135002001,0x16005010),(0x40030020012f4,90117),(0x4265003002001,0x4f016005),(0x42f5003002001,90117),(0x42f6003002001,90117),(0x40030020010b6,0x160051f300e),(0x40030020010b6,0x160051f3),(0x31800020010b6,0x1600500e004),(0x40030f1002001,0x1600500e),(0x40030020010b6,0x1618100500e),(0x419b003002001,0x4f016005),(0x4280003002001,0x4f016005),(0x300204e0010b6,0x16005004)]
noncomputable def s25_stB9_13 : List (Nat × Nat) := [(0x401f0020010b6,0x1600500e),(0x640030020010b6,0x1600500e),(0x40030020010b6,0x16005185),(0x40030020010b6,0x160052a7),(0x31800020010b6,0x16005004),(0x40030f1002001,90117),(0x40030020010b6,0x16181005),(0x40030020010b6,0x264016005),(0x30bd0020010b6,0x16005004),(0x301f0020010b6,0x16005004),(0x640030020010b6,0x16005004),(0x640030020010b6,90117),(0xc90030020010b6,0x16005004),(0x40030020010b6,0x4f016005),(0x4053003002001,0x1600500e),(0x40db003002001,0x1600500e),(0x4059003002001,0x1600500e),(0x4059003002001,0x4f016005),(0x193004003002001,0x4f016005),(0x6400301f002001,0x4f005004),(0x18300301f002001,0x16005004),(0x400301f002001,0x4f00500e),(0x5900301f002001,0x4f005004),(0xb700301f002001,0x4f005004),(0x40b7003002001,323589),(0x400301f002001,0x4f0051d5),(0xe00401f002001,323589),(0x6400301f002001,323588),(0x18300301f002001,0x4f005004),(0x41b1003002001,0x4f016005),(0x42a5003002001,0x4f016005),(0x2ae004003002001,0x4f016005),(0x400301f002001,323589),(0xe004135002001,0x4f016005),(0x183003135002001,0x16005004),(0x41b1003002001,90117),(0x42a5003002001,90117),(0xe004135002001,90117),(0x40030020012f7,90117),(0x40030020012f8,90117),(0xb8004003002001,0x1600500e),(0xb8004003002001,90117),(0xdb053003002001,0x16005004),(0xc90030020012f9,0x16005004),(0x40030020012f9,0x16005136),(0x40030020012f9,90117),(0x4053003002001,0x160be005),(0x4053003002001,0xca016005),(0x30bd0020011d4,0x160050040db),(0x30bd0020011d4,0x16005004),(0xdb0030020011d4,0x16005004),(0x40030020011d4,90117),(0x40db003002001,0x160be005),(0x40db003002001,0xca016005),(0x30bd0020010dd,0x16005004),(0xc90030020010df,0x16005004),(0x30bd0020010df,0x16005004),(0xc90030020010dd,0x16005004),(0x31f70020010dd,0x160be005004),(0x40031f7002001,0x160be005),(0x30020550010dd,0x16005004),(0x31f70020010dd,0x16005004),(0x40031f7002001,90117),(0x301f0020010dd,0x16005004)]
noncomputable def s25_stB9_14 : List (Nat × Nat) := [(0x40032fa002001,0x160be005),(0x32fb0020010df,0x16005004),(0x40032fa002001,90117),(0x301f0020010df,0x16005004),(0x4059003002001,0x160be005),(0x4059003002001,0xca016005),(0xb7059003002001,0x16005004),(0x301f0020010f5,0x160050040b7),(0x301f0020010f5,0x16005004),(0x4059003002001,0x160051d5),(0x4059003002001,0x161a4005),(0x64003188002001,0x160050ec004),(0x64003188002001,0x16005004),(0x6400326e002001,0x16005004),(0x5900301f002001,0x160c0005004),(0xb70030020010f5,0x16005004),(0x40030020010f5,90117),(0x4003188002001,0x160050ec),(0x400326e002001,0x160050ed),(0x400301f002001,0x160050ed),(0x4059003002001,0x160c0005),(0x301f0020011b3,0x16005004),(0x640030020012b5,0x16005004),(0x193004003002001,0x119016005),(0x6400301f002001,0x119005004),(0x2fc00301f002001,0x16005004),(0x40030020012b5,90117),(0x40030020011b3,90117),(0x400301f002001,1150981),(0x400301f002001,0x160050b9),(0xb9004003002001,90117),(0x301f0020011ef,0x16005004),(0x40032fd002001,90117)]
noncomputable def s25_st9 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s25_stB9_0
  | 1 => s25_stB9_1
  | 2 => s25_stB9_2
  | 3 => s25_stB9_3
  | 4 => s25_stB9_4
  | 5 => s25_stB9_5
  | 6 => s25_stB9_6
  | 7 => s25_stB9_7
  | 8 => s25_stB9_8
  | 9 => s25_stB9_9
  | 10 => s25_stB9_10
  | 11 => s25_stB9_11
  | 12 => s25_stB9_12
  | 13 => s25_stB9_13
  | 14 => s25_stB9_14
  | _ => []).getD (i % 64) (0,0))
noncomputable def s25_hB9_0 : List (List Nat) := [[0x1002007005006001,0xb004003,0x139054004e246],[0x100700a006005001,53260,0x13970c004e442,321105],[0x1002007005006001,0xb004003,0x13a118004e745,322069],[0x100700a006005001,0x1200d013,0x13af0c004ea42,0x13b544004ec83],[0x1002007005006001,0x1100400300b,323142],[0x100700a006005001,0x1100d00f,0x13c208004ef42,0x13cb48004f1c3],[0x1003007005006001,0x1000f011004,0x13bd18004eb45],[0x1011007006005001,53251,0x13b410004e784,0x13c214004ef05,324434],[0x100300d005006001,9,0x13ab14004e885,324038],[0x100400a005007001,0x1000d006,0x13920c004e2c3,324695],[0x100a00d005008001,0x7006009,321027],[0x100d009001007006,32773,0x138e14004f5c4,0x13cb1c004e9c6,0x13d92c004f34a],[0x1401800500100a,0x13e104004f740,325957],[0x1301800500100a,0x13ed04004fa40,326725],[0xf01000500100a,0x13fb08004fd40,327622],[0x101601c005009001,0xd007006010,0x13eb14004f784,0x14014c004fd46],[0x100300d009001006,5,0x13fb18004fcc5],[0x100401e00a001007,0x1000d006,0x14055c004f883,328279],[0x101f00300d005006,9,0x13ff18004fbc5,328537],[0x102000a012005007,0x10001004,0x14115c004f983],[0x100a00d007006009,0x8021003001,329155],[0x100400a003007006,0xd005001],[0x1007006005001004,0x23022002014012,0x141d4000506cf,0x1421500050793,0x116c001f458],[0x8005007001006,0x1428700050959,330333],[0x1007005008001006,0x1701b01201100d,0x2418001f480,0x25300000648,0x1431440050b90,0xa4c0050d51,0x1438500050d14,0x143954001f495,0x143d540050f15,0x1442580000095,0x36000008d8,0x46800009da],[0x1008005007001006,57361,0x7d254001f487,0x7d2580051155,332374],[0x1003002007001006,0xb005017004,332824],[0x1028012008001006,36869,0x1455740051459],[0x1003002007005006,0xb019004],[0x100d005008007,0x1460700051659,333917],[0x100a00d008001007,5],[0x101200a008001006,5,329283],[0x100400f001007006,0xb005011,331330],[0x5001007006,330626],[0x1029003001007006,0xb00c00d005011,603],[0x100100d004007006,45061,0x1468680051999],[0x102600f001006007,0x1100b00900a,0x141d0c0050842],[0x100500a004007006,11],[0x100d007006011008,0x902800500a001,0x14310c0050f02],[0x100800f007009006,0x1002600d00a001,0x143d080050a42,0x14350c0050943,0x2a20004f4c4,0x2b340051749,0xb540000314],[0x100500a004007006,11],[0x100900d001007006,0x1402802c00500b,0x146908001f4c2,0x144118004f3c4],[0x100500c001007006,69652,0x7d41c0051b42],[0x100502d001007006,0xe01400f,334914],[0x1003007005006001,45060,335174],[0x100700102e009006,0x2102a00e02f005,0x147d340051e4c,0x14813400003cd,0x148538000008d,0x303c005224e,0x44000009d0,0x148d440000451,1814],[0x1008011002003001,18,0x1498140052484,337485],[0x101100a003002001,0x12010008,337741],[0x1009006007004001,0x3400200801200a,0x14a60c0052841,0x14ad400052a4f,856],[0x1009006007001004,0x23022002014005,0x14b5500052c50,0x27600052ed7,1115],[0x101400a004012001,0xd01300e036006,0x14c1040052fc1,0x7d6340053182],[0x1008028001006009,0x501101202400d,0xf44005234c,0x14cd440053251,0x1b480000091,0x14d1540000293,0x23600053555,0x276800000d8,282],[0x8012014003001,0x14e0140053684,338702],[0x101801200a003001,0x801402b002,338958],[0x100d00a012008001,221190,0x14e50400538c1,0x14f0080053b02,0x149c40001f54d,337937],[0x100e007012005004,0x2702300200102c,0x14f5500053c50,1115],[0x100a01100d008001,0x6012009,343617],[0x101100d005008007,0x2101200e010025,0x1180051e40,0x14fd440052346,0x1b4c0054051,0x1505540000293,0x3a580054255,0x36000008d8,0x46800009da],[0x1014007004009006,0xc02900101d00a,0x15121c0054381,0x25000000d0,923],[0x100200d008007004,0x1000b014005001,0x3b580054555,2264],[0x100102b00d005006,9,0x151a2c0051e85,346009],[0x100603700700100e,53291,0x1525380054909,346706],[0x102a00500100e009,0x2100702f030006,0x148508001f482,0x147d10001f484,0x7d76c0000219,1117],[0x101100f007009006,0x5010029026001,0x1489080051242,0x14810c0051143,0x2a2400500c4,0x2b380054a4a,0xb540000314,533]]
noncomputable def s25_hB9_1 : List (List Nat) := [[0xb004007006,0x152f580052406,0x1538600054c97],[0x100f00e001009006,0xd00500702a030,1239],[0x100101c00d007006,20526,0x15395c001f5d7],[0x102f001006009007,0x1200503703000c,0xf580054f43,0x11640000517],[0x100102e009007006,0x1100503c012,348248],[0x100100600700e009,0x802b00500b02a,0x15450c001f483,0xd7800003d6],[0x100101c00d007006,0x1403700503c],[0x100f00e006007001,0x2b01303002e008,0x14f9180052845,0xc500055310,0xd6800002d5],[0x1003007002005006,45060,0x1550540052a06],[0x1003002007006001,0xb005031004,0x1554540052445],[0x1003007002005006,0xb011004,337222],[0x1001005003007006,32781,349513],[0x1012001005009007,0x800602c,0x14ad080052740,0x14a9180052644,0x154c280055689,350031],[0x100300d001009006,0x802101200e007,0x15662c0055844,0x155334005538c],[0x500100d008007,0x1569640054648,0x156d740055b1c],[0xa00500d008007,351316],[0x1004009001007006,45073,351554],[0x1001005003007006,0xb00c00d011029,0x96c00003d8],[0x100500d004007006,11,0x1580680055e99],[0x102600100f006007,0x1100b00900a,0x14b10c0052d42],[0x100500a004007006,11,0x15846c00560d7],[0x100500d007011008,0x901200a00e,0x14fd0c0054142],[0x100a01101200d008,163854,352578],[0x100d00f008009007,0x1002600102b00a,0x1509080051842,0x15010c0051643,0x2a2000501c4,0x64c0055a49,0xb540000314,1175],[0x100a01200f00d008,0x1001102802b,0x158d080056242,0x14b90c00502c3,0x151d180050384,0x1597480056447,351316],[0x100500a004007006,11],[0x100d00500700e006,0xf03e00b009,0x1598840056642],[0x101b00c005007006,69646,354114],[0x100403d001007006,0xe01300900f01b],[0x1011007009006005,0x2803002e02a00f,0x14bd180053845,0x155e2c005684a,0x134c0000052,0x8540000314],[0x1012014013006001,53256,0x14e5140053044,0x15aa38005694b,355153],[0x1003002007006001,0xb005004,0x15b4540053b06],[0x100d00a008007005,81932,0x14c70c0053b42,0x15b5440054846,356050],[0x100b002007006001,0x5011004003,0x1450600053646],[0x1003007002005006,0xb03f004,341829],[0x100e001005003006,0x2802100900702c,0x7d51c001f586,0x15a3280056f49,0x152540005684f,0x12600000518,537],[0x100300800100e006,0x9007012,0x15ad240057043,0x15b42c005714a],[0x100d00e012009006,0x14007003013,0x15ba240057244,0x15cd3c00513ca],[0x100101902d028006,0x3200b00900e005,0x788005745d],[0x100400e005007006,11,357698],[0x1001009011003006,0xc02100f005029,0xd6c00002d5],[0x102601100100f007,0xb00901200a,0x14f10c0053d42],[0xb00a004007006],[0x100100600d009008,69672,0x14c90c0053442],[0x101200800f006009,0x2600100d02a00a,0x14d5080051542,0x14cd0c0051443,0x101800504c4,0x2b34000014d,0x11440000a0f,0x7500000314,725],[0x100d00b001009006,28716,357954],[0x101b00c001009006,0x1100800702c,358210],[0x102c04100500e007,0xf009006],[0x100c00d005007006,69643,0x1473180051c45],[0x100502a00d009006,0xb00c01102c,0x1514180054385],[0x100e00c007009006,0x2b02a011001003,0x15e5080057842,0x85400002d5],[0x100100400a007006,0xb005003],[0x100800601a00d007,0xb02c01d03b011,0xf640000259],[0x100300200d007006,20484,0x15e9180057ac5],[0x100200a006005001,0x1200d007003,0x15ef480057b51],[0xd002007006,359503],[0x1008002006007001,73741,0x15f9480057d51,360274],[0x100f00200d007006,0xb004003,0x15ed140058042,0x15fb480057d4c],[0x100a03b008009007,53254,0x1609080058142,0x160d640057f8c],[0x102600f001008007,0xd00b00900a,361538],[0x100100a002007006,0xb005004003],[0x100b013012006007,17,0x146e180051b44],[0x101101400c007004,16],[0x101100c00f007004,0x100201401000a,0x1615080054f40,0x15de140057743,0x159d200000147,0x33c005678a,362067]]
noncomputable def s25_hB9_2 : List (List Nat) := [[0x100903103d006007,0x1100b013],[0x100103f04100e007,0xb01304502c],[0x1004001003007006,0xb00500d],[0x100700a003011006,0xc00800b00e009,0x161d380058642],[0x100300200a007006,0x9005004],[0x100a009006005001,0xd003002007],[0x300800e006],[0x100302800600e001,32781,362320],[0x100a002009007006,4,362562],[0x100100e00900a006,0xb00c00f005003,539],[0x100f00700b009006,53262,0x7d918001f4c5,0x7d23c001f489],[0x100f00800b007006,0x1300d02b02802a,0x13db100050e42,0x13da140051a44,0x143c180051b05,0x7d224001f487,0x7d358001f48e,0xc5c001f657,128217],[0x100300f00e00b009,10,0x16281c0058941,0x162c400058a4f,0x7d3580058213,0x7d964001f657,360795],[0x100100a01000f00b,0x3013011002005,0x1545000050a40,0x162d080055d41,0x15c10c0058942,0x1562100057643,0x15ca140056704,0x15cb180057605,0x16301c0057546,0x1563200058a07,0x15c4240056648,0x1578280057709,0x1601300050e4b,0x162134005830c,0x16353c0058ccf,0xc400058c90,0x143c440058e10,0x163d480058e92,0x1604500058913,361044],[0x102600e00b006009,53255,0x162508001f482,128143],[0x102a00800b009006,0x31040024012035,0x15ce3000005c6,0xf48000014e,0xd4c0000052,0xc5c00004d6,0x14506000001d7],[0x100300900e00b006,0x702200d,0x7dc600058a42],[0x1004001002007006,0xb005048,364821],[0x100d00700e006009,32779,0x163a08001f4c2,0x163910001f4c4,0x16425c0059156,0x16446800590d8,0x164180005839b,361315],[0x100b00a003007006,0x9049004,0x163d08001f642],[0x1004003001007006,0xb00500a],[0xd00600e001009],[0x2100d006009001,0x164d5c0059256],[0x100702e00500e006,0x13035001021009,0x165534005944d,0x165d38005964e,0x374000000cf,0x4400000510,0x1661440001291,0x16600000716],[0x101c00e021001009,0xd006010014016],[0x102e001006007009,0x1400203200e005,0x166938005994d,0x1c580001291,0x2f680000598],[0x100b02b00e001009,53254,0x1673140059b84],[0x102f00700500e006,0x2100101000902e,0x33c00008cf,0xb4400009d0,0x1c580000651,1432],[0x100500100900e021,0x602801c007035,0x124c0059d41,0x8500000bd4,0x36c00008db,0x387400009dc],[0x100e02100102f009,114741,0x16531400596c2],[0x100e02100d009006,0x1c03400102f023,0x164d080050041,0x16491000597c2,0x141400595c4,0x1b180000745,0x3340000a89,0x125000009d4,1045],[0x1012021027001009,0x302f01b04702b,0x1666140059a82,533],[0x100e012004007009,0x1003400f02100a,0x16795c00598c3],[0xf00e00d009008,0x1681680059f58],[0x100700e00d009006,135169,368983],[0x100e00900100d006,0x4c03701c007],[0x100e001008012006,0x902f03801601c,369241],[0x100100700d009008,0x3801603c00e,369497],[0x100802100600e001,0x3c02e00302b01c,0x30240000586,0x169530005a44b,0x134c005a652,0x169d540000514,858],[0x102101c03000100e,43,0x16a514005a844,0x16ad38005aa4b,371796],[0x100500100e009007,0x35029027004021,0x169728005ad86,0x16bd40005ae4f,0x16c64c005b092,0x67c005b25c,3043],[0x101000d02f007021,0x500100e008009,0x16921c0054640,0x7d844005a4ca,0x326c001f792,0x16cd74000049b,0x6800000d60],[0x100103002a010009,12341,0x16d13c005ae49,374096],[0x103002a005010009,0xa00c01300200f,372553],[0x103803000e006021,0xd01f00900f003,0x16a910005a644,0x16d964001f745,0x1a68000041a],[0x100a00f029007009,0x1001e02a,0x16c120005b147,0x16a02c001f749,0x16dd5c005ac0b,374871],[0x103200d016008007,0x1b01000504e00e,0x16ea44005ba0c,0x16ed500000254,0x16f16c0000499],[0x101c00f00e006009,0x16010030003001,0x16f24c005b4cf],[0x100f02102a007009,0x1c01004c00e005,0x1654005b590,3034],[0x101600f02b00e009,0x1c01002a,0x16f558005b7cf],[0x100f01602b00e009,0x4d01000a,0x16e3300054740,0x16f93c005b68d,375636],[0x100e008010009007,0x6035027004001,0x16fe50005acca,0x170174005be1c],[0x100700900600100e,225300,0x170958005c155],[0x100601403700100e,13,377682],[0x102e00900600e007,0x14003013005001,0x171534005c4c8,0x171d38005c64d,0x440005c84e,0x1725440001291,0x1c580000dd4,1432],[0x1032016037005009,0xc01400a,0x172a140054840,0x17312c005cb4b,0x173c38005cdcc,0x17413c005d00e,381394],[0x100100900600e007,0x2300501002f02e,0x274000000cf,0xb440000110,0x1c5800005d1,2712],[0x103702e02b00100e,0xd02f006014010,0x174b14005d303],[0x1001007005006009,0x4a01400202100e,0x175138005d34d,0x1c580000b93,0x30680000598],[0x100600500100e009,8,0x171310005d541,0x1711480054949],[0x800600100e009,0x171510005c742,382551],[0x102a03600e006009,0x3702e001021003,0x17090800500c1,0x17050c005c842,0x2914005c643,0x1a180000406,0x14500054a47,0x2f540000494,0x506c0000215],[0x1303600400900e,0x175d50005cd82,383067],[0x100b01202a00800e,0x2f00302204a00d,0x17300c005d502,381958]]
noncomputable def s25_hB9_3 : List (List Nat) := [[0x100a00e00d009008,0x14012013036,0x173408005c942,383317],[0x102e00900e00d006,0x14001007,383575],[0x101200102e009006,50360353,383832],[0x100900100800e006,0x5001201600702e],[0x1402a00e009,381315],[0x100900d00700e008,0x1205003c001016,0x177164005d103,413],[0x100800600e009001,0xf01603c01c02e,0x248005ad4b,0x34c005dd53,0x1250005de54,0xd680000455],[0x100600101000e009,5,384861],[0x103000f02b01000e,8242,0x17813c005b044,385360],[0x103000f00101000e,0x301300202a02b,0xc34005b144,0xa3800002ce],[0x1003026030006009,0x1000d02f02c00f,384458],[0x100f02100700e009,0x400c02001200a,0x16b908005af41,0x17895c005de85,0x1a6c000041b],[0x100100f021006009,0x1c01003000300e,0x1654005e0cf,3034],[0x100500f00e007009,0x1601c01005202a,0x178d58005e190],[0x100e00f02102a009,0x2f01601c010,0x179158005e2cf],[0x100600801000e007,67129394,0x178e6c005e594,0x179974005e51c],[0x101c00e021001009,0xd006010034016],[0x102e00600900e001,0xd014003036037,0x86c005bd03],[57353],[0x102f02103000e009,0x1000d006,0x17a15c005e756],[0x102e00e009007006,0x3013021005001,0x17a534005d6c8,0x17ad38005ea4d,0x1440005ec4e,0x4a440000110,0x2a58005ed51,1432],[0x101c00e02a021009,0x2f010014016],[0x1005001007006009,0x4a01400202100e,0x17bd38005ee4d,0x1c580000b93,0x16600000a97,3034],[0xb02b02a00e009,0x17c340005f08f],[0x102f00e009007006,0x2300500101002e,0x274000000cf,0xb440000110,0x2a600000716],[0x102e00e007006009,0x1003002f003,0x17c95c005f156],[0x102f03002a00e009,16,0x17d13c005f34f,0x17d940005f550,390996],[57353,0x17a748005eb4f,387414],[0x102a02f03000e009,0x52036034037021,0x4b20001f5c0,0x7d53400003cd,0x17a334005e84d,0x179d3c005ec4d,0x1440005eacf,0x1b440000750,0x17a948005e7d2,0x10540000a54,0x17e1580000695,391515],[0x100d00300e006009,65551,391769],[0x103702f02b021009,0x1a02601b04700c,0x17ba40005ef4d,0x17ed5c005ee52,128986],[0x100f00a00e007009,16,0x17f15c005edce,392535],[0xf00800d00e009,0x17fd60005fe58,393306],[0x2a00e009,391251],[0x102100602e00e009,0x1003000d007,387159],[0x103700e02102a009,192528,392020],[0x1002b02a00e009],[0x100700603000e009,0x2900d01c037,393560],[0x101c00600902f00e,0x3002e016012,0x180964001f7d7],[0x103200700800e009,0x1001603c00d038,0x17e558005f755,0x180d64001f819,3104],[0x102a01601c00e009,16,394323],[0x100300c02100e009,0x5401a00f00a,394702],[0x1030026007009006,0x400c013029021,0x18202c0060645,0x3400000510,0xa440000891,0x106c00003d4],[0x100300f00e006009,0x1601003000101c,0x2f60005f3cf],[0x100f01c02a00e009,0x2f010003,0x17d330005f1cc,0x182150006008d],[0x102a00f00e007009,0x2f01601c010005,0x17d640005fecf,395606],[0x101000f02a00e009,0x3c03702f00a,0x17ca34005ffcc,0x18293c005f68d],[0x101602a00f00e009,114704,0x182d58005fccf],[0x100f01602a00e009,0x3701000a,0x17ea34005fdcc,396367],[0x600900e007,0x183650005f74f,0x18266c00608da,0x1839740060c1c],[0x2b02a010003,0x16820c0054b40,383239],[0x2b02a01000f00a,0x175d080054c40,368582],[0x2b02a01000f00a,0x1765080054d40,368326],[0x100f00400e007009,0x1001300a003],[0x101800900700e004,0x201000b014006,397141],[0x102b00c02a00e009,77839],[0x100100e007006009,0x10003014013005,0x166c0000717],[0x101000700800e009,0x1601403b006,0x184250001f814],[0x100e00902e00d006,0x4027002007,0x7d55c001f552,397655],[0x102e008006009001,0x1c00e02f012035,0x3c14005bd03,0x16e5240000586,0x2480000d92,0x34c0000d13,0x50540001314,858],[0x102e00601c00e009,53255,0x7d530001f545,0x7d564001f598],[0x100102e01c00e009,0x1603c021005035,0x7d504001f5c0,0x7d640001f547,0x17a148001f551,0x180e50005e8d3,0x1810540060d54,0x7e16c0060dd5],[0x102e00d00600701c,0x10004014,0x1847280061144,0x7d544001f590,0x184b5c0061255,0x184f680061359,128347],[0x102a00100a01c02e,0xc01300f02b002,0x17ad000054e40,0x1851040061141,0x16eb08005a142,0x168e10005da43,0x177214005bf44,0x184718005e5c5,0x176b1c00614c6,0x16e920005a1c8,0x179524005dd09,0x16ff28005a40a,0x17a330005e84b,0x185934006158d,0xb38006160e,0x303c00616ce,0x1861440061750,0x1863480061951,0x185f4c00619d2,0x1869500061054]]
noncomputable def s25_hB9_4 : List (List Nat) := [[0x101400f006009007,0x2f010003004,399186],[0x100f00700600e009,0xd01002e002,0x1871240061c02,0x1861480061d4f],[0x101003200e007009,73,0x184c440061e48,0x187d580061a11],[0x1004010008009007,90139,0x7d5800061394],[0x100f02a016007009,0x1004902100e005,0x1881580000713,3034],[0x100e00d009007006,0x202600500101c,0x43c000050f,0x1889400062150,0x166c0001391],[0x100600800400d007,22,0x186944001f851,0x186a50001f854,0x1881640061f58,0x1883740061f9b,0x18847c006209e,402272],[0x2f00b00e00d],[0x102f02102b00e00d,16,402509],[0x101400a007009004,0x2f010002],[0x102a00700400e009,0xb00201801300a,1041],[0x100d01c007009006,0x300f00500100e,0x143c0000dcf,0x4400000310,0x10440000bd1,1434],[0x101000600700e02f,0x3021028014009,0xa4c00624c2,0x1897500000c14,0x16640000218],[0x101c00e006001009,0x4c00802f037016,0xd6800013d5],[0x103c02e00600100e,0xd02f058050],[0x103700e02f021009,0x3001601c,0x180c5400602d3],[0x101202e007006009,0x3000a003],[0x103c00202e030009,0xf02b02a00104e,0x176d0c0055040,0x189918005db85,0x168c28005a2c8,0xc3400004cc,0xb38000028d,402771],[0x100100f00600e009,3],[0xb00f00e009,403265],[0x100f01002b00e009,315439,0x186d500061c4c,400980],[0x200a00e009,0x18a25c00628d6],[0x100a01802a00e009,0x3700200c01302f,0x1878500061d4c],[0x100200e007006009,0x1c04a013005001,0x1668006294f],[0x100703700600e009,0x4901b02604d022,0xd680000718],[0x1035037006009001,0x1c02e00e014003,0x12400000586,0x1819480001351,0x181d540000294,0x86c000035a],[0x103001c03700e009,0x1b027016014,0x1808540060152],[0x100100f007006009,0x1400302100e005,0x1c4c0000411,0x2f680000595],[0x100f010030001006,0x1c00e02c00d021,0x18ab28001f745,0x18b13c0062b4f,0x4740001f750,0x18b95c0062dd0,3225],[0x100e010001009007,0xf00a03d01d021,0x16c5140062f42,0x7dd38006310b,0x18ca400063190,0x305c0063356],[0x1006012010009001,0xd003035002030,0x7d2380062f45,0x7d73c006344e,0x18d548001f492,0x86c001f5d3],[0x100800d009006001,3,0x7d25c001f492,407127],[0x1007012008009001,0x10006035,0x7d24c001f744,0x7d2600063753,0x7dd7c0063858,407903],[0x100e001009007021,0x1200602c003038,0x18ad04001f501,0x1050001f5cb,0xd640000214,0x277000008db],[0x1012021007001009,0x2700800603802c,0x18e9500063181,2653],[0x100100600900e021,0x1001200d030038,0x18ad08001f502,0x7d72c001f746,0x27700000219],[0x100e02300d021006,0x3500903402704b,0x18b1080000042,0x14140000c04,0x1b180000745,0x384400000cd,0x10540000494],[0x1038012021001009,0x29027008006,0x7dd140063182],[0x1012021027001009,0x302901b04702b,0x8540063282],[0x100e007004009012,0x3400f021,404931],[0x102100300100d009,0x8029023054030,0x18b9140063b44,406342],[0x100700300100d006,0x4c004009030,0x7d460001f513],[0x100800f00600e001,0x1100303002e02b,0x18f5180063c45,0x18fd500063e53,858],[0x100a00500100e009,0x1300200f01601c,0xc3400000cc,718],[0x1006001010009007,0x3200e03002e,0x19072400640c9,0x148938006424e],[0x102b00603600100e,0xd01404d02e,410435],[0x100d00100600e009,0x5900301302c030,0x19153c00644ca,0x2f44006464f,0x2e4c00003d3,3225],[0x100e021006009001,0x3403803c02b012,0x1922140064784,0xd680000415,539],[0x100e012001009007,0x1e01403202904d,0x192c2c0064a0b,0x7d2400064c0b,0x1936400064c90,0x4400064e90,0xf500000290,0x193d5c0000b94,0x305c0065057,0x19496c006515a],[0x100d00800100e009,0xf00b01b00a010,0x195030001f48c,0x195144001f491,0x1959440065611,0x32680000c18,414298],[0x100503402f006009,0xd01000301c,415553],[0x101200d00e008009,0x3703500500302a,0x19680c00658c1,0xb180065b03,0x15491c0000586,0x3648005280d,1300],[0x101200d01000e008,43,416594],[0x101c03003402f009,16,0x18fb200065747],[0x100103802100e009,0x1a01005203c00c,0x18fe080065841,0x4d640065c8f],[0x100d02e00700e006,0xf02100101c010,0x13380065dca,0x19793c00000ce,0x4d40005974f,0x4400000510,0x32640065f57],[0x101000e007009006,0x203000102e,0x19854000660cb,382032],[0x100300c02b00900e,188417,0x197d4c0066243],[0x103000d00700e006,0x1302600101c04d,0x323c00000ce,0x43c000030f,0x22440000510,0xf500000291,2964],[0x101203001000600e,0xd003014001008,418641],[0x101000d00800e007,0x14001016004032,0x1949180065144,0x1994300065b4b,0xb40000030f,0x199544001f851,0x199d440066651,0xf540000291,3096],[0x1013018005010009,0xc00300200f02a,0x1448000028d],[0x1008031001006009,0x1202801701400d,0x18b8200066907,0x19a54000001cc,0xc4c0066a51,0x19b0500000293,0x3600066c55,282],[0x100700d009006001,32812,0x19b570001f741,421471]]
noncomputable def s25_hB9_5 : List (List Nat) := [[0x100d04b007006003,0x12028009021005,0x18b1040066fc1,0x7d61c0062ac2,0x386c0000411],[0x1007003001021009,0xd00805102c012,0x29880067081],[0x1004001021009012,0x1004103400f007,0x18b71800668c5,0x19c97c006715c,547],[0x105400d006003009,0x8029021,0x19a6140062e41],[0x103200d006003009,0x802902101b001,0x19aa140066c84],[0x101200a003002001,0x804c010,422926],[0x102c012010007004,0x200a01d005001,0xb540067454,0x235c00675d6],[0x100505c00a00e012,0x5000b001004010,0x19de0800676c1,0x36500000752,0x135c0067856],[0x103502802401b006,0x5045040009001,0x19e840005984c,0x19ed440067a51,0xa4c0000352,0x19f15400002d4,0x13600067d55,0x18600067ed8,0x146800000d8,282],[0x105004c012003001,81928,0x1a04140067fc1],[0x101200a003002001,0x805004c02b,426322],[0x101200700e005004,0x13002045006018,0x1a0d500068250,4763],[0x100600d009008001,73738,0x19cd440064741],[0x1017008001006009,0x1202702802f00d,0x166420001f788,0x144800001cc,0xa4c0000313,0x1a18500068514,0x1a1d540068655,0x36000008d8,282],[0x104900a009,0x1a06140055340,0x1a25180068846,0x19e51c00678c7,0x1a29300067548,0x1a313c0068bcc,429583],[0x1008014018007004,0xb00500601b04a,0x1a35400068d10,0x10500068e51,0x2540068f55,1240],[0x101800c00101000e,0x1300202a00a00f,0xb3800000cc,1298],[0x1006008007009001,0xd00303d004012,405313],[0x1006004007009001,0xd03400a01e008,0x14ad40005b141,0x106c0069057],[0x100300904b001007,0x604503d01d012,0x8500069141,0x237c000131e,3619],[0x103d00902100d006,0x7003001],[0x1021007004009012,1,0x1a495c00668c3],[0x1012021001007009,0x2900800300a02c,0x18c4080063281,430929],[0x100a03d00d006009,0x802904c021,0x19a6100063341],[0x100100e00d006009,0x2902302100a034,0x19af100066c83,536],[0x1008009002003001,323602,411713],[0x100900a003002001,32811],[0x1006009007001004,0x31002014018,0x1a55500069450],[0x1012004006009001,0x3600800e01d00a,0x1a5e0800696c1,0x3500069850,0x135c0069956,856],[0x102400d006001009,0x200702f01b008,0x1a6d540069a51,1304],[0x101800a00e003001,32770,0x1a7148006990d],[0x100e031012007004,0x500100900a014,0x2500069d54],[0x101201a00a00d008,0x305a00100e009],[0x101b02500d008007,0x10032012009031,0x5200000046,0x1a79440000388,0xb500000293,0x14600069f55,0x46800000d8],[0x501a03a00e00a,0x1a81040055440,0x1a7214006a141,0x1a8c3c00699c7],[0x1009014008007004,0x201000b031001,0x1a8d44006a250,0x1858006a455,855],[0x100b02a005010009,0xc01300200a00f,0x1a9a10006a543,0x1aa124006a748,3538],[0xf02b00b001010,0x1aa90c006a942,0x1ab21c006ab46,0x1ab930006ad4c],[0x1301800100a,0x1abd040059b40,0x1ac514006b0c5],[0x1301800500a,0x1ac9040059c40,0x1ad114006b341],[0x100d003009001006,11,0x1aa504006a901,0x1ad53c006b4c5],[0x100a00401e001009,0x800d00e006012,0x1aa904006a801,0x7dd38006af83,0x1add5c006b650,731],[0x100300d00500600e,0x21012009007,0x1a9b08006b901,0x7dd2c006b2c5],[0x100d00100300e006,0xb00900f01f02b,0x1ae564006b3c5],[0x102c02b00100e009,0x800600a,0x1a9808006ba81,0x1aed44006b104],[0x100500100a00900e,0xf00400c02b,438659],[0x100100d00e006009,0x800a003,0x1af20c006ad41],[0x104d00d009003006,0xb00e00100a004,0x1af540006ae41],[0x104d00a004007012,0x304c041001020,0x95000009d2,0x345c0000094],[0x1027023012007004,0x14013003005001,0x22540000094,0x106c006bf15],[0x100a00d012008001,0x5002f024038006,0x3654006c002],[0x101000700e005004,0x202900602c012,0xb6c00008d7],[0x100900f007003006,0x10012005011002,0x148904006c0c1,0x19070800640c2],[0x1001012007009004,0x2302904102c002,0x37c006c15c,1059],[0x1007002003006009,0x2101b001032004,0x1a52140069543,0x8600000491],[0x1027002012003001,32848,442962],[0x1002009007003006,0x8010012011,0x18d504001f481,0x18d108001f482,0x7d254001f491,0x1b1160006c357],[0x102100d007006003,0x3802800e014005,0x1b1904006c5c1,128455],[0x102702c001007009,0x800302a012,0x1b2144006c781,444756],[0x1041004007009012,0x35037021,0x1b2950006c94f,0x1b3154006cb54],[0x100101001200d008,9,0x1b3554001f48d,446037],[0x1002004003006009,0x4f008012007,0x1b0d38006cf4d,446552],[0x2010003009006,0x1b3138006c44c,446547],[0x105400d006003009,8,0x1b0928006d183,447054]]
noncomputable def s25_hB9_6 : List (List Nat) := [[0x101000400d007008,9,0x1b5154006d351,447829],[0x100603400e021001,0x1000903801c02b,0x1a5b140067fc4,0x126c000035a],[0x104c012002003001,32848,0x1a5e100064341,0x1b5948006c005],[0x1009012007004001,0x4d03400800600a,0x4c400000783,0x1a415c0000094,856],[0x101200a00d008001,0x601a00e009,0x1b5d440068103],[0x100d003012006009,14,0x1b61100068140,0x1b59240069945,0x1b0938006904a,448847],[0x100d009007006003,0x10012028014005,0x18d904001f481,0x191904006dac1,0x191308001f482,439622],[0x100105900e012009,0x3034007020,449375],[0x103200d006003009,0x802f02101b001,0x1a6a140069b84],[0x1001029007006004,65538,0x1b757c006dc5c],[0x1014034009001007,0x801200601b01e,0x1b7904001f581,0x237c001f747,3619],[0x100700101e00d006,0x2102c032009,0x1b7d70001f75c,0x1b817c001f75f],[0x100600a001009007,73736,0x192c080064d81,0x7dd7c001f744,450911],[0x102c001012009007,0x2a00a00c014029,0x18e104001f481,0x193a04006e301,0x18dd08001f482,0x1930080064a02,0x238006b646,0x33c0000d0f,1041],[0x100100d007006004,8201,0x1b917c006e35c],[0x1006001012007009,0x400a01e03504d,0x1a13100068683,0x7dd44001f750,0xd88001f753],[0x100e01200d009006,0x102900a023034,0x7dd040050141,0x1a1e0c0066e43,0x19b51000004c4,0x1a17100000784,0x2a200000505,0x1b7d3c000084e,0x1060006e353],[0xa004012007009,0x1b970c0064f41,0x1b8540001f74e],[0x101302900a012009,0x3402a014,0x18e5040050241,0x1b990c0065041,0x1add14006e7c3,0x1ba130006dd4b,0x1ba950006e94f],[0x100100d004007008,73737,0x1ba9580065141],[0x100900d004007008,15,0x1bad440065241,0x1bb560006ec51],[0x102104b00600e007,0x1200901b020005,0x237c006ee41,0x388c00000df],[0x100d009008,0x195804001f481,128130],[0x100d011008009007,0x2a00a00b02c001,0x195904006f001,0x2380065402,0x12400000d0f,1041],[0x103400800900d006,0x1200a00100e,0x1a0b1000683c3],[0x100d00100a008009,0x3027047032012],[0x1027005006009007,0x2901a003028,0x1bc550006f081],[0x1007002003006009,0x1b00102b021004,0xf380069d83,0x516c0000218],[0x1006021003034007,0x4b02c00d027023,0x5a1c001f502,0x352c001f588,0x38740001313],[0x100d03404b021006,0x905a03004c038,0x1a45140062b41,0x1b1524001f588,0x7d650001f58b,1172],[0x105a04c03404b030,0x1000301800100a,0x1675000055540,0x18af040066f41,0x1b7910006c6c2,0x19bf18006eec5,0x1b19200062b46,0x1b7b28006ee49,0x1bcb38006f24d,455508],[0x100804b00600d007,36916,455489],[0x102b002012003001,56,455757],[0x100700900e02c021,0x1402b012005006,0x1b1c006f581,0x1bd130001f5c8,0x29880000354],[0x102b021006003009,0x803801b00c001,0x1a7a14006f684,859],[0x100d021009006003,0x3800c02b,0x1bde100050341,0x1afa14006b945],[0x1051012029021009,0x800304c001,0x19c2100063181],[0x105c00d01200800e,0x1b00302a,0x1be70c006f8c3,0x1be928001f989],[0x100a00205204f009,0x1300f018010001,0x1b1d100055640,0x1bed1c0063146,0x1bf520006fc47,0x1bd528006f049,0x330006fe4c,0xb38000030d,0x1c013c006ff4e,0x1c094c0070151,459604],[0x103403502a02f009,16,0x19da100065881,0x14ad340055747,128463],[0x1005008007012009,0xd02c03202700a,456833],[0x101202c008007009,0x2700d00a032005,0x1c1150006f981],[0x105100a00d009008,0xf01201a001,0x1aed140065941],[0x100500a00d008009,0x1204c00c014,0x1969040063a41,0x1c151400677c3,0x1bc52c006c847,0x1c1d44007064e,460882],[0x102c005012009007,0x2104100a00400c,0x277c006fb81],[0x100e021012009007,0x2904c00a02c,0x1bf204006fb01,0x1c1144006c949],[0x100800700900e012,0x2c02b01000a005,0x1bf604001f9c1,0x7d2440000850,0x51600000351,0x2780001fa1e],[0x1027002006009007,0x2900d00301b,459649],[0x100a00e02702c009,0x2100d003,0x19e4140070181,0x1c254c0070851,129557],[0x100700900e02c012,0x301000a006,459393],[0x100400a047009007,0x2700800d,458881],[0x100e004007009012,0x600a00c020021,461399],[0x102900600e007004,0x2302100f012020,0x1c317c0070b5c,0x108c000009f],[0x100e007004009012,40993,0x1c355c0067e43],[0x100600701200a009,0x2102000c00e004,0x19e6100070e83,0x37c00008df],[0x100a00902100e012,0x2004c007004,0x19eb100070fc3,0x1c35600070a46],[0x103400e023021012,0x1400102900300a,0x1c410c0050441,0x19c51000711c3,0x1a49140067bc4,0x9240000d48,0x4c4000009d0,0x1c2d4c0000092,1048],[0x100a00400d007008,0xf00900e001,463448],[0x100600800a00900d,0x2501005402100e,0x1c4e0c001fa03,0x7d2400067584,0x3480001fa12],[0x100901201a00800d,0x302100a00100e,0x274000714c3,3353],[0x103200a00d007008,65545,0x1c55440065b41,0x1c5d6c0071651],[0x101200d00a008009,0x1002700104702b,0x1c5d6800000d6],[0x104b002003007006,0x2800902100500d,0x165d0400718c1,0x7d61c0065dc2,0x10440000490,3611],[0x100d007006003009,0x21004048,0x1a8a140065f41]]
noncomputable def s25_hB9_7 : List (List Nat) := [[0x1007002003006009,0x1b00103200d004,0x1a8e14006a484,0x868000084f],[0x1007002003006009,0x1200800a005,0x198308005d441],[0x105403d00d006009,0x8001029021034,408385],[0x104900e02d022009,0xa003002,0x7e4280071947,0x1c704c0071a4f],[0x100a049033031009,0x2b005010001002,0x1b45100055940,0x1c3918006d885,0x1c4d200071c47,0x1c7c300071d4c,0x1c7d3c00004cf,0xc4000000cf],[0x100d02f034006009,65566,0x1b65240066241,0x1a4158007204f],[0x102000c00600e009,0xd02900302301b,0x1a22100071983,0x7d574006a0c6,129571],[0x102b034038021009,0x1f00c02000100e,0x1a87140068983,0x1c2540006d248,0x415c00003d3,0x106800000d9],[0x100600800a00d009,12302,0x1a2a100071a83,0x7e850001f550],[0x100e00a00d009008,0x301201a001,0x1c85440068c03],[0x100700a00800d009,0x3800c00e004006,0x1a32100071d83,0x7ea500000492],[0x100a00c00e00900d,59,0x1c7b0c0071bc3,0x7e8380068dc4,467537],[0x100500d007006003,0x4d04c012009037,0x1c91040072341,0x1414001f502,0xa18006bd46,1041],[0x1005008007006003,0x1200900e03805a,0x1c990400725c1,0x7d51c0000286,1041],[0x100800a006009003,16834578],[0x5100d008007,468801],[0x100905100d008007,0x2c01a010038001,0x1ca5040072901,0x39180066502,0x7e11c0000286,0x238006d349,0x1c19440000d0f,0x1c55540071751,0x7ea640071655,0x126c0072259],[0x101203401a00800d,0x2702300a00100e,0x1a3b100072ac3,0x35c0000252],[0x1030008012006001,0x1402f009003027,0x7d7440072bc7,0x7d7580072c51,0xe800072d56,2273],[0x1035005021030006,0x3801f014009037,0x1cbd100072e44,0x1cc71800730c5,0x1ccd3c007324f,0x2e4c0000351,0x10680073459,129883],[0x1006022007001004,0x2a002014009010,0x1cd75c00008d7,731],[0x100e012008006001,0x902c040,0x7ec400072bc1],[0x100d012001017006,0x1a008023040009,0x28200000bc0,0x73000009ca,0x274c0000392,0xa4c0000513,0x1cdd540073714,0x46800000d8],[0x100502a027006003,0x1202801100702c,0x1cb504001f5c1,0x1ccd0400738c1,0x1cb108001f5c2,0x1cbf080072ec2,0x7ec18006b685,0xe44001fb90,0x844001fb11,0x7ec54001fb94,0x1ce96c0073959],[0x1001004027009012,0x2000302100700e,0x7ee400073141,0x237c0073b5c],[0x100101700d007008,0x2103a01200900e,0x25080073041,0x2c4c001fb10,0x1cf5740073c59,2272],[0x100800b00600300e,0x2201202a,0x1cdc180073743,474715],[0x102a02700e006003,11,0x1cd30400503c1,0x1ade140074003,0x1d014c0073605,475476],[0x102a023006003009,0xe014012,0x1ce538006c248,0x1d0560001fbd1,475739],[0x100100900400d008,0x2c00e017007027,0x1ce940001f781,0x126c00000d9,0x1d0d740073e5c,0x2380007425e],[0x100e01202b00d008,0x2102500100a,0x1d15540074455,476760],[0x1001009008007004,0x1000d022018,0x1d24500074786,0x1d2b580074955,478166],[0x102a010004007009,50581505,476871],[0x102a010007004009,0x1800500200a014,207],[0x100903a00e02100d,0x2b01f03e00f003,0x1d11100074c41,0x1d35640074852,0x1d296c000041a],[0x103e02102b00e00d,65551,0x1d150c0074e41,0x1d36480074f4b,0x1d2d500075052],[0x100902d021005010,0x801b00d00e00a,0x7f010001fb03,0x1d4618001f486,0x1d4e180075286,0x7f03c001fb0e,0x1d5144001f491,0x1d59440075611,0x7ec600075756,0x30600000d58,0x1d65680075859],[0x1006014007001004,0x18013022009002,0x1d70440075a50,0x4a6c0075c54],[0x1004006007001010,41007,0x17351c0075dc7,0x1d7f3c0075f0c,0x1d8540007604f,484050],[0x102a018001012009,192573,484179],[0x1006001052007009,0x2d02900e036012,0x7eb080076441,0x1d95440000a88,0x4d540000214,0x1d9b600000b18,3042],[0x100900e001004006,0x2c04d03d02d032,0x7f470000051a,0x2f74007675c,0x7f48800009df,128355],[0x1014007001009012,0x602a004,0x1d5604001fac1,0x1d4c08001fac2,485468],[0x100502a02c012014,0x303600a00c007,0x1d5a040076a01,0x1d50080075202,0xe440075e03,0x1bd45400766d2,130392],[0x1004001006012009,0x4c01d00804d007,0x1da14c001fac1],[0x104c036012006009,0x701d00400100e,0x1d71080000841,0x10180075a43,0x14200000286,0x2f440000a89,212],[0x100100e006012009,0x803600d04d007,0x1da90800757c1,0x7f54c0075c03,486242],[0x100400101200d008,0x1802f00a,0x1d7b0800758c1,0x7f4340076349,486228],[0x100b00a01200800e,0x100304a00d,483330],[0x101200400d009008,77878,0x1d820800759c1,0x1db144001f54d,0x1db9540076d51],[0x100401802000e012,0x1302b02100a001,0x1dc15c0076f54],[0x100a00e01200d008,0x2b001025010011,0x1dc55400003d5],[0x100803200e019007,110669,0x1dcc3000763c7,0x1dd24c0077350,0x1dd9540077554,489307],[0x100103102a010009,50593845,0x1de24000770c7],[0x104102100e007009,0xc006012003020,0x43c007778e,0xa4400003d0,0x1a6c000041b],[0x1007003026006009,0x1000d00f02f,0x1de1640077947],[0x103a00f02b01000e,33812530,0x1deb3c0077142,0x1dcd500077b90],[0x103100b02a010009,0x204003500500a,0x133c007760c,784],[0x102600302100e007,0xd01f00f038032,0x1dbd100077c41,0x2b4c0077452,0x1ded640000259,0xa68000041a],[0x103d001029006009,0x300f01e02c035,0x345c0000291,0x106c0077a57],[0x1010002007009004,0x1d005001,433492],[0x100b00e00600300d,34,433604],[0x102c00303200d006,81934,0x7ed70001fb90,0x1df9780077d5c,0x1dfd7c001fb5f],[0x101701100d008007,0x102100e010025,0x1e01440000148,0xa4c00006d3,0x31580078155,0x36000008d8,0x2768000049a,282]]
noncomputable def s25_hB9_8 : List (List Nat) := [[0x101200a00d00e008,151568,0x1e0d540078302,492629],[0x1009002012007004,0x2302201d005001,0x1e1c540078554,0x106c00009d8],[0x103200701800d006,0x1400e02c01e,0x7ed70001fb90,0x1e1d780077d5c,0x1dfd7c001fb5f],[0x100a01200d00e008,43,0x1e25540078855,494168],[0x102b00d006014003,0x801b00100900c,0x1e06100077f44,0x1e02140077e45,0x1e2d280078386,0x1e1d2c0078c4a,0x7ed44007888c],[0x101402b00d006003,12,0x1e35100051381,0x1e12140078e84,0x1e3d240078685,0x1e26280079049,0x1b8838006c4cc],[0x100e00b00600d003,81954,0x1e2a3000785c4,0x14b03c006c3ce,485648],[0x102700601400e00d,50561086],[0x100a00b006005001,0xc003002007],[0x100801400600e001,0x1c030003012021,0x1e4b1800791c5,0x1e4d480000ac8,0x1e515400004d3,858],[0x101e004006012001,0xd01301400a,0x16a11c00791c1,0x1e5540001facd,0x1e5d5c0079654],[0x104001200d008001,24586,0x16a51c00792c1,0x1e6444001fd8d,498005],[0x100601e004012001,0xd01301400a018,0x7eb34005a447,0x1e69500079550,497495],[0x100301b00600e001,0x800d02b,0x1d992c0079b81,498770],[0x102401200d008001,24586,0x16951c005afc1,0x1e6444001fd8d,499029],[0x1009012014006003,0x10004001007038,0x1e7d080079e42,0x211c0000286,0x2b34007a048,533],[0x100801200600e003,0x2b00a00100900b,0x1e8508001f4c2,0x1e8d08007a242,0x1e9120001f4c8,0x1adc340079c8c,0x7f14000739ce,0x1e956c0000514],[0x101201300e006003,0x100c00a00900d,0x150b0c007a643,0x1ea124007a749,0x14400000ace,536],[0x101300b00600d003,0x1400800a00e,343491],[0x100900d01200e008,0x2700300a00b014,0x38340000044,1238],[0x100100400a00d008,0x3b018012,0x1ceb34005ac47,0x1e9550007a951,502357],[0x101200d00e008,0x1eb108007ab42,503109],[0x101202b00d00800e,0x1001800101b021,0x1e6e140073041,503378],[0x100701200d00e008,0x1303a036001,0x1ebd18007ab41,0x1ec564007b047,504413],[0x100101200d00e008,19,0x1ece14007ac41,0x1ed554007b506,505429],[0x102500d00800e007,0x500101001201b,0x1d971c005c946,0x1ee144007b751,0x1ee5540000293,0x1eee58007ba55,0x36000004d8,0x468000051a],[0x100a017027009007,0xc01402c005,0x1ef214006c841,0x1ef630005cc47,0x1efd44007be4f,0x1f0544007c051,0x1f0f48007c251],[0x100a00100d00e008,18,0x1ebd08007ad41,504706],[0x100a01200d00e008,0x14013036001,0x1ed408007b042,509013],[0x100100900d012008,57391,0x1f1554006ca10,509528],[0x101200d00a00e008,0x9025050021,0x1edd0c007c742,0x1e21380078347,510048],[0x103600d00e008009,0x102100300a012,0x1f250800501c1,0xf0c007ca42,0x1ee10c007b143,0x2a200000406,0x14500073c49,0x1f2d6c00006d7],[0x101200a00d00e008,43,0x1f3808007cc42,0x1e25300078446,511576],[0x100a01200d00e008,0x3601000f02b01b,0x1f3d0800502c1,0x1f4508007d042,0x1ae610007d302,0x1f1520007d347,0x1f5550007d452],[0x100901301200d00e,81930,0x1f0e08007bb82,0x1e7130007d649,0x1f5d64007d455],[0x102b01200d00e008,10,0x1f21540078a4c,511573],[0x100701200d00a008,0x1403204d,0x1ef708007ae41,0x1f2d50007d851,0x1f5d58007d554],[0x100400a00d00e008,0x1303601202b001,0x1f6554007bf02],[0x100202d007006004,57391,0x1f6d7c007da5c],[0x1009012007004001,0xf00a01e008006,0x16b51c005b141,0x2500079850,0x1f755c007dc57,856],[0x100802d029007004,0x1000e022018006,0x1f7a18001fd03,0x1f8450007df53,516566],[0x100600e007009004,0x1000302300202c,516700],[0x1009008019007004,0xe00201b010005,0x1f9030001f543,0x1f9760007e455],[0x1009001027007004,0x2c041010023002,0x7d118006ca41,0x1fa060007e718],[0x100a00e012007004,0x31029005041,0x1fa35c007da85],[0x1002041031007004,0x1301801000100a,0x1b0504005b240,0x1f6a08006cb41,0x1b72100073b43,0x1f1c240076785,0x1f8938007df8c,0x33c007e9cf,0xb44007eb11,0x1fb44c007eb92],[0x100e02c01b00800d,0x2802f009012010,0x1f9980000029e],[0x102f00e01b00800d,0x900a012010028,0x1f9d60006cd0b],[0x100f00303a00d009,0x1002c026,0x1fb54c007dcca],[0x106202b00a00d009,0x1000f02f,0x1fb918007c542,0x1f6f20006ddc7,0x1fbd2c007ddc8,0x1fc648007f04c,516436],[0x100e007009006004,0x2200203d00f,519004],[0x101b02800600900d,0x3800e00803e,518240],[0x104000900d006021,0x2601f03e00f003,0x1f81480079d44,0x1068007f159,0x386c000029a],[0x101000e00d00901b,0x601200800702f,0x2c34000084b,0x374000051d,0x1fb180000029f],[0x100e00d008007004,0x23002010001,0x1fb850007f286,0x1fd360007f355],[0x1b00d008017007,0x1fd940007f60c,0x1fe154007f754,0x1fe96c007f9d6],[0x103101700d008010,0x2802100e009012,0x7d2200078786,0x3a48001f609,0x1e3954007fb55,523480],[0x100103103a010009,0xa00302b,0x1cf10c0055a40,0x1e5f1c0077dc7,0x1ff73c006dfc8,0x1ffa40007ed4f,521812],[0x103d029007006009,0x2c01800100f01e,0x340007fa8e,0x1ff55c0000291,1051],[0x103e00600903d007,0x3800a022014012,0x1ffd7c007fc5c],[0x1003009006007021,0x3d01802600f038,0x51c0079a44,0x1f400000387,0x1ff9640000351,1050],[0x103a017010008007,0xd025011031,0x7d228001f487,0x1ff070007fb54],[0x101703a025011007,0x1002c00102f009,0x7d208006cd41,0x1dff24001f605,0x7de50007fb4d,0x1ffe5c0000114,495384],[0x103a031017025011,0x1300a001002010,0x16cd000055b40,0x1dfe08006ce41,0x1cf50c0080042,0x1dff1c006e084,0x1b83200080107,0x1b3c280073e09,0x1fe0300078e4b,0x20064000801cf,0x1e3c440000310,0x1fdd500080292]]
noncomputable def s25_hB9_9 : List (List Nat) := [[0x100e00700903e03d,0x1203500d014006,0x45240000c88,0x1fe8540000b0d,0x20097c0000858,0x1fe58800008a0],[0x1037012002003001,8,0x1d1d24005b946,0x1c5838007724a,525138],[33566721,0x20150c0080440,0x1f641c0080644,0x1c5c20007de47,0x201d30007f548,0x202538008084e],[0x101a01000e00d007,0x1400802c03202d,0x2024300080a41],[0x1800800d007,0x202d400080a0c,0x2036580080cd3,528087],[0x1000a007009,0x1f2d0c007f642,0x1dcd1c0077546,0x202d3c0074a48,528338],[65546,0x16ed000055c40,0x1f55080081041,0x204514007e142,0x1d2d18006eac6,0x204f300081249],[0x1000400a007009,0x200e140076b43,0x2051180080785,0x1f5f1c0081546,0x205930007f948,0x203d480080c4f,529234],[0x1401800500a,0x1c5d04005bc40,0x1ddd14007fa41],[0x100100e007010004,0x23002009027,343378],[0x100d01700e010008,0x3500503101200b,0x1ea218007a786,0x206054001f488,0x9680054315],[0x1010002007009004,0xb01d001,0x1a91500081893],[0x100400300a007009,0x2602100e,0x206148006a48e],[0x3b006009007004,530776],[0x100a02b003002001,32786,0x1f8d28007f249,0x1bb0380076d0d],[0x2b003002001,0x206d100081a43,0x1bb4200076e07,0x2075380081c4e],[0x2a01000f00a,0x1db9080055e40,0x1fd11800712c6],[0x2b01000f00a,0x1f65080055f40,0x1bb718007e542],[0x100f00400d007009,0x1300e00300802c,0x2074300081ec7],[0x101000800700d004,8216,0x207d600081e0c],[0x1002009027007004,0x1002303800100e,0x1e1548006cf41,0x2c680082115],[0x1001009008007004,0xd03b002017014,0x2089540082214,2264],[0x104c00700a004009,0x2a01403401d00e,0x1e0f1c0000d83,0x2124007c8c8,0x1ff1280000f4a,0x208a3800003ce,0x1e3c00004cf,0x208d4800821cf],[0x101800400700a009,0x1304c02a,0x1b42100069041,0x20831800784c6,0x209120007cec7,0x20993c00825cc],[0x100a01000700400e,0x1303200102b00f,0x33c0077943,0xb440000090],[0x202b00a003001],[0x2b00a001003],[0x2b00a003,352320],[0x103101700d008010,0x3500502100e012,0x1e32180078b86,0x7d824001f488,0x200154001f612,0x9680078155],[0x1012002010007004,0x3b00b01d001009,0x2089500082393,2263],[0x102804801b01000d,40974,533848],[0x103101700d008010,0x902802100e012,0x1e42180078f86,0x7d824001f488,0x209d54001f612,0x2093600078e55],[0x102804801b01000d,40974,0x20956000826d5],[0x100a03102a010009,0xc013035002,0x20a4300074c48],[0x102b04800f01000d,40962,0x20a404005bd40,0x1fb50c0082943,0x1d211c006e3c7,0x20af200082ac8,0x20b3400073f09,0x20b9480082d90,0x202d500082f52],[0x100b02a00a00e009,8211,0x20c73c00830ce,0x20b84c0082c53,528219],[0xa02b031010009,0x1f4d0c0056440,0x1e5f1c00832c7,0x1d3920006e8c8,0x20d33c008340c,0x1fc13c00835cf,0x2041500083690],[0x103f00f02b01000e,50,0x1fb90c0083742,0x20e64000838cf,528724],[0x102b04800f01000d,40963,0x20d004005be40,0x20e90c007ef42,0x1ba71c007f043,0x20ef200074f47,0x1d04240082bc8,0x20f6400083cd0,0x20fd480083e52,528980],[0x1302a00e00a009,0x1add040056540,0x1ae8180074185,0x1f531c00840c6,0x20f13c00841cc,0x204d500083e0f],[0x100201800a003001,43],[0x102104000600900e,0xb03e04900300d,0x8014c001f4c5,0x7d36c0081516,0x7fa8c008425b],[0x102104000d00e006,0x24005035009037,0x1f5a18007a444,0x1b4b24001f4c8,0x210f4c008160e,0x145000844d3,0x21026400007d4,0x176800002da],[0x103e03b00700900e,0x300b006012021,0x205c540020041,867],[0x101702300d008009,0x701202800103b,0xe480000091,0xa4c0000313,0x2115540083214,0x46800000d8],[0x100b00900e00700d,0x21010006008003,0xa7c0082d1e,542304],[0x100903b00e00d007,0x10038032006,0x1e9510001fe81,0x1d0b20007f945,0x20b5640080d12,0x212168008475a],[0x1009021014006007,0x5035038018003,0xe20007a044,0x3d4c000010f,0x21294c0084953,0x10680000355,3162],[0x100102300d007004,0x1000b002014013,219],[0x100901b01000e00d,0xa00500602d02c,0x212d540000e95,0x13600084c55,0x20296400000d8,532058],[0x200700d006004,0x21357c0082a5c],[0x1009012007004001,0xa01800800601e,0x1d1d200084ec1,0x3650007aa10,0x345c0000094,0xd600082b57],[0x100a02501200d008,0x3605002b00e001,0x1fd520007fb02,0x20a554006d410],[0x100103b027007004,0x4f00202302f009,0x209860006d441,1498],[0x101400d008007004,65547,0x211f580084d86,544728],[0x101703b04f007004,0x501000100200a,0x1b5504005c040,0x1d0d0c0084d82,0x1d2510006e484,0x1fe1280000ac7,0x2065380080e8c,0x133c00850cf,0x20984400000cf,0x21234800846d2,3156],[0x100900801000d007,16443,0x213d800082e9e],[0x100900302100700d,0x2600e00501f00f,0x1ea9100085141,0x20be640080d52,0xa68000041a,3611],[0x1005030010006009,0x4700300f01c,0x214d100085243,0x1eaf140085444,0x215738001f58b,0x215d3c00856ce,0x1ec340008584f],[0x1003030005010009,15,0x21690c0085943,0x16f218007acc4,0x2171240085b47,0x2179300085d4c,0x1ed2340085f8d],[0x101d010007005009,196618,0x218120007adc4,0x16bd2c0072b49,406096],[0x100800601400e001,0x9030003012018,0x2183180085bc3,0x7d33c001f5ce,0x7d74800861cf,0x21894c001f4d3,0xd680000bd5],[0x100901200e008001,24589,0x21730c001f543,0x2191640086414,128349],[0x102100e005006009,0x2f02c03601a010,0x215d04001f581,0x219710001f584,0x3540085252,128470]]
noncomputable def s25_hB9_10 : List (List Nat) := [[0x103000900600100e,0x1201403504d,0x215f08001f542,0x7d7300085544,0x21955c001f557],[0x103605200e006009,0x27030001021003,0x21590c0085842,0x10180000a45,0x2a200000686,0x12500000514,0x8540000bd5,5147],[0x102f00b01200800e,0x102a02204a00d,0x21800c00632c2,0x1b5c00000d2],[0x103000801200e006,0x50003001],[0x103702a035009006,0x2e00500e02f036,0x219d0c0086641,0x21a1180000406,0x3340056847,0x148001fb11,0x12500000514],[0x101402101801200e,176129,471361],[0x102e005010009006,0x402700e030007,0x21a90c0086943,0x1489380086b4e],[0x103604d02b00100e,0xd006014,0x21b80c0086d03,552710],[0x1037029005007009,0xa00e02d004021,0x21be14001f445,0x21c6140087085,0xc3c000080e,0x21c940001f450,0x1939400087350,0x305c0000b94,0x1d656c000041b],[0x103203003800e021,0x1000905202b01c,0x2199040056940,0x7eb140079342,0x21d34000867cf,1685],[0x103502a01802f009,65612,0x19621c0056ac0,0x7d7280079508,554383],[0x102e010009006007,0x1400f00501c030,0x21dd100087644,0x17213c008784f,272],[0x102e010007006009,33636357,367184],[0x100e00c03502a009,0x13054003,0x21e5240056bc0,0x21e960007574c,555867],[0x1029030009007006,0x2600501c02d037,0xc3c00000cd,0x1440000010f,0x2e500000291,1051],[0x102d030028006010,0x3700500e02f009,0x143c0087c46,0x21f544000028f,556625],[0x102f037010009007,0x501602a00a004,0x7d118007aec4,0x7ed240087f86,0x1d6530007584b,0xd38000050e,0x7d144000030f,0x2205440088051,0x21ed580088251,3096],[0x100804000100600e,0x1701801200d014,0x220f1c0000906,0x1ebd2c0000a08,0x1ec13000001cc,0x2211440000d91,0xa4c0000091,0x2219540088614,0x36000004d8,282],[0x1009012006008001,44,0x7d53c001f541,0x221d64001f550,559197],[0x1050036006009003,0x10007052021005,0x2179040088941,0x21491c001f542,0xd440088350,0x2c54001f554],[0x100500e052006003,0x802a028027,0x2161040088ac1,0x21530800853c2,0x7d530001f587,128337],[0x101204900600300e,0x8035001,560130],[0x100800b00600300e,0x4902a022012,0x2218180088643],[0x1014018005007009,0xc03f00a,0x223108007b3c1,0x223614007b442,0x2239240077747,0x222d440088f4e],[0x1018012014003001,8,0x223c140085bc1,460046],[0x600d012001008,0x7d5340085cc1,0x2245540089111],[0x100700e052006003,0x8035001027,0x217b0400892c1,0x216b0800859c2,0x7d61c0088dc6,0x7d544001f54c],[0x101204900600300e,0x8035001,0x2240180088c02],[0x100a00401200e001,0x36058008050006,0x224e080086cc1,0x2255540089450,0x135c0089656,856],[0x101b024001006009,0x2f02801200800d,0x7d53000897c7,0x17253000001cc,0x2265440089910,0xa4c0089a51,0x226d5400002d4,0x13600089c55,0x146800000d8,282],[0x105005200d006003,0x14010005,0x219f040086541,0x227610006bb84,0x1711180089f05,0x225d340076549,565073],[0x101801200a003001,0x8050002,0x228148008950d],[0x101801200700e004,0x4a013005001002,0x228950008a150],[0x1400504900a009,0x1aed040056c40,0x228214008a341,0x229518008a446,0x22611c00896c7,0x2299300075b48,0x22a13c008a7cc,0x22ab48008aa0f],[0x101000400700a009,11,0x1b5a100089543,0x1eed200068185,0x22b03c008a009,567890],[0x101400d008007004,0x1000b001018002,0x22a540008a910,0x22b554008ac51,0x1360008abd6],[0x100701000400e006,40961,0x22bb3c005cd42,0x22bd40007becf],[0x100505000d006003,16,0x219f04008b041,0x22c5100070584,0x22d014008b284,0x1ef124005ca46,0x22d534008b50d,0x22dd48008b651],[0x105000a00600e001,32781,0x224d080086dc1,0x22d134008b8c2,0x22e948008b951],[0x102c019005027007,0xc01403200a,0x22ed08006f141,0x173108008bc42,0x22f538008b585,0x22f94400760cf,0x230348008bf51],[0x104c012003002001,8,0x230a10008c1c1,0x1c1c38008c405,574546],[0x100501801400d007,10,0x1ef604005d040,0x1ef90c008c543,0x1d83200075e87,0x231d38008c64e,0x23274c008c8d0],[0x1400504900a009,0x1c15040056d40,0x1c1d08008ca41,0x232d18008b785,0x22eb1c008a546,0x1d8920008bd47,0x233730008cc4c,0x231d3c008c64f,577234],[0xa00b010,0x1745000056e40,0x23010c008b943,0x1c231c008c484,0x22dc20007c347,0x233938008c84c],[0x103600a01200d008,0xe02f001025038,0x50400089e02,0x233d5400000d1],[0x100a01200700e004,0x201000500102c,0x235c008d115,731],[0x2b01000f00a,0x233d080051340,0x1a4318008d042],[0x1014018005010009,0x300200c00f02a,653],[0x101300b018001010,176148],[0x101800f01000500a,20,381504],[0x100600d012008001,0x2f040009,0x223c0800860c1,578065],[0x100d006009008001,0x1203600e00a024,0x1de008005afc1,337937],[0x1003006007052009,0x1a010021005050,0x4144008d241,0x12500088351,0xe600001355],[0x101202c001007009,0x800300a00502b,0x2231440063281,0x2768008d154],[0x100d00800e006009,0x1202a00a036001,0x22110c0088642,0x496c00000d5],[0x100900a003002001,0x12010008,448526],[0x101d00100a012009,0x5202700400e003,0x227a0800868c1,0x135c0000d94],[0x101000101b006009,0x800d024005028,0x254008d355,1304],[0x101405800e003001,8,552641],[0x202b00a003001],[0x1009014007005004,0x2900601201800e,0x235550008d450,0x3f6c0000094],[0x1009018014007004,0xb005006029008,0x1050008d651,0x254008d755],[0x100200700300f006,0x12010011005009,0x148904008d841,0x21a91c0086947,529],[0x100b00e00600300d,139272,0x235418008d5c4]]
noncomputable def s25_hB9_11 : List (List Nat) := [[0x100802f006003009,44,0x236904008d941,128450],[0x100200e007003006,0x2b028032011005,0x218b04001f481,0x7d21c001f486,0x7d2300086147,580439],[0x101800100e012009,3,0x23715c001f4ce,580951],[0x800e006003009,0x237d08008de42,581709],[0x100800900d006003,0x5800e02a02f,580559],[0x103b01200d009008,24,0x238544007634a,582232],[0x300a00900e006,0x225a10008e383,0x22e530008954c,582734],[0x100600400700900e,0x37021005012052,0x239504001f541,0x225d44001f551,0x3700000512],[0x100900102400e006,0x2701b02d,0x239974001f4dd,128354],[0x102700500600e007,12328,0x21ce04001f481,0x21c120001f488,0x22ed500020114,131360],[0x102702b012009007,0xa03902c014001,0x239d04001f841,0x193a040086501,0x218d1c0086f47,0xf380087147,0x1ad73c000008e,0x114400000cf,0x22f1440089051,583769],[0x100600100e008009,13,0x22640c008e942],[0x100d001006008009,57400,0x22650c0089b42,128340],[0x1012036008006009,0xd01b00e02a00a,0x7d50400504c1,0x1080000841,0x2271080088842,0x240c0088743,0x10180089a43,0x14500000bd1,213],[0x100a00e01200d009,42,0x23a444008c082],[0x103600605200e009,0x2702f00302c050,0x222710001f542,0x222548001f588],[0x102703605200e006,0x800302a050030,0x217b0c00857c1,0x7d620008d2c6,0x7d530008d94a,0x7d5540088953],[0x1002050036052030,0x301801000100a,0x1755000056f40,0x215d040088a41,0x1d9110008da43,0x222b18008e5c5,0x236b1c00857c6,0x1d9328008e549,0x2179300085ecb,0x23ab38008ea4d,0x23af48008eb51,584788],[0x2900303600e009,0x23b70c008eb41,0x227d3c008cf4e,0x23bd6c008ee52],[0x100705005200e009,0x10038006004008,0x1a18008ec41,0x2f300000dc8,0x14480000351,0x4d600000492,0x23bd700000b19,585694],[0x102700200e003001,8,585810],[0x102200b00600300e,0x1202f02a,0x23c96c008f203],[0x101200600900300e,81939,0x23c124008d0c4,0x23d128008f34a],[0x101400600800400e,0x2703b019007,0x7d538001fd0c,0x7e474008f25c,587101],[0x105201200900400e,135175],[0x100305201200e009,0x21007026004001,0x23d9080000d82,0x22850c00009c3,0xa180000406,2696],[0x100104a00a01200e,3,569090],[0x100d00e052006003,0x2a028027005,0x172304008f7c1,0x21df0800876c2,128391],[0x4800e00600300d,588034],[0x100b00e00600300d,34,0x235c18008d804],[0x1005012006009003,0xa05100704d052,0x23eb04008f9c1,0x2a1c0087cc2,0xe440000510,2837],[0x101200600e009003,0xb00100a],[0x100d01204900600e,0x1b00100802a040,0x2379280088c02],[0xa00200900e,0x23f140008fb41,589147],[0x104900a03604000e,0x2b005010001002,0x23ed080057140,0x1da910008df43,0x23a514008e385,0x22302c008edc6,0x133c008f90c,0xc4000000cf,0x23fe48008fe50,0x2405500090054],[0x100d00b00600e009,3,0x22940c008fb42],[0x103500800e009006,0x2400d02a036012,0x22980800879c1,0xb180000c45,0x23913000005c6,0x148009030e,0x3600000517],[0x103a00102b03600e,0x1401303f02504d,0x238128008a402,0x233d48008ee4d],[0x100300600a00e009,0x4900800b007,0x229c0c008fc42],[0x100100a01200e009,0xb004007003036,0x229e080087ac1,0x1d480090350,0x135c0090456],[0x300a00e009,0x22aa0c008ff82,0x241150009054a,591451],[0x100900a00d00e008,0x1200b007006004,0x22a40c0090042,221],[0x100d04900e008009,0xa012027007004,0x23f5080087bc1,0x22a50c0090142,0x6300076b4b,0x23bd38000134d,0x241964001f911],[0x101200800e006003,0x703805001b005,0x2423040090741,0x1018006bd85,0x2f1c0000286,0x2425640000a87],[0x101200e006009003,0xa01b00d,0x2425440090a49],[0x101401802a012009,47,0x1b651c0057346,0x23cd2c008e48a,592724],[0x2a013014018,0x23d114008eec5,0x1c28200090cc6,0x243524007d648,0x24292c009054b,0x243d380090e4d],[0xa01800e00d,0x232208008abc2,0x242d200074247,0x23bf2c0090f48,0x244138007d74d,0x241940009114e,594513],[0x101200500600300e,0x802a007,367297],[0x105c00400d007008,0x2705000a012,0x244f04001f901,0x7e470001f782,0x244178002039d],[0x100d02c05c00e008,0x3905100501b012,0x2457040091501,0x23180c0088002,0x80e1c0000286,0x2385280000a87,0x3380000d8e,0x1f61540001355,594265],[0x100904900d004008,0xa038007012050,0x80e50000038f,594526],[0x104901200d008009,0x700300e004036,0x1080000841,0x270c0091642,0x1018008ac43,0x2a200000286,0x2f4400006cf],[0x102d002007006004,14,0x7d174007da5c],[0x100a00e012007004,0x2300200500102c,0x27600078554,3163],[0x100700202d00e006,67268625,0x8046c001f48f,0x245d74001f45d],[0x1028011019009006,0x1b00200502d001,0xa4c0000352,0x24540000214,0x23600091855,0x46800009da],[0x100701902d00e006,0x4027011009,0x7d174001f48f,595805],[0x1003004009002006,0x1b05100102b007,0x1e160c007da43,0x2465240020106,0x149d38008db4d,0x8600000458,596571],[0x100300200e011006,0x1202f02202b00b,0x24610c0091743,0x7d1140070a85,0x804400091b49,597083],[0x100600400700900e,0x1103f002,0x7d230001f485],[0x100603b00700e004,0x3002011019,0x2471700091a5b,597341],[0x1006004007012001,0x200f00800a03d,0x1e61400063c41,0xd600091e57],[0x101100600d008001,0xf00a024012,0x247d440063d41]]
noncomputable def s25_hB9_12 : List (List Nat) := [[0x100600d009008001,0xf00a024010012,597841],[0x102000700401200e,0x300f02b00a001,0x24855c0092054,0x86c000045b],[0x1004003002009006,0x1000101100f007,0x14b5080092242,0x2b340092348,533],[0x100f003002006009,0xa01200b00800e,0x2491080000042,0x2495200053542,0x24996c0000acd],[0x100d00e006009003,0x2b00100c00a012,0x249d0c001f4c3,0x24a60c0092883,0x23c1280092a49,0x23a140006b5ce,1112],[0x100e00b00600d003,0x2701100800a,601027],[0x100d01100e008009,0x104700a00b012,0x24c00003d3,214],[0x100a00400d007008,0x200f010001,0x2499500092c51],[0x1041020029021009,0x601801200f00e,0xc3c0000147,0x340000010f,0x345c0000291,1051],[0x105904102100e009,0x2f012004020007,601439],[0x101800f003026009,0xd02f02c007041,1050],[0x101100e019009006,0x3f02404002d028,0x7d238001f443],[0x102401101900e006,0x4002700503f,0x23731c0091743,0x8042c001f488,0x24b65c001f514],[0x104003f019024011,0xc013005001010,0x177d000057440,0x24bc080091742,0x1b6e10008e643,0x237718008dd85,0x24b91c0091807,0x239c24006dbc8,0x24be400092fcf,602258],[0x100605902000e009,7,602207],[0x101002b00700400e,0x203204100f,598082],[0x100a00c00700400e,0x1800102b00f002,0x133c0000405,0xb4400000cf],[0x102600300d006009,0x1002a00f02f,0x2487280093147],[0x101000e006007004,0x14002005009,0x14b5480092343],[0x102401000e009006,0x402700200f005,0x7d2200092543,0x14d5480093252,0xb600000d56],[0x100200900700e004,0xb01d005006012,0x235d500093393],[0x100400300a007009,0x5202100c00e,0x24cd48008d78e,603219],[0x100600e009007004,59,0x24d25c0092643],[0x100e00a012007004,0x10029035005009,0x1e15500091985,603669],[0x100801900700e004,0x201400500603b,0x24dd540093714],[0x101204100700e004,0x1005202d,0x24e1500091a85],[0x105200700400e00a,0x2000f035009021,0x1c35080070a41,0x24db3c009378e,0x24e14c0093952],[0x102a010007004009,0x1300a002,0x24ea300077c48],[0x105200f010004007,176166,0x24ea04005e340,0x24f10c0093b43,0x24d1400077447],[0x2b00300a002001],[0x102801901000e009,0xa00d01b00f001,0x247030001f482,0x85000002d4,0x2461540092e55,0x32680000b56],[0x101200200700e004,0x1d00501000603b,0x24dd500093993,725],[0x102d02801000900d,72,0x24e3540091d0c],[0x103f00f02b01000e,0xc003013032001,0x2440093143,657],[0x102a04800f01000d,2,0x1dd804005e440,0x1f811c0070bc7,0x24fb200093dc8,0x24ff40008f309,0x2505480094090,606802],[0x102302103500a00e,33599497,0x25133c00943ce,0x25044c0093f53],[0xb00703100e009,607580],[0x100400a01200e009,0xc020024005031,0x23ce180092a85,0x7d320008f486,0x7d638008e10a,0x251d50009470e,0x1fbc540094854,0x355c008d115,0x176c00002db],[0x100201902301a00e,0x1800c02d027008,0x2525540094514,282],[0x100600b00800d009,0x2c02f007,0x25007800203c8,608864],[0x1000703b00d009,0x803300094647,0x252d680094059,609370],[0x100302c01800e009,0x1300f007001004,0x414c001f482,0x25394c0094d53,0xd540000bd5,0xc640000517,4058],[0x101401000700e004,0x1300500602700d,0xb540000094,219],[0x100402c01800e009,0x29021005006003,0xc4c001f445,0x253d500001054,0xa540095054,0x135c0000516,0x20796c000041b],[0x100602000e007004,0x4a00202d,0x7d5640093b58,0x25457c0093d5c,128096],[0x100a020004007012,0x3604101800e001,0x23883c007de48,0x345c0093c54,605783],[0x100600d009008001,0x3600a012024,0x1de00800952c1,0x24b4440077248],[0x100603b00700e004,0x51002005019,597315],[0x103b008019007004,0x1000b018014,0x254618001f903,0x254f600094bd6],[0x101903b051007004,0x502a00100200a,0x255108005e640,0x1c3210008f543,0x101c008e2c6,0x25573c007764a,0x33c00004cf,0x2533480094ad2,4052],[0x100701000800d009,4,0x7d43800203c8,0x254d80009419e],[0x102600f00300d009,0x1002f007,0x250a640095647],[0x100801100a003001,0x12014002010],[0x101403b01000d009,0x700602f003018,0x803300080a4b,0x2079300000b0c,0x44c0000313,0x2561540095755,1240],[0x101802a013010009,0x200f00500c003,0x14480000290],[0x101801300b010009,0x200f00500a02a,0xc4000000cf,1298],[0x100600400700900d,0x2604801400e027,0x7d548001f551,0x4c780000097],[0x102700d012008009,0x101001400a00e,0x20212000002c6,0x364c000130f,0x34580000093],[0x100700202e00d006,16423,0x7d55c001f552,0x7e17c0061157,129121],[0x100d01c009007006,0x200f00502e02f,0x18513c0095944,0x1440005ec4f,0x10440000110,612949],[0x200700d006004,0x20a9700095b5b,0x21357c0095c5e],[0x100100d008007004,0x201000b014017,0x2579440095d50,0x3b580082255,2264],[0x100801903b007004,0x18014005006027,0xb500095f51,0x24dd540000414,0x23600000095],[0x100d003002007006,0x4c02805a052005,0x184504001f541,0x17b10400611c1,0x256708001f542,0x25651c001f587,0x7d5200057c48,0x50440000490,0x2583640096058,128347]]
noncomputable def s25_hB9_13 : List (List Nat) := [[0x102600200300600d,294926,0x258c080096202,0x2591200096348,0x25813c001f54d,0x7d5400020450,0x25955c0020454,616025],[0x100d007009006003,0x48054004,0x256b04001f841,0x259e0c001f583,0x2576140095b45,0x25a5380096849,0x25833c0096a4e,0x2595540091110,617306],[0x1007003002009006,0x103204c00d004,0x213510001f841,0x2571140082284,0x54180095e85,0x25b12800006c6,0x25b93c0096d4a,0x1a05580096655,538],[0x100b00300200600d,0x4c02200e050,0x2580180093804,0x25ad5c0020510],[0x101200802e006001,0x303400203601c,0x25bf14008c1c3,0x20112400970c6,0x7d53c001f54e,0x7d544001f850,0x7d54c001f552,0x4c50001f854,0x5054001f555,0x7d560001f557,0x25c9640097159,858],[0x100201c02a005009,0xa00c01300f02e,0x2139280095249,0x2f4c00002ce,619348],[0x1006004007012001,0x203600800a01e,0x230a080096fc1,0x25d4400080548,0x25d9580097556,0x20ad5c0000d17,856],[0x102401200d008001,0x3605000a006,0x23100800970c1,0x25e0440080648],[0x1007003002009006,0x1021012036004,0x25e108001f541,0x10180075c42,0x25e5200000286,0x25ed340097a48,533],[0x1003002036006009,0x100e00a012008,0x7d5040057b41,0x2271080097c42,0x15f51c00002c6,0x25f9200097d48,0x2f440097f4d,622683],[0x1012034006009003,0x1300100a00e00d,0x25c5040057bc1,0x1a1e0c0098143,0x15f91c0097545,0x260d240098249,0x4c40009844e,0x860001f711],[0x18003012009,0x2311080097241,0x261a0c0098543,0x15fd180097644,0x201d1c0080347,0x2621300098748,0x1c8c38009120d,624980],[0x100b03400600d003,0x1202700e00800a,426947],[0x100a00d004007008,0x12036018001,0x20252000973c1,0x2601500098a51,0x2625580098b55,625752],[0x1002006010007004,0x18013009,0x25e9100097944,482387],[0x100601000e007004,33632280,0x1a0d4c0097b44],[0x100d024010006009,0x1300f040007035,0x25f5100061c00,0x2638200097e44,0x2613280061d48,0x263b48001f58b,0x3480000612,0x22714c0098f53,0x4500000514,730],[0x101000d017008009,0x702f00403700b,0x260a180061d00,0x7d9200098386,0x12280061e08,0xa34009800c,0xc4c0000512,0x1a1d540099055,0x356000991d6],[0x1009014018007004,0xa048006029008,0x264d440099250,0xb5c00004d5,0x2651600000417,152],[0x103200400a007009,299022,0x2649480099149],[0x102303500d00a00e,0x54002003009,0x264f3c00994ce,628243],[0x100600900d007004,241680,0x2655640098044],[0x49017007009,0x261e180096886,0x7e9280099647,0x80330001fe8a,0x26614c009974f,0x2619600096758,130714],[0x104900e010009007,16443,0x8200c0099641,0x2051140099943,0x2622180096986,0x26693c009640c,0x266e5c0099913,0x7de600099c97,614744],[0xa04d010032007,0x2675080061e40,0x2055100094643,0x242f180096a85,0x2594280090fc6,0x267a40008114b,0x2589440099f51,630994],[0x100401000e00d009,0x700603b,0x2685100099741,0x26691c0081645,0x26894c001f90c,0x269160009a357,0x269968009a559],[0x4901000400700d,0x2661040061f40,0x2626140080c44,0x20341c0099906,0x269d4400989c8,632850],[0x3b00a00e009,0x26810c0058340,0x2596140090644,0x241b1c009a0c6,0x268d34009660a,631759],[0x100400a00700d00e,0x4d049009,0x25ae18001fe81,0x26a12400912c8,0x269938009670c,0x26a548009a44f,0x26a95c009a753],[0x100900a008007004,0x3500d01000b014,0x25b6180096c86,0x26a3580082255],[0x100a01000e007004,0xb018014008,0x25ba1800203c3,603989],[0x100600800700d004,0x201000b01800a,0x26ad44009a950,633944],[0x101000a004007009,241737,0x1dd5180068185,0x26a948009a24f],[0xa00800700d004,0x269f4c009a250,634197],[0x101a00700400d00a,0x903505404900e,0x2124001f540,0x26b13800003ce,0x26ad48009abcf,634195],[0x102a010007004009,0x201300500a,0x26ba300085148],[0x100a01000700400e,0x3200102b00f002,0x133c0095643,207],[0x100a00f00400700d,0x10049002,0x26ba040062040,0x20351c0098b43,0x2656400098cc8],[0x2b00300a002001],[0x2b00a003002001],[0x101000600700d004,8216],[0x100200a00400700d,0x3b02b00502a001,0x54380062340,0x494000000cf,4628],[0x100e014010007004,172041,0x142148009af43],[0x100301100b00d006,0x1400800e00a,329923],[0x101401100e00b00d,0x2b03e03a010,133204],[0x101100a00b006001,0x3002010008013,0x14340000ac6,1165],[0x1010006007009004,8212,0x1a5550009b045],[0x1031012014010006,0xe02802f004009,0x26c51800624c0,0x82320009b246,0x26cd5400001cc,635989],[0x101101400700c004,16],[0x100c007004009006,0x10014002001011,0x1421080058542,0x2b34009af48,533],[0x100f00c00700400e,0x1402b03f041006,0x7d218001f4c4,0x7d230001f48a,0x11600000497,536],[0x100f00a00c006001,0x14003002010008,0x1138000048d,851],[0x100e014010007004,33591302,0x26db2c009b545,578900],[0x100600300401000e,0xa03f018014,636757],[0x1007003002006009,0x800102100400a,0x26c1200069542,636237],[0x100e00d00a006003,32779,0x26d924008d5c3],[0x100905000a006003,0x1a00102100702f,0x26e1080020881,0x161d1c009b942,0x26c920009b148,909],[0x100e00d00a006003,0x4c00800b,637635],[0x2007012009006],[0x102e00e007009006,0x38002012001030,0x189940009bbcb,0x1044005ef50,657],[0x1007003002006009,0x800a005,0x26ef08005ef41],[0x1012008006009001,0x4c04e03c03002e,0x7e144001f58f,0x34c001f593,0x4f540020115,858],[0x103002102e00100e,0xf04e02a02b03c,0x1330000008b,0xc3400000cc,0xa3800002ce],[0x100a003002006009,0x800100e,0x26f1340069b42]]
noncomputable def s25_hB9_14 : List (List Nat) := [[0x100202e007006009,0x2f010014012005,388944],[0x104e03000600100e,0xd058050,133271],[0x103002e02a005009,0x1300f04e03c002,0xa34000030d,0x2f4c00002ce],[0x100900e00a006003,0x800b001,0x26f5200073742,638536],[0x1002024010006009,0x14037007,432980],[0x100901000b00e006,0x28012008031017,0x26f918009bd46,0x26f430001f4c8,0x26fd54000034e,0x3540073755],[0x100f00b01000e009,0x3503f03203a02a,0x189d00001f480,0x27010c001f483,0x270420001f488,0x7d248009970f,0x1628480058952,0x40580050f52,0x824640000c57,628315],[0x2200f00900e00b,0x162808001f482,0x82560001f489,133155],[0x101200e00b009006,0xa003002001008,0x143d080058b42,0x2b34009c048,0xd5800003ce,629083],[0x101000b00e006009,0xf02c00304000d,0x270910009c144,0x270f28001f4c8,0x271348007760f,0x23ed4c009c5d2,0x47500088653,0x31640001214,628571],[0x100703100b010009,40989,0x80124001f589,0x271a4c0099b0e,420948],[0xc00e009,0x229244008fbd0,0x266d58009c455],[0x102100c00300e009,0x5401a05200a,0x27154800886ce,629843],[0x100a003026023009,0x1a02d02902100e,0x2719480066c8e,5403],[0x102200300e006009,0x4901b00d031007,0x818340020908,0x178c00002e3],[0x103200f00b02b00e,0x1101903f03a025,0x7d310001f482,0x7d2180020205,0x7d228001f488,0x7d230001f48b,0x20dd480090c4d,0x7d850001f613,0x658009c756,0x860009c857,0x26356c0001359,630107],[0x100f00a00b006001,0x12003002010008,0x24093400720cc,641362],[0x102003800e021009,0x4105202b01f00c,0x272210009ca41,0x2296380090f0b,0x2679480098e52,0x10680083959,1690],[0x101e03d03402f009,65578,0x272e1c0090d43,0x20e158009c7ca],[0x101e00b02a00e009,192522,0x27321c0090543,0x273638009c9ca,0x264848009ced0,630875],[0x102200d037006009,0x12007031035003,0xa340090a86,0x13480000910,0x44c0000313,0xb6c0000514,1499],[0x100800600900e003,0x1200b00100a,0x2705200088642,0x26856c009c248],[0x100d00a006003009,0x800100e,0x270d380066c83,128785],[0x103b01b01800e009,0x1300a00200c048,0x80c001f600,0x28240000186,0x273d4000001cc,0x144c009d051,0x27445c00000d5,643416],[0xc00a00e009,0x268e4c009cf52,633435],[0x200300a00e009,0x27433c009d14e,632339],[0x100900a003002001,0x1202b008,467470],[0x102b00a00e003001,32770,0x274948009040d],[0x3b01300e00a009,0x2735040059040,0x273918009d285,0x264c3c00904c7],[0xa00300200e009],[0x100203b00a00e009,0x2b00502a001003,0x48500059140],[0x104900a006009003,0x4d03700100e008,0x275108009d342,0x7d834006be0d,592334],[0x102a014018005009,0x300200f04e030,0xa34000030d,0x2f4400002ce]]
noncomputable def s25_h9 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s25_hB9_0
  | 1 => s25_hB9_1
  | 2 => s25_hB9_2
  | 3 => s25_hB9_3
  | 4 => s25_hB9_4
  | 5 => s25_hB9_5
  | 6 => s25_hB9_6
  | 7 => s25_hB9_7
  | 8 => s25_hB9_8
  | 9 => s25_hB9_9
  | 10 => s25_hB9_10
  | 11 => s25_hB9_11
  | 12 => s25_hB9_12
  | 13 => s25_hB9_13
  | 14 => s25_hB9_14
  | _ => []).getD (i % 64) []
noncomputable def s25_chk9 (j : Nat) : Bool := stOKF false s25_T s25_t 8 1267 s25_st8 (s25_st9 j) (s25_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_0 : sp s25_chk9 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_1 : sp s25_chk9 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_2 : sp s25_chk9 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_3 : sp s25_chk9 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_4 : sp s25_chk9 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_5 : sp s25_chk9 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_6 : sp s25_chk9 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_7 : sp s25_chk9 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_8 : sp s25_chk9 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_9 : sp s25_chk9 16 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_10 : sp s25_chk9 16 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_11 : sp s25_chk9 16 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_12 : sp s25_chk9 16 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_13 : sp s25_chk9 16 208 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_14 : sp s25_chk9 16 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_15 : sp s25_chk9 16 240 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_16 : sp s25_chk9 16 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_17 : sp s25_chk9 16 272 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_18 : sp s25_chk9 16 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_19 : sp s25_chk9 16 304 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_20 : sp s25_chk9 16 320 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_21 : sp s25_chk9 16 336 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_22 : sp s25_chk9 16 352 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_23 : sp s25_chk9 16 368 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_24 : sp s25_chk9 16 384 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_25 : sp s25_chk9 16 400 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_26 : sp s25_chk9 16 416 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_27 : sp s25_chk9 16 432 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_28 : sp s25_chk9 16 448 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_29 : sp s25_chk9 16 464 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_30 : sp s25_chk9 16 480 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_31 : sp s25_chk9 16 496 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_32 : sp s25_chk9 16 512 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_33 : sp s25_chk9 16 528 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_34 : sp s25_chk9 16 544 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_35 : sp s25_chk9 16 560 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_36 : sp s25_chk9 16 576 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_37 : sp s25_chk9 16 592 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_38 : sp s25_chk9 16 608 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_39 : sp s25_chk9 16 624 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_40 : sp s25_chk9 16 640 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_41 : sp s25_chk9 16 656 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_42 : sp s25_chk9 16 672 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_43 : sp s25_chk9 16 688 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_44 : sp s25_chk9 16 704 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_45 : sp s25_chk9 16 720 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_46 : sp s25_chk9 16 736 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_47 : sp s25_chk9 16 752 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_48 : sp s25_chk9 16 768 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_49 : sp s25_chk9 16 784 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_50 : sp s25_chk9 16 800 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_51 : sp s25_chk9 16 816 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_52 : sp s25_chk9 16 832 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_53 : sp s25_chk9 16 848 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_54 : sp s25_chk9 16 864 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_55 : sp s25_chk9 16 880 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_56 : sp s25_chk9 16 896 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_57 : sp s25_chk9 16 912 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9_58 : sp s25_chk9 1 928 := span_ok (by decide +kernel)
private theorem s25_C9 : sp s25_chk9 929 0 := (range_split s25_C9_0 (range_split s25_C9_1 (range_split s25_C9_2 (range_split s25_C9_3 (range_split s25_C9_4 (range_split s25_C9_5 (range_split s25_C9_6 (range_split s25_C9_7 (range_split s25_C9_8 (range_split s25_C9_9 (range_split s25_C9_10 (range_split s25_C9_11 (range_split s25_C9_12 (range_split s25_C9_13 (range_split s25_C9_14 (range_split s25_C9_15 (range_split s25_C9_16 (range_split s25_C9_17 (range_split s25_C9_18 (range_split s25_C9_19 (range_split s25_C9_20 (range_split s25_C9_21 (range_split s25_C9_22 (range_split s25_C9_23 (range_split s25_C9_24 (range_split s25_C9_25 (range_split s25_C9_26 (range_split s25_C9_27 (range_split s25_C9_28 (range_split s25_C9_29 (range_split s25_C9_30 (range_split s25_C9_31 (range_split s25_C9_32 (range_split s25_C9_33 (range_split s25_C9_34 (range_split s25_C9_35 (range_split s25_C9_36 (range_split s25_C9_37 (range_split s25_C9_38 (range_split s25_C9_39 (range_split s25_C9_40 (range_split s25_C9_41 (range_split s25_C9_42 (range_split s25_C9_43 (range_split s25_C9_44 (range_split s25_C9_45 (range_split s25_C9_46 (range_split s25_C9_47 (range_split s25_C9_48 (range_split s25_C9_49 (range_split s25_C9_50 (range_split s25_C9_51 (range_split s25_C9_52 (range_split s25_C9_53 (range_split s25_C9_54 (range_split s25_C9_55 (range_split s25_C9_56 (range_split s25_C9_57 s25_C9_58))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem s25_I9 : LevelNF false s25_T 9 929 s25_st9 := levelStepF s25_B s25_W s25_I8 s25_C9
noncomputable def s25_stB10_0 : List (Nat × Nat) := [(0x300200100700a,0x16005004),(0x400300200100a,90117),(0x26003002001007,0x16005004),(0x4026003002001,90117),(0x3013002001007,0x16005004),(0x3002001008007,0x16005004),(0x7a003002001007,0x16005004),(0x300200107c007,0x16005004),(0xc003002001007,0x16005004),(0x30bb002001007,0x16005004),(0x4003002001007,0x1600500e),(0x30bd002001007,0x16005004),(0x4003002001007,0x160be005),(0x301f002001007,0x16005004),(0x4003002001007,0x160c0005),(0x3013002001008,0x16005004),(0x7a003013002001,0x16005004),(0x301300200107c,0x16005004),(0xc003013002001,0x16005004),(0x3013040002001,0x16005004),(0x4003040002001,90117),(0x11003013002001,0x16005004),(0x4011003002001,90117),(0x30bb013002001,0x16005004),(0x4003013002001,0x1600500e),(0x30bd013002001,0x16005004),(0x4003013002001,0x160be005),(0x301f013002001,0x16005004),(0x4003013002001,0x160c0005),(0x3060002001008,0x16005004),(0x4003060002001,90117),(0x40030020012c8,90117),(0x4003002001008,0x16005144),(0x413e003002001,90117),(0x40030020012c9,90117),(0x4003002001008,0x161fd005),(0x4145003002001,90117),(0x4003002001219,90117),(0x41c4003002001,90117),(0x7a003002001008,0x16005004),(0x407a002001008,90117),(0x300200107c008,0x16005004),(0x4003002001008,0x16005010),(0x30020010cb008,0x16005004),(0x4003002001008,0x16061005),(0x4003002001008,0x96016005),(0xc003002001008,0x16005004),(0x300206e001008,0x16005004),(0x4003002001008,0x1600500d),(0x3002078001008,0x16005004),(0x4003002001008,0x1609e005),(0x4003002001008,0xcc016005),(0x4003002001008,0x1600500e),(0x4003002001008,0x160be005),(0x64003002001008,0x16005004),(0x4003002001008,0x160c0005),(0x4003002001008,0xca016005),(0x4003002001008,0x4f016005),(0x7a00300200107c,0x16005004),(0x407a003002001,0x16061005),(0x400300200107c,0x16061005),(0x407a003002001,0x96016005),(0x400300200107c,0x1600500d),(0x4003002001014,0x1600500d)]
noncomputable def s25_stB10_1 : List (Nat × Nat) := [(0x4003002001014,90117),(0x400300200107c,0xcc016005),(0x407a003002001,0x1609e005),(0x407a003002001,0xcc016005),(0x5004003002001,323788),(0x7a0030bd002001,0x16005004),(0x7a00301f002001,0x16005004),(0x4003245002001,90117),(0x246004003002001,90117),(0x4003175002001,0x16061005),(0x4003175002001,90117),(0x5004003002001,90814),(0x400302a002001,0xcc016005),(0x500402a002001,835606),(0x400302a002001,90117),(0x500402a002001,22),(0x5004003002001,90815),(0x400301f002001,0x1600500d),(0x40030bd002001,0x1600500d),(0x40030bb002001,0x16061005),(0x407a003002001,0x4f016005),(0x308700200107c,0x16005004),(0x400309d002001,90117),(0x8800300200107c,0x16005004),(0x408800200107c,90117),(0x4088003002001,90117),(0x5004003002001,61),(0x41c6003002001,90117),(0x40030020012ca,90117),(0x400300200107c,0x170016005),(0x41c7003002001,90117),(0x400300200107c,0x16005010),(0x1000300200107c,90117),(0x30020010d307c,0x16005004),(0x400300200107c,0x96016005),(0x300200900107c,0x16005004),(0xc00300200107c,0x16005004),(0x400300200107c,0x1609e005),(0x400300200107c,0x1600500e),(0x400300200107c,0x160be005),(0x301f00200107c,0x16005004),(0x400300200107c,0x291016005),(0x6400300200107c,90117),(0x400300200107c,0xca016005),(0x400300200107c,0x4f016005),(0xc003002001020,0x16005004),(0x4003002001020,90117),(0x400c003002001,0x96016005),(0x400c003002001,0x1609e005),(0xc0030bd002001,0x16005004),(0xc00301f002001,0x16005004),(0x400324c002001,90117),(0x4003126002001,0x1609e005),(0x4003126002001,90117),(0x5004003002001,90816),(0x4003127002001,0x96016005),(0x4003127002001,90117),(0x400301f002001,0x16005010),(0x40030bd002001,0x16005010),(0x40030bb002001,0x1609e005),(0x400c003002001,0x4f016005),(0x4265003002001,90117),(0x40032c1002001,90117),(0x5004003002001,90818)]
noncomputable def s25_stB10_2 : List (Nat × Nat) := [(0x40030bb002001,0x4f016005),(0x40030020010b6,0x1600500e),(0x40030020010b6,90117),(0x40030bd002001,0x1600500e),(0x400301f002001,0x1600500e),(0x400301f002001,323589),(0x4003135002001,0x4f016005),(0x4003135002001,90117),(0x5004003002001,90819),(0xe004003002001,0x4f016005),(0x530030bd002001,0x16005004),(0x4053003002001,90117),(0xdb0030bd002001,0x16005004),(0x40db003002001,90117),(0x2c4004003002001,90117),(0x40030bd002001,0x160be005),(0x40030bd002001,0xca016005),(0x40030020010dd,0x160be005),(0x40030020010dd,90117),(0x40030020010df,0xca016005),(0x40030020010df,90117),(0x400301f002001,0x160be005),(0x40032c6002001,90117),(0x5900301f002001,0x16005004),(0x4059003002001,90117),(0x400301f002001,0x160051d5),(0x193004003002001,90117),(0x6400301f002001,0x16005004),(0x400301f002001,0x160c0005),(0x40030020011ef,90117),(0x40032c7002001,90117)]
noncomputable def s25_st10 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s25_stB10_0
  | 1 => s25_stB10_1
  | 2 => s25_stB10_2
  | _ => []).getD (i % 64) (0,0))
noncomputable def s25_hB10_0 : List (List Nat) := [[0x100f007006005001,69645,0x138e10004e2c4,0x139714004e485,0x139d18004e706,0x13a524004e849,0x13ad2c004ea4a,0x13b564004ec4c],[0x100300f005001010,10,0x13bf10004ee83,0x13c518004f045,0x13cd24004f248,0x13d534004f44c,0x13dd48004f652],[0x3005007001006,0x13a508004e842,0x13ae14004eac4,0x13b418004f845,0x13e918004f946,0x13f124004fb47,0x13f938004fd4c,0x14044c004ff51,0x1409540050214,0x1413580050415,0x141a5c0050556,0x1424600050757,0x142a600050a18,0x1433680050bd9,331163],[0x10018003002,0x143d000050e40,0x1445080051041,0x144d100051284,0x1455140051485,0x145f1c00516c6,0x1465240051909,0x146d280051b0a,0x1475500051c94],[0x2b00502a001,0x13ed0c004f143,0x13c7100050f43,0x143f10004fbc4,0x13ee14004f185,0x13c8180050f85,0x144018004fc06,0x147d280051ec9,0x147e300051f0b,0x14793c0051fce,0x147a440052010,0x1485480052052,0x14834c0052252,0x148b4c00521d3,0x1486500052094,0x1484540052294,0x148c540052215,0x1491580052356,0x14995c0052557,0x14a2600052758,0x14a1640052799,0x149b6800525da,0x14926c005239b],[0x100801100f006001,0xd012003002010,0x14410c0051140,0x1469180051245,0x14ab280052948,0x14b4300052b8b,0x14b9500052d53,339801],[0x102a010001007006,83898370,0x13ce14004f4c4,0x1400180051385,0x147b1c0051c06,0x14c144005224e,0x14c9540053213,0x14d15800533d6,0x14d95c0053597,0x14e4600053818,0x14ec600053a18,0x14f3640053b98,0x14fa6c0053dda],[0x1014013003006001,0xd008018012,0x1459100051740,0x1461180051445,0x1501200053fc8,0x150c240054149,0x151430005438b,0x1515480051f4d,0x1519600052f15,345945],[0x102b010007005006,16789506,0x13d614004f2c4,0x13f8180051985,0x1489240051606,0x152554005484c,0x14d3580054ad6,0x15315c0054b97,0x153c600054e18,0x153f640053bd8,0x15466c00550da],[0x100101101300f006,0x5002014003010,0x1435140055242,0x1437180051c45,0x148d1c0051cc6,0x14f92c0055348,0x154f3400551cc,0x14fb440055150,0x1555500055454,0x15575400554d5,349787],[0x100201000d007006,0x5003001018,0x14020c0050102,0x1561100055744,0x1476140050544,0x14911c0051e06,0x1565280053208,0x14d1280055a4a,0x15673c005318e,0x14d33c0055acf,0x1574540055b55,0x15725c0055bd7,0x1579640055d99,0x157b680055e1a,349851],[0x101000100f00c007,0x300201100a014,0x1581080055f42,0x1431100056142,0x14951c0050c86,0x1541280056248,0x534005508c,0x14f53c005634d,0x15514c0053d91,0x1552540056453,0x1595680056495],[0x1002010012007006,0x500300100a018,0x1407100050202,0x159d140056645,0x14991c0050745,0x15a340005364b,0x15314000569d0,0x15aa580056a55,0x15795c0056bd7,0x15b06c00565d8,351899],[0x101000a00100f00b,0x11005003002,0x15b5080056c42,0x15bd080056e42,0x13b7100050243,0x142d10004f6c4,0x13da14004ed85,0x140c180050c05,0x15c1200052747,0x14c9240057148,0x153d28005464a,0x14f42c0052f8b,0x152830005478c,0x15c834005710d,0x15253800547ce,0x14f13c0052fcf,0x1540400054710,0x15534c0053311,0x15cf4c0057253,0x15cc500055494,0x156d580057394,0x15a95c0055d16,0x15d5640057459,0x15706c0056b1a,351323],[0x100301400d007006,0x1200501800100a,0x140e0c004f742,0x14291400503c4,0x14a11c004f806,0x14f0400053b4b,0x1579500057654,0x15dc6c0057555,352027],[0x102b02f021001009,0x1000300200f02a,0x15dd10004f141,0x15e7100057844,0x15ee140057a45,0x15f8180057c46,0x15fd4c0057e4f,0x1605500058053,0x160d540058254,0x1615640058456,0x161d6c005865a],[0x102f03002e00902a,33771536,0x1623240051ec0,0x16292c00589c9,0x1631340058b4c,0x163b3c0058d4e,0x16444c0058f90,0x164a5c00591d6,0x1654600059418,365915],[0x100302a03700100e,0x1401302b,0x15dd0c004f1c1,0x165d0c0059643,0x16680c0059843,0x166a140057c85,0x1674180059b46,0x1675380051f47,0x167d480059e52,0x168554005a054,0x168d58005a255,0x169560005a457,0x169d6c005a659],[0x103002e02102b00e,0x3002032010,0x162a14005a843,0x16a934005a946,0x16b33c005ab4e,0x16bb58005ad90,0x16c460005af97,373083],[0x102b02a02102f009,16,0x16c9040052040,0x16cf1c0059e44,0x16d13c0057fca,0x16db3c005b54f,0x16e240005b750,0x16ec44005b951,0x16f148005bb52,0x16f94c005bd53,0x170150005bf53,0x170954005c154,0x171158005c356,0x171960005c557,0x172168005c759,379227],[0xa00300f010,0x1729000052140,0x1631080058d41,0x16b10c0059f43,0x163d100058184,0x16a91c005ab46,0x16392000580c8,0x16b524005a209,0x173148005cb52],[0x100302e02a00e009,48,0x16f134005bb4d,0x170640005bfcf,0x173758005c311,0x173e5c005ced6,0x174860005d097,0x174d6c005d318],[0x101802b02a003002,16,0x160a100052240,0x168c24005a085,0x17533c005840a,0x175c44005d590,0x176150005d794],[0x100f02a01000e009,0x1300202b030003,0x15dd080052340,0x16d13400577c8,0x170f3c005c34e,0x1440000060f,0x175f44005d750,0x176950005d954,0x176b54005d9d5,0x176d6c0000bd8],[0x101801002a02e01c,0x3000202b,0x1611080052440,0x168d0c0059102,0x177510005dc44,0x1656140058785,0x16c818005a786,0x161324005a3c8,0x1773280059089,0x16a02c005ddca,0x162030005b18b,0x171134005960c,0x17793c005c4ce,0x17813c005df4f,0x172640005e14f,0x176240005d390,0x175044005ca11,0x178950005d911,0x179454005e355,0x17925c005e3d7,0x179664005e2d8,0x179d64005e699,0x179c68005e61a,0x176e6c005e7da,387163],[0x101002103702f009,0xf02b00a00c02a,0x15e9080052540,0x17ab08005e9c2,0x16dd340059bc8,0x17b134005eb4d,0x238005c54e,0x33c000050f,0x1840005c590,0x17b54c005d953,0x17b654005d995,0x17b968005e256,385691],[0x103c02a03002e009,0x2b00a018002010,0x16910c0052640,0x169218005ef45,0x17c32c00586c9,0x4e30005870c,0x338005c8ce,0x17c940005f150,0x172444005f350,0x179d5c005f4d7,0x17d46c005eed8,386971],[0x100b02a01000e009,0x300200f02b00a,0x15f1080052740,0x17dc08005f602,0x15f420005a686,0x17d920005f548,0x16e534005a6c9,0x17e134005f74d,0x172f3c005c64e,0x171c44005cb90,0x17e74c005d9d3,0x17e650005d994,0x179458005e356,0x17e9640000bd8,0x17916c005e41b],[0x102a01401c030037,0x4d02b00a00303c,0x1615080052840,0x169618005fb45,0x17f02c005a5c8,0x171d34005860c,0x17f140005cc4d,0x1720440000610,0x17f550005cd11,0x17e954005e754,0x17a06c005fe1b],[0x300f021001010,0x17fd14005fe44,0x180124005b248,0x18092c006014a,0x181140006034f,0x18194c0060553,0x1821500060754,0x1829640060954,396121],[0x100200a01802b010,3,0x1831040052940,0x1835040051141,0x183d0c0060e42,0x1846100061043,0x184d140061244,0x18582400614c8,0x185f30006164a,0x18653c006188d,0x186d480061a50,0x18754c0061c52,400980],[0x101800f010003001,0x1400a013,0x15dd180061fc1],[0xd010001003,0x188214005fe41,0x18852c0057847,0x188d40006224f,0x18955c0062450,403033],[0x10018003002,0x15e5000052a40,0x18a2100062742,0x18a9140062985,0x18b31c0062bc6,0x18bc280062d49,0x18c438006300a,405844],[0x100f00c018001010,12308,0x15e9180063241],[0x100f012001010009,12290,0x18820c005ff41,0x18d12c0063348,0x18d938006354e,0x18e140006374f,0x18e5580060950,408151],[0x10018003002,0x15ed000052b40,0x18f1080063b41,0x18fa140063d44,0x19031c0063f45,0x190c280064149,0x191438006434a,410964],[0x100300f00b001010,10,0x191d040064701,0x1927100064883,0x1929200057c46,0x1931300064b49,0x1939340064d4c,0x1941480064f4d,414034],[50397186,0x15f5000052c40,0x194e100065284,0x1955240065509],[0x9003002001010,0x18f6140060e41,0x195d40006564e,415831],[0x202a010003001,0x18cd100060041,0x19692c0065948,0x1971340065bcc,0x1979380065d4d,0x1981440065f50,0x1989500066152],[0x1012034036003001,0x805004c002010,0x183d080062c40,0x18f9140062b44,0x198d200065446,0x19952c0066449,0x196538006664c,0xd680066759],[0x101800d009001003,65583,0x180504004f241,0x18fe140061041,0x1958180064a46,0x19a540006684f,420441],[0x100800a006009001,0x1204c003002010,0x1846080063c40,0x18ee140062e84,0x18ed240061148,0x4f540062e4c,858],[0x100a018012001009,0x300200f02a029,0x180904004f341,0x18850c0061241,0x192d180062f83,0x19b1380066b4d,0x19b9400066d4e,0x1609400066f50,0x19c55c0067052,0x19cd5c0067257,0x19d5680067457,0x19d96c000041b],[0x100800d010001009,0x200f01202a00a,0x18b70c0061341,0x19e14400677ce,0x160d440067951,0x3600067a58,0x19d9680067b5a],[0x1021003006010002,4139,0x19ad2c0064185,0x19f55c0067c50],[0x105a04c04b034003,0xf014005010001,0x19fd040067e41,0x1a01040067fc1,0x1853080060342,0x190b140063545,0x194b180064c46,0x18511c00603c7,0x15f9200052d48,0x19b12c0065bc9,0x19334000677cc,0x18d7440065250,0x196d4c0064251,0x19b3540067754,426331],[0x100d010021006003,0x1802b038001,0x18d914004f441,0x1935180064385,0x1a092800653c6,0x196d380066d4b,0x1a11640068350,427353],[0x100500105104c009,0xf00c01400a010,0x1a20040068641,0x1811080068881,0x188d100061602,0x1939180062a04,0x14b9200068947,0x2380065c49,0x33c0064ccf,0x1a2d440068a51,0x1a35440068c51,0x1a0d4c0067c52,0x1a3d500068e54,0x1a45580069055,0x1a4d680069259,431195],[0x101801000a021012,0x200f02b029001,0x18910c004f541,0x18dd100062ac3,0x1825140069545,0x195d200064f46,0x19a5240065d48,0x19dd38005824b,0x1a3d3c0068e4f,0x1a5d500069652,0x1a655c0069856,0x35c0069a57,432987],[0x101200a00d008010,0x302102b001,0x18a40c0061641,0x160d300065e48,0x1a413c0066cce,0x1a75600069c56,0x1a7d680069e59,432986],[0x1001003006010002,13,0x1916140061941,0x19c12c0058447,0x1a4540006a04f,0x1a855c0069650,434777],[0x1009003010006002,0x1200100a,0x1a8d400061a41],[0x1001034054003009,0xf01300a01000c,0x182904004f641,0x1a910c0061b41,0x1a9a0c006a583,0x18c2100062544,0x1913140063945,0x14bd1c0065046,0x1a9d240066148,0x193338006674a,0x1aa538006a84e,0x1a61400069250,0x2480069c51,0x1aa960006a153,0x1ab16c006ab58,437595],[0x100a00d012006003,0x2904c014010001,0x182d04004f741,0x1945180061c41,0x1ab9400058547],[0x1012001010006003,32778,0x16191c0061d41,0x1abd44006934f,438362],[0x100100a00d008010,12306,0x18c70c0061e41,0x1989200058747,0x19d930006754a,0x1a513c006814e,0x1ac5440069e50,0x1a6d44006b251,0x1ab558006ac56,439128],[0x101002a027001003,20,0x1ad104004f4c1,0x192e14006b5c1,0x1add18006b685,0x196520006b846,0x1ae940006b94e,0x1aed440069111,0x1af560006bc58,0x1afd6c006be59],[0x103100900700402a,0x2f00203d018010,0x1b042c006c0c8,0x1b0940006c18e,0x1b0d50006c293,0x1b1854006c515,0x1b175c006c4d7,442714],[0x102a014001018012,12298,0x1b1d08006c6c1,0x1b2524006c882,0x1b2d34006ca4d,0x1b3540006cc50,0x1a1044005a050,0x1b3d50006ce54,0x1b4568006d055,0x1b4d6c006d25b],[0x102401701002a009,0x200a040035031,0x1b5320006c985,0x1b5c38006d60c,0x1b6348006d751,0x1b6c50006d993,0x1b7360006db55,449946],[0x100d00e006018003,16953364,0x1b7d68006dec6],[0x1802b00d006003,0x1b8114004fcc1,0x1b8a18006e185,0x1b912c006e3c6,0x196b38006e58c,0x19bc44006cd10,0x1b9d64006e659,0x1ba56c006e85a]]
noncomputable def s25_hB10_1 : List (List Nat) := [[0xa018010001003,0x1bad04006ea41,0x1bb1100058dc1,0x162118006ed45,0x1a091c0058946,0x1bbe28006ee49,0x1ae72c006f04a,0x1b383400656cc,0x19c038006d44d,0x1bc540006c04e,0x1bcd48006f251,0x1bd550006f453,456276],[0x100a01200d00e008,0x301b018001010,0x1bdd04004f3c1,0x1be1040000ac1,0x1be908006f942,0x1bf408006fb42,0x1bf5140064d84,0x1bf918006e246,0x1bfd24006bb48,0x1bbd30006e54c,0x1b2b34005a24c,0x1c01540065d10,0x1c09540070155,0x1c11580070355,0x1c156000004d8,0x14680070659,460634],[0x100a041031007004,0x2b02a018002010,0x195d040058a40,0x1ae90c0065d41,0x1c22140066b84,0x1b2e180070985,0x1c0028006f0c8,0x1c2d440070a8e,0x1c35500070c92,0x1c3d500070e54,0x1c48540071115,0x1c50540071315,0x1c575c0071496,0x35c00716d7,0x1c616c0071818],[0x103a031025017010,0x300a02b02a002,0x162d000053040,0x1aed0c0065e41,0x1b92180066d84,0x1b9320006ee86,0x19b724006eec8,0x197c2c006bc0a,0x1c69440071a0e,0x1c73480071b51,0x1c764c0071912,0x1c6c500071e93,0x1c7d540071c14,0x1c84540072055,0x1c8a580072155,0x1c7b600071dd8,0x1c72680071959,464986],[10,0x1641000053140,0x1c65040069e41,0x1c2b080070642,0x1b5918006d1c6,0x1b071c00675c7,0x1c9428007240a,0x1c992c007254b,0x1ca134007274d,0x1ca95000729cf],[0x1007009003010002,67158058,0x1bd3240072b47],[0x102a003009002010,11,0x1cb41c0053240,0x1c2d2c006f3c9,0x1cba5c0072d50,470875],[65539,0x1645000053340,0x1c71100069f84,0x1b6124006d309,469644],[0x1001802a003002,0x19da100053440,0x1cc320006d385,0x1c202400731c8,0x1a70280070c89,0x1cca48007190a,0x1cd2500073413,472468],[0x102a00400700a009,24,0x1b390c0063441,0x1b8b1c0065f84,0x1c17200073687,0x1ba42c0071d49,0x1ce15c007378e,473431],[0x300a00f010,0x1649000053540,0x1b0908006c341,0x1b650c006cf43,0x1ce9180065884,0x1c79200069dc8,0x1cb948006e009],[0x2a00300a002,0x1cef240053640,0x1cf7400073cc9,474644],[0x2b02101000a,0x1cf9040053740,0x1c010c0071a42,0x1b9a180071043,0x1d003800671c9,0x1ce3600074052],[0x1002b00a,0x1d05040053840,0x1c45080070242,0x19cf1c006e785,0x1d092c0066109,473553],[0x300a00f010,0x164d000053940,0x1c6d080074341,0x1c490c0070143,0x1b70180068484,0x19cb20006da47,0x1af424006c448,0x1d1748007444f,468820],[40976,0x1651000053a40,0x1c0d080074641,0x1a160c0071342,0x19d3180074745,0x1af81c006c546,0x1d27300074849,469070],[0x2a00a003,0x1d2c240053b40],[0x102b00b01000e003,24,0x1935040053c40,0x1d31040074b41,0x1a7214006f244,0x1c12180072245,0x19301c0071506,0x198724006bec8,0x1d3540006d10b,0x1ca8480074ed0,0x1d28640074619,0x1d416c0074f5b],[0x100c038014018003,0x2b021010,0x1d45040053d40,0x1c5e18006f144,479953],[0x100f029014018009,0x202d03d02a00a,0x1d4f1c0053e40,0x1bd82c006ea0b,0x1c9768005d74b,0x1cd16c000041b],[0x101703b007010004,0x302a01800200a,0x1989040059540,0x19c210006bf43,0x1d5218006c144,0x1bdb200075586,0x1c652c005d848,0x1c6130007570c,0x1cbd40007270e,0x1d04500073592,0x1d5d540074514,0x1d65540075855,0x1d43580074fd6,0x1d6f600075ad8],[0x100301400101800e,19,0x1d770c0075cc3,0x16cd200075ec6,0x1d7d28006b449,0x1d8738007604c,0x1d8948006f751,0x1d91540076352,0x1d9560006fe55],[0x100200a01802a010,3,0x1503000053f40,0x1a26100076643,0x1d9f14006f8c4,0x145f18006ebc6,0x1da11c0060d46,0x1ad52000663c8,0x1da9240076a09,0x1daf30006c64a,0x1db53c0076c8d,0x1dbd480076e50,0x1dc54c0077052,488020],[0x14018001003,0x1dcd180075cc1,0x1dd1300059647,0x1dd93800775cd,0x1be5440068b11,0x1de1600077755],[0x14013018001003,0x1de8140075dc1,0x1de9200059746,0x1df12c0077b4a,0x1be9380068c0e,490833],[0x10018003002,0x1661000054140,0x18b1080066441,0x1dfa14006c744,0x1e03180077f45,0x1e092400781c7,0x1bed280068d0a,0x1e1248007840e,492884],[40984,0x1665000054240,0x1bf1040068d41,0x1e1e1000786c2,0x1e251400788c5,0x1e2c20006c8c6,0x1e312c0078b49,495052],[50397186,0x1669000054340,0x1ad9100066584,0x1e3d240078f09,495889],[0x101300b018001010,40980,0x1e490400791c1,0x1e4f100079402,367430],[0x100d00801800100e,0x13003012014,0x1dcd080075ec1,0x1add200077a02,0x1e55300079449,0x1bf54000796cd,0x1bf9440079811,497749],[0x10018003002,0x1671000054440,0x1b7a100079942,0x1e6d140079a85,0x1e771c0079cc6,0x199c280079e49,0x1e7d50006b90a],[0x101400d018001003,42,0x1e7c1800768c1,0x1a3c44007a0cf,500058],[0x2a018001003,0x1de9080075f41,0x1b25240079445,0x1e8f30007a24b,0x1a4038007a44d,0x1e9544006ff4e,0x1e9d50007a653],[0x100300a00600e001,0x800d058010050,0x1da6080079d40,0x1e220c0077e83,0x1da5200079c86,0x1df92c0079c4a,0x1ea160007884b,501913],[0x101b00d008012001,0x1300300a01002a,0x1d8104004f5c1,0x1dd1080076ac1,0x1dfd080077b42,0x192a100078a02,0x1ea934007a9cd,0x1eb0440067d10,0x168944007ad11,0x1eb954007ad54,0x1ec158007af55,0x1b4d68000051a],[0x1001050052036003,0x14013005010,0x1ec904007b141,0x1ecd04007b2c1,0x1d9b0800761c2,0x1e030c00775c3,0x1e3b140064e85,0x1e6b1800796c6,0x1d991c0076147,0x1675200054548,0x1b292c007a24a,0x1dd53c007a9cc,0x1e5940007804f,0x193c440079a50,0x1e8b480078e51,0x1b2b54007a954,0x1ed364007b458,505179],[0x101800100e006003,0x1401002b027,0x193e14004f2c1,0x1e70180078f85,0x1b2d2c007b649,0x1e8b34007aa4c,0x1ee164007b758,506203],[0x100100a01201800e,0x1300302b014,0x1e09080076741,0x1ae9200078682,0x16812c007a449,0x1ee950007a94d,0x1ef16c007bb54,460635],[0x101400d018006003,4112,0x1e80180076dc1,0x1ef53c005a347,0x1ef9540069511,507738],[0x1001018012006003,0x1400a010,0x16911c00771c1,0x1a5044007c050,508251],[0x100103604900300e,0x1300f01000a00b,0x1dbf04004f6c1,0x1f0d08007c242,0x1ddd0c007c442,0x1942140078403,0x1f15200054647,0x1e9528007c648,0x1ea130006d04b,0x193c34007ad4c,0x1ed138007c74d,0x1f21500000514,0x1ef958007c954,0x1f2d6c007ca59,511067],[0x100a008012006003,0x1405001b001010,0x1d9504004f7c1,0x19461000770c1,0x1f3544005a547,511574],[0x14013018,0x1e36080078482,0x151d1800790c3,0x199d1c005a646,0x1f3d20006be47,0x1ea228007d048,0x1ed32c007b04a,0x1a4c38007b84b,0x1f2944007044e,0x1f4550007ce51],[0x100801800e006003,0x101200a010014,0x1f49440076ec1],[0x101201400d018008,0x1300300101000a,0x1e150800772c1,0x169d1c0078c02,0x1e9d24006bf48,0x1b4d30006d14a,0x1ee534007b54d,0x1c19400069210,0x1f5144007d351,0x1f2d500070751,0x1f5554007cc54,0x1f4558007d655],[0x1002b003006002,0x1a5614004fe41,0x1f6214007d745,0x1f6c18007d946,0x1f6d30007084b,0x1ead40007a34d,0x1f715c0067911,0x1f796c007dd58,515931],[0x1018010002003001,10,0x183104006ea41,0x1f8110005ab41,0x16a118007e145,0x1c2524007b648,0x1e812c007e24a,0x1eb13400668cc,0x19e838007e34d,0x1f9140006d54e,0x1f9948007e551,0x1fa150007e753,518484],[0x104003f024019010,0x300a02b02a002,0x16a5000054840,0x1f8908007db42,0x19a610007aa43,0x1e931c007a485,0x1eac2800669c9,0x1f8c30007dc0c,0x1c3448007ead2,0x1fb24c007eb93,0x1fb954007ed55,0x1fbd54007ef15,0x1faf60007f096,0x1faa68007ecd8,461914],[0x101000702b00400e,0x3f032041021018,0x1f8e14007e342,0x1fc64c007f150,0x250007f254,0xa54007f415,0x35c007f3d7],[0x100f007003010002,0xc02b004027021,0x1f910c007f441],[0x102b00301000e002,11,0x1fd5040054940,0x1a6214007e543,0x1eb82c0071445,0x1fde5c007f650,522331],[65539,0x16b9000054a40,0x1b75100067b84,0x1fa924007bd09],[0x102b02100700400a,24,0x1fe5040069541,0x1ee90c0069742,0x1f7214007eb43,0x1e9c2800795c7,0x1fed48007fa8e,523351],[0x300a00f010,0x16bd000054b40,0x1eed0c007fd41,0x19f610007ec43,0x1fc51c007f246,0x1b71200067ac8,0x1ff93c007a209,522066],[0x2b00300a002,0x1ffd100054c40],[0x2a01000a009,0x1eb90c0054d40,0x1a67240080047,0x1f78300071549,0x200948008020e,523480],[0x300a00f010,0x16c1000054e40,0x1b5d08006db41,0x1fcd0c007af43,0x200d180066a84,0x1c59200069ac8,0x20113c007b809,525778],[0x101000b02f009003,98346,0x1929040054f40,0x1ec218007a543,0x201c1c0065007,0x1ee3200080807,0x1fc12c007e6ca,0x2023400070c0c,0x20256c0080619,526939],[0x100c02f018009003,172048,0x202d1c0055040,0x1c5d30007e7ca,527569],[0x100f02101401800e,0x202b02d04100a,0x2035040055140,0x1fa214007de85,0x2954005d745,0x35c00004d7,0x1cd36c000041b],[0x101903b007010004,0x302b01800200a,0x1f7d08005b140,0x176108007e942,0x1a5a10007b943,0x203a180070a44,0x1c31180080f86,0x1b592c007a7c7,0x1fe140008110c,0x1fee4c0073612,0x200c50007fe93,0x2045540080514,0x204d540081255,0x202b5800809d6,0x20576000814d8],[0x1802a010003,0x205b1c0055340,0x1d4d280080d49,530260],[0x101300f01000300c,24,0x1765000055440,0x2067180081841],[0x1800a003,0x1769000055540]]
noncomputable def s25_hB10_2 : List (List Nat) := [[0xa01a018014010,0x176d000055640,0x1c97100081741,0x206e180081a86,0x205f1c0073446,0x206c30007254b,0x1cd3300081c0c],[0x101800d003006002,16,0x2071040055741,0x2079140081dc1,0x2084180081f85,0x17711c0055947,0x20853c007544b,0x203940007d410,0x208954006b211,0x2091640082357,0x20696c008255a],[0x1018010002003001,10,0x2099040055841,0x1e290800827c1,0x20a1100072b02,0x1569180082945,0x1c8d1c005dd46,0x1d55240072447,0x1ef72c008104a,0x1f5434006a0cc,0x1acc380080f4d,0x20a940007564e,0x20b1480082b51,0x20b94c0082d52,0x20bd500081b54],[0x100f007003002010,0xc018004014,0x20c104005e240,0x20c51c0082a44,536266],[0xb00f003002010,0x178d000055b40,0x20ad100083241,0x1d4014006ac85,0x20b3280083407,0x20282c007cc0b,0x20d65c0083490,0x20dd6c0083719],[40976,0x1791000055c40,0x1cbd080083841,0x20290c007cc43,0x1ca510006a184,0x20b6140082385,0x20e9180083946,0x1fe11c007d1c7,0x1d4120006adc8,0x208c28007bf09,0x20dd3c0083b4c,0x20d5480083c4f,0x20f94c0083d52],[0x400701000a,0x20fd04005e540,0x20510c007d543,0x21011c0082486,0x2098300075a49,0x21094000841ce,0x20fb580084352,541784],[0x300a00f010,0x1799000055d40,0x1f590c0084541,0x1a8a100081543,0x1acf200084646,0x1f00240075b48,0x20db48008474f],[50372610,0x179d000055e40,0x2127240084844],[0x101801000400700d,50339850,0x1c9c04005e840,0x1cd60c0082f43,0x20be1800726c4,0x1c9a200073546,0x1cd8240082fc9,0x20c030007264b,0x20dd4000735cc,0x20f1400083810,0x211d440084351,0x20de4c00837d3,0x210f540083c93,0x210e5800847d5,0x21105c0084796,0x2129600084817,0x212d600084a98],[0x1014007004010009,0xc00300200f018,0x21311c005e9c0,0x17ad240084dc9,663],[0x100200a01802a010,3,0x17ab000056240,0x213b1c007f446,0x17b11c0084fc7,0x1fd2240075148,0x20c130007518a,0x21454c008504d,536724],[0x100f00700c010004,0x3002021014018,0x21490c0084c41,0x17ad0c0085343,663],[0x100200a01802b010,3,0x1cad040056340,0x2155080085442,0x202d0c005ec42,0x202e140072b84,0x215934008314c,0x20c6500085753],[0x14010018003,0x17b5000056440,0x1d4c280080d05],[0x100700900a003002,16400,0x2161140085041,0x21672c0085647],[0xc01000a003,0x17b9000056540,0x2169180085141,0x216f300085747],[0x900a003006002,0x2171040056641,0x2179400085d41],[0x101000200300a001,24,0x217d040056741,0x17bd180086041,0x1abf30007d2cb,0x1ac038007d30d,0x2185440085850,0x216d4c0086192],[0x800e00600a003,0x218b0400566c1,0x217b440056847],[0x1801000a001003,0x218d0400567c1,0x15a51800864c1,0x1f032c005f046,0x1f0434006a3cc,0x216940006a40e,0x2196480086551,547155],[0x1000300a009002,0x2199040056a40,0x21a01c0086145,550411],[0xa010003,0x17d1000056b40,0x1f0824006b084],[0x100200f00b010009,40963,0x17d8000057040,0x21a11c007c544,0x21ac240086a09,0x1aa328005f749,0x20192c0074b4a,0x21b1400086b4f,0x21b7580083a13,0x21be5c0086ed6,0x20e16c0087059],[0x100200a01802a010,3,0x17dc000057140,0x1a9e10007c643,0x1f4214007cf85,0x21c81c007f546,0x17e11c0087307,0x1d3120006a9c8,0x201d24007c809,0x20c9300072c4a,0x2199340083b0c,0x21d24000873cf,0x1e44440074811,0x21d9480087592,0x20cd500086753],[0xe01000b003,0x21ad040057240,0x1aaa140087744,0x21b41c0074e05,0x1f242c00878ca,0x210c4c0087990,0x21f0640087a97,539483],[0x10018003002,0x17e5000057340,0x1cb6100087c43,0x202414007c985,0x1fda240087dc8,0x1d3c28006ac0a,0x20d1500087f0e],[0x100b00a00300e009,0x200f01301000c,0x1941040057440,0x19420c0087581,0x1f29100087543,0x19441c007ca86,0x1f2b2000875c7,0x21d82400650c9,0x21fd38007cb0b,0x2201380087f8e,0x21fa3c0087a8f,0x21fb400087ad0,0x21fc480087b12,0x20d84c0083593,0x21e9600083d93,0x20d56c0087e58,0x20f56c00835db],[0x1000b02200a003,0x17e9000057540,0x21c1040065141,0x2205140087641,0x19481c007ce86,0x21dc1c0087107,0x22082c007cec8],[0x101801400a003001,16,0x17ed180088301,0x1abc38007cdcb,557393],[0x1400a010003,0x17f5000057640]]
noncomputable def s25_h10 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s25_hB10_0
  | 1 => s25_hB10_1
  | 2 => s25_hB10_2
  | _ => []).getD (i % 64) []
noncomputable def s25_chk10 (j : Nat) : Bool := stOKF false s25_T s25_t 9 929 s25_st9 (s25_st10 j) (s25_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_0 : sp s25_chk10 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_1 : sp s25_chk10 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_2 : sp s25_chk10 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_3 : sp s25_chk10 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_4 : sp s25_chk10 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_5 : sp s25_chk10 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_6 : sp s25_chk10 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_7 : sp s25_chk10 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_8 : sp s25_chk10 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C10_9 : sp s25_chk10 15 144 := span_ok (by decide +kernel)
private theorem s25_C10 : sp s25_chk10 159 0 := (range_split s25_C10_0 (range_split s25_C10_1 (range_split s25_C10_2 (range_split s25_C10_3 (range_split s25_C10_4 (range_split s25_C10_5 (range_split s25_C10_6 (range_split s25_C10_7 (range_split s25_C10_8 s25_C10_9)))))))))
theorem s25_I10 : LevelNF false s25_T 10 159 s25_st10 := levelStepF s25_B s25_W s25_I9 s25_C10
noncomputable def s25_stB11_0 : List (Nat × Nat) := [(0x4003002001007,90117),(0x4003013002001,90117),(0x4003002001008,90117),(0x407a003002001,90117),(0x400300200107c,90117),(0x400c003002001,90117),(0x40030bb002001,90117),(0xe004003002001,90117),(0x40030bd002001,90117),(0x5004003002001,90302),(0x400301f002001,90117),(0x5004003002001,90304)]
noncomputable def s25_st11 (i : Nat) : List Nat := getW swAt (s25_stB11_0.getD i (0,0))
noncomputable def s25_hB11_0 : List (List Nat) := [[0,0x138d08004e242,0x139508004e442,0x138f0c004e2c3,0x13970c004e4c3,0x138e10004e284,0x139610004e484,0x139014004e305,0x139814004e505,0x139d1c004e646,0x13a520004e847,0x139e24004eac8,0x13a628004e889,0x13a72c004eb0a,0x139f30004ea4b,0x13a834004e8cc,0x13a038004ea8d,0x13ad3c004e90e,0x13b540004ec4f,0x13bd44004ee50,0x13be48004f091,0x13b74c004f052,0x13ae50004eed3,322708],[0,0x13c508004e640,0x13cd0c004f242,0x13c610004f4c3,0x13ce14004f284,0x13cf1c004f505,0x13c720004f447,0x13d024004f2c8,0x13c828004f489,0x13d52c004f30a,0x13dd2c004f64b,0x13d730004f84b,0x13df30004f6cc,0x13d634004f8cc,0x13de34004f68d,0x13d838004f88d,0x13e038004f70e,0x13e53c004f90e,0x13ed40004fa4f,0x13f544004fc50,0x13f648004fe91,0x13ef4c004fe52,0x13e650004fcd3,326292],[16,0x13fd04004e341,0x14050c0050041,0x140f0c0050243,0x1415100050444,0x141d140050684,0x139d180050905,0x14251c004f146,0x142d200050a47,0x1435240050c48,0x143d280050e49,0x144530005104b,0x144d34005124c,0x145538005144d,0x145d40005164f,0x1465480051852,0x146d500051a53],[8195,0x13c900004e840,0x1429040050941,0x143a100051c43,0x147a140051d44,0x1483180051f45,0x148b1c00521c7,0x144b20004f847,0x1491240052409,0x149528005160a,0x149d34005270c,0x14a73c005284e,0x14ae400052a4f,0x14b5400052c90,0x14c0440052f11,0x14c8440053111,0x14cf480053291,0x14d65000534d3,341588],[24,0x14dd04004e3c1,0x14050800538c1,0x14e9080053942,0x14f4080053b42,0x14f6100050784,0x14fd140053e45,0x13a5180054105,0x142d1c004f346,0x1505200051c47,0x1479240054248,0x151128005434a,0x15192c005454b,0x151d34005204c,0x148d38005140e,0x152540005484f,0x152d440054a51,0x15354c0054c52,347732],[12290,0x13d100004ea40,0x153d080051041,0x13e1080055042,0x1452100054643,0x151e140052484,0x1507180055145,0x14332000542c6,0x1549240054509,0x148028005100a,0x155138005534d,0x14ab3c00555cf,0x155e400055690,0x1568440055850,0x14cb440055b11,0x15734c0055bd2,0x1579500055d94],[0x18003010,0x13e500004eb40,0x157d040050141,0x1577140053544,0x157f1800501c6,0x14d7280055d49,0x158534005604d,0x15873800560ce,352852],[12290,0x13e900004ec40,0x149c040051641,0x158d0c0054842,0x14a90c0056443,0x14da100051b84,0x157c140054e85,0x145b1c00548c6,0x158f200052687,0x14ab2000564c8,0x157a240054f09,0x14dc280051c0a,0x159938005654d,0x159b40005680e,0x1597440056790,0x15a6480056892,0x15a44c0056a52,0x15ab4c0056a13,0x15ad500056294],[98320,0x13ed00004ed40,0x15b1040050441,0x149d080056d41,0x149e100055c43,0x14fb180055c85,0x15bd180056e46,0x14d1200055347,0x14d2280055389,0x15c130005604c,0x15c238005608e,0x15c540005654f,0x1596500057253],[33595395,0x13f100004ee40,0x1525080051741,0x15cd100051783,0x14b5100057444,0x1537180054985,0x1538200051ac7,0x15db2400575c9,0x146c280055849,0x15dd38005714c,0x15e340005778f,0x15cb440056a50,0x15aa500057914],[16,0x13f500004ef40,0x15e5040050741,0x14a1080057a41,0x156d0c0054a43,0x14d0100051884,0x1554140054c85,0x15e8180050806,0x15331c0057b06,0x1463200055447,0x152c240053348,0x14a4280055c09,0x15ed3000560cc,0x1582340057ccc,0x15f2340057c0d,0x15a03c005664f,0x15f5480057750,0x15e04c0057e52,0x159d500056714],[0xa018003,0x13f900004f040,0x15fd100051941,0x152e140053244,0x1600240054bc6,0x1468280053309,0x15a934005804d,0x1604500057e4e,355092]]
noncomputable def s25_h11 (i : Nat) : List Nat := s25_hB11_0.getD i []
noncomputable def s25_chk11 (j : Nat) : Bool := stOKF false s25_T s25_t 10 159 s25_st10 (s25_st11 j) (s25_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C11 : sp s25_chk11 12 0 := span_ok (by decide +kernel)
theorem s25_I11 : LevelNF false s25_T 11 12 s25_st11 := levelStepF s25_B s25_W s25_I10 s25_C11
noncomputable def s25_stB12_0 : List (Nat × Nat) := [(0x5004003002001,22)]
noncomputable def s25_st12 (i : Nat) : List Nat := getW swAt (s25_stB12_0.getD i (0,0))
noncomputable def s25_hB12_0 : List (List Nat) := [[0,0x138d00004e240,0x139504004e441,0x139f08004e642,0x13960c004e483,0x13a010004e684,0x139d14004e6c5,0x139718004e4c6,0x139e1c004e707,0x139820004e508,0x13a524004e849,0x13ad28004ea4a,0x13b62c004ec4b,0x13b530004ec8c,0x13af34004eacd,0x13a638004e88e]]
noncomputable def s25_h12 (i : Nat) : List Nat := s25_hB12_0.getD i []
noncomputable def s25_chk12 (j : Nat) : Bool := stOKF false s25_T s25_t 11 12 s25_st11 (s25_st12 j) (s25_h12 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C12 : sp s25_chk12 1 0 := span_ok (by decide +kernel)
theorem s25_I12 : LevelNF false s25_T 12 1 s25_st12 := levelStepF s25_B s25_W s25_I11 s25_C12
theorem s25_L : LowN false s25_R s25_T 13 := lowSearchF s25_B s25_I12 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 12 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (18368189366389999744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 13 := s25_L
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 12 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=13) mtopL k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=12) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 16]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79789__k13_aux

theorem PEqualNP.Outside.V_meta_79789__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366389999744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366389999744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79789__k13_aux.upper, PEqualNP.Outside.V_meta_79789__k13_aux.lower⟩
