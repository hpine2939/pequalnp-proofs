import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96720__k13_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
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

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 128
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

def mk128 (hi lo : Nat) : Nat := hi * 2^64 + lo
def dup64 (x : Nat) : Nat := mk128 x x
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := mk128 0xffffffffffffffff 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => dup64 0xaaaaaaaaaaaaaaaa
  | 1 => dup64 0xcccccccccccccccc
  | 2 => dup64 0xf0f0f0f0f0f0f0f0
  | 3 => dup64 0xff00ff00ff00ff00
  | 4 => dup64 0xffff0000ffff0000
  | 5 => dup64 0xffffffff00000000
  | _ => mk128 0xffffffffffffffff 0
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
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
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
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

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
  Nat.beq m 0 || Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x => Nat.beq x m || Nat.beq x dm)
    else P.any (Nat.beq m)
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
  unfold av at h
  simp only [Bool.or_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [Bool.cond_false] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true he]
      exact hP x hx
    · rw [Bool.cond_true] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · rw [←Nat.eq_of_beq_eq_true he]
        exact hP x hx
      · have e := hP x hx
        rw [Nat.eq_of_beq_eq_true he, rf_xor dom] at e
        have e' := avail_inv rfl e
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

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

def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 128 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
theorem testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0 = !(w.testBit p) := by
  have hsh : ∀ k, (Nat.shiftLeft 1 p).testBit k = decide (k = p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k = (decide (p ≤ k) && (1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h, decide_true, Bool.true_and]
      cases hk : k - p with
      | zero => simp [show k = p by omega]
      | succ m =>
        have hne : k ≠ p := by omega
        simp only [hne, decide_false]
        have : (1 : Nat) < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k ≠ p := by omega
      simp [h, hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p) = 0 by rw [h0]; rfl
    apply Nat.eq_of_testBit_eq; intro k
    rw [tb_land, hsh, Nat.zero_testBit]
    by_cases hk : k = p
    · subst hk; simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p) ≠ 0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    intro h0
    have := congrArg (fun x => x.testBit p) h0
    simp [tb_land, hsh, hw] at this

def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
def sepMask (u : Bool) (T : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (pm : Nat) : Nat :=
  let m0 := sepStep u pm (Nat.xor full T) z
  let m1 := bif ka then sepStep u pm m0 a else m0
  let m2 := bif kb then sepStep u pm m1 b else m1
  sepFold u pm m2 rest
def sepAuto (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : Bool :=
  posRows.any fun pm => !(Nat.beq (sepMask u T rest a b z ka kb pm.2) 0)
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 128) := by
  by_cases h : n < 128
  · have : ∀ r : Fin 128, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 128 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 128)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n = true) : acc.testBit n = true ∧ same ub (p, n) w = true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true] at h
      exact ⟨h, by simp [same, hw]⟩
    · rw [hw, Bool.not_true, Bool.cond_false, tb_land, Bool.and_eq_true] at h
      exact ⟨h.1, by simp [same, h.2]⟩
  · simp only [Bool.cond_true, tb_land, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true, tb_xor, full_testBit, decide_eq_true hn, Bool.true_xor, Bool.not_eq_true'] at h
      simp [same, hw, h.2]
    · rw [hw, Bool.not_true, Bool.cond_false] at h
      simp [same, hw, h.2]
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 128) : sepStep ub pm acc w < 2 ^ 128 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 128) :
    sepFold ub pm acc l < 2 ^ 128 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 128
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 128) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n = true) :
    acc.testBit n = true ∧ l.all (same ub (p, n)) = true := by
  induction l generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨ha, hw⟩ := sepStep_bit hn h1
      exact ⟨ha, by simp [hw, h2]⟩
    · rw [hz, Bool.cond_true, Nat.zero_testBit] at h
      exact Bool.noConfusion h
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
    (hpos : posRows.all (posOK T) = true)
    (h : sepAuto u T posRows rest a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm⟩, hp, hne⟩ := List.any_eq_true.mp h
  have hp' := List.all_eq_true.mp hpos (p, pm) hp
  simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp'
  obtain ⟨⟨hp1, hp2⟩, hpm⟩ := hp'
  have hpm_eq : pm = Nat.shiftLeft 1 p := Nat.eq_of_beq_eq_true hpm
  subst hpm_eq
  have hnz : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) ≠ 0 := by
    intro hz; rw [hz, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  have hex : ∃ n, (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n = true := by
    by_contra hnone
    apply hnz
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.zero_testBit]
    cases hb : (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n
    · rfl
    · exact False.elim (hnone ⟨n, hb⟩)
  obtain ⟨n, hn_bit⟩ := hex
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 128 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 128 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 128 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 128 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 128 := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hn_bit; exact Bool.noConfusion hn_bit
  unfold sepMask at hn_bit
  obtain ⟨hm2, hrest⟩ := sepFold_bit hn64 rest _ hn_bit
  have ⟨hm1, hb_ok⟩ : (bif ka then sepStep u (Nat.shiftLeft 1 p) (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!kb || same u (p, n) b) = true := by
    cases kb
    · exact ⟨hm2, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm2; exact ⟨h1, by simp [h2]⟩
  have ⟨hm0, ha_ok⟩ : (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!ka || same u (p, n) a) = true := by
    cases ka
    · exact ⟨hm1, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm1; exact ⟨h1, by simp [h2]⟩
  obtain ⟨hxt, hz_ok⟩ := sepStep_bit hn64 hm0
  rw [tb_xor, full_testBit, decide_eq_true hn64, Bool.true_xor, Bool.not_eq_true'] at hxt
  have hsepOK : sepOK T (p, n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn64, hp2, hxt]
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
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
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
  | 0 => dup64 0x2222222222222222
  | 1 => dup64 0x0c0c0c0c0c0c0c0c
  | 2 => dup64 0x00f000f000f000f0
  | 3 => dup64 0x0000ff000000ff00
  | 4 => dup64 0x00000000ffff0000
  | _ => mk128 0 0xffffffff00000000
def loM : Nat → Nat
  | 0 => dup64 0x4444444444444444
  | 1 => dup64 0x3030303030303030
  | 2 => dup64 0x0f000f000f000f00
  | 3 => dup64 0x00ff000000ff0000
  | 4 => dup64 0x0000ffff00000000
  | _ => mk128 0x00000000ffffffff 0
def keM : Nat → Nat
  | 0 => dup64 0x9999999999999999
  | 1 => dup64 0xc3c3c3c3c3c3c3c3
  | 2 => dup64 0xf00ff00ff00ff00f
  | 3 => dup64 0xff0000ffff0000ff
  | 4 => dup64 0xffff00000000ffff
  | _ => mk128 0xffffffff00000000 0x00000000ffffffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 32
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 6) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 6) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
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
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 6) = true) :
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
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 6) && Nat.beq (permN l T) T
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
  posRows : List (Nat × Nat)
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

inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev TL {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev TN {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs, _ => vs
  | .n a b, k => bif Nat.beq (k % 2) 0 then a.go (k / 2) else b.go (k / 2)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  (t.go (i / 8)).getD (i % 8) d

def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 5000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    !u && Nat.blt j t.nKws && Nat.beq kd.length (k+1) && kwList kd (t.kwAt j)
  else
    let code := i - 5000
    let pi := code % t.nPerms
    let nj := code / t.nPerms
    Nat.blt pi t.nPerms && Nat.blt nj nextN &&
      let pl := t.permAt pi
      let kd := kidN rest a b z ka kb
      beqL (bif pl.isEmpty then kd else sortN (kd.map (permN pl))) (nextAt nj)

def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let v := x % 4096
    bif Nat.beq v 0 then acc else swAt (v - 1) :: unpackW swAt n (x / 4096) acc
def getW (swAt : Nat → Nat) (p : Nat × Nat) : List Nat :=
  unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x % 4096
    bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x / 4096)
def takeSh : List Nat → List Nat × List Nat
  | [] => ([], [])
  | w :: ws =>
    let h := unpackSh1 5 w
    bif w.testBit 60 then
      let r := takeSh ws
      (h ++ r.1, r.2)
    else (h, ws)
def unpackSp : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | w :: ws =>
    let v0 := w % 1073741824
    let v1 := (w / 1073741824) % 1073741824
    let h0 := v0 / 2048
    let h1 := v1 / 2048
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 % 64, (v1 / 64) % 32, h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 % 64, (v0 / 64) % 32, h0 - 1) :: r1
def splitIdx (idx : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | (p, cid, h) :: xs =>
    bif Nat.beq p idx then
      let r := splitIdx idx xs
      ((cid, h) :: r.1, r.2)
    else ([], (p, cid, h) :: xs)
def allPairsIdx (f : Nat × Nat × List Nat → List (Nat × Nat) → Bool) :
    Nat → List (Nat × Nat × List Nat) → List (Nat × Nat × Nat) → Bool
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

def keepsIdx : List (Bool × Bool × Nat) := [(true,true,0),(true,false,1),(false,true,2),(false,false,3)]
def kidOK (u : Bool) (T : Nat) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (rest : List Nat) (hints : List (Nat × Nat)) (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  shCuts.any (cutEval u k rest a b z kk.1 kk.2.1) ||
  sepAuto u T t.posRows rest a b z kk.1 kk.2.1

def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u T k rlen nextN nextAt t shCuts p.2.2 hints p.1 p.2.1 z oBase)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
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
    have hki : ∃ ki, (ja, jb, ki) ∈ keepsIdx := by
      cases ja <;> cases jb
      · exact ⟨3, by simp [keepsIdx]⟩
      · exact ⟨2, by simp [keepsIdx]⟩
      · exact ⟨1, by simp [keepsIdx]⟩
      · exact ⟨0, by simp [keepsIdx]⟩
    obtain ⟨ki, hkim⟩ := hki
    have hk := List.all_eq_true.mp hf (ja, jb, ki) hkim
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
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
      have : k < p.2.2.length + (bl ja + bl jb) := hk
      omega
    · obtain ⟨ch,_,hch⟩ := List.any_eq_true.mp hk
      have hi := (Bool.and_eq_true _ _ |>.mp hch).2
      let i := ch.2
      change hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i = true at hi
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ s := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 5000
        · rw [h2,Bool.cond_false] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
          rw [←kid_fin]
          cases hpl : (t.permAt ((i - 5000) % t.nPerms)).isEmpty
          · rw [hpl, Bool.cond_false] at he
            apply perm_sound (t.permAt ((i - 5000) % t.nPerms)) (ht.p _ hpi)
            have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 5000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 5000) / t.nPerms)).map W).toFinset := by
              rw [←beqL_ok he]
              ext v
              simp only [List.mem_toFinset,List.mem_map,mem_sortN]
            rw [this]
            exact hn _ hnj
          · rw [hpl, Bool.cond_true] at he
            rw [beqL_ok he]
            exact hn _ hnj
        · rw [h2,Bool.cond_true] at hi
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
                · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                · rfl
            unfold kidN kidW
            cases ja <;> cases jb <;> simp [kept,il]
          subst hu
          exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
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

noncomputable def swT : BTree Nat := TN (TN (TN (TN (TN (TN (
  TL [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff00ff00ff00ff00,dup64 0xffff8888ffff8888,dup64 0xfff00000fff0000,dup64 0xaaa0aaa0aaa0aaa0,dup64 0xffff0000ffff0000]) (
  TL [dup64 0xff00ff00f000f000,dup64 0xffaaffaa00000000,mk128 0xffaaffaaffaaffaa 0,dup64 0xffffaaaa00000000,dup64 0xfaaafaaaf000f000,dup64 0xaaaaaaaa00000000,dup64 0xfa00fa00f000f000,dup64 0xfa00fa0000000000])) (TN (
  TL [dup64 0x8880888088808880,dup64 0x7770777077707770,dup64 0xfff00000fff0,dup64 0x88f888f888f888f8,dup64 0x8088808880888088,dup64 0xaa0aaa0aaa0aaa0a,dup64 0xf8f88888f8f88888,dup64 0x88888800888888]) (
  TL [dup64 0xfffffffff0f00000,dup64 0xaaaaa0a000000000,dup64 0xfffff0f000000000,dup64 0xfffff0f0ffff0000,mk128 0xfafafafaf0f0f0f0 0xaaaaaaaa00000000,dup64 0xffaaaaaaff000000,dup64 0xffffffffff000000,dup64 0xaaaaaa0000000000]))) (TN (TN (
  TL [dup64 0x2020202020202020,dup64 0xbb00bb00bb00bb00,dup64 0x2200220022002200,dup64 0xb0b0b0b0b0b0b0b0,dup64 0x4444444444444444,dup64 0xc0c0c0c0c0c0c0c0,dup64 0xecececececececec,dup64 0x22aa22aa22aa22aa]) (
  TL [dup64 0xfa000000fa000000,dup64 0xfffffffffa00fa00,dup64 0xffffffffffff0000,dup64 0xfafa0000fafa0000,dup64 0xfffffafaffff0000,dup64 0xfffafffaff00ff00,dup64 0xfafa000000000000,dup64 0xfafafa00fafafa00])) (TN (
  TL [dup64 0xcae0cae0cae0cae,dup64 0xc0c0c0c0c0c0c0c,dup64 0xf0aaf0aaf0aaf0aa,dup64 0xccc0ccc0ccc0ccc,dup64 0x3300bb003300bb00,dup64 0x3030b0b03030b0b0,dup64 0xaa88aa00aa88aa,dup64 0xf0003000f0003000]) (
  TL [dup64 0xffffffaaaaaaaaaa,dup64 0xf0f0f000f0f00000,dup64 0xaaaaaa00aaaa0000,dup64 0xffffaaaaffffaa00,dup64 0xfffff0f0fffff000,dup64 0xffffaaaaffaaaaaa,dup64 0xfffff0f0fff0f0f0,mk128 0xffffffffffffffff 0xffff0000ff000000])))) (TN (TN (TN (
  TL [dup64 0xfcfcfcfcfcfcfcfc,dup64 0xaa00aa00aa00aa,dup64 0xaaaa0000aaaa0000,dup64 0xffffaaaaffffaaaa,dup64 0xaaaa0000aaaa,dup64 0xff000000ff0000,dup64 0x7070707070707070,dup64 0x70f070f070f070f0]) (
  TL [mk128 0xfffffcfcfcfcfcfc 0xffffcccccccccccc,dup64 0xf0f0f0f0f0f00000,mk128 0xfffff0f0fffff0f0 0xffff0000ffff0000,mk128 0xfffffcfccccccccc 0xffffcccccccccccc,dup64 0xffff000000000000,dup64 0xfafafaf0f0f0f0f0,mk128 0xffffff00ffffff00 0xffff0000ffff0000,mk128 0xffffffcccccccccc 0xffffcccccccccccc])) (TN (
  TL [dup64 0xa0a0ececa0a0ecec,dup64 0xa0a02020a0a02020,dup64 0xa0a0a000a0a0a000,dup64 0x33ff30f033ff30f0,dup64 0x3b003b003b003b00,dup64 0x8cc08cc08cc08cc,dup64 0xf030f030f030f030,dup64 0xace0ace0ace0ace]) (
  TL [dup64 0xfff0fff0fff00000,dup64 0xfcfccccccccccccc,dup64 0xaaaaaaaaa0a00000,dup64 0xfff0ff00f0f00000,dup64 0xff00f00000000000,dup64 0xfffff0f0ff00f000,dup64 0xaaaaa0a0aaaa0000,dup64 0xff00f000ff000000]))) (TN (TN (
  TL [dup64 0xf8f0f8f0f8f0f8f0,dup64 0xff80ff80ff80ff80,dup64 0x7788778877887788,dup64 0xff88ff8800000000,dup64 0xfff00000fff00000,dup64 0x7777888877778888,dup64 0xf888f888f888f888,dup64 0xcccccc00cccccc00]) (
  TL [dup64 0xfffafffaf0f0f0f0,dup64 0xffaaffaaffaa0000,dup64 0xeeeecccccccccccc,dup64 0xffffffffaaaa0000,dup64 0xf0f0f0f0a0a00000,dup64 0xff00ff00aa000000,dup64 0xfaaaf000faaaf000,dup64 0xfafaf0f0aaaa0000])) (TN (
  TL [dup64 0xa0a0a0a0a0a0a0a,dup64 0xaa000000aa00,dup64 0xa2a2a2a2a2a2a2a2,dup64 0xf050f050f050f050,dup64 0x2222aaaa2222aaaa,dup64 0xcccc0000cccc0000,dup64 0xcccc4444cccc4444,dup64 0xcccc0000cccc]) (
  TL [dup64 0xfafaaaaafafaaaaa,dup64 0xf0f0000000000000,dup64 0xfafafafaaaaaaaaa,dup64 0xfff0fff0ff00ff00,dup64 0xaaaaaaaaa0a0a0a0,mk128 0xfffffffff0f0f0f0 0xffffffff00000000,dup64 0xff00000000000000,dup64 0xaaaaaaaaaa00aa00]))))) (TN (TN (TN (TN (
  TL [dup64 0x2a2a2a2a2a2a2a2a,dup64 0xffffaa00ffffaa00,dup64 0x3f3f00003f3f0000,dup64 0xfcfc0000fcfc0000,dup64 0xfcfc0000fcfc,dup64 0xfff0ff00fff0ff00,dup64 0xf0f0f000f0f0f0,dup64 0xaaaaaa00aaaaaa00]) (
  TL [dup64 0xfaaa0000faaa0000,dup64 0xfaaaaaaafaaaaaaa,dup64 0xfffffffff0000000,dup64 0xfaaafaaaaaaaaaaa,dup64 0xfffffffff000f000,dup64 0xffff0000f0000000,dup64 0xfffffff0f0f0f0f0,dup64 0xf000f000f0000000])) (TN (
  TL [dup64 0x20a020a020a020a0,dup64 0xb300b300b300b300,dup64 0x4c4c4c4c4c4c4c4c,dup64 0xffa0ffa0ffa0ffa0,dup64 0xc000c000c000c000,dup64 0xa000a000a000a0,dup64 0x5f005f005f005f00,dup64 0x80cc80cc80cc80cc]) (
  TL [dup64 0xfffff0f0aaaaa0a0,dup64 0xfffff0f0ffffa0a0,dup64 0xffffff00aaaaaa00,dup64 0xffffff00ffffaa00,mk128 0xffffaaaa00000000 0xffff000000000000,mk128 0xffffaaaaaaaaaaaa 0xffff000000000000,mk128 0xaaaaaaaaaaaaaaaa 0,dup64 0xfcccccccfccccccc]))) (TN (TN (
  TL [dup64 0x5050505050505050,dup64 0xf000f000f000f000,dup64 0xeaeaeaeaeaeaeaea,dup64 0x3f003f003f003f00,dup64 0xbabababababababa,dup64 0x88cc88cc88cc88cc,dup64 0xa0f0a0f0a0f0a0f0,dup64 0xffff3030ffff3030]) (
  TL [dup64 0xfaf0faf0aa00aa00,dup64 0xaa00aa00a000a000,dup64 0xffff0000f0f00000,dup64 0xffffaa00aa00aa00,dup64 0xaa00aa00aa000000,dup64 0xfffff0a0fffff0a0,dup64 0xf0a0f0a000000000,dup64 0xf0f0f0f000000000])) (TN (
  TL [dup64 0xa222a222a222a222,dup64 0xaaaaa000aaaaa000,dup64 0xaaaa0aaaaaaa0aaa,dup64 0x222a222a222a222a,dup64 0x2a222a222a222a22,dup64 0x22a222a222a222a2,dup64 0xaa222222aa222222,dup64 0xa2a22222a2a22222]) (
  TL [dup64 0xaaaaaaaaaaaa0000,dup64 0xffaaffaaffaaaaaa,dup64 0xfff0fff0fff0f0f0,mk128 0xff00ff00ff000000 0,mk128 0xaaaaaaaaaaaa0000 0xaaaaaaaa00000000,mk128 0xaaaaaaaaaaaa0000 0xaaaa0000aaaa0000,dup64 0xa0a00000a0a00000,dup64 0xaa000000aa000000])))) (TN (TN (TN (
  TL [dup64 0xe0e0e0e0e0e0e0e,dup64 0xe0f0e0f0e0f0e0f0,dup64 0x3300330033003300,dup64 0xffffcc00ffffcc00,dup64 0xeccceccceccceccc,dup64 0x2aaa2aaa2aaa2aaa,dup64 0x7050705070507050,dup64 0xffff5500ffff5500]) (
  TL [dup64 0xffffa000ffffa000,dup64 0xa000a00000000000,dup64 0xff00a000ff00a000,dup64 0xffffa0a000000000,dup64 0xffa0ffa0ff00ff00,dup64 0xa0a0a0a000000000,dup64 0xffffa0a0ffff0000,dup64 0xffffffffa0a0a0a0])) (TN (
  TL [dup64 0xffffc0c0ffffc0c0,dup64 0xaaaa8080aaaa8080,dup64 0xf0f0a000f0f0a000,dup64 0xaaaa2a2aaaaa2a2a,dup64 0xf0f050f0f0f050f0,dup64 0xae0cae0cae0cae0c,dup64 0xa200a200a200a200,dup64 0xf300f300f300f300]) (
  TL [mk128 0xfefefefefefefefe 0xeeeeeeeeeeeeeeee,mk128 0xfcfc0000fcfc0000 0xcccc0000cccc0000,mk128 0xfffffcfcfffffcfc 0xffffccccffffcccc,mk128 0xfcfcfcfc00000000 0xcccccccc00000000,mk128 0xfffffffffcfcfcfc 0xffffffffcccccccc,mk128 0xaaaaa0a0aaaaa0a0 0xaaaa0000aaaa0000,mk128 0xfffff0f000000000 0xffff000000000000,mk128 0xaaaaaaaaa0a0a0a0 0xaaaaaaaa00000000]))) (TN (TN (
  TL [dup64 0x8000800080008000,dup64 0xf8f8f8f800000000,dup64 0x88008800880088,dup64 0x7000700070007000,dup64 0x80f080f080f080f0,dup64 0xfff0fff0fff0fff0,dup64 0xf0f00000f0f00000,dup64 0x8888000088880000]) (
  TL [mk128 0xfffffffff0f0f0f0 0,dup64 0xff00aa0000000000,dup64 0xffffaaaaff00aa00,dup64 0xfafafafaf0f0f0f0,dup64 0xfafa0000f0f00000,mk128 0xfafafafaf0f0f0f0 0,dup64 0xf0a0f0a0f000f000,dup64 0xfafaf0f0f0f0f0f0])) (
  TL [dup64 0xffffff0000000000,dup64 0xffa0ffa0a0a0a0a0,dup64 0xfffffa0000000000,dup64 0xfa00fa00fa00fa00,dup64 0xffff0000ff000000,dup64 0xffff0000fa000000,dup64 0xfa00fa00fa000000,dup64 0xff00fa00ff000000]))))) (TN (TN (TN (TN (TN (
  TL [dup64 0xee00ee00ee00ee,dup64 0xeeee0000eeee0000,dup64 0xeeee0000eeee,dup64 0xff50ff50ff50ff50,dup64 0xaa22aa22aa22aa22,dup64 0xffff00ccffff00cc,dup64 0xafaf0000afaf0000,dup64 0xffc0ffc0ffc0ffc0]) (
  TL [dup64 0xfaf0faf0f0f0f0f0,dup64 0xffaaffaaff00ff00,dup64 0xffaa0000ff000000,dup64 0xfaaa0000f0000000,dup64 0xfaaafaaa00000000,dup64 0xff00ff00f0000000,mk128 0xfcfcfcfca8a8a8a8 0xcccccccc88888888,mk128 0xffffaaaaffffaaaa 0xffff0000ffff0000])) (TN (
  TL [dup64 0xffffff00000000,dup64 0x8888808088888080,dup64 0x7777707077777070,dup64 0xaaaaa0a0aaaaa0a0,dup64 0xff00f000ff00f0,dup64 0x88ff888888ff8888,dup64 0x8080888880808888,dup64 0xaa00aaaaaa00aaaa]) (
  TL [dup64 0xffffff00ffff0000,mk128 0xffffaaaaffff0000 0xaaaaaaaa00000000,mk128 0xffffffffffff0000 0xffffffff00000000,dup64 0xf000f000a000a000,dup64 0xf0f0f0f0a0a0a0a0,dup64 0xffffffffaaaaaaaa,dup64 0xff00ff00aa00aa00,dup64 0xfff0fff0aaa0aaa0]))) (TN (TN (
  TL [dup64 0xcc00cc00cc00cc00,dup64 0xa000a000a000a000,dup64 0x30f030f030f030f0,dup64 0xffffa0a0ffffa0a0,dup64 0xbbaabbaabbaabbaa,dup64 0x88aa88aa88aa88aa,dup64 0x3000300030003000,dup64 0xaf00af00af00af00]) (
  TL [dup64 0xfafafafafa00fa00,dup64 0xfafafafafafa0000,dup64 0xffffaa0000000000,dup64 0xaa00aa0000000000,dup64 0xffffaa00ffff0000,dup64 0xffffffffaa00aa00,dup64 0xf0f0f0f0a000a000,dup64 0xfaf0aa00faf0aa00])) (TN (
  TL [dup64 0xf0c0f000f0c0f0,dup64 0xf0f05050f0f05050,dup64 0xcc88cc00cc88cc,dup64 0xf0f03030f0f03030,dup64 0xf0a0f000f0a0f0,dup64 0xff005500ff005500,dup64 0xf000faaaf000faaa,dup64 0xc0ccccc0c0ccccc]) (
  TL [mk128 0xaaaaaa00aaaaaa00 0xaaaa0000aaaa0000,mk128 0xffffff0000000000 0xffff000000000000,mk128 0xaaaaaaaaaa00aa00 0xaaaaaaaa00000000,mk128 0xff00ff00ff00ff00 0,dup64 0xffffaaaaaaaaaaaa,mk128 0xffffffffffffffff 0xffff000000000000,dup64 0xfffff0f0f0f0f0f0,dup64 0xffffeeeeeeeeeeee])))) (TN (TN (TN (
  TL [dup64 0xf8f8f8f8f8f8f8f8,dup64 0xff88ff88ff88ff88,dup64 0x7700770077007700,dup64 0x7777000077770000,dup64 0x6666666666666666,dup64 0xe0e0e0e0e0e0e0e0,dup64 0x2222222222222222,dup64 0xee00ee00ee00ee00]) (
  TL [dup64 0xfffffcfcfcfcfcfc,mk128 0xffffffffffffffff 0xffffcccccccccccc,dup64 0xf0a0f0a0f0a0a0a0,mk128 0xffaaffaaffaaaaaa 0,dup64 0xfaaafaaafaaaaaaa,mk128 0xfff0fff0fff0f0f0 0,mk128 0xffffff00ffff0000 0xffff0000ffff0000,dup64 0xffffffffa000a000])) (TN (
  TL [dup64 0x2a002a002a002a00,dup64 0xb030b030b030b030,dup64 0xfaf0faf0faf0faf0,dup64 0xfaf00000faf0,dup64 0xa0aaa0aaa0aaa0aa,dup64 0xc000c000c000c0,dup64 0x80aa80aa80aa80aa,dup64 0x50f050f050f050f0]) (
  TL [dup64 0xfff0f0f0ff000000,dup64 0xf0f0f00000000000,dup64 0xffffaaaaffffa0a0,dup64 0xffffff00f0f0f000,dup64 0xffffff00fffff000,dup64 0xffaaffaafaaafaaa,dup64 0xffffaaaafafaaaaa,mk128 0xa8a8a8a8a8a8a8a8 0x8888888888888888]))) (TN (TN (
  TL [dup64 0xf0f0f000f0f0f000,dup64 0x70f0707070f07070,dup64 0x3cf03cf03cf03cf0,dup64 0x3fc03fc03fc03fc0,dup64 0x2a2a2aaa2a2a2aaa,dup64 0xcc0ccc00cc0ccc,dup64 0xff00f000ff00f000,dup64 0x8800880088008800]) (
  TL [mk128 0xfafaf0f0fafaf0f0 0xaaaa0000aaaa0000,dup64 0xffaaff00aaaa0000,dup64 0xf000a000f000a000,dup64 0xf0f0a0a0f0f0a0a0,dup64 0xff00aa00ff00aa00,dup64 0xfff0aaa0fff0aaa0,dup64 0xf0f0a0a000000000,dup64 0xffffaaaaf0f0a0a0])) (TN (
  TL [dup64 0xcccccc00cccccc,dup64 0xaaaaaa00aaaaaa,dup64 0xa0a0aaaaa0a0aaaa,mk128 0xffffffffffffffff 0,dup64 0xff000000ff000000,dup64 0xff00ff0000000000,dup64 0xfff0fff0f0f0f0f0,dup64 0xffffcccccccccccc]) (
  TL [mk128 0xffffffffff00ff00 0xffffffff00000000,mk128 0xffffffffffff0000 0xffff0000ffff0000]))))) (TN (TN (TN (TN (
  TL [dup64 0xff00aa00ff00aa,dup64 0x8888888888888888,dup64 0xeeeeeeeeeeeeeeee,dup64 0xf000f000f000f0,dup64 0xa0a0a0a0a0a0a0a0,dup64 0xfafafafafafafafa,dup64 0xcc00cc00cc00cc,dup64 0xaa00aa00aa00aa00]) (
  TL [mk128 0xfff0fff0fff0fff0 0,mk128 0xfcfcfcfcfcfcfcfc 0xcccccccccccccccc,mk128 0xffffa8a8ffffa8a8 0xffff8888ffff8888,mk128 0xffffffffa8a8a8a8 0xffffffff88888888,mk128 0xfefefefe00000000 0xeeeeeeee00000000,mk128 0xfffffffffcfc0000 0xffffffffcccc0000,mk128 0xfffffcfcffff0000 0xffffccccffff0000,mk128 0xaaaaaaaaa8a8a8a8 0xaaaaaaaa88888888])) (TN (
  TL [dup64 0xaaaa8800aaaa8800,dup64 0xf0f0c000f0f0c000,dup64 0xaaaa22aaaaaa22aa,dup64 0xf0f030f0f0f030f0,dup64 0xa0a00000a0a0,dup64 0xeca0eca0eca0eca0,dup64 0xa0eca0eca0eca0ec,dup64 0xa020a020a020a020]) (
  TL [dup64 0xf0000000f0000000,dup64 0xfffff00000000000,dup64 0xfffff000ffff0000,dup64 0xaaaaaaaaa000a000,dup64 0xffaaffaaaaaaaaaa,dup64 0xfffff000f000f000,dup64 0xffffaaa0ffffaaa0,dup64 0xfffffff0ffff0000]))) (TN (TN (
  TL [dup64 0xaaaa8888aaaa8888,dup64 0x3333222233332222,dup64 0xaaaaeeeeaaaaeeee,dup64 0xaaaa2222aaaa2222,dup64 0xaaa0aaa0aaa0aaa,dup64 0xeac0eac0eac0eac0,dup64 0xffffffff00000000,dup64 0xf888f88800000000]) (
  TL [dup64 0xfffffffff0f0f0f0,dup64 0xfffffffff0a0f0a0,dup64 0xffaa0000ffaa0000,dup64 0xffaaf0a0ffaaf0a0,dup64 0xffaaffaaffaaffaa,dup64 0xffaaffaaf0a0f0a0,dup64 0xfffaf0f0fffaf0f0,dup64 0xffffffaaffff0000])) (TN (
  TL [dup64 0x222222aa222222aa,dup64 0x303030f0303030f0,dup64 0x22222a2a22222a2a,dup64 0x33003f0033003f00,dup64 0xaa0aaa00aa0aaa,dup64 0x2a2a22222a2a2222,dup64 0x22aa222222aa2222,dup64 0xfffff0f0fffff0f0]) (
  TL [dup64 0xfafaf0f0fafaf0f0,dup64 0xaaaa000000000000,mk128 0xffff0000ffff0000 0,mk128 0xffffffff00000000 0,dup64 0xffffaaaaffff0000,mk128 0xaaaaaaaa00000000 0,dup64 0xffff0000aaaa0000,mk128 0xffffffffaaaaaaaa 0])))) (TN (TN (TN (
  TL [dup64 0xfffff000fffff000,dup64 0xe0c0e0c0e0c0e0c0,dup64 0xfaaafaaafaaafaaa,dup64 0x3300770033007700,dup64 0xaa00ee00aa00ee00,dup64 0x8080808080808080,dup64 0x3030303030303030,dup64 0x1010101010101010]) (
  TL [dup64 0xff00ff00a000a000,dup64 0xffa0a0a0ffa0a0a0,dup64 0xa0a0a0a0a000a000,dup64 0xf0f0f0f0f000f000,dup64 0xffffa0a0a0a0a0a0,dup64 0xa0a0a0a0a0a00000,dup64 0xfffffa00fffffa00,dup64 0xffffffffff00ff00])) (TN (
  TL [dup64 0xaa00eeccaa00eecc,dup64 0xaa002200aa002200,dup64 0xf0000000f000,dup64 0xaa00a000aa00a000,dup64 0x3f3f3f003f3f3f00,dup64 0xff000000ff00,dup64 0x30b030b030b030b0,dup64 0x8aa08aa08aa08aa]) (
  TL [mk128 0xf0f0f0f0f0f0f0f0 0,mk128 0xfffff0f0f0f0f0f0 0xffff000000000000,dup64 0xffaaaaaaffaaaaaa,mk128 0xffffffffffffffff 0xff000000ff000000,dup64 0xfff0f0f0fff0f0f0,dup64 0xffcccccccccccccc,dup64 0xaaaaaaaaaa000000,dup64 0xf0f0f0f0f0000000]))) (TN (TN (
  TL [dup64 0xf0f08080f0f08080,dup64 0xff00ff88ff00ff88,dup64 0xf0f07070f0f07070,dup64 0x888800008888,dup64 0x8888ffff00000000,dup64 0xffffff00ffffff00,dup64 0xf0f00000f0f0,dup64 0x888088808880888]) (
  TL [dup64 0xffaaff00ff00ff00,dup64 0xf0f0a0a0f0f00000,dup64 0xff00aa00ff000000,mk128 0xffffffffaaaaaaaa 0xffffffff00000000,dup64 0xf000f00000000000,dup64 0xaaa0aaa000000000,dup64 0xfff0fff000000000,dup64 0xfafaaaaaf0f00000])) (
  TL [dup64 0xfafafafa00000000,dup64 0xff00ff00ff000000,dup64 0xfffa0000ff000000,dup64 0xfefecccccccccccc,dup64 0xfafafa0000000000,mk128 0xfafafafafafafafa 0,mk128 0xfffffafafafafafa 0xffff000000000000,dup64 0xf0a0f0a0f0a0f0a0])))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s18_T : Nat := dup64 0xeee0eac0eee0eac0
def s18_R : List Nat := [0, 1, 2, 3, 4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 0, SliceN true s18_R s18_T (s18_zAt i) := by omega
noncomputable def s18_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
noncomputable def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s18_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | 2 => [1,2,0,1]
  | 3 => [0,1,2,0,1,0]
  | _ => []
noncomputable def s18_t : FTabs := ⟨0, s18_cutAt, [(6,64),(9,512),(21,2097152),(7,128),(26,67108864),(14,16384),(11,2048),(13,8192),(25,33554432),(22,4194304)], 0, s18_kwAt, 4, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s18_st3 (_ : Nat) : List Nat := []
theorem s18_I3 : LevelNF true s18_T 3 0 s18_st3 := by intro j hj; omega
noncomputable def s18_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0x5004003002001,0),(0x4003002001006,0),(0x8004003002007,0),(0x8003002001009,0),(0x400300a002001,0),(0x400300200100b,0),(0x800c003002001,0),(0x800400300200d,0)]) (
  TL [(0x8016003002001,0),(0x8004002001017,0),(0x8004003002018,0),(0x8003002001019,0)])) (
  TL [(0xe004003002001,0),(0x400300200f001,0),(0x8010003002001,0),(0x8004003002011,0),(0x12004003002001,0),(0x4003002001013,0),(0x4014003002001,0),(0x4003002001015,0)])
noncomputable def s18_st4 (i : Nat) : List Nat := getW swAt (s18_stT4.get (0,0) i)
noncomputable def s18_hT4 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[]])) (
  TL [[],[],[],[],[],[],[],[]])
noncomputable def s18_h4 (i : Nat) : List Nat := s18_hT4.get [] i
noncomputable def s18_chk4 (j : Nat) : Bool := stOKF true s18_T s18_t 3 0 s18_st3 (s18_st4 j) (s18_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C4 : sp s18_chk4 20 0 := span_ok (by decide +kernel)
theorem s18_I4 : LevelNF true s18_T 4 20 s18_st4 := levelStepF s18_B s18_W s18_I3 s18_C4
noncomputable def s18_stT5 : BTree (Nat × Nat) := TN (
  TL [(0x400300200101a,8),(0x400301b002001,8),(0x400300200101c,8),(0x400300200101d,8),(0x401e003002001,8),(0x400300200101f,8),(0x4003002001020,8),(0x4021003002001,8)]) (
  TL [(0x4003002001022,8),(0x4003002001023,8),(0x8004003002001,36),(0x4003002001025,8),(0x4003002001026,8)])
noncomputable def s18_st5 (i : Nat) : List Nat := getW swAt (s18_stT5.get (0,0) i)
noncomputable def s18_hT5 : BTree (List Nat) := TN (
  TL [[0,0x271f01009c4a04],[0,0x272cc2409c9909,0x272ac2809ca10a,0x273ac2c09cc90b],[],[],[],[0,0x274b00009d2200,0x276101009d4a04],[0,0x276d00409d9a01,0x276f00809d9202,0x277d01009dca04],[0,0x278ac3409e090d]]) (
  TL [[],[0,0x27a100409e5a01],[0,0x27ab03409ea10d],[],[]])
noncomputable def s18_h5 (i : Nat) : List Nat := s18_hT5.get [] i
noncomputable def s18_chk5 (j : Nat) : Bool := stOKF true s18_T s18_t 4 20 s18_st4 (s18_st5 j) (s18_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5 : sp s18_chk5 13 0 := span_ok (by decide +kernel)
theorem s18_I5 : LevelNF true s18_T 5 13 s18_st5 := levelStepF s18_B s18_W s18_I4 s18_C5
noncomputable def s18_stT6 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s18_st6 (i : Nat) : List Nat := getW swAt (s18_stT6.get (0,0) i)
noncomputable def s18_hT6 : BTree (List Nat) := 
  TL [[0,0x271a50009c4840,0x2728d0009c9a40,0x273250409ca841,0x2740d0409cf241,0x274c50809d0842,0x2758d0809d4a42,0x276250c09d6843,0x2778d0c09daa43,0x274a51009d1044,0x2756d1009d5244,0x273451409cb045,0x273ed1409cea45,0x276451809d7046,0x2776d1809db246,0x271e51c09c5847,0x2724d1c09c8a47,0x276652009d7848,0x2774d2009dba48,0x276852409d8049,0x2772d2409dc249]]
noncomputable def s18_h6 (i : Nat) : List Nat := s18_hT6.get [] i
noncomputable def s18_chk6 (j : Nat) : Bool := stOKF true s18_T s18_t 5 13 s18_st5 (s18_st6 j) (s18_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6 : sp s18_chk6 1 0 := span_ok (by decide +kernel)
theorem s18_I6 : LevelNF true s18_T 6 1 s18_st6 := levelStepF s18_B s18_W s18_I5 s18_C6
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchF s18_B s18_I6 (by omega) (by decide +kernel)

def s32_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s32_R : List Nat := [0, 1, 2]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 0, SliceN true s32_R s32_T (s32_zAt i) := by omega
noncomputable def s32_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
noncomputable def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s32_permAt (_ : Nat) : List Nat := []
noncomputable def s32_t : FTabs := ⟨0, s32_cutAt, [(3,8),(5,32),(6,64)], 0, s32_kwAt, 0, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s32_st2 (_ : Nat) : List Nat := []
theorem s32_I2 : LevelNF true s32_T 2 0 s32_st2 := by intro j hj; omega
noncomputable def s32_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s32_st3 (i : Nat) : List Nat := getW swAt (s32_stT3.get (0,0) i)
noncomputable def s32_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s32_h3 (i : Nat) : List Nat := s32_hT3.get [] i
noncomputable def s32_chk3 (j : Nat) : Bool := stOKF true s32_T s32_t 2 0 s32_st2 (s32_st3 j) (s32_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C3 : sp s32_chk3 1 0 := span_ok (by decide +kernel)
theorem s32_I3 : LevelNF true s32_T 3 1 s32_st3 := levelStepF s32_B s32_W s32_I2 s32_C3
theorem s32_L : LowN true s32_R s32_T 4 := lowSearchF s32_B s32_I3 (by omega) (by decide +kernel)

def s31_T : Nat := dup64 0xa880a880a880a880
def s31_R : List Nat := [0, 1, 2, 3]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_S0 : SliceN true s31_R s31_T (dup64 0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s31_B s32_B s32_L (by decide +kernel)
def s31_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 1, SliceN true s31_R s31_T (s31_zAt i) := by
  intro i hi; interval_cases i
  · exact s31_S0
noncomputable def s31_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s31_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s31_cT.get (0,[]) i
noncomputable def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
noncomputable def s31_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s31_permAt (_ : Nat) : List Nat := []
noncomputable def s31_t : FTabs := ⟨1, s31_cutAt, [(7,128),(11,2048),(13,8192)], 0, s31_kwAt, 0, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s31_st3 (_ : Nat) : List Nat := []
theorem s31_I3 : LevelNF true s31_T 3 0 s31_st3 := by intro j hj; omega
noncomputable def s31_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s31_st4 (i : Nat) : List Nat := getW swAt (s31_stT4.get (0,0) i)
noncomputable def s31_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s31_h4 (i : Nat) : List Nat := s31_hT4.get [] i
noncomputable def s31_chk4 (j : Nat) : Bool := stOKF true s31_T s31_t 3 0 s31_st3 (s31_st4 j) (s31_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s31_C4 : sp s31_chk4 1 0 := span_ok (by decide +kernel)
theorem s31_I4 : LevelNF true s31_T 4 1 s31_st4 := levelStepF s31_B s31_W s31_I3 s31_C4
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchF s31_B s31_I4 (by omega) (by decide +kernel)

def s30_T : Nat := dup64 0xeae8ea00eae8ea00
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_S0 : SliceN true s30_R s30_T (dup64 0xff00ff00ff00ff,5,[4, 0, 1, 2]) := mkSlice (w:=0) s30_B s31_B s31_L (by decide +kernel)
def s30_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[4,0,1,2])
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 1, SliceN true s30_R s30_T (s30_zAt i) := by
  intro i hi; interval_cases i
  · exact s30_S0
noncomputable def s30_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s30_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s30_cT.get (0,[]) i
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s30_permAt (_ : Nat) : List Nat := []
noncomputable def s30_t : FTabs := ⟨1, s30_cutAt, [(9,512),(14,16384),(19,524288),(21,2097152),(11,2048),(13,8192),(22,4194304),(25,33554432)], 0, s30_kwAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st4 (_ : Nat) : List Nat := []
theorem s30_I4 : LevelNF true s30_T 4 0 s30_st4 := by intro j hj; omega
noncomputable def s30_stT5 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s30_st5 (i : Nat) : List Nat := getW swAt (s30_stT5.get (0,0) i)
noncomputable def s30_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s30_h5 (i : Nat) : List Nat := s30_hT5.get [] i
noncomputable def s30_chk5 (j : Nat) : Bool := stOKF true s30_T s30_t 4 0 s30_st4 (s30_st5 j) (s30_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C5 : sp s30_chk5 1 0 := span_ok (by decide +kernel)
theorem s30_I5 : LevelNF true s30_T 5 1 s30_st5 := levelStepF s30_B s30_W s30_I4 s30_C5
theorem s30_L : LowN true s30_R s30_T 6 := lowSearchF s30_B s30_I5 (by omega) (by decide +kernel)

def s35_T : Nat := dup64 0xe888e888e888e888
def s35_R : List Nat := [0, 1, 2, 3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_S0 : SliceN true s35_R s35_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s35_B s32_B s32_L (by decide +kernel)
def s35_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s35_Y : ∀ i < 1, SliceN true s35_R s35_T (s35_zAt i) := by
  intro i hi; interval_cases i
  · exact s35_S0
noncomputable def s35_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s35_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s35_cT.get (0,[]) i
noncomputable def s35_cutAt (i : Nat) : CutV := mkCutF true s35_zAt (s35_cAt i)
noncomputable def s35_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s35_permAt (_ : Nat) : List Nat := []
noncomputable def s35_t : FTabs := ⟨1, s35_cutAt, [(3,8),(13,8192),(14,16384),(7,128),(11,2048)], 0, s35_kwAt, 0, s35_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_W : FTabsP true s35_R s35_T s35_t :=
  ⟨cutsGoodF s35_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s35_T (s35_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s35_T (s35_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s35_st3 (_ : Nat) : List Nat := []
theorem s35_I3 : LevelNF true s35_T 3 0 s35_st3 := by intro j hj; omega
noncomputable def s35_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s35_st4 (i : Nat) : List Nat := getW swAt (s35_stT4.get (0,0) i)
noncomputable def s35_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s35_h4 (i : Nat) : List Nat := s35_hT4.get [] i
noncomputable def s35_chk4 (j : Nat) : Bool := stOKF true s35_T s35_t 3 0 s35_st3 (s35_st4 j) (s35_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s35_C4 : sp s35_chk4 1 0 := span_ok (by decide +kernel)
theorem s35_I4 : LevelNF true s35_T 4 1 s35_st4 := levelStepF s35_B s35_W s35_I3 s35_C4
theorem s35_L : LowN true s35_R s35_T 5 := lowSearchF s35_B s35_I4 (by omega) (by decide +kernel)

def s34_T : Nat := dup64 0xa8808080a8808080
def s34_R : List Nat := [0, 1, 2, 3, 4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,19,27),(4,11,27)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_S0 : SliceN true s34_R s34_T (dup64 0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) s34_B s35_B s35_L (by decide +kernel)
def s34_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
  | _ => (0,0,[])
theorem s34_Y : ∀ i < 1, SliceN true s34_R s34_T (s34_zAt i) := by
  intro i hi; interval_cases i
  · exact s34_S0
noncomputable def s34_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s34_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s34_cT.get (0,[]) i
noncomputable def s34_cutAt (i : Nat) : CutV := mkCutF true s34_zAt (s34_cAt i)
noncomputable def s34_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s34_permAt (_ : Nat) : List Nat := []
noncomputable def s34_t : FTabs := ⟨1, s34_cutAt, [(7,128),(27,0x8000000),(29,0x20000000),(15,32768),(23,8388608)], 0, s34_kwAt, 0, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s34_st4 (_ : Nat) : List Nat := []
theorem s34_I4 : LevelNF true s34_T 4 0 s34_st4 := by intro j hj; omega
noncomputable def s34_stT5 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s34_st5 (i : Nat) : List Nat := getW swAt (s34_stT5.get (0,0) i)
noncomputable def s34_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s34_h5 (i : Nat) : List Nat := s34_hT5.get [] i
noncomputable def s34_chk5 (j : Nat) : Bool := stOKF true s34_T s34_t 4 0 s34_st4 (s34_st5 j) (s34_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C5 : sp s34_chk5 1 0 := span_ok (by decide +kernel)
theorem s34_I5 : LevelNF true s34_T 5 1 s34_st5 := levelStepF s34_B s34_W s34_I4 s34_C5
theorem s34_L : LowN true s34_R s34_T 6 := lowSearchF s34_B s34_I5 (by omega) (by decide +kernel)

def s36_T : Nat := dup64 0xeac8eac0eac8eac0
def s36_R : List Nat := [0, 1, 2, 3, 4]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 0, SliceN true s36_R s36_T (s36_zAt i) := by omega
noncomputable def s36_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
noncomputable def s36_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s36_permAt (_ : Nat) : List Nat := []
noncomputable def s36_t : FTabs := ⟨0, s36_cutAt, [(6,64),(9,512),(19,524288),(7,128)], 0, s36_kwAt, 0, s36_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_W : FTabsP true s36_R s36_T s36_t :=
  ⟨cutsGoodF s36_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s36_T (s36_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s36_T (s36_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s36_st3 (_ : Nat) : List Nat := []
theorem s36_I3 : LevelNF true s36_T 3 0 s36_st3 := by intro j hj; omega
noncomputable def s36_stT4 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s36_st4 (i : Nat) : List Nat := getW swAt (s36_stT4.get (0,0) i)
noncomputable def s36_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s36_h4 (i : Nat) : List Nat := s36_hT4.get [] i
noncomputable def s36_chk4 (j : Nat) : Bool := stOKF true s36_T s36_t 3 0 s36_st3 (s36_st4 j) (s36_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s36_C4 : sp s36_chk4 1 0 := span_ok (by decide +kernel)
theorem s36_I4 : LevelNF true s36_T 4 1 s36_st4 := levelStepF s36_B s36_W s36_I3 s36_C4
theorem s36_L : LowN true s36_R s36_T 5 := lowSearchF s36_B s36_I4 (by omega) (by decide +kernel)

def s33_T : Nat := dup64 0xeae8eae8eae8eae8
def s33_R : List Nat := [0, 1, 2, 3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s33_B s32_B s32_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 1, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
noncomputable def s33_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s33_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s33_cT.get (0,[]) i
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s33_permAt (_ : Nat) : List Nat := []
noncomputable def s33_t : FTabs := ⟨1, s33_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s33_kwAt, 0, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s33_st3 (_ : Nat) : List Nat := []
theorem s33_I3 : LevelNF true s33_T 3 0 s33_st3 := by intro j hj; omega
noncomputable def s33_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s33_st4 (i : Nat) : List Nat := getW swAt (s33_stT4.get (0,0) i)
noncomputable def s33_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s33_h4 (i : Nat) : List Nat := s33_hT4.get [] i
noncomputable def s33_chk4 (j : Nat) : Bool := stOKF true s33_T s33_t 3 0 s33_st3 (s33_st4 j) (s33_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C4 : sp s33_chk4 1 0 := span_ok (by decide +kernel)
theorem s33_I4 : LevelNF true s33_T 4 1 s33_st4 := levelStepF s33_B s33_W s33_I3 s33_C4
theorem s33_L : LowN true s33_R s33_T 5 := lowSearchF s33_B s33_I4 (by omega) (by decide +kernel)

def s37_T : Nat := dup64 0xeac8eac8eac8eac8
def s37_R : List Nat := [0, 1, 2, 3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s37_Y : ∀ i < 0, SliceN true s37_R s37_T (s37_zAt i) := by omega
noncomputable def s37_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s37_cutAt (i : Nat) : CutV := mkCutF true s37_zAt (s37_cAt i)
noncomputable def s37_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s37_permAt (_ : Nat) : List Nat := []
noncomputable def s37_t : FTabs := ⟨0, s37_cutAt, [(3,8),(6,64),(9,512)], 0, s37_kwAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st2 (_ : Nat) : List Nat := []
theorem s37_I2 : LevelNF true s37_T 2 0 s37_st2 := by intro j hj; omega
noncomputable def s37_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s37_st3 (i : Nat) : List Nat := getW swAt (s37_stT3.get (0,0) i)
noncomputable def s37_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s37_h3 (i : Nat) : List Nat := s37_hT3.get [] i
noncomputable def s37_chk3 (j : Nat) : Bool := stOKF true s37_T s37_t 2 0 s37_st2 (s37_st3 j) (s37_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s37_C3 : sp s37_chk3 1 0 := span_ok (by decide +kernel)
theorem s37_I3 : LevelNF true s37_T 3 1 s37_st3 := levelStepF s37_B s37_W s37_I2 s37_C3
theorem s37_L : LowN true s37_R s37_T 4 := lowSearchF s37_B s37_I3 (by omega) (by decide +kernel)

def s38_T : Nat := dup64 0xeac8e888eac8e888
def s38_R : List Nat := [0, 1, 2, 3, 4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_S0 : SliceN true s38_R s38_T (dup64 0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s38_B s33_B s33_L (by decide +kernel)
theorem s38_S1 : SliceN true s38_R s38_T (dup64 0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s38_B s33_B s33_L (by decide +kernel)
theorem s38_S2 : SliceN true s38_R s38_T (dup64 0xffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s38_B s37_B s37_L (by decide +kernel)
theorem s38_S3 : SliceN true s38_R s38_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) s38_B s35_B s35_L (by decide +kernel)
theorem s38_S4 : SliceN true s38_R s38_T (dup64 0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s38_B s32_B s32_L (by decide +kernel)
theorem s38_S5 : SliceN true s38_R s38_T (dup64 0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s38_B s32_B s32_L (by decide +kernel)
def s38_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 1 => (dup64 0xff00ff00ff00ff00,5,[0,1,2,4])
  | 2 => (dup64 0xffff0000ffff0000,4,[0,1,2,3])
  | 3 => (dup64 0xffff0000ffff,5,[0,1,2,3])
  | 4 => (dup64 0xff000000ff00,4,[0,1,2])
  | 5 => (dup64 0xf0f00000f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s38_Y : ∀ i < 6, SliceN true s38_R s38_T (s38_zAt i) := by
  intro i hi; interval_cases i
  · exact s38_S0
  · exact s38_S1
  · exact s38_S2
  · exact s38_S3
  · exact s38_S4
  · exact s38_S5
noncomputable def s38_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
noncomputable def s38_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s38_cT.get (0,[]) i
noncomputable def s38_cutAt (i : Nat) : CutV := mkCutF true s38_zAt (s38_cAt i)
noncomputable def s38_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s38_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
noncomputable def s38_t : FTabs := ⟨6, s38_cutAt, [(3,8),(13,8192),(14,16384),(22,4194304),(25,33554432),(7,128),(11,2048),(19,524288),(29,0x20000000),(23,8388608)], 0, s38_kwAt, 2, s38_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_W : FTabsP true s38_R s38_T s38_t :=
  ⟨cutsGoodF s38_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s38_T (s38_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s38_T (s38_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s38_st3 (_ : Nat) : List Nat := []
theorem s38_I3 : LevelNF true s38_T 3 0 s38_st3 := by intro j hj; omega
noncomputable def s38_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0x8004002001027,0),(0x8004002001028,0),(0x802a029002001,0),(0x802a002001027,0),(0x502a003002001,0),(0x800200102b027,0),(0x5004002001027,0),(0x400200102c027,0)]) (
  TL [(0x8002001031009,0),(0x300200100900b,0),(0x8004032002001,0),(0x34003002001033,0),(0x8004003035001,0),(0x8004003002036,0),(0x34003002001020,0),(0x8004002001037,0)])) (TN (
  TL [(0x800400300102d,0),(0x800402e00101a,0),(0x800402e00102f,0),(0x803002e002001,0),(0x802e002001009,0),(0x400a02e002001,0),(0x402e00200100b,0),(0x800402e002001,0)]) (
  TL [(0x38003002001033,0),(0x39003002001033,0),(0x800403a002001,0),(0x38003002001020,0),(0x803b003002020,0),(0x39003002001020,0),(0x800300200103c,0),(0x800300200103d,0)]))
noncomputable def s38_st4 (i : Nat) : List Nat := getW swAt (s38_stT4.get (0,0) i)
noncomputable def s38_hT4 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[],[],[],[],[]])) (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[],[],[],[],[]]))
noncomputable def s38_h4 (i : Nat) : List Nat := s38_hT4.get [] i
noncomputable def s38_chk4 (j : Nat) : Bool := stOKF true s38_T s38_t 3 0 s38_st3 (s38_st4 j) (s38_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C4 : sp s38_chk4 32 0 := span_ok (by decide +kernel)
theorem s38_I4 : LevelNF true s38_T 4 32 s38_st4 := levelStepF s38_B s38_W s38_I3 s38_C4
noncomputable def s38_stT5 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x400300201a02f,8),(0x400300200102f,8),(0x400300200103e,8),(0x2a00300200101a,8),(0x400200101a027,8),(0x4003002001027,8),(0x8004002001027,0),(0x400300200101a,5)]) (
  TL [(0x4003002001048,8),(0x3002049001033,8),(0x400300200104a,8),(0x400300200104b,8),(0x400300200101d,76),(0x4c004003002001,0),(0x400204600101d,8),(0x400300204d001,8)])) (TN (
  TL [(0x800402e002001,0),(0x301b002001009,8),(0x4003002001040,8),(0x301b00a002001,4),(0x301b00200100b,4),(0x400300200100b,0),(0x400300200101a,8),(0x400301b002001,8)]) (
  TL [(0x400204600103f,8),(0x3052002001020,8),(0x4003002055001,8),(0x4003002001056,8),(0x4003002001057,8),(0x400300200103f,88),(0x58004003002001,0),(0x4003002001059,8)]))) (TN (TN (
  TL [(0x5004003002001,0),(0x300200101a02c,4),(0x400301b00101a,8),(0x400300202001a,8),(0x400300101a03f,8),(0x400301b00102f,8),(0x401b02e002001,8),(0x400302e002001,8)]) (
  TL [(0x400300200104e,8),(0x400300200104f,8),(0x4003002050001,8),(0x400200105103f,8),(0x3052002001033,8),(0x4003053002001,8),(0x4003002001011,8),(0x4003002001054,8)])) (TN (
  TL [(0x4003002001041,8),(0x4003002042001,8),(0x4003002001043,8),(0x4003002044001,8),(0x400300104502f,8),(0x400304600102f,8),(0x400300103f02f,8),(0x4003047002001,8)]) (
  TL [(0x400300200105a,8),(0x400300205b001,8),(0x400300200105c,8),(0x403b003002001,8),(0x400300200105d,8),(0x4003052002001,57),(0x39004003002001,0)])))
noncomputable def s38_st5 (i : Nat) : List Nat := getW swAt (s38_stT5.get (0,0) i)
noncomputable def s38_hT5 : BTree (List Nat) := TN (TN (TN (
  TL [[1],[],[67121154,0x271900c09c4c02],[5,0x271f00809c6a02,0x272281009c5403],[1,0x272701c09c7a07,0x272f02009caa08],[],[],[4,0x272b00809c9202,0x272d00c09c8a03]]) (
  TL [[],[1,10320395],[16387,0x276900409d8a01],[],[4,10322946],[6,0x276c21009d8381],[0,0x276c81009d3a01],[]])) (TN (
  TL [[0,0x273aa0009cd880],[5,0x274243009d4402,0x2756c3409d4b0c],[67121154,0x275d00c09d3c02],[83910659,0x274843409d190c],[4,0x2758c3009d290c,0x2756c3409d310d],[],[0x4003002001,0x271500c09c4c02],[0x3004002001,0x275042809d3909]]) (
  TL [[1,10355204],[1,0x278683409e0a06],[1],[0,10245123],[],[4,10355714],[6,0x278021009dd381],[12289,10368002]]))) (TN (TN (
  TL [[],[83910659,0x273102009cbc07],[0,0x273642409ccc01],[2],[1],[1,10283273],[1,0x273e43009cec06,0x274643409d0b0c,10300173],[]]) (
  TL [[67121153,0x271500c09dbc02],[16387],[],[0,0x277481009c4a00],[1,10344973],[0x3004002001,0x277c42809d3909],[],[]])) (TN (
  TL [[16387],[],[],[16387],[0,10275328],[],[1],[0,10303753]]) (
  TL [[],[12290,10369287],[],[1,10356995],[2],[4],[50352134,0x278620809de381,0x2776e1409e2084]])))
noncomputable def s38_h5 (i : Nat) : List Nat := s38_hT5.get [] i
noncomputable def s38_chk5 (j : Nat) : Bool := stOKF true s38_T s38_t 4 32 s38_st4 (s38_st5 j) (s38_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5_0 : sp s38_chk5 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5_1 : sp s38_chk5 31 32 := span_ok (by decide +kernel)
private theorem s38_C5 : sp s38_chk5 63 0 := (range_split s38_C5_0 s38_C5_1)
theorem s38_I5 : LevelNF true s38_T 5 63 s38_st5 := levelStepF s38_B s38_W s38_I4 s38_C5
noncomputable def s38_stT6 : BTree (Nat × Nat) := TN (
  TL [(0x400300200101a,8),(0x400301b002001,8),(0x400300200102f,8),(0x400300200101d,8),(0x4003002001033,8),(0x4003002001020,8),(0x400300200103f,8),(0x8004003002001,36)]) (
  TL [(0x4003002001025,8),(0x4003052002001,8)])
noncomputable def s38_st6 (i : Nat) : List Nat := getW swAt (s38_stT6.get (0,0) i)
noncomputable def s38_hT6 : BTree (List Nat) := TN (
  TL [[0x3004002001,0x2716f0009c4b80,0x2718f0409c5381,0x272060809c68c2,0x2726f0809c8b82,0x271c30c09cac02,0x2724e0c09c7983,0x272d00c09ca3c3,0x273281009cb984,0x273a61409cdb84,0x2712b1409cf1c5,0x273e31c09c5385,0x274032409d13c7,10292169],[0x3004002001,0x273c30009ce880,0x2748f0009d1a80,0x2748f0409c6381,0x2746f1409c5b85,0x274e32409d2889,0x2758a2409d4909,0x274c22809d6bc9,0x275442809d40ca,0x275cf2809d5a8a,0x2762a2c09d788b,10328843],[0x3004002001,0x276af0009c4b80,0x276e70409d1981,0x2778f0809dc8c2,0x2780f0c09de8c3,0x274661409c48c5,0x2784f1409e0b85,0x278af2409e18c9],[0x6003004002001,0x278e70409c68c1,0x2794f0409dcac1,0x279a30c09e6382,0x27a261009e83c3,0x2798e1809e9a04,10397833],[0x5003004001002,0x27ae70009de8c0,0x27b2f0009d72c0,0x27bcf0809ed8c2,0x27c0e1c09e5b83,0x27c223009e588a],[0x5003004001002,0x27c870409c70c1,0x27ccf0409deac1,0x27d0f0809e68c2,0x273e31409f5383,0x27d4e1c09e23c5,0x27d623009eb08a],[0x6003004002001,0x27da70009dc8c0,0x27e0f0009d6ac0,0x27b630c09f4b82,0x27e661009f93c3,0x274221409faa04,0x27bee1809e2a85,10438793],[0x5006004003,0x27f2e2009fc088]]) (
  TL [[0x1002006001004003,5,0x27fcf0409fe1c1],[0x3004005002001,0x27fe60409e6881,0x27b8e040a00a81,0x27d620c09f1382,0x280061409e7085,0x27b6e140a01285,0x27c2e1c09f6086,0x280a82c0a0198b]])
noncomputable def s38_h6 (i : Nat) : List Nat := s38_hT6.get [] i
noncomputable def s38_chk6 (j : Nat) : Bool := stOKF true s38_T s38_t 5 63 s38_st5 (s38_st6 j) (s38_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6 : sp s38_chk6 10 0 := span_ok (by decide +kernel)
theorem s38_I6 : LevelNF true s38_T 6 10 s38_st6 := levelStepF s38_B s38_W s38_I5 s38_C6
noncomputable def s38_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s38_st7 (i : Nat) : List Nat := getW swAt (s38_stT7.get (0,0) i)
noncomputable def s38_hT7 : BTree (List Nat) := 
  TL [[0x5006004002001,0x271650009c4840,0x271cd0009c6a40,0x2724d0409c7841,0x272cd0809c9842,0x273290c09cb943,0x272ad1009ca044,0x2722d1409c8045,0x273491809cc146,10278983]]
noncomputable def s38_h7 (i : Nat) : List Nat := s38_hT7.get [] i
noncomputable def s38_chk7 (j : Nat) : Bool := stOKF true s38_T s38_t 6 10 s38_st6 (s38_st7 j) (s38_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C7 : sp s38_chk7 1 0 := span_ok (by decide +kernel)
theorem s38_I7 : LevelNF true s38_T 7 1 s38_st7 := levelStepF s38_B s38_W s38_I6 s38_C7
theorem s38_L : LowN true s38_R s38_T 8 := lowSearchF s38_B s38_I7 (by omega) (by decide +kernel)

def s28_T : Nat := dup64 0xeac8e888eac00000
def s28_R : List Nat := [0, 1, 2, 3, 4, 5]
def s28_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22),(5,3,35)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (dup64 0xaaaaaaaaaaaaaaaa,7,[1, 3, 4, 5, 2]) := mkSlice (w:=1) s28_B s18_B s18_L (by decide +kernel)
theorem s28_S1 : SliceN true s28_R s28_T (dup64 0xcccccccccccccccc,7,[0, 2, 4, 5, 3]) := mkSlice (w:=2) s28_B s18_B s18_L (by decide +kernel)
theorem s28_S2 : SliceN true s28_R s28_T (dup64 0xf0f0f0f0f0f0f0f0,6,[1, 0, 3, 4, 5]) := mkSlice (w:=4) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S3 : SliceN true s28_R s28_T (dup64 0xff00ff00ff00ff00,6,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S4 : SliceN true s28_R s28_T (dup64 0xffff0000ffff,6,[5, 0, 1, 2, 3]) := mkSlice (w:=0) s28_B s34_B s34_L (by decide +kernel)
theorem s28_S5 : SliceN true s28_R s28_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s28_B s36_B s36_L (by decide +kernel)
theorem s28_S6 : SliceN true s28_R s28_T (dup64 0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S7 : SliceN true s28_R s28_T (dup64 0xffff000000000000,4,[0, 1, 2, 3]) := mkSlice (w:=48) s28_B s37_B s37_L (by decide +kernel)
theorem s28_S8 : SliceN true s28_R s28_T (dup64 0xf0f00000f0f0,5,[5, 0, 1, 3]) := mkSlice (w:=4) s28_B s31_B s31_L (by decide +kernel)
theorem s28_S9 : SliceN true s28_R s28_T (dup64 0xff000000ff00,5,[5, 0, 1, 2]) := mkSlice (w:=8) s28_B s31_B s31_L (by decide +kernel)
theorem s28_S10 : SliceN true s28_R s28_T (dup64 0xff00ff0000000000,5,[0, 1, 2, 4]) := mkSlice (w:=40) s28_B s33_B s33_L (by decide +kernel)
theorem s28_S11 : SliceN true s28_R s28_T (dup64 0xf0f000000000,4,[0, 1, 3]) := mkSlice (w:=36) s28_B s32_B s32_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,7,[1,3,4,5,2])
  | 1 => (dup64 0xcccccccccccccccc,7,[0,2,4,5,3])
  | 2 => (dup64 0xf0f0f0f0f0f0f0f0,6,[1,0,3,4,5])
  | 3 => (dup64 0xff00ff00ff00ff00,6,[0,1,2,4,5])
  | 4 => (dup64 0xffff0000ffff,6,[5,0,1,2,3])
  | 5 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | 6 => (dup64 0xffffffff00000000,8,[0,1,2,3,4])
  | 7 => (dup64 0xffff000000000000,4,[0,1,2,3])
  | 8 => (dup64 0xf0f00000f0f0,5,[5,0,1,3])
  | 9 => (dup64 0xff000000ff00,5,[5,0,1,2])
  | 10 => (dup64 0xff00ff0000000000,5,[0,1,2,4])
  | 11 => (dup64 0xf0f000000000,4,[0,1,3])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 12, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
  · exact s28_S1
  · exact s28_S2
  · exact s28_S3
  · exact s28_S4
  · exact s28_S5
  · exact s28_S6
  · exact s28_S7
  · exact s28_S8
  · exact s28_S9
  · exact s28_S10
  · exact s28_S11
noncomputable def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(1,[(2,0,1)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(1,[(0,1,4),(3,5,0)]),(0,[(0,1,4),(3,5,0)])]) (
  TL [(6,[(2,1,4),(3,5,0)]),(1,[(2,0,2),(3,5,1)]),(0,[(2,0,2),(3,5,4)]),(1,[(0,1,2)]),(6,[(2,0,4)]),(0,[(2,2,4)]),(6,[]),(6,[(0,2,3),(3,5,0)])])) (
  TL [(0,[(3,1,4)]),(0,[(0,1,4)]),(1,[(0,0,4),(3,5,1)]),(1,[(0,0,1),(3,5,4)]),(0,[(2,1,4)]),(6,[(0,0,2),(0,5,3)]),(1,[(0,1,4)]),(6,[(0,1,3),(3,5,2)])])) (TN (TN (
  TL [(6,[(0,0,1),(3,5,2)]),(1,[(3,0,1)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(7,[]),(1,[(0,0,2)])]) (
  TL [(0,[(0,1,2),(3,5,3)]),(1,[(0,2,4),(3,5,3)]),(0,[(1,2,4)]),(1,[(1,1,2)]),(1,[(1,2,4),(0,5,1)]),(1,[(1,1,2),(0,5,4)]),(0,[(1,2,4),(2,5,1)]),(1,[(1,1,2),(2,5,4)])])) (
  TL [(0,[(2,0,1)]),(0,[(1,0,1)]),(1,[(0,0,4),(1,5,1)]),(6,[(0,1,2),(3,5,0)]),(6,[(0,1,2),(3,5,3)]),(1,[(3,1,4)]),(0,[(0,1,2)]),(6,[(0,0,3)])]))) (TN (TN (TN (
  TL [(0,[(0,0,1),(3,5,4)]),(0,[(0,0,4),(3,5,1)]),(3,[]),(4,[]),(5,[]),(6,[(0,0,1),(0,5,2)]),(0,[(0,0,1)]),(1,[(0,0,4)])]) (
  TL [(6,[(0,2,3)]),(1,[(1,1,4)]),(0,[(1,1,4),(0,5,2)]),(1,[(1,1,4),(0,5,2)]),(0,[(1,1,4),(2,5,2)]),(1,[(1,1,4),(2,5,2)]),(1,[(0,2,4)]),(0,[(0,1,2),(3,5,0)])])) (
  TL [(1,[(2,1,4)]),(0,[(0,2,4)]),(6,[(0,0,2)]),(6,[(0,1,2),(0,0,2)]),(0,[(0,0,4)]),(1,[(1,0,4)]),(9,[]),(10,[])])) (TN (TN (
  TL [(0,[(0,0,2)]),(6,[(0,0,1)]),(6,[(0,0,3),(0,0,1)]),(8,[]),(1,[(0,0,1),(1,5,4)]),(1,[(0,0,1)]),(6,[(0,1,3),(3,5,0)]),(1,[(2,0,4)])]) (
  TL [(0,[(3,2,4)]),(1,[(2,2,4)])])) (
  TL [(6,[(0,0,3),(0,2,3)]),(0,[(1,1,4)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,5,4)]),(11,[]),(1,[(2,1,2)]),(0,[(3,0,2)])])))
noncomputable def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
noncomputable def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s28_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
noncomputable def s28_t : FTabs := ⟨90, s28_cutAt, [(22,4194304),(25,33554432),(35,0x800000000),(23,8388608),(45,0x200000000000),(29,0x20000000),(46,0x400000000000),(30,0x40000000),(27,0x8000000),(39,0x8000000000),(43,0x80000000000),(51,0x8000000000000),(54,0x40000000000000),(57,0x200000000000000),(31,0x80000000),(47,0x800000000000),(62,0x4000000000000000)], 0, s28_kwAt, 2, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s28_st3 (_ : Nat) : List Nat := []
theorem s28_I3 : LevelNF true s28_T 3 0 s28_st3 := by intro j hj; omega
noncomputable def s28_stT4 : BTree (Nat × Nat) := 
  TL [(0x5f00805205e01a,0),(0x8060003002020,0)]
noncomputable def s28_st4 (i : Nat) : List Nat := getW swAt (s28_stT4.get (0,0) i)
noncomputable def s28_hT4 : BTree (List Nat) := 
  TL [[],[]]
noncomputable def s28_h4 (i : Nat) : List Nat := s28_hT4.get [] i
noncomputable def s28_chk4 (j : Nat) : Bool := stOKF true s28_T s28_t 3 0 s28_st3 (s28_st4 j) (s28_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C4 : sp s28_chk4 2 0 := span_ok (by decide +kernel)
theorem s28_I4 : LevelNF true s28_T 4 2 s28_st4 := levelStepF s28_B s28_W s28_I3 s28_C4
noncomputable def s28_stT5 : BTree (Nat × Nat) := TN (TN (
  TL [(0x802a061002001,95),(0x8062002001027,95),(0x8003002001063,95),(0x8062003002011,95),(0x8004061002048,95),(0x6400300202001a,8),(0x65004002001027,95),(0x4003002001066,95)]) (
  TL [(0x800300200106c,95),(0x8069002001054,95),(0x805205e002001,95),(0x800400300206d,95),(0x806f04600106e,95),(0x800406900206d,95)])) (
  TL [(0x800400305e01a,95),(0x805204602001a,95),(0x8067003002020,95),(0x800306802001a,95),(0x806900202001a,95),(0x4060003002001,8),(0x800400200106a,95),(0x800400200106b,95)])
noncomputable def s28_st5 (i : Nat) : List Nat := getW swAt (s28_stT5.get (0,0) i)
noncomputable def s28_hT5 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[28,10242304],[],[],[]])) (
  TL [[0,10242313],[0,10242565],[0,10246413],[],[],[0,0x271841409c5903],[],[]])
noncomputable def s28_h5 (i : Nat) : List Nat := s28_hT5.get [] i
noncomputable def s28_chk5 (j : Nat) : Bool := stOKF true s28_T s28_t 4 2 s28_st4 (s28_st5 j) (s28_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C5 : sp s28_chk5 22 0 := span_ok (by decide +kernel)
theorem s28_I5 : LevelNF true s28_T 5 22 s28_st5 := levelStepF s28_B s28_W s28_I4 s28_C5
noncomputable def s28_stT6 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x6200300200101a,389128),(0x400200101a028,389128),(0x402900200103e,389128),(0x400200103e027,389128),(0x400300203e011,389128),(0x4003002070048,389128),(0x4003002001071,389128),(0x6200300200103e,389128)]) (
  TL [(0x52002046001020,389128),(0x40030020b6001,389128),(0x40030020010b7,389128),(0xb8003002001020,389128),(0x52002046001022,389128),(0x40030020010b9,389128),(0x40030020010ba,389128),(0x204600107f025,389124)])) (
  TL [(0x4003002020048,389128),(0x400300201d05d,389128),(0x4003002049036,389128),(0x9400300200104a,389128),(0x400209500104b,389128),(0x400300204a05d,389128),(0x400303500104a,389128),(0x4003002095036,389128)])) (TN (TN (
  TL [(0x300202001a01c,389128),(0x800300202001a,389246),(0x404600101a07f,389128),(0x4067003002001,389128),(0x4003002001080,389128),(0x4003002001081,389128),(0x4003002001082,389128),(0x400300200701a,389128)]) (
  TL [(0x40ca052002001,389128),(0x40030020010cb,389128),(0x30cc002001025,389124),(0x40030020010cd,389128),(0x40cc052002001,389128),(0xce00300200107f,389124),(0x40030cf002001,389128),(0x30020010d0025,389124)])) (
  TL [(0x40030020010a3,389128),(0x40030020010a4,389128),(0x406900200101d,389128),(0x40030020010a5,389128),(0x40030020010a6,389128),(0x30a7002001020,389128),(0x40030020010a8,389128),(0x4061002001020,389128)]))) (TN (TN (TN (
  TL [(0x4003002001075,389128),(0x76004002001027,389128),(0x400200102701c,389128),(0x4077002001027,389128),(0x300200102b026,389128),(0x4003002001078,389125),(0x4003079002001,389128),(0x7a00300200101a,389128)]) (
  TL [(0x20010200be07f,389123),(0x3002068001020,389128),(0x3069002001020,389128),(0x8069002001020,95),(0x40030020010bf,389128),(0x40030020010c0,389128),(0xb8003002001022,389128),(0x40030020010c1,389128)])) (
  TL [(0x300200102004b,389128),(0x300200104b022,389128),(0x405200200104b,389128),(0x300200109701c,389128),(0x8003002001020,389172),(0x4003002001099,389128),(0x400309a002001,389128),(0x400300200109b,389128)])) (TN (TN (
  TL [(0x400300200108a,389128),(0x400300200108b,389128),(0x400300208c01a,389128),(0x400300201801a,389128),(0x406900200101a,389128),(0x300200101a08d,389128),(0x400300200108e,389128),(0x400300200108f,389128)]) (
  TL [(0x40030020010d8,389128),(0x40030020010d9,389128),(0x40030020010da,389128),(0x40030020010db,389128),(0x40030020010dc,389128),(0x400300200106e,389128),(0x40030020010dd,389128),(0x40690020010a3,389128)])) (
  TL [(0xab052002001020,389128),(0x30020010200ac,389124),(0x40030020200ad,389128),(0x30020010540ae,389128),(0x52002046001054,389128),(0x40030020010af,389128),(0x3052002001054,389128),(0x300200105401c,389128)])))) (TN (TN (TN (TN (
  TL [(0x4002001070028,389128),(0x4003002001028,389128),(0x8004002001028,95),(0x2a00300202001a,389128),(0x7200300200101a,32772),(0x300200102b073,389128),(0x404600101a027,389128),(0x4003002001074,389128)]) (
  TL [(0x305200202005d,389128),(0x400204600105d,389128),(0x8003002001020,389177),(0x30020010200bb,389128),(0x40020460010ad,389128),(0x40030020010bc,389128),(0x40030020010bd,389128),(0x6f003002001020,389128)])) (
  TL [(0x4003002001036,389128),(0x8004003002036,95),(0x3002095001054,389128),(0x400204600104a,389128),(0x3002095001022,389128),(0x400300208601d,389128),(0x3002001097096,389128),(0x4003002001098,389128)])) (TN (TN (
  TL [(0x400300200101a,389221),(0x300200101a083,389124),(0x4003002001084,389128),(0x4003002001085,389128),(0x400300208601a,389128),(0x4087003002001,389128),(0x4003002001088,389128),(0x300200101a089,32772)]) (
  TL [(0x4003052002036,389128),(0x40030020010d1,389128),(0x40030020010d2,389128),(0x40030020010d3,389128),(0x40030020010d4,389128),(0x40030020010d5,389128),(0x40030020010d6,389128),(0x40030020010d7,389128)])) (
  TL [(0x4002001020028,389128),(0x40030020010a9,389128),(0x40030020aa001,389128),(0x4003002011022,389128),(0x4003002011025,389128),(0x400300202005d,389128),(0x4003002046036,389128),(0x40ab00200104a,389128)]))) (TN (TN (TN (
  TL [(0x407b00200101a,389128),(0x300200102c07c,389124),(0x400307b002001,389128),(0x800407b002001,95),(0x300200107d01a,32772),(0x400304601a011,389128),(0x400304602001a,389128),(0x305200202001a,389128)]) (
  TL [(0x520020010c2022,389128),(0x30c3052002001,389128),(0x30020010c4022,389128),(0x40030020010c5,389128),(0x40030020010c6,389128),(0x40030020010c7,389128),(0x40030c8002001,389128),(0x40030020010c9,389128)])) (
  TL [(0x400309c002001,389128),(0x400204600109d,389128),(0x400204601d011,389128),(0x400309e002001,389128),(0x400300200109f,389128),(0x40030020010a0,389128),(0x40030020010a1,389128),(0x40030020010a2,389128)])) (TN (TN (
  TL [(0x400300209001a,389128),(0x400300201d011,389128),(0x6200300200101d,389128),(0x4002049001028,389128),(0x3002049020048,389128),(0x4003002001091,389128),(0x4003002092001,389128),(0x400300109301f,389128)]) (
  TL [(0x6f00300200106e,389128),(0x6f0030020010bc,389128),(0x6f0030020010dd,389128),(0x40030020010de,389128),(0x40030020010df,389128)])) (
  TL [(0x8003002001054,389246),(0x40020010b007f,389128),(0x400204600107f,389297),(0x40030020010b2,389128),(0x40030b3002001,389128),(0x40030020010b4,389128),(0x40030b5002001,389128),(0x400305e002001,389128)]))))
noncomputable def s28_st6 (i : Nat) : List Nat := getW swAt (s28_stT6.get (0,0) i)
noncomputable def s28_hT6 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0,0x271700809c5202],[],[0,0x271480c09c7402],[1,10246664],[1,10254856],[1,10258951],[0xa009008007],[10,0x272500409c7c00,10247170]]) (
  TL [[0,0x273641c09d6a01],[2],[8],[1],[],[8193],[12],[]])) (
  TL [[1],[1],[],[29,10306563],[36865],[28673],[0x24023008007],[1]])) (TN (TN (
  TL [[],[0,0x274244009cf90d],[],[14,0x273c41809ce903,10295569],[],[45059],[],[2]]) (
  TL [[11],[13],[],[],[114699],[],[],[]])) (
  TL [[],[3],[1],[],[],[1],[],[51,10257409]]))) (TN (TN (TN (
  TL [[10],[0,10266898],[9],[69645],[],[0,10271748],[],[]]) (
  TL [[],[0,10287367],[1],[0x3001c00b03d,0x2764b1809d08c5],[],[],[],[]])) (
  TL [[],[],[1],[],[],[],[],[]])) (TN (TN (
  TL [[],[],[2,10289419],[2],[0,10291464],[],[],[45059,10302467]]) (
  TL [[],[],[],[],[],[3],[3],[]])) (
  TL [[47],[],[1],[0,10308096],[],[10],[1],[]])))) (TN (TN (TN (TN (
  TL [[3],[],[],[0,10262803],[0,10264843],[0,10250752],[],[]]) (
  TL [[1],[28674],[11],[1],[],[12290,10322945],[3],[4099,10314754]])) (
  TL [[],[],[40961],[2],[4106],[45057],[0,10306048],[10]])) (TN (TN (
  TL [[45059,0x272d00c09cac02],[],[],[10],[2],[],[13],[]]) (
  TL [[],[8],[],[],[],[],[],[12]])) (
  TL [[],[],[8],[7],[12],[1],[],[51,10310658]]))) (TN (TN (TN (
  TL [[],[0,10271232],[],[],[],[],[0,0x273643c09cca06],[0,0x273643009cea02]]) (
  TL [[],[],[],[],[],[13],[],[]])) (
  TL [[],[2],[],[],[],[8],[],[]])) (TN (TN (
  TL [[2],[1],[29,10261505],[],[],[],[8],[8]]) (
  TL [[0,10324235],[12374,0x275900809da401],[],[],[]])) (
  TL [[0,10311952],[12],[],[],[],[],[],[0xd00c001002,0x275a43c09cc900]]))))
noncomputable def s28_h6 (i : Nat) : List Nat := s28_hT6.get [] i
noncomputable def s28_chk6 (j : Nat) : Bool := stOKF true s28_T s28_t 5 22 s28_st5 (s28_st6 j) (s28_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6_0 : sp s28_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6_1 : sp s28_chk6 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6_2 : sp s28_chk6 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6_3 : sp s28_chk6 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6_4 : sp s28_chk6 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6_5 : sp s28_chk6 29 160 := span_ok (by decide +kernel)
private theorem s28_C6 : sp s28_chk6 189 0 := (range_split s28_C6_0 (range_split s28_C6_1 (range_split s28_C6_2 (range_split s28_C6_3 (range_split s28_C6_4 s28_C6_5)))))
theorem s28_I6 : LevelNF true s28_T 6 189 s28_st6 := levelStepF s28_B s28_W s28_I5 s28_C6
noncomputable def s28_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x300200101a03e,0x5f008004),(0x400300200103e,389128),(0x2900300200101a,0x5f008004),(0x300200101a073,0x5f008004),(0x300200101a027,0x5f008004),(0x4003002001027,389128),(0x300200101a078,0x5f008004),(0x400300200101a,0x5f005008)]) (
  TL [(0x300200102001c,389128),(0x300204600101c,0x5f008004),(0x4003002001020,0x5f0e0008),(0x300200102007f,0x5f008004),(0x8003002001020,389246),(0x400204600107f,389128),(0x40030020010e3,389128),(0x40030e4002001,389128)])) (TN (
  TL [(0x400300200109d,389128),(0x300204600101d,0x5f008004),(0x400204600101d,389128),(0x3002049001022,389128),(0x300204900101d,0x5f008004),(0x300200101d01f,0x5f008004),(0x3002049001025,0x5f008004),(0x305200200101d,0x5f008004)]) (
  TL [(0x4003002001086,389128),(0x40030020010ad,389128),(0x40030020010e9,389128),(0x40030020010ea,389128),(0x4003002001089,8),(0x400300200108c,389128),(0x4003002001018,389128),(0x4003069002001,389128)]))) (TN (TN (
  TL [(0x307700200101a,0x5f008004),(0x400300200101a,0x5f0e0008),(0x300200101a07f,0x5f008004),(0x300200101a026,0x5f008004),(0x300200101d03e,0x5f008004),(0x3002049001048,0x5f008004),(0x4003002001048,389128),(0x300200101d04a,0x5f008004)]) (
  TL [(0xce003002001025,0x5f008004),(0x40030cc002001,389128),(0x30020010e8025,389124),(0x3052002001025,0x5f008004),(0x3077002001025,389124),(0x300200107f025,389124),(0x305200200104a,0x5f008004),(0x305200200105d,0x5f008004)])) (
  TL [(0x3002046001011,0x5f008004),(0x4003002001011,389128),(0x300200102004a,0x5f008004),(0xab003002001020,0x5f008004),(0x30020460010ae,0x5f008004),(0x3002046001054,0x5f008004),(0x4003002001054,389128),(0x4003002001020,0x5f012008)]))) (TN (TN (TN (
  TL [(0x8004003002001,389125),(0x300200101a07c,0x5f008004),(0x400300200107c,389128),(0x300200101a02c,0x5f008004),(0x400300202001a,389128),(0x305200200101a,0x5f008004),(0x400300200101a,0x5f008076),(0x300200101a01c,0x5f008004)]) (
  TL [(0x30020010c2022,0x5f008004),(0x3052002001022,389128),(0x40030020010e5,389128),(0x30020e6001025,389124),(0x30020e7001025,0x5f008004),(0x400300200105c,389128),(0x30ca002001025,0x5f008004),(0x40030ca002001,389128)])) (TN (
  TL [(0x300200101d01c,0x5f008004),(0x400300200101d,0x5f07e008),(0x300204900107f,0x5f008004),(0x400300200100d,389128),(0x40030a7002001,389128),(0x30020010e101f,0x5f008004),(0x300200102001f,389128),(0x300204600103e,0x5f008004)]) (
  TL [(0x8004069002001,95),(0x800300200108d,95),(0x30020010be07f,389124),(0x4003002001090,389128),(0x40030020010eb,389128)]))) (TN (TN (
  TL [(0x400300200104a,389128),(0x400300200101d,0x5f008094),(0x300200101d096,0x5f008004),(0x300204900104b,0x5f008004),(0x400300200104b,389128),(0x400300200101d,0x5f04c008),(0x8004003002001,389196),(0x300200101d09d,0x5f008004)]) (
  TL [(0x400300200105d,389128),(0x4003052002001,0x5f039008),(0x8004003002001,389177),(0x30520020010bb,0x5f008004),(0x40030020010bb,389128),(0x4003002001007,389128),(0x65004003002001,95),(0x4003002001083,95)])) (
  TL [(0x8004003002001,389138),(0x30020010200e2,0x5f008004),(0x40030020010e2,389128),(0x3002046001020,0x5f008004),(0x3002046001022,0x5f008004),(0x3002046001025,0x5f008004),(0x3052002001020,0x5f008004),(0x3052002001020,389128)])))
noncomputable def s28_st7 (i : Nat) : List Nat := getW swAt (s28_stT7.get (0,0) i)
noncomputable def s28_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[83902467,0x271901009c4a04,0x271f02409c6a09],[0x100c00b006005004,57357,0x2728e0409c8b80,0x272a30c09c7b82,0x2734e0c09cb983,0x273d00c09ce3c3],[0xe002001006003,0x274043409c6902,10291480],[0xb01000f,10296330],[33558531,0x2748c2409c7909,10299666],[0x100b00e011001002,0x1200600d00c,0x274e30c09c7b82,0x275673c09d53c3,0x275e34009d6acf,10326992],[0xc01401300d,10328587],[49165,10328324]]) (
  TL [[0x102200103a03000b,0x2101c00302f,0x279232c0a513c2],[0x302700200b,0x28ef03c0a37402],[45059,0x29464140a3d402,0x294e45c0a53405],[0xc00300b01c00d,0x28f70240a4f904,10832665],[0x103c03b00c03000b,192513,0x295623409e58c6,0x295e4400a56890],[0x103e00300200c01c,63,0x294030c0a1d8c0,0x292ea2409e6887,0x2954a480a3e98d],[0x100200500e001003,0x1e03e00d00c00b,0x2964f0c0a468c3],[0x100300203000b022,0x2f00d00c001,0x2968a180a47086,0x296ca1c0a48087]])) (TN (
  TL [[0x100e00b00201c00d,23,0x2874f0c0a1c3c1,10606731],[0xe003002001,0x27f6c1c0a05402],[0x100202d02c001003,30,0x283e30c0a01382,0x28647100a153c3,0x287ab180a1dac4],[0x100100202e00f00b,196655,0x2856f300a108cc],[0,0x287e80409ca901,0x28090040a01b01],[8203,0x28870000a20a00,10501128],[13,0x28910040a23201],[16916491,0x2816c200a17404]]) (
  TL [[0x102200203000b021,0x2f00d00c003001,0x29c8f0409f00c1,0x284631c09f08c6],[0x1022001002025003,0x3e00d00c,0x29ccf0409ef8c1,0x294222c0a368c8],[0x100102f00201c00c,0x5004f03e00b00d,0x29cef0009f28c0],[0x103e02f00101c00c,0xb00d002,0x29d4f0409f28c1,10928781],[0x105103e02f01c00c,82,10434629],[0x100203e00d001003,339979,0x29d8f0409f48c1,0x29dcf0c0a518c3,0x295822c09f68c6],[0x100203000d00100b,245763,0x29e0f0409f50c1,0x29e4f080a248c2,10451142],[0x100103000301c00b,0xd05500203d,0x29e8a040a24881,0x295a20c0a26882,0x29eca180a52086,10829959]]))) (TN (TN (
  TL [[0xe00300c,0x27ccc0809f1a02,0x27d105409d7c03],[33558531,0x27d701409f4905,0x279843409f690b,0x27e445c09f8110,10460183],[114701,10381586],[4107,0x27f100009faa00,0x276302809fcc01],[0x1e006002,0x27fa81009fdc01,0x27290200a00404],[0xf00b002001,0x280242809c9907],[0x100200300b00100f,0x2001f00d00c,0x280630809c9b80,0x2810b1c0a033c2,10504392],[0x2101e00b,0x281d0080a05c01,0x28250280a07a0a]]) (
  TL [[53259],[0x100103e00d00201c,0x300b04400c043,0x2998a040a23881,0x298a3300a66a84,0x29a233c0a683cc,10920594],[0xc00200100d,0x299af200a673c4],[0x2f00b00300d,0x298d0080a6aa02,0x29a50100a64c03],[0x100100304602f00c,253965,10926731],[0x1c00c00300100d,0x292e23c0a69bc4],[0x22001027,0x28ed00c0a6d401,0x2826c200a17404],[0x2200b003001,0x29324280a09908]])) (
  TL [[0x2d001002003,0x278642009c8907,10610953],[0x100300e03400102d,0x400d00c00b002,0x28b630c09c8b80,0x27f631c0a2f3c3,0x28c2b240a2fac8],[0x25010003,0x28cd0080a31c01,0x283d0240a33a09],[0x2f00b001021003,0x28d244c0a33902,10705687],[45095,0x28df03c0a37402],[50339851,0x28dec3c0a0e90f,10717462],[0x1027001035002003,0x3600a00d00c,0x28e6f000a2d8c0,0x28ea23c0a0eb83,0x28f27480a3ba8f,10740434],[0x100b00c00d02f,10744598]]))) (TN (TN (TN (
  TL [[0x101501700100200d,0xb003016,0x276c24009da88d],[0xd01901800c,0x277300c09dc203,0x277501009dba04,10345483],[0x100b00301301400d,94222,0x277f00809debc2,0x278100c09df3c3],[0xc00e00d,0x2776c2c09e0c06],[0x201b00100b010,0x274ce0c09cf983,0x278a32c09e2386,0x2792a3c09e388f,0x279cb4809e59d2],[0,0x279e80809ca902,0x274f00809e8b02,0x279043809e390a],[0x200100b003,0x275900c09d5c02,0x27ab01009e9904,0x27b043c09eb90a,0x27b6c6409ec919],[50335755,0x27c100009eea00,0x275b02409f0c01,10373391]]) (
  TL [[45059,0x296d00c0a5ba00,0x29724580a5ac0a],[0x101c00302202f00b,196609,0x284222c0a5d9c2,0x29222300a5ea8b,10865292],[0x100d01c01300100c,0x1903e00202f],[0x100102f00204000c,0x3e01c00d],[0x100c00200d],[0x100300c04100100d,0x1800200b,0x2980f080a238c2,0x2984f0c0a4a8c3],[0x100c00300d],[0x100c03e00d01c001,0x300b04200202a,0x2988a180a4b086,0x2990f300a630cc,10897615]])) (TN (
  TL [[0x2200100b,0x285f0280a11c01],[12299,0x28990140a24905,10643732],[114701],[0x100300f03001000b,0xd00c002001,0x28a0f080a218c2],[0x100200300102700b,0x2f03000d00c,0x28a4a040a21881,10655875],[45059,10660352],[0x100f00103203000b,0x1000202f,10656707],[0x2d012001,0x28b08100a05402,0x2722c1c0a2d404]]) (
  TL [[0x103d03000d01c00b,94293,0x29ee10409f8840,0x295e2080a7d241,0x29fc9140a7e045],[0x105703001c00b003,94296,10459205],[0x100c01c00b00300d,47,0x295423c0a5488d],[0x100203000c01c00b,241665,0x2a00f0409fc0c1,10471622],[0x102f00100200c003,62,0x2a04f0409fb8c1]]))) (TN (TN (
  TL [[0x100c025021002022,155661,0x272a3040a09b80,0x2830e040a0a981,0x28390040a0d3c1,0x2824e0c0a0f382,0x2844a2c0a0f88b],[151563,10516739],[45090,0x284b0280a11c01],[3,0x284cc380a0890e],[0x100302700b001002,0x2900902800d00c,0x2850f000a018c0,0x28522200a08b82,0x285a33c0a15a88,10585039],[0xc00d01c],[0x101700100301c00d,45058,0x28682240a19086,10596496],[0xd02a00c01c]]) (
  TL [[0x100300b002001022,0x704800d00c,0x27a23040a09b80,0x281631c0a6e3c1,0x293622c0a318c8,10875531],[0x100c00d00300b01c,47],[0x101700300b01c00d,33558575,0x29ba2100a4e882,0x29bc2240a4f086],[0xd02f00c01c],[0x100e00200101c00d,192535,0x29c0f040a6fbc0,0x294022c0a4f888],[0x100203000b001003,0x3a00d00c,0x29c4f0409e98c1,10401990],[0x104b03000c00b003,76,10405952],[0x103001c00d00b003,0x4e04d017,10410053]])) (
  TL [[0x100200100b02f00d,94211,0x29022340a40089],[0xd03700c02f],[0x100e00300202f00d,23,0x290af080a423c1],[45059,0x290e80409ca901,0x28b90040a2db01,0x278a4200a0f903,0x29124580a1010f],[16789515,0x291d0040a46201,0x28bec1c0a48403,0x29224580a1090f],[0xc00100300d,0x292d0040a4a201,0x28c2c1c0a1d903,10795799],[0x102200b003,0x28c6c200a3b403],[0x103902200300100b,192540,0x28e4e0c0a34983,0x2932b1c09e38c6,0x2938a2c0a1008b,0x2924a300a4488c,0x293eb400a4e9d0]])))
noncomputable def s28_h7 (i : Nat) : List Nat := s28_hT7.get [] i
noncomputable def s28_chk7 (j : Nat) : Bool := stOKF true s28_T s28_t 6 189 s28_st6 (s28_st7 j) (s28_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7_0 : sp s28_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7_1 : sp s28_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7_2 : sp s28_chk7 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7_3 : sp s28_chk7 13 96 := span_ok (by decide +kernel)
private theorem s28_C7 : sp s28_chk7 109 0 := (range_split s28_C7_0 (range_split s28_C7_1 (range_split s28_C7_2 s28_C7_3)))
theorem s28_I7 : LevelNF true s28_T 7 109 s28_st7 := levelStepF s28_B s28_W s28_I6 s28_C7
noncomputable def s28_stT8 : BTree (Nat × Nat) := TN (
  TL [(0x400300200101a,389128),(0x400300200101d,389128),(0x400300200101f,389128),(0x4003002001020,389128),(0x4003002001022,389128),(0x4003002001023,389128),(0x4003002001025,389128),(0x4003052002001,389128)]) (
  TL [(0x76004003002001,389128),(0x400300200101c,389128),(0x4003077002001,389128),(0x8004003002001,389344),(0x400300200107f,389128),(0x4003002001026,389128)])
noncomputable def s28_st8 (i : Nat) : List Nat := getW swAt (s28_stT8.get (0,0) i)
noncomputable def s28_hT8 : BTree (List Nat) := TN (
  TL [[0x100b00301a002001,12,0x271630809c4842,0x272090809c6942,0x2726f0809c8b42,0x271830c09c5043,0x271e90c09c7143,0x2728f0c09c9343,0x272e51009ca844,0x273691009cc9c4,0x273ed1009ceac4,0x274432c09d08c8,0x274a53c09d184f,0x2750d3c09d3a4f,0x275654009d4850,0x2760d4009d6a50,0x275854809d5052,0x275ed4809d7252],[0x101e00302b01c001,155659,0x271630409d8841,0x276cf0409da341,0x277230c09db843,0x277a90c09dd943,0x2784f0c09e0343,0x278a71009e1944,0x2792b1009e3a44,0x279a22c09e584b,0x27a213009e828b,0x27ac93409e9a4c,0x27b293c09eb84f,0x27bc94809ed952],[0x100103002f00200b,0x3100e003,0x27c2f0809efbc0,0x27c691c09e9847,10430600],[0x101000b02f038001,0x1b030003,0x271830409f4041,0x27d8f0409f5341,0x277230809f6842,0x27e490809f7942,0x27ecf0809fa342,0x27f271009fb944,0x27fab1009fda44,0x27fe12c09d08c6,0x27981300a0124b,0x27caa3009e708c,0x280a13c0a0224d,0x2812a3c0a0388f,0x281a5400a0634f,0x28227480a07a50,10527442],[0x100203002f00100b,0x2000e003,0x282ef080a0b3c1,0x283292c0a0084b,0x283623c09e788c],[0x103e02f01c00100c,0xe00b003002,0x2840a340a0f3c1],[0x101c01300c00100d,0x3e04502f,0x2842d0409ce8c1,0x27923080a123c1,0x284ef080a12b42,0x2852d0c09fe8c3,0x280612c0a163c3,0x283e23409ea84c,0x285e13c0a16a8d,0x2866a400a18890],[0x100300b02702201c,0x3003e02f049,0x286a10409d1840,0x286e90409dc881,0x27ae1080a1ca81,0x280e20c0a02843,0x285e9100a0da83,0x27742180a1b046,0x2874a180a1c246,0x281021c0a03047,0x27b01200a0e287,0x28765340a18249,0x287e9340a1e9cd,10619597]]) (
  TL [[0x103a03001c00b003,0xc00200104a,0x288620c09d2840,0x288a4480a22088,10631954],[0x103002f00301c00b,0x1049002001029021,14,0x2898f040a24bc0,0x27b211c09d3846,0x281612c0a04888],[0x100303e01c02f00c,0x100b00200104402a,106510,0x289ca0409d4840,0x28a0a180a18a84,10654734],[0x105303e00d00c003,0x100b00200102f054,28,0x281a10809d5840,0x28242180a29884,0x28ac22409ee047,0x28b44400a2c090,10673168],[0x100303e00c00d01c,0x100200102f05903f,11,0x27fc30409e48c0,0x275a1180a208c3,0x2866a240a07848,0x27ba1300a0988b,10676882],[0x100103001c00c00b,0x5a03b00e003002,0x28c4f040a2fbc0,10319942]])
noncomputable def s28_h8 (i : Nat) : List Nat := s28_hT8.get [] i
noncomputable def s28_chk8 (j : Nat) : Bool := stOKF true s28_T s28_t 7 109 s28_st7 (s28_st8 j) (s28_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8 : sp s28_chk8 14 0 := span_ok (by decide +kernel)
theorem s28_I8 : LevelNF true s28_T 8 14 s28_st8 := levelStepF s28_B s28_W s28_I7 s28_C8
noncomputable def s28_stT9 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,95)]
noncomputable def s28_st9 (i : Nat) : List Nat := getW swAt (s28_stT9.get (0,0) i)
noncomputable def s28_hT9 : BTree (List Nat) := 
  TL [[33558599,0x271610409c4840,0x271e10809c7241,0x272610c09c8a42,0x272011409caa43,0x271811809c9245,0x272811c09c6a46,0x272e12409cb247,0x273692409cc949,0x273a12809ce349,0x274292809cf94a,0x273c13009d234a,0x274493009d014c,10296140]]
noncomputable def s28_h9 (i : Nat) : List Nat := s28_hT9.get [] i
noncomputable def s28_chk9 (j : Nat) : Bool := stOKF true s28_T s28_t 8 14 s28_st8 (s28_st9 j) (s28_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9 : sp s28_chk9 1 0 := span_ok (by decide +kernel)
theorem s28_I9 : LevelNF true s28_T 9 1 s28_st9 := levelStepF s28_B s28_W s28_I8 s28_C9
theorem s28_L : LowN true s28_R s28_T 10 := lowSearchF s28_B s28_I9 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xfaaafaa8f8a8a8a8 0xfaaac888f8888888
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,14,46),(6,5,69)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0x3333333333333333,10,[0, 2, 3, 5, 4, 6]) := mkSlice (w:=0) s0_B s28_B s28_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,10,[0,2,3,5,4,6])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 1, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt (_ : Nat) : List Nat := []
noncomputable def s0_t : FTabs := ⟨1, s0_cutAt, [(28,0x10000000),(3,8),(46,0x400000000000),(69,mk128 32 0),(49,0x2000000000000),(7,128),(11,2048),(19,524288),(29,0x20000000),(30,0x40000000),(35,0x800000000),(67,mk128 8 0),(105,mk128 0x20000000000 0),(92,mk128 0x10000000 0),(77,mk128 8192 0),(85,mk128 2097152 0),(101,mk128 0x2000000000 0),(108,mk128 0x100000000000 0)], 0, s0_kwAt, 0, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s0_st9 (_ : Nat) : List Nat := []
theorem s0_I9 : LevelNF true s0_T 9 0 s0_st9 := by intro j hj; omega
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,966751)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 0 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10 : sp s0_chk10 1 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s90_T : Nat := dup64 0xeac8e888eac00000
def s90_R : List Nat := [0, 1, 2, 3, 4, 5]
def s90_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22),(5,3,35)]
theorem s90_B : baseOK s90_T s90_R s90_E = true := by decide +kernel
theorem s90_L : LowN false s90_R s90_T 10 := lower_down s28_L

def s80_T : Nat := dup64 0xeee0eac0eee0eac0
def s80_R : List Nat := [0, 1, 2, 3, 4]
def s80_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s80_B : baseOK s80_T s80_R s80_E = true := by decide +kernel
theorem s80_L : LowN false s80_R s80_T 7 := lower_down s18_L

def s104_T : Nat := dup64 0xeae8ea00eae8ea00
def s104_R : List Nat := [0, 1, 2, 3, 4]
def s104_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s104_B : baseOK s104_T s104_R s104_E = true := by decide +kernel
theorem s104_L : LowN false s104_R s104_T 6 := lower_down s30_L

def s48_T : Nat := dup64 0xeeeaece8eeeaec00
def s48_R : List Nat := [0, 1, 2, 3, 4, 5]
def s48_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,1,17),(5,3,35)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_S0 : SliceN true s48_R s48_T (dup64 0xffffffff,7,[0, 1, 3, 4, 2]) := mkSlice (w:=0) s48_B s18_B s18_L (by decide +kernel)
def s48_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,7,[0,1,3,4,2])
  | _ => (0,0,[])
theorem s48_Y : ∀ i < 1, SliceN true s48_R s48_T (s48_zAt i) := by
  intro i hi; interval_cases i
  · exact s48_S0
noncomputable def s48_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s48_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s48_cT.get (0,[]) i
noncomputable def s48_cutAt (i : Nat) : CutV := mkCutF true s48_zAt (s48_cAt i)
noncomputable def s48_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s48_permAt (_ : Nat) : List Nat := []
noncomputable def s48_t : FTabs := ⟨1, s48_cutAt, [(10,1024),(13,8192),(17,131072),(35,0x800000000),(22,4194304),(11,2048),(37,0x2000000000),(19,524288),(14,16384),(21,2097152),(25,33554432),(26,67108864),(38,0x4000000000),(42,0x40000000000),(49,0x2000000000000)], 0, s48_kwAt, 0, s48_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s48_W : FTabsP true s48_R s48_T s48_t :=
  ⟨cutsGoodF s48_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s48_T (s48_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s48_T (s48_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s48_st6 (_ : Nat) : List Nat := []
theorem s48_I6 : LevelNF true s48_T 6 0 s48_st6 := by intro j hj; omega
noncomputable def s48_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,95)]
noncomputable def s48_st7 (i : Nat) : List Nat := getW swAt (s48_stT7.get (0,0) i)
noncomputable def s48_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s48_h7 (i : Nat) : List Nat := s48_hT7.get [] i
noncomputable def s48_chk7 (j : Nat) : Bool := stOKF true s48_T s48_t 6 0 s48_st6 (s48_st7 j) (s48_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s48_C7 : sp s48_chk7 1 0 := span_ok (by decide +kernel)
theorem s48_I7 : LevelNF true s48_T 7 1 s48_st7 := levelStepF s48_B s48_W s48_I6 s48_C7
theorem s48_L : LowN true s48_R s48_T 8 := lowSearchF s48_B s48_I7 (by omega) (by decide +kernel)

def s101_T : Nat := dup64 0xeeeaece8eeeaec00
def s101_R : List Nat := [0, 1, 2, 3, 4, 5]
def s101_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,1,17),(5,3,35)]
theorem s101_B : baseOK s101_T s101_R s101_E = true := by decide +kernel
theorem s101_L : LowN false s101_R s101_T 8 := lower_down s48_L

def s58_T : Nat := dup64 0xeaeaeae8eaeaeae8
def s58_R : List Nat := [0, 1, 2, 3, 4]
def s58_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s58_B : baseOK s58_T s58_R s58_E = true := by decide +kernel
theorem s58_S0 : SliceN true s58_R s58_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s58_B s33_B s33_L (by decide +kernel)
def s58_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s58_Y : ∀ i < 1, SliceN true s58_R s58_T (s58_zAt i) := by
  intro i hi; interval_cases i
  · exact s58_S0
noncomputable def s58_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s58_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s58_cT.get (0,[]) i
noncomputable def s58_cutAt (i : Nat) : CutV := mkCutF true s58_zAt (s58_cAt i)
noncomputable def s58_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s58_permAt (_ : Nat) : List Nat := []
noncomputable def s58_t : FTabs := ⟨1, s58_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(14,16384),(22,4194304)], 0, s58_kwAt, 0, s58_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s58_W : FTabsP true s58_R s58_T s58_t :=
  ⟨cutsGoodF s58_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s58_T (s58_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s58_T (s58_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s58_st4 (_ : Nat) : List Nat := []
theorem s58_I4 : LevelNF true s58_T 4 0 s58_st4 := by intro j hj; omega
noncomputable def s58_stT5 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s58_st5 (i : Nat) : List Nat := getW swAt (s58_stT5.get (0,0) i)
noncomputable def s58_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s58_h5 (i : Nat) : List Nat := s58_hT5.get [] i
noncomputable def s58_chk5 (j : Nat) : Bool := stOKF true s58_T s58_t 4 0 s58_st4 (s58_st5 j) (s58_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s58_C5 : sp s58_chk5 1 0 := span_ok (by decide +kernel)
theorem s58_I5 : LevelNF true s58_T 5 1 s58_st5 := levelStepF s58_B s58_W s58_I4 s58_C5
theorem s58_L : LowN true s58_R s58_T 6 := lowSearchF s58_B s58_I5 (by omega) (by decide +kernel)

def s119_T : Nat := dup64 0xeaeaeae8eaeaeae8
def s119_R : List Nat := [0, 1, 2, 3, 4]
def s119_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s119_B : baseOK s119_T s119_R s119_E = true := by decide +kernel
theorem s119_L : LowN false s119_R s119_T 6 := lower_down s58_L

def s61_T : Nat := dup64 0xeaeaeaaaeac8e888
def s61_R : List Nat := [0, 1, 2, 3, 4, 5]
def s61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22),(5,1,33)]
theorem s61_B : baseOK s61_T s61_R s61_E = true := by decide +kernel
theorem s61_S0 : SliceN true s61_R s61_T (dup64 0xffffffff,8,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s61_B s38_B s38_L (by decide +kernel)
def s61_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,8,[0,1,2,3,4])
  | _ => (0,0,[])
theorem s61_Y : ∀ i < 1, SliceN true s61_R s61_T (s61_zAt i) := by
  intro i hi; interval_cases i
  · exact s61_S0
noncomputable def s61_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s61_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s61_cT.get (0,[]) i
noncomputable def s61_cutAt (i : Nat) : CutV := mkCutF true s61_zAt (s61_cAt i)
noncomputable def s61_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s61_permAt (_ : Nat) : List Nat := []
noncomputable def s61_t : FTabs := ⟨1, s61_cutAt, [(3,8),(13,8192),(22,4194304),(33,0x200000000),(14,16384),(25,33554432),(7,128),(11,2048),(19,524288),(46,0x400000000000),(37,0x2000000000),(41,0x20000000000),(49,0x2000000000000),(54,0x40000000000000)], 0, s61_kwAt, 0, s61_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s61_W : FTabsP true s61_R s61_T s61_t :=
  ⟨cutsGoodF s61_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s61_T (s61_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s61_T (s61_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s61_st7 (_ : Nat) : List Nat := []
theorem s61_I7 : LevelNF true s61_T 7 0 s61_st7 := by intro j hj; omega
noncomputable def s61_stT8 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,95)]
noncomputable def s61_st8 (i : Nat) : List Nat := getW swAt (s61_stT8.get (0,0) i)
noncomputable def s61_hT8 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s61_h8 (i : Nat) : List Nat := s61_hT8.get [] i
noncomputable def s61_chk8 (j : Nat) : Bool := stOKF true s61_T s61_t 7 0 s61_st7 (s61_st8 j) (s61_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s61_C8 : sp s61_chk8 1 0 := span_ok (by decide +kernel)
theorem s61_I8 : LevelNF true s61_T 8 1 s61_st8 := levelStepF s61_B s61_W s61_I7 s61_C8
theorem s61_L : LowN true s61_R s61_T 9 := lowSearchF s61_B s61_I8 (by omega) (by decide +kernel)

def s122_T : Nat := dup64 0xeaeaeaaaeac8e888
def s122_R : List Nat := [0, 1, 2, 3, 4, 5]
def s122_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22),(5,1,33)]
theorem s122_B : baseOK s122_T s122_R s122_E = true := by decide +kernel
theorem s122_L : LowN false s122_R s122_T 9 := lower_down s61_L

def s52_T : Nat := dup64 0xeaeaeac8eaeaeac0
def s52_R : List Nat := [0, 1, 2, 3, 4, 5]
def s52_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,3,35)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_S0 : SliceN true s52_R s52_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s52_B s36_B s36_L (by decide +kernel)
def s52_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4,5])
  | _ => (0,0,[])
theorem s52_Y : ∀ i < 1, SliceN true s52_R s52_T (s52_zAt i) := by
  intro i hi; interval_cases i
  · exact s52_S0
noncomputable def s52_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s52_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s52_cT.get (0,[]) i
noncomputable def s52_cutAt (i : Nat) : CutV := mkCutF true s52_zAt (s52_cAt i)
noncomputable def s52_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s52_permAt (_ : Nat) : List Nat := []
noncomputable def s52_t : FTabs := ⟨1, s52_cutAt, [(6,64),(9,512),(17,131072),(35,0x800000000),(7,128)], 0, s52_kwAt, 0, s52_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_W : FTabsP true s52_R s52_T s52_t :=
  ⟨cutsGoodF s52_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s52_T (s52_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s52_T (s52_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s52_st4 (_ : Nat) : List Nat := []
theorem s52_I4 : LevelNF true s52_T 4 0 s52_st4 := by intro j hj; omega
noncomputable def s52_stT5 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,95)]
noncomputable def s52_st5 (i : Nat) : List Nat := getW swAt (s52_stT5.get (0,0) i)
noncomputable def s52_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s52_h5 (i : Nat) : List Nat := s52_hT5.get [] i
noncomputable def s52_chk5 (j : Nat) : Bool := stOKF true s52_T s52_t 4 0 s52_st4 (s52_st5 j) (s52_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C5 : sp s52_chk5 1 0 := span_ok (by decide +kernel)
theorem s52_I5 : LevelNF true s52_T 5 1 s52_st5 := levelStepF s52_B s52_W s52_I4 s52_C5
theorem s52_L : LowN true s52_R s52_T 6 := lowSearchF s52_B s52_I5 (by omega) (by decide +kernel)

def s113_T : Nat := dup64 0xeaeaeac8eaeaeac0
def s113_R : List Nat := [0, 1, 2, 3, 4, 5]
def s113_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,3,35)]
theorem s113_B : baseOK s113_T s113_R s113_E = true := by decide +kernel
theorem s113_L : LowN false s113_R s113_T 6 := lower_down s52_L

def s102_T : Nat := dup64 0xeac8eac0eac8eac0
def s102_R : List Nat := [0, 1, 2, 3, 4]
def s102_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s102_B : baseOK s102_T s102_R s102_E = true := by decide +kernel
theorem s102_L : LowN false s102_R s102_T 5 := lower_down s36_L

def s54_T : Nat := dup64 0xeaaac888eaaac000
def s54_R : List Nat := [0, 1, 2, 3, 4, 5]
def s54_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17),(5,3,35)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_S0 : SliceN true s54_R s54_T (dup64 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s54_B s36_B s36_L (by decide +kernel)
def s54_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,5,[0,1,3,4,5])
  | _ => (0,0,[])
theorem s54_Y : ∀ i < 1, SliceN true s54_R s54_T (s54_zAt i) := by
  intro i hi; interval_cases i
  · exact s54_S0
noncomputable def s54_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s54_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s54_cT.get (0,[]) i
noncomputable def s54_cutAt (i : Nat) : CutV := mkCutF true s54_zAt (s54_cAt i)
noncomputable def s54_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s54_permAt (_ : Nat) : List Nat := []
noncomputable def s54_t : FTabs := ⟨1, s54_cutAt, [(14,16384),(17,131072),(35,0x800000000),(15,32768)], 0, s54_kwAt, 0, s54_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s54_W : FTabsP true s54_R s54_T s54_t :=
  ⟨cutsGoodF s54_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s54_T (s54_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s54_T (s54_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s54_st4 (_ : Nat) : List Nat := []
theorem s54_I4 : LevelNF true s54_T 4 0 s54_st4 := by intro j hj; omega
noncomputable def s54_stT5 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,95)]
noncomputable def s54_st5 (i : Nat) : List Nat := getW swAt (s54_stT5.get (0,0) i)
noncomputable def s54_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s54_h5 (i : Nat) : List Nat := s54_hT5.get [] i
noncomputable def s54_chk5 (j : Nat) : Bool := stOKF true s54_T s54_t 4 0 s54_st4 (s54_st5 j) (s54_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s54_C5 : sp s54_chk5 1 0 := span_ok (by decide +kernel)
theorem s54_I5 : LevelNF true s54_T 5 1 s54_st5 := levelStepF s54_B s54_W s54_I4 s54_C5
theorem s54_L : LowN true s54_R s54_T 6 := lowSearchF s54_B s54_I5 (by omega) (by decide +kernel)

def s115_T : Nat := dup64 0xeaaac888eaaac000
def s115_R : List Nat := [0, 1, 2, 3, 4, 5]
def s115_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17),(5,3,35)]
theorem s115_B : baseOK s115_T s115_R s115_E = true := by decide +kernel
theorem s115_L : LowN false s115_R s115_T 6 := lower_down s54_L

def s49_T : Nat := dup64 0xeeeaece8eeeaece8
def s49_R : List Nat := [0, 1, 2, 3, 4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_S0 : SliceN true s49_R s49_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s49_B s33_B s33_L (by decide +kernel)
def s49_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s49_Y : ∀ i < 1, SliceN true s49_R s49_T (s49_zAt i) := by
  intro i hi; interval_cases i
  · exact s49_S0
noncomputable def s49_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s49_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s49_cT.get (0,[]) i
noncomputable def s49_cutAt (i : Nat) : CutV := mkCutF true s49_zAt (s49_cAt i)
noncomputable def s49_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s49_permAt (_ : Nat) : List Nat := []
noncomputable def s49_t : FTabs := ⟨1, s49_cutAt, [(3,8),(5,32),(10,1024),(17,131072),(6,64),(13,8192),(22,4194304),(25,33554432),(26,67108864)], 0, s49_kwAt, 0, s49_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s49_W : FTabsP true s49_R s49_T s49_t :=
  ⟨cutsGoodF s49_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s49_T (s49_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s49_T (s49_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s49_st4 (_ : Nat) : List Nat := []
theorem s49_I4 : LevelNF true s49_T 4 0 s49_st4 := by intro j hj; omega
noncomputable def s49_stT5 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s49_st5 (i : Nat) : List Nat := getW swAt (s49_stT5.get (0,0) i)
noncomputable def s49_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s49_h5 (i : Nat) : List Nat := s49_hT5.get [] i
noncomputable def s49_chk5 (j : Nat) : Bool := stOKF true s49_T s49_t 4 0 s49_st4 (s49_st5 j) (s49_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s49_C5 : sp s49_chk5 1 0 := span_ok (by decide +kernel)
theorem s49_I5 : LevelNF true s49_T 5 1 s49_st5 := levelStepF s49_B s49_W s49_I4 s49_C5
theorem s49_L : LowN true s49_R s49_T 6 := lowSearchF s49_B s49_I5 (by omega) (by decide +kernel)

def s108_T : Nat := dup64 0xeeeaece8eeeaece8
def s108_R : List Nat := [0, 1, 2, 3, 4]
def s108_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s108_B : baseOK s108_T s108_R s108_E = true := by decide +kernel
theorem s108_L : LowN false s108_R s108_T 6 := lower_down s49_L

def s51_T : Nat := dup64 0xeaaae888eaaae888
def s51_R : List Nat := [0, 1, 2, 3, 4]
def s51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_S0 : SliceN true s51_R s51_T (dup64 0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s51_B s33_B s33_L (by decide +kernel)
def s51_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | _ => (0,0,[])
theorem s51_Y : ∀ i < 1, SliceN true s51_R s51_T (s51_zAt i) := by
  intro i hi; interval_cases i
  · exact s51_S0
noncomputable def s51_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s51_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s51_cT.get (0,[]) i
noncomputable def s51_cutAt (i : Nat) : CutV := mkCutF true s51_zAt (s51_cAt i)
noncomputable def s51_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s51_permAt (_ : Nat) : List Nat := []
noncomputable def s51_t : FTabs := ⟨1, s51_cutAt, [(3,8),(13,8192),(17,131072),(14,16384),(7,128),(11,2048),(30,0x40000000),(21,2097152),(25,33554432)], 0, s51_kwAt, 0, s51_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s51_W : FTabsP true s51_R s51_T s51_t :=
  ⟨cutsGoodF s51_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s51_T (s51_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s51_T (s51_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s51_st4 (_ : Nat) : List Nat := []
theorem s51_I4 : LevelNF true s51_T 4 0 s51_st4 := by intro j hj; omega
noncomputable def s51_stT5 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s51_st5 (i : Nat) : List Nat := getW swAt (s51_stT5.get (0,0) i)
noncomputable def s51_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s51_h5 (i : Nat) : List Nat := s51_hT5.get [] i
noncomputable def s51_chk5 (j : Nat) : Bool := stOKF true s51_T s51_t 4 0 s51_st4 (s51_st5 j) (s51_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s51_C5 : sp s51_chk5 1 0 := span_ok (by decide +kernel)
theorem s51_I5 : LevelNF true s51_T 5 1 s51_st5 := levelStepF s51_B s51_W s51_I4 s51_C5
theorem s51_L : LowN true s51_R s51_T 6 := lowSearchF s51_B s51_I5 (by omega) (by decide +kernel)

def s112_T : Nat := dup64 0xeaaae888eaaae888
def s112_R : List Nat := [0, 1, 2, 3, 4]
def s112_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
theorem s112_B : baseOK s112_T s112_R s112_E = true := by decide +kernel
theorem s112_L : LowN false s112_R s112_T 6 := lower_down s51_L

def s53_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s53_R : List Nat := [0, 1, 2, 3, 4]
def s53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_S0 : SliceN true s53_R s53_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s53_B s37_B s37_L (by decide +kernel)
def s53_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2,4])
  | _ => (0,0,[])
theorem s53_Y : ∀ i < 1, SliceN true s53_R s53_T (s53_zAt i) := by
  intro i hi; interval_cases i
  · exact s53_S0
noncomputable def s53_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s53_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s53_cT.get (0,[]) i
noncomputable def s53_cutAt (i : Nat) : CutV := mkCutF true s53_zAt (s53_cAt i)
noncomputable def s53_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s53_permAt (_ : Nat) : List Nat := []
noncomputable def s53_t : FTabs := ⟨1, s53_cutAt, [(3,8),(6,64),(9,512),(17,131072)], 0, s53_kwAt, 0, s53_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_W : FTabsP true s53_R s53_T s53_t :=
  ⟨cutsGoodF s53_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s53_T (s53_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s53_T (s53_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s53_st3 (_ : Nat) : List Nat := []
theorem s53_I3 : LevelNF true s53_T 3 0 s53_st3 := by intro j hj; omega
noncomputable def s53_stT4 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s53_st4 (i : Nat) : List Nat := getW swAt (s53_stT4.get (0,0) i)
noncomputable def s53_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s53_h4 (i : Nat) : List Nat := s53_hT4.get [] i
noncomputable def s53_chk4 (j : Nat) : Bool := stOKF true s53_T s53_t 3 0 s53_st3 (s53_st4 j) (s53_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C4 : sp s53_chk4 1 0 := span_ok (by decide +kernel)
theorem s53_I4 : LevelNF true s53_T 4 1 s53_st4 := levelStepF s53_B s53_W s53_I3 s53_C4
theorem s53_L : LowN true s53_R s53_T 5 := lowSearchF s53_B s53_I4 (by omega) (by decide +kernel)

def s114_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s114_R : List Nat := [0, 1, 2, 3, 4]
def s114_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s114_B : baseOK s114_T s114_R s114_E = true := by decide +kernel
theorem s114_L : LowN false s114_R s114_T 5 := lower_down s53_L

def s17_T : Nat := dup64 0xfefefeaafeeefaaa
def s17_R : List Nat := [0, 1, 2, 3, 4, 5]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,10,42)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (dup64 0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s17_B s18_B s18_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,7,[1,2,3,4,5])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 1, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
noncomputable def s17_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s17_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s17_cT.get (0,[]) i
noncomputable def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
noncomputable def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s17_permAt (_ : Nat) : List Nat := []
noncomputable def s17_t : FTabs := ⟨1, s17_cutAt, [(12,4096),(18,262144),(1,2),(42,0x40000000000),(52,0x10000000000000),(14,16384),(22,4194304),(26,67108864),(28,0x10000000),(3,8),(5,32),(9,512),(17,131072),(33,0x200000000),(44,0x100000000000),(50,0x4000000000000)], 0, s17_kwAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st6 (_ : Nat) : List Nat := []
theorem s17_I6 : LevelNF true s17_T 6 0 s17_st6 := by intro j hj; omega
noncomputable def s17_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,95)]
noncomputable def s17_st7 (i : Nat) : List Nat := getW swAt (s17_stT7.get (0,0) i)
noncomputable def s17_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s17_h7 (i : Nat) : List Nat := s17_hT7.get [] i
noncomputable def s17_chk7 (j : Nat) : Bool := stOKF true s17_T s17_t 6 0 s17_st6 (s17_st7 j) (s17_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C7 : sp s17_chk7 1 0 := span_ok (by decide +kernel)
theorem s17_I7 : LevelNF true s17_T 7 1 s17_st7 := levelStepF s17_B s17_W s17_I6 s17_C7
theorem s17_L : LowN true s17_R s17_T 8 := lowSearchF s17_B s17_I7 (by omega) (by decide +kernel)

def s79_T : Nat := dup64 0xfefefeaafeeefaaa
def s79_R : List Nat := [0, 1, 2, 3, 4, 5]
def s79_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,10,42)]
theorem s79_B : baseOK s79_T s79_R s79_E = true := by decide +kernel
theorem s79_L : LowN false s79_R s79_T 8 := lower_down s17_L

def s56_T : Nat := dup64 0xeaaac888eaaac888
def s56_R : List Nat := [0, 1, 2, 3, 4]
def s56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s56_B : baseOK s56_T s56_R s56_E = true := by decide +kernel
theorem s56_S0 : SliceN true s56_R s56_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) s56_B s37_B s37_L (by decide +kernel)
def s56_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s56_Y : ∀ i < 1, SliceN true s56_R s56_T (s56_zAt i) := by
  intro i hi; interval_cases i
  · exact s56_S0
noncomputable def s56_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s56_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s56_cT.get (0,[]) i
noncomputable def s56_cutAt (i : Nat) : CutV := mkCutF true s56_zAt (s56_cAt i)
noncomputable def s56_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s56_permAt (_ : Nat) : List Nat := []
noncomputable def s56_t : FTabs := ⟨1, s56_cutAt, [(3,8),(14,16384),(17,131072),(7,128),(11,2048)], 0, s56_kwAt, 0, s56_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s56_W : FTabsP true s56_R s56_T s56_t :=
  ⟨cutsGoodF s56_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s56_T (s56_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s56_T (s56_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s56_st3 (_ : Nat) : List Nat := []
theorem s56_I3 : LevelNF true s56_T 3 0 s56_st3 := by intro j hj; omega
noncomputable def s56_stT4 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s56_st4 (i : Nat) : List Nat := getW swAt (s56_stT4.get (0,0) i)
noncomputable def s56_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s56_h4 (i : Nat) : List Nat := s56_hT4.get [] i
noncomputable def s56_chk4 (j : Nat) : Bool := stOKF true s56_T s56_t 3 0 s56_st3 (s56_st4 j) (s56_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s56_C4 : sp s56_chk4 1 0 := span_ok (by decide +kernel)
theorem s56_I4 : LevelNF true s56_T 4 1 s56_st4 := levelStepF s56_B s56_W s56_I3 s56_C4
theorem s56_L : LowN true s56_R s56_T 5 := lowSearchF s56_B s56_I4 (by omega) (by decide +kernel)

def s117_T : Nat := dup64 0xeaaac888eaaac888
def s117_R : List Nat := [0, 1, 2, 3, 4]
def s117_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s117_B : baseOK s117_T s117_R s117_E = true := by decide +kernel
theorem s117_L : LowN false s117_R s117_T 5 := lower_down s56_L

def s42_T : Nat := dup64 0xeeeaeeeaeeeae0c0
def s42_R : List Nat := [0, 1, 2, 3, 4, 5]
def s42_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,1,17),(5,1,33)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
theorem s42_S0 : SliceN true s42_R s42_T (dup64 0xffff0000ffff,7,[0, 1, 2, 5, 3]) := mkSlice (w:=0) s42_B s18_B s18_L (by decide +kernel)
def s42_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff,7,[0,1,2,5,3])
  | _ => (0,0,[])
theorem s42_Y : ∀ i < 1, SliceN true s42_R s42_T (s42_zAt i) := by
  intro i hi; interval_cases i
  · exact s42_S0
noncomputable def s42_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s42_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s42_cT.get (0,[]) i
noncomputable def s42_cutAt (i : Nat) : CutV := mkCutF true s42_zAt (s42_cAt i)
noncomputable def s42_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s42_permAt (_ : Nat) : List Nat := []
noncomputable def s42_t : FTabs := ⟨1, s42_cutAt, [(6,64),(13,8192),(17,131072),(33,0x200000000),(26,67108864),(7,128),(19,524288),(22,4194304),(38,0x4000000000),(42,0x40000000000),(14,16384),(21,2097152),(25,33554432),(35,0x800000000),(37,0x2000000000),(41,0x20000000000)], 0, s42_kwAt, 0, s42_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s42_W : FTabsP true s42_R s42_T s42_t :=
  ⟨cutsGoodF s42_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s42_T (s42_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s42_T (s42_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s42_st6 (_ : Nat) : List Nat := []
theorem s42_I6 : LevelNF true s42_T 6 0 s42_st6 := by intro j hj; omega
noncomputable def s42_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,95)]
noncomputable def s42_st7 (i : Nat) : List Nat := getW swAt (s42_stT7.get (0,0) i)
noncomputable def s42_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s42_h7 (i : Nat) : List Nat := s42_hT7.get [] i
noncomputable def s42_chk7 (j : Nat) : Bool := stOKF true s42_T s42_t 6 0 s42_st6 (s42_st7 j) (s42_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s42_C7 : sp s42_chk7 1 0 := span_ok (by decide +kernel)
theorem s42_I7 : LevelNF true s42_T 7 1 s42_st7 := levelStepF s42_B s42_W s42_I6 s42_C7
theorem s42_L : LowN true s42_R s42_T 8 := lowSearchF s42_B s42_I7 (by omega) (by decide +kernel)

def s94_T : Nat := dup64 0xeeeaeeeaeeeae0c0
def s94_R : List Nat := [0, 1, 2, 3, 4, 5]
def s94_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,1,17),(5,1,33)]
theorem s94_B : baseOK s94_T s94_R s94_E = true := by decide +kernel
theorem s94_L : LowN false s94_R s94_T 8 := lower_down s42_L

def s59_T : Nat := dup64 0xeaeaea00eaaac000
def s59_R : List Nat := [0, 1, 2, 3, 4, 5]
def s59_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17),(5,9,41)]
theorem s59_B : baseOK s59_T s59_R s59_E = true := by decide +kernel
theorem s59_S0 : SliceN true s59_R s59_T (dup64 0xcccccccccccccccc,7,[0, 2, 3, 4, 5]) := mkSlice (w:=2) s59_B s18_B s18_L (by decide +kernel)
def s59_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,7,[0,2,3,4,5])
  | _ => (0,0,[])
theorem s59_Y : ∀ i < 1, SliceN true s59_R s59_T (s59_zAt i) := by
  intro i hi; interval_cases i
  · exact s59_S0
noncomputable def s59_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s59_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s59_cT.get (0,[]) i
noncomputable def s59_cutAt (i : Nat) : CutV := mkCutF true s59_zAt (s59_cAt i)
noncomputable def s59_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s59_permAt (_ : Nat) : List Nat := []
noncomputable def s59_t : FTabs := ⟨1, s59_cutAt, [(14,16384),(17,131072),(41,0x20000000000),(54,0x40000000000000),(15,32768),(30,0x40000000),(19,524288),(21,2097152),(25,33554432),(46,0x400000000000),(43,0x80000000000),(45,0x200000000000),(49,0x2000000000000)], 0, s59_kwAt, 0, s59_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s59_W : FTabsP true s59_R s59_T s59_t :=
  ⟨cutsGoodF s59_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s59_T (s59_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s59_T (s59_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s59_st6 (_ : Nat) : List Nat := []
theorem s59_I6 : LevelNF true s59_T 6 0 s59_st6 := by intro j hj; omega
noncomputable def s59_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,95)]
noncomputable def s59_st7 (i : Nat) : List Nat := getW swAt (s59_stT7.get (0,0) i)
noncomputable def s59_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s59_h7 (i : Nat) : List Nat := s59_hT7.get [] i
noncomputable def s59_chk7 (j : Nat) : Bool := stOKF true s59_T s59_t 6 0 s59_st6 (s59_st7 j) (s59_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s59_C7 : sp s59_chk7 1 0 := span_ok (by decide +kernel)
theorem s59_I7 : LevelNF true s59_T 7 1 s59_st7 := levelStepF s59_B s59_W s59_I6 s59_C7
theorem s59_L : LowN true s59_R s59_T 8 := lowSearchF s59_B s59_I7 (by omega) (by decide +kernel)

def s120_T : Nat := dup64 0xeaeaea00eaaac000
def s120_R : List Nat := [0, 1, 2, 3, 4, 5]
def s120_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17),(5,9,41)]
theorem s120_B : baseOK s120_T s120_R s120_E = true := by decide +kernel
theorem s120_L : LowN false s120_R s120_T 8 := lower_down s59_L

def s110_T : Nat := dup64 0xa8808080a8808080
def s110_R : List Nat := [0, 1, 2, 3, 4]
def s110_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,19,27),(4,11,27)]
theorem s110_B : baseOK s110_T s110_R s110_E = true := by decide +kernel
theorem s110_L : LowN false s110_R s110_T 6 := lower_down s34_L

def s103_T : Nat := dup64 0xeac8eac8eac8eac8
def s103_R : List Nat := [0, 1, 2, 3]
def s103_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s103_B : baseOK s103_T s103_R s103_E = true := by decide +kernel
theorem s103_L : LowN false s103_R s103_T 4 := lower_down s37_L

def s105_T : Nat := dup64 0xa880a880a880a880
def s105_R : List Nat := [0, 1, 2, 3]
def s105_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s105_B : baseOK s105_T s105_R s105_E = true := by decide +kernel
theorem s105_L : LowN false s105_R s105_T 5 := lower_down s31_L

def s107_T : Nat := dup64 0xeae8eae8eae8eae8
def s107_R : List Nat := [0, 1, 2, 3]
def s107_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s107_B : baseOK s107_T s107_R s107_E = true := by decide +kernel
theorem s107_L : LowN false s107_R s107_T 5 := lower_down s33_L

def s111_T : Nat := dup64 0xe888e888e888e888
def s111_R : List Nat := [0, 1, 2, 3]
def s111_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s111_B : baseOK s111_T s111_R s111_E = true := by decide +kernel
theorem s111_L : LowN false s111_R s111_T 5 := lower_down s35_L

def s123_T : Nat := dup64 0xeac8e888eac8e888
def s123_R : List Nat := [0, 1, 2, 3, 4]
def s123_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22)]
theorem s123_B : baseOK s123_T s123_R s123_E = true := by decide +kernel
theorem s123_L : LowN false s123_R s123_T 8 := lower_down s38_L

def s106_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s106_R : List Nat := [0, 1, 2]
def s106_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s106_B : baseOK s106_T s106_R s106_E = true := by decide +kernel
theorem s106_L : LowN false s106_R s106_T 4 := lower_down s32_L

def s62_T : Nat := mk128 0xfaaafaa8f8a8a8a8 0xfaaac888f8888888
def s62_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s62_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,14,46),(6,5,69)]
theorem s62_B : baseOK s62_T s62_R s62_E = true := by decide +kernel
theorem s62_S0 : SliceN false s62_R s62_T (dup64 0x3333333333333333,10,[0, 2, 3, 5, 4, 6]) := mkSlice (w:=0) s62_B s90_B s90_L (by decide +kernel)
theorem s62_S1 : SliceN false s62_R s62_T (dup64 0x2222222222222222,7,[2, 5, 4, 6, 3]) := mkSlice (w:=1) s62_B s80_B s80_L (by decide +kernel)
theorem s62_S2 : SliceN false s62_R s62_T (dup64 0x3333333300000000,6,[0, 2, 3, 4, 6]) := mkSlice (w:=32) s62_B s104_B s104_L (by decide +kernel)
theorem s62_S3 : SliceN false s62_R s62_T (dup64 0xff00ff00ff00ff00,8,[0, 2, 5, 4, 1, 6]) := mkSlice (w:=8) s62_B s101_B s101_L (by decide +kernel)
theorem s62_S4 : SliceN false s62_R s62_T (dup64 0xffff00000000,6,[0, 2, 3, 1, 6]) := mkSlice (w:=32) s62_B s104_B s104_L (by decide +kernel)
theorem s62_S5 : SliceN false s62_R s62_T (0xf0f0f0f0f0f0f0f0,7,[0, 3, 4, 1, 5]) := mkSlice (w:=4) s62_B s80_B s80_L (by decide +kernel)
theorem s62_S6 : SliceN false s62_R s62_T (mk128 0xffffffff00000000 0,6,[0, 2, 3, 1, 4]) := mkSlice (w:=96) s62_B s119_B s119_L (by decide +kernel)
theorem s62_S7 : SliceN false s62_R s62_T (mk128 0xffffffffffffffff 0,9,[0, 2, 3, 5, 4, 1]) := mkSlice (w:=64) s62_B s122_B s122_L (by decide +kernel)
theorem s62_S8 : SliceN false s62_R s62_T (dup64 0xffff0000ffff0000,6,[0, 2, 3, 1, 5, 6]) := mkSlice (w:=16) s62_B s113_B s113_L (by decide +kernel)
theorem s62_S9 : SliceN false s62_R s62_T (dup64 0x3333000033330000,5,[0, 2, 3, 5, 6]) := mkSlice (w:=16) s62_B s102_B s102_L (by decide +kernel)
theorem s62_S10 : SliceN false s62_R s62_T (dup64 0xffffffff,6,[0, 2, 3, 4, 1, 6]) := mkSlice (w:=0) s62_B s115_B s115_L (by decide +kernel)
theorem s62_S11 : SliceN false s62_R s62_T (dup64 0x3300330033003300,6,[2, 0, 5, 4, 6]) := mkSlice (w:=8) s62_B s104_B s104_L (by decide +kernel)
theorem s62_S12 : SliceN false s62_R s62_T (dup64 0xff000000ff00,6,[0, 2, 5, 1, 6]) := mkSlice (w:=8) s62_B s104_B s104_L (by decide +kernel)
theorem s62_S13 : SliceN false s62_R s62_T (dup64 0xff00ff00,5,[0, 2, 4, 1, 6]) := mkSlice (w:=8) s62_B s102_B s102_L (by decide +kernel)
theorem s62_S14 : SliceN false s62_R s62_T (0xff00ff00ff00ff00,7,[0, 2, 4, 1, 5]) := mkSlice (w:=8) s62_B s80_B s80_L (by decide +kernel)
theorem s62_S15 : SliceN false s62_R s62_T (mk128 0xff00ff00ff00ff00 0,6,[0, 2, 5, 4, 1]) := mkSlice (w:=72) s62_B s108_B s108_L (by decide +kernel)
theorem s62_S16 : SliceN false s62_R s62_T (mk128 0xffff0000ffff 0,6,[0, 2, 3, 5, 1]) := mkSlice (w:=64) s62_B s112_B s112_L (by decide +kernel)
theorem s62_S17 : SliceN false s62_R s62_T (dup64 0xffff0000,5,[0, 2, 3, 1, 6]) := mkSlice (w:=16) s62_B s102_B s102_L (by decide +kernel)
theorem s62_S18 : SliceN false s62_R s62_T (mk128 0xffff0000ffff0000 0,5,[0, 2, 3, 1, 5]) := mkSlice (w:=80) s62_B s114_B s114_L (by decide +kernel)
theorem s62_S19 : SliceN false s62_R s62_T (dup64 0xaaaaaaaaaaaaaaaa,8,[1, 2, 5, 4, 6, 3]) := mkSlice (w:=1) s62_B s79_B s79_L (by decide +kernel)
theorem s62_S20 : SliceN false s62_R s62_T (mk128 0xffffffff 0,5,[0, 2, 3, 4, 1]) := mkSlice (w:=64) s62_B s117_B s117_L (by decide +kernel)
theorem s62_S21 : SliceN false s62_R s62_T (dup64 0x3030303030303030,7,[0, 3, 4, 6, 5]) := mkSlice (w:=4) s62_B s80_B s80_L (by decide +kernel)
theorem s62_S22 : SliceN false s62_R s62_T (dup64 0xf0f0f0f0f0f0f0f0,8,[0, 3, 4, 5, 1, 6]) := mkSlice (w:=4) s62_B s94_B s94_L (by decide +kernel)
theorem s62_S23 : SliceN false s62_R s62_T (0xffffffffffffffff,8,[0, 2, 3, 4, 1, 5]) := mkSlice (w:=0) s62_B s120_B s120_L (by decide +kernel)
theorem s62_S24 : SliceN false s62_R s62_T (dup64 0x333300003333,6,[6, 0, 2, 3, 5]) := mkSlice (w:=0) s62_B s110_B s110_L (by decide +kernel)
theorem s62_S25 : SliceN false s62_R s62_T (mk128 0xff00ff00 0,4,[0, 2, 4, 1]) := mkSlice (w:=72) s62_B s103_B s103_L (by decide +kernel)
theorem s62_S26 : SliceN false s62_R s62_T (dup64 0x330000003300,5,[6, 0, 2, 5]) := mkSlice (w:=8) s62_B s105_B s105_L (by decide +kernel)
theorem s62_S27 : SliceN false s62_R s62_T (mk128 0xff000000ff00 0,5,[0, 2, 5, 1]) := mkSlice (w:=72) s62_B s107_B s107_L (by decide +kernel)
theorem s62_S28 : SliceN false s62_R s62_T (mk128 0x333300003333 0,5,[0, 2, 3, 5]) := mkSlice (w:=64) s62_B s111_B s111_L (by decide +kernel)
theorem s62_S29 : SliceN false s62_R s62_T (dup64 0x333300000000,5,[6, 0, 2, 3]) := mkSlice (w:=32) s62_B s105_B s105_L (by decide +kernel)
theorem s62_S30 : SliceN false s62_R s62_T (mk128 0x3333333300000000 0,5,[0, 2, 3, 4]) := mkSlice (w:=96) s62_B s107_B s107_L (by decide +kernel)
theorem s62_S31 : SliceN false s62_R s62_T (mk128 0x3333333333333333 0,8,[0, 2, 3, 5, 4]) := mkSlice (w:=64) s62_B s123_B s123_L (by decide +kernel)
theorem s62_S32 : SliceN false s62_R s62_T (mk128 0x330000003300 0,4,[0, 2, 5]) := mkSlice (w:=72) s62_B s106_B s106_L (by decide +kernel)
theorem s62_S33 : SliceN false s62_R s62_T (mk128 0xffff00000000 0,5,[0, 2, 3, 1]) := mkSlice (w:=96) s62_B s107_B s107_L (by decide +kernel)
theorem s62_S34 : SliceN false s62_R s62_T (mk128 0xffff0000 0,4,[0, 2, 3, 1]) := mkSlice (w:=80) s62_B s103_B s103_L (by decide +kernel)
theorem s62_S35 : SliceN false s62_R s62_T (mk128 0x333300000000 0,4,[0, 2, 3]) := mkSlice (w:=96) s62_B s106_B s106_L (by decide +kernel)
def s62_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,10,[0,2,3,5,4,6])
  | 1 => (dup64 0x2222222222222222,7,[2,5,4,6,3])
  | 2 => (dup64 0x3333333300000000,6,[0,2,3,4,6])
  | 3 => (dup64 0xff00ff00ff00ff00,8,[0,2,5,4,1,6])
  | 4 => (dup64 0xffff00000000,6,[0,2,3,1,6])
  | 5 => (0xf0f0f0f0f0f0f0f0,7,[0,3,4,1,5])
  | 6 => (mk128 0xffffffff00000000 0,6,[0,2,3,1,4])
  | 7 => (mk128 0xffffffffffffffff 0,9,[0,2,3,5,4,1])
  | 8 => (dup64 0xffff0000ffff0000,6,[0,2,3,1,5,6])
  | 9 => (dup64 0x3333000033330000,5,[0,2,3,5,6])
  | 10 => (dup64 0xffffffff,6,[0,2,3,4,1,6])
  | 11 => (dup64 0x3300330033003300,6,[2,0,5,4,6])
  | 12 => (dup64 0xff000000ff00,6,[0,2,5,1,6])
  | 13 => (dup64 0xff00ff00,5,[0,2,4,1,6])
  | 14 => (0xff00ff00ff00ff00,7,[0,2,4,1,5])
  | 15 => (mk128 0xff00ff00ff00ff00 0,6,[0,2,5,4,1])
  | 16 => (mk128 0xffff0000ffff 0,6,[0,2,3,5,1])
  | 17 => (dup64 0xffff0000,5,[0,2,3,1,6])
  | 18 => (mk128 0xffff0000ffff0000 0,5,[0,2,3,1,5])
  | 19 => (dup64 0xaaaaaaaaaaaaaaaa,8,[1,2,5,4,6,3])
  | 20 => (mk128 0xffffffff 0,5,[0,2,3,4,1])
  | 21 => (dup64 0x3030303030303030,7,[0,3,4,6,5])
  | 22 => (dup64 0xf0f0f0f0f0f0f0f0,8,[0,3,4,5,1,6])
  | 23 => (0xffffffffffffffff,8,[0,2,3,4,1,5])
  | 24 => (dup64 0x333300003333,6,[6,0,2,3,5])
  | 25 => (mk128 0xff00ff00 0,4,[0,2,4,1])
  | 26 => (dup64 0x330000003300,5,[6,0,2,5])
  | 27 => (mk128 0xff000000ff00 0,5,[0,2,5,1])
  | 28 => (mk128 0x333300003333 0,5,[0,2,3,5])
  | 29 => (dup64 0x333300000000,5,[6,0,2,3])
  | 30 => (mk128 0x3333333300000000 0,5,[0,2,3,4])
  | 31 => (mk128 0x3333333333333333 0,8,[0,2,3,5,4])
  | 32 => (mk128 0x330000003300 0,4,[0,2,5])
  | 33 => (mk128 0xffff00000000 0,5,[0,2,3,1])
  | 34 => (mk128 0xffff0000 0,4,[0,2,3,1])
  | 35 => (mk128 0x333300000000 0,4,[0,2,3])
  | _ => (0,0,[])
theorem s62_Y : ∀ i < 36, SliceN false s62_R s62_T (s62_zAt i) := by
  intro i hi; interval_cases i
  · exact s62_S0
  · exact s62_S1
  · exact s62_S2
  · exact s62_S3
  · exact s62_S4
  · exact s62_S5
  · exact s62_S6
  · exact s62_S7
  · exact s62_S8
  · exact s62_S9
  · exact s62_S10
  · exact s62_S11
  · exact s62_S12
  · exact s62_S13
  · exact s62_S14
  · exact s62_S15
  · exact s62_S16
  · exact s62_S17
  · exact s62_S18
  · exact s62_S19
  · exact s62_S20
  · exact s62_S21
  · exact s62_S22
  · exact s62_S23
  · exact s62_S24
  · exact s62_S25
  · exact s62_S26
  · exact s62_S27
  · exact s62_S28
  · exact s62_S29
  · exact s62_S30
  · exact s62_S31
  · exact s62_S32
  · exact s62_S33
  · exact s62_S34
  · exact s62_S35
noncomputable def s62_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,0,1),(0,2,6)]),(2,[]),(0,[(0,0,1),(0,2,6),(1,7,3)]),(3,[(0,0,1),(1,6,2)]),(4,[])]) (
  TL [(0,[(0,1,3),(0,0,6)]),(0,[(0,1,3),(0,0,6),(1,7,2)]),(7,[(0,1,3),(1,6,0)]),(7,[(0,1,3)]),(0,[(0,1,3),(0,2,6)]),(0,[(0,1,3),(1,2,6)]),(0,[(0,1,3),(1,6,4),(0,0,7)]),(0,[(0,1,3),(1,6,4),(0,2,7)])])) (
  TL [(14,[(0,0,4)]),(0,[(0,0,2),(0,6,3),(1,7,1)]),(0,[(0,1,2),(0,0,2),(0,7,3)]),(0,[(0,0,2),(1,3,6)]),(14,[(1,0,4)]),(0,[(0,1,2),(0,0,2)]),(7,[(0,1,2),(0,0,2)]),(0,[(0,1,3),(0,0,2)])])) (TN (TN (
  TL [(0,[(0,0,1),(1,2,4),(0,7,3)]),(0,[(0,2,3),(0,0,1)]),(0,[(0,0,1),(0,2,3),(1,6,7)]),(0,[(1,2,3),(0,0,1)]),(0,[(0,0,1),(1,2,3),(0,6,7)]),(0,[(0,0,1),(1,2,3),(0,7,1)]),(0,[(0,0,1),(1,2,3),(0,7,4)]),(0,[(0,3,4),(0,0,1)])]) (
  TL [(0,[(1,2,3),(0,6,1)]),(0,[(1,2,3),(0,6,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(1,4,3),(0,2,6),(0,0,7)]),(0,[(1,4,3),(0,2,6),(0,1,7)]),(21,[(1,2,4),(0,5,1)])])) (
  TL [(19,[(0,1,4),(1,6,2)]),(31,[(0,0,3),(1,5,1)]),(22,[(0,1,2),(1,6,3)]),(0,[(0,0,3),(1,3,4),(0,7,2)]),(0,[(1,2,4),(0,0,3)]),(0,[(0,0,3),(1,2,4),(0,6,7)]),(0,[(0,0,3),(1,2,4),(0,7,3)]),(0,[(0,2,3),(0,0,3)])]))) (TN (TN (TN (
  TL [(16,[]),(0,[(0,0,1),(1,4,6)]),(17,[]),(5,[(1,0,2)]),(18,[]),(7,[(0,0,1),(1,4,6)]),(19,[(1,1,3)]),(0,[(0,0,1),(1,6,4),(0,2,7)])]) (
  TL [(31,[(0,1,3)]),(14,[(0,3,4)]),(23,[(0,4,5),(1,6,3)]),(14,[(0,3,4),(1,5,2)]),(31,[(0,1,3),(1,5,4)]),(5,[(1,3,4),(0,5,0)]),(14,[(1,3,4),(0,5,0)]),(23,[(1,4,5)])])) (
  TL [(31,[(1,0,4)]),(1,[(0,0,3)]),(0,[(0,0,3),(1,6,4)]),(0,[(0,0,3)]),(0,[(0,0,3),(0,1,6)]),(0,[(0,0,3),(0,1,6),(1,7,2)]),(22,[(0,0,3),(1,6,1)]),(19,[(0,1,2),(1,6,5)])])) (TN (
  TL [(22,[(1,1,3)]),(1,[(1,1,4)]),(22,[(1,1,3),(0,6,2)]),(1,[(1,1,4),(0,5,2)]),(19,[(0,2,3)]),(22,[(0,2,3)]),(1,[(0,1,2)]),(21,[(0,2,4)])]) (
  TL [(0,[(0,1,2),(1,6,4),(0,0,7)]),(0,[(0,1,2),(1,6,4),(0,7,3)]),(1,[(0,0,4),(1,5,1)]),(5,[(0,1,4),(1,5,0)]),(14,[(0,1,4),(1,5,0)]),(0,[(0,1,2),(0,3,6)]),(0,[(0,1,2),(0,6,3),(1,6,3)]),(5,[(0,1,4)])])))) (TN (TN (TN (TN (
  TL [(9,[]),(10,[]),(0,[(0,0,1),(0,6,2),(0,7,3)]),(0,[(0,0,2),(0,1,6),(1,7,3)]),(0,[(0,1,2),(0,0,6),(1,7,3)]),(0,[(0,0,2),(0,1,6)]),(0,[(0,1,2),(0,0,6)]),(11,[])]) (
  TL [(23,[(0,0,4),(1,6,3)]),(14,[(0,0,3),(1,5,2)]),(31,[(0,0,1),(1,5,4)]),(23,[(0,0,4),(1,6,5)]),(14,[(0,0,3),(1,5,4)]),(14,[(1,0,3)]),(14,[(1,0,3),(0,5,4)]),(31,[(1,0,1),(0,5,3)])])) (
  TL [(1,[(1,0,1)]),(21,[(1,0,1)]),(14,[(1,1,4)]),(1,[(1,0,1),(0,5,4)]),(22,[(1,0,1),(0,6,3)]),(0,[(0,0,4)]),(0,[(1,3,4),(0,6,0)]),(28,[])])) (TN (
  TL [(5,[(1,2,4)]),(0,[(0,0,1),(1,3,4),(0,7,2)]),(14,[(1,2,4)]),(22,[(1,1,2)]),(22,[(1,1,2),(0,6,3)]),(1,[(0,1,4)]),(22,[(0,1,3)]),(19,[(0,3,5)])]) (
  TL [(35,[]),(0,[(0,1,2)]),(14,[(0,0,1),(1,5,4)]),(14,[(0,0,1)]),(5,[(1,0,1)]),(7,[(0,1,2),(1,6,0)]),(14,[(1,0,1)]),(22,[(1,0,1),(0,6,2)])]))) (TN (TN (TN (
  TL [(5,[(1,0,4)]),(7,[(0,0,1),(1,3,6)]),(1,[(0,0,4)]),(21,[]),(0,[(0,1,2),(0,0,1)]),(7,[(0,1,2),(0,0,1)]),(0,[(0,1,2),(1,2,4),(0,0,1)]),(0,[(0,0,1),(0,1,2),(1,2,4),(0,8,3)])]) (
  TL [(0,[(1,2,4)]),(0,[(1,2,4),(0,6,0)]),(0,[(1,2,4),(0,6,1)]),(0,[(0,2,3),(1,6,4)]),(0,[(1,2,4),(0,6,3)]),(0,[(1,2,4),(0,6,3),(0,0,7)]),(0,[(1,2,4),(0,6,3),(0,1,7)]),(0,[(0,2,3)])])) (
  TL [(0,[(0,0,3),(1,3,4)]),(0,[(0,0,3),(1,6,4),(0,1,7)]),(0,[(0,0,3),(1,6,4),(0,2,7)]),(31,[(0,0,3)]),(19,[(0,2,4)]),(0,[(0,1,2),(0,0,3)]),(19,[(0,1,5),(1,6,2)]),(0,[(0,0,3),(0,1,2),(1,6,7)])])) (TN (
  TL [(1,[(0,1,2),(1,5,3)]),(14,[(0,2,4)]),(7,[(1,0,1)]),(0,[(0,0,2)]),(21,[(0,0,1)]),(26,[]),(7,[(0,0,2)]),(27,[])]) (
  TL [(0,[(0,1,2),(1,2,4),(0,7,3)]),(0,[(0,1,2),(0,2,3),(1,7,4)]),(21,[(1,1,2),(0,5,4)]),(0,[(0,2,3),(0,1,2)]),(21,[(0,1,4)]),(7,[(0,1,2),(0,2,3),(1,7,4)]),(0,[(1,3,4),(0,1,2)]),(0,[(0,1,2),(1,4,3),(0,6,7)])]))))) (TN (TN (TN (TN (TN (
  TL [(5,[(0,0,1),(1,5,4)]),(6,[]),(5,[]),(7,[(0,0,1)]),(3,[(0,0,1)]),(5,[(0,0,1)]),(7,[(0,0,1),(0,6,2)]),(8,[])]) (
  TL [(7,[(0,1,3),(1,6,4)]),(0,[(1,2,4),(0,1,3)]),(0,[(0,1,3),(1,2,4),(0,6,7)]),(0,[(0,1,3),(1,2,4),(0,7,3)]),(0,[(0,2,3),(0,1,3)]),(19,[(1,1,2),(0,6,3)]),(31,[(0,0,1)]),(14,[(0,0,3)])])) (
  TL [(0,[(0,0,2),(0,1,3),(1,6,7)]),(0,[(0,2,3),(0,0,2)]),(0,[(1,3,4),(0,0,2)]),(0,[(0,0,2),(1,4,3),(0,6,7)]),(0,[(0,0,2),(1,3,4),(0,7,2)]),(1,[(0,0,1)]),(19,[(1,1,2)]),(3,[(1,1,2)])])) (TN (
  TL [(0,[(0,0,1),(0,4,3),(1,6,7)]),(23,[(0,3,5)]),(24,[]),(23,[(0,3,5),(1,6,4)]),(0,[(1,3,4),(0,0,1)]),(0,[(0,0,1),(1,4,3),(0,6,7)]),(23,[(1,3,5)]),(0,[(0,0,1),(1,3,4),(0,7,1)])]) (
  TL [(0,[(0,0,3),(0,2,3),(1,7,4)]),(19,[(0,4,5)]),(34,[]),(1,[(1,0,4)]),(21,[(1,0,4)]),(14,[(1,0,4),(0,5,3)]),(5,[(0,2,4),(1,5,3)]),(5,[(0,2,4)])]))) (TN (TN (TN (
  TL [(19,[(0,1,5)]),(0,[(0,0,1),(1,6,4),(0,7,3)]),(0,[(0,0,1),(0,3,6)]),(0,[(0,0,1),(0,3,6),(1,7,2)]),(5,[(0,0,4)]),(20,[]),(19,[(0,1,2)]),(0,[(0,0,1),(1,3,6)])]) (
  TL [(14,[(1,3,4)]),(5,[(1,3,4)]),(31,[(1,1,4),(0,5,0)]),(14,[(0,0,2)]),(0,[(0,2,4)]),(19,[(0,3,5),(1,6,4)]),(0,[(1,3,4),(0,6,2)]),(7,[(0,2,3)])])) (
  TL [(21,[(0,0,4)]),(19,[(1,1,2),(0,6,4)]),(0,[(0,0,3),(0,2,6)]),(19,[(0,2,5),(1,6,1)]),(0,[(0,0,3),(0,6,2),(1,6,2)]),(0,[(0,0,3),(1,2,6)]),(0,[(0,2,3),(0,0,3),(1,2,7)]),(7,[(0,0,3)])])) (TN (
  TL [(19,[(1,2,3)]),(1,[(1,1,2)]),(19,[(1,2,3),(0,6,5)]),(22,[(1,2,3),(0,6,1)]),(1,[(1,1,2),(0,5,4)]),(25,[]),(7,[(1,0,1),(0,6,3)]),(14,[(0,2,4),(1,5,3)])]) (
  TL [(14,[(0,1,4)]),(0,[(0,1,2),(0,6,3),(1,0,7)]),(0,[(0,1,2),(1,3,6)]),(0,[(0,1,2),(0,2,3),(1,3,6)]),(5,[(1,1,4)]),(0,[(0,1,2),(1,3,4),(0,7,2)]),(0,[(0,1,2),(1,2,4)]),(0,[(0,1,2),(1,2,4),(0,7,0)])])))) (TN (TN (TN (TN (
  TL [(0,[(0,0,1),(1,2,6)]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(0,1,2),(0,0,1),(1,2,7)]),(0,[(0,0,1),(0,4,6)]),(5,[(0,0,2)])]) (
  TL [(31,[(1,0,1)]),(23,[(0,3,4)]),(23,[(0,3,4),(1,6,5)]),(23,[(1,3,4)]),(14,[(1,2,3)]),(5,[(1,2,3)]),(31,[(1,1,4)]),(23,[(0,4,5)])])) (
  TL [(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(19,[(1,1,5)]),(19,[(1,1,5),(0,6,4)]),(7,[(1,0,4),(0,6,1)])])) (TN (
  TL [(22,[(0,1,2)]),(1,[(0,2,4)]),(7,[(1,0,1),(0,6,2)]),(19,[(1,3,5)]),(3,[(1,0,1)]),(1,[(1,2,4)]),(1,[(1,2,4),(0,5,1)]),(19,[(1,2,5)])]) (
  TL [(5,[(1,0,1),(0,5,4)]),(14,[(1,0,1),(0,5,4)]),(7,[(0,1,2)]),(22,[(0,1,2),(1,6,0)]),(7,[(0,1,2),(0,2,3)]),(0,[(0,1,2),(1,4,6)]),(5,[(1,1,2)]),(14,[(1,1,2)])]))) (TN (TN (TN (
  TL [(0,[(0,1,2),(0,2,3),(0,0,1)]),(0,[(0,0,1),(0,1,2),(0,2,3),(1,6,8)]),(22,[(1,0,1)]),(0,[(0,2,4),(0,0,1)]),(0,[(0,0,1),(0,2,4),(1,6,7)]),(0,[(1,2,4),(0,0,1)]),(0,[(0,0,1),(1,2,4),(0,6,7)]),(0,[(0,0,1),(1,2,4),(0,7,1)])]) (
  TL [(0,[(0,2,3),(0,0,6)]),(7,[(0,2,3),(1,6,0)]),(0,[(0,2,3),(0,1,6)]),(0,[(0,2,3),(1,6,4),(0,0,7)]),(0,[(0,2,3),(1,6,4),(0,1,7)]),(7,[(0,2,3),(1,6,4)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,6,0)])])) (
  TL [(14,[(0,0,4),(1,5,1)]),(0,[(0,0,3),(0,1,2),(1,6,7),(0,2,3)]),(5,[(0,0,4),(1,5,1)]),(0,[(0,0,3),(0,1,2),(0,7,3)]),(0,[(0,1,2),(0,2,3),(0,0,3)]),(0,[(0,0,3),(1,3,4),(0,7,1)]),(0,[(0,1,3),(0,0,3)]),(0,[(0,0,3),(0,1,3),(1,7,4)])])) (TN (
  TL [(0,[(0,0,2),(1,4,6)]),(14,[(1,0,2)]),(7,[(0,0,2),(1,4,6)]),(0,[(0,1,2),(0,0,2),(1,7,4)]),(7,[(0,1,2),(0,0,2),(1,7,4)]),(0,[(0,0,2),(1,6,4),(0,1,7)]),(0,[(0,0,2),(1,6,4),(0,7,3)]),(0,[(0,0,2),(0,3,6)])]) (
  TL [(14,[(1,2,4),(0,5,1)]),(5,[(1,2,4),(0,5,1)]),(0,[(0,1,4)]),(0,[(1,3,4),(0,6,1)]),(19,[(0,1,3)]),(7,[(1,1,4)]),(0,[(0,1,3),(1,6,4)]),(0,[(0,1,3)])])))))
noncomputable def s62_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s62_cT.get (0,[]) i
noncomputable def s62_cutAt (i : Nat) : CutV := mkCutF false s62_zAt (s62_cAt i)
noncomputable def s62_kwT : BTree KwD := TN (TN (
  TL [(28,97,20,105,12,49),(46,17,44,3,14,49),(28,97,24,69,12,49),(28,97,24,69,20,105),(46,25,44,3,42,28),(49,14,48,3,33,28),(28,97,20,105,44,49),(46,21,44,3,38,28)]) (
  TL [(28,97,21,105,44,49),(49,14,56,3,41,28),(46,21,44,3,42,28),(28,97,24,69,13,49),(28,97,56,69,13,49),(46,97,44,3,14,105),(46,65,44,3,42,69),(105,21,73,49,13,69)])) (TN (
  TL [(46,21,38,28,45,3),(46,89,42,28,14,105),(28,97,25,69,52,105),(46,73,44,3,14,105),(46,21,44,3,54,28),(28,97,25,69,44,49),(46,97,44,3,38,105),(28,97,24,69,21,105)]) (
  TL [(105,21,89,49,41,69),(28,97,56,69,52,105),(49,14,48,3,45,28),(105,22,104,3,97,28)]))
noncomputable def s62_kwAt (i : Nat) : KwD := s62_kwT.get (0,0,0,0,0,0) i
def s62_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s62_t : FTabs := ⟨327, s62_cutAt, [(3,8),(28,0x10000000),(69,mk128 32 0),(46,0x400000000000),(49,0x2000000000000),(105,mk128 0x20000000000 0),(108,mk128 0x100000000000 0)], 28, s62_kwAt, 1, s62_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s62_W : FTabsP false s62_R s62_T s62_t :=
  ⟨cutsGoodF s62_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s62_T (s62_kwAt j)) 28 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s62_T (s62_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s62_st5 (_ : Nat) : List Nat := []
theorem s62_I5 : LevelNF false s62_T 5 0 s62_st5 := by intro j hj; omega
noncomputable def s62_stT6 : BTree (Nat × Nat) := 
  TL [(0xef0ee0ed003001,966896)]
noncomputable def s62_st6 (i : Nat) : List Nat := getW swAt (s62_stT6.get (0,0) i)
noncomputable def s62_hT6 : BTree (List Nat) := 
  TL [[458760]]
noncomputable def s62_h6 (i : Nat) : List Nat := s62_hT6.get [] i
noncomputable def s62_chk6 (j : Nat) : Bool := stOKF false s62_T s62_t 5 0 s62_st5 (s62_st6 j) (s62_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C6 : sp s62_chk6 1 0 := span_ok (by decide +kernel)
theorem s62_I6 : LevelNF false s62_T 6 1 s62_st6 := levelStepF s62_B s62_W s62_I5 s62_C6
noncomputable def s62_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x805200200101d,966897),(0x80f2052002001,966751),(0x8004003002001,966899),(0x80f4003002001,966897),(0xf50f4003002001,966751),(0x80f4003002001,966899),(0xf60f4003002001,966751),(0xf00080f4003001,966751)]) (
  TL [(0x800411a122001,966751),(0x80fa11a003001,966751),(0x1230fa003002001,966751),(0x124008004003001,966751),(0xee0ed003002001,0xec1250ef),(0xf00ee0ed003001,236),(0x80fa003002001,966897),(0x8004126002001,966897)])) (
  TL [(0x10510c003002001,0xec05f004),(0x10510d003002001,0xec008004),(0xee105003002001,0xec008004),(0xee105003002001,0xec05f008),(0xee105003002001,966664),(0x10e003002001106,966664),(0x800410f003001,966751),(0xf0110004003001,966751)])) (TN (TN (
  TL [(0x40fd003002001,966664),(0x80040fe003001,389360),(0x8004003002001,389375),(0xfa0fe003002001,389128),(0x8101100002001,966751),(0x80fa100002001,966751),(0x102101003002001,966664),(0x1020fa003002001,966664)]) (
  TL [(0x12f0fa003002001,966751)])) (
  TL [(0xee003052002001,966934),(0xf1008052002001,966935),(0xee003118002001,0xec05f008),(0x80ee003052001,0xec05f0f0),(0x80ee003052001,966896),(0x1190fa003002001,389128),(0x10e003118002001,0xec05f008),(0x806f003002001,966897)]))) (TN (TN (TN (
  TL [(0x80f7003002001,966751),(0x80f8003002001,966751),(0x40f9003002001,966901),(0x80040f9003001,966896),(0xfa0f9003002001,966664),(0x40f9003002001,966907),(0x40fc0f9003001,966664),(0xf80f9003002001,966664)]) (
  TL [(0xef0040ee003001,0xec0f0008),(0x1270fa003002001,966751),(0x128008004003001,966751),(0x129008004003001,1220703),(0x80fa12b002001,966751),(0x12c0fa003002001,389128),(0x80fa12d003002,966751),(0x12e0fa003002001,389128)])) (
  TL [(0x111003052002001,0xec05f0ee),(0x10d003052002001,0xec0080ee),(0x108003052002001,0xec00810d),(0xee112003052002,0xec05f008),(0xee003052002001,0xec113008),(0x10e003052002001,0xec05f008),(0x10e003052002001,0xec113008),(0x8004114003002,966933)])) (TN (
  TL [(0x1030fa003002001,389128),(0x80fa003002001,966916),(0x4105003002001,0xec05f008),(0x107003002001106,0xec0080ee),(0x105107003002001,0xec05f008),(0x108003002001106,0xec008107),(0x810a109002001,966751),(0xee003002001106,966923)]) (
  TL [(0x8101003002001,966897),(0x11b00411a003001,966751),(0x800411a003001,966940),(0x411d11a003001,966664),(0x800411a003001,966942),(0x11f00411a003001,966751),(0x800411a003120,966751),(0x121008004003001,966751)])))
noncomputable def s62_st7 (i : Nat) : List Nat := getW swAt (s62_stT7.get (0,0) i)
noncomputable def s62_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x1c00d038,4106692],[0x3b00b03a,0xfac63403ea884,0xfaa24803ea811],[348177],[0xd05f055],[409699,4118931],[389205],[409699,4118931],[104,0xfb823403ee08b,4118931]]) (
  TL [[0xf909a051,0xfae63003ea884],[630867,0xfaa31c03ea884,4110732],[0x10053023011],[0x2e01201b0cf04c],[466952,10242571],[0x7006e07601b008,0xfb850003ea840,0x271251803ea942],[0x23011010,4122763],[0x1202e055]])) (
  TL [[0,0xfb845c03ef916,4141337],[606391,0xfb845c03f3113],[8],[32935],[0x80b90ba,0xfc673003ea881,0xfcc04003f300f,4123090],[0x801a005],[0xce0a209a,4098444],[0x2102307004c0cf]])) (TN (TN (
  TL [[0x5501202e],[426096,4104653],[113],[438381],[146],[438381],[148],[0x2300506d]]) (
  TL [[0xfa023011010053]])) (
  TL [[0x7800800507601a,0xfac20803ee181,4108751],[0x1c0f3055,4106372],[442373],[0x68008005],[0x7000807601a,0xfc672c03ea881],[0x5306c076,4106373],[442373,4131329],[53265]]))) (TN (TN (TN (
  TL [[0x6c06b06d],[0x10023011],[450660],[0x2e01b012068],[0x2300506d],[450660],[0x1b02e012068],[446499]]) (
  TL [[458760,0x271244c03f1908],[0xfa023011010053],[0x109c0cf0d104c012,0x2e01101b],[0xcf07604b098,4112515],[438381],[438381],[446571],[0x5306c147,4106373]])) (
  TL [[884744],[0x950940ba],[610452,4141583],[901128],[0x1a0c3005],[36869],[0x1a0c3005],[929975,0xfac34803eb0d0]])) (TN (
  TL [[438381],[0x10005011],[33587209,4141335],[148,4141571],[606375,0xfbe45803f3114],[148,4141572],[0x1201b02e0a7],[0x6e00d099008,4127170]]) (
  TL [[53401],[0x112113111],[0xd111511409a],[0x1180a2117],[0x9a11b09809c],[0x124125123,0xfa221003e8881,0xfa263403f60c8],[0xd112712609a,4098189],[0x9807004c]])))
noncomputable def s62_h7 (i : Nat) : List Nat := s62_hT7.get [] i
noncomputable def s62_chk7 (j : Nat) : Bool := stOKF false s62_T s62_t 6 1 s62_st6 (s62_st7 j) (s62_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C7_0 : sp s62_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C7_1 : sp s62_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C7_2 : sp s62_chk7 17 64 := span_ok (by decide +kernel)
private theorem s62_C7 : sp s62_chk7 81 0 := (range_split s62_C7_0 (range_split s62_C7_1 s62_C7_2))
theorem s62_I7 : LevelNF false s62_T 7 81 s62_st7 := levelStepF s62_B s62_W s62_I6 s62_C7
noncomputable def s62_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (TN (
  TL [(0x400300200101d,0xec130008),(0x8004003002001,0xec05f131),(0x4003002001132,0xec05f008),(0x400300200104a,0xec130008),(0x8004003002001,966960),(0x9405200200101d,0xec05f008),(0x4133003002001,0xec05f008),(0x8004003002001,0xec05f134)]) (
  TL [(0xee003052002001,0xec008125),(0xee003052002001,0xec14305f008),(0x8004003052001,0xec05f0f0),(0x8004003002001,0xec05f19e),(0x4003118002001,0xec05f008),(0xfa003052002001,0xec05f008),(0x8004003002001,0xec05f19f),(0x8004003002001,0xec05f1a0)])) (
  TL [(0xee00316c002001,0xec05f008004),(0x4003158002001,0xec104008),(0x8101003002001,0xec05f024),(0x153004003002001,0xec05f024),(0x8004003002001,0xec05f170),(0x8004003002001,0x17105f024),(0x800411a003001,0xec05f024),(0x24004003002001,0xec05f123)])) (TN (TN (
  TL [(0x40030b3002001,0xec05f008),(0x8004003002001,0xec05f14b),(0x4109002001020,0xec05f008),(0x410900200114c,0xec05f008),(0x8004003002001,0xec05f14d),(0x305200200114c,0xec05f008),(0x4003002001106,0xec14e008),(0x400314f002001,0xec05f008)]) (
  TL [(0x1bd004003002001,0x1bc05f008),(0x81be004003001,966751),(0x40030020011bf,0xec05f008),(0x40031c0002001,0xec05f008),(0xee0ed003002001,0xec05f0080ef),(0xfa0ee003002001,0xec05f008),(0xee0ed003002001,966949),(0xf00040ed003001,966751)])) (
  TL [(0x8004003001106,0xec05f0f0),(0xfa003002001106,0xec05f008),(0x3122002001106,0xec008004),(0xfa003002001106,0xec008004),(0xfa003002001106,0xec143008),(0xfa003002001106,966664),(0x8004003002001,0xec05f18a),(0x4003002001106,0xec18b008)]))) (TN (TN (TN (
  TL [(0x80f4003002001,0xec05f07e),(0xee0f4003002001,0xec05f008),(0x80f4003002001,0xec14005f),(0xf4141003002001,0xec05f008),(0x80f4003002001,0xec05f13f),(0xf4108003002001,0xec05f008),(0x80f4003002001,0xec14205f),(0x1250f4003002001,0xec05f008)]) (
  TL [(0x40031aa002001,0xec05f008),(0x4003158002001,0xec0f1008),(0x4003158002001,0xec05f0f5),(0x8004003158001,0xec05f0f0),(0xfa003158002001,0xec05f008),(0x8004003002001,0xec05f1ab),(0x8101003002001,0xec05f07e),(0x8004003002001,0xec1590f1)])) (
  TL [(0x179003002001106,0xec05f008),(0x400317a002001,0xec05f008),(0x417b003002001,0xec05f008),(0x4003002001106,0xec17c008),(0x105003002001106,0xec05f008004),(0x105003052002001,0xec05f008004),(0x4105003002001,0xec05f008),(0x317d002001106,0xec008004)])) (TN (TN (
  TL [(0x4003158002001,0xec008102),(0x15d101003002001,0xec05f008),(0x102004003002001,0xec159008),(0x15e004003002001,0xec05f008),(0x15b004003002001,0xec05f15f),(0x8004003002001,0xec05f160),(0x102004003002001,0xec143008),(0x4003157002001,0xec008102)]) (
  TL [(0x40030020011c9,0xec05f008),(0x127004003002001,0xec14305f),(0x8004003002001,0xec05f1ca),(0x40030020011cb,0xec05f008),(0x1cc0fa003002001,0xec05f008),(0x1cd008004003001,0xec05f0f0),(0x8004003002001,0x1ce05f1cd),(0xf0008004003001,0xec05f1cf)])) (
  TL [(0x4198003052001,0xec05f008),(0x4003052002001,0xec11305f008),(0x4003052002001,0xec113008),(0x3052199002001,0xec05f0080ee),(0x8004198003001,966751),(0x8004003002001,966931),(0x40030020010d2,0xec05f008),(0x8004003002001,0xec05f19a)])))) (TN (TN (TN (TN (
  TL [(0x13a004003002001,0xec05f008),(0x40030020010a3,0xec05f008),(0x406900200101d,0xec05f008),(0x400300200101d,0xec0f1008),(0xf2004003002001,0xec05f008),(0x400300200113b,0xec05f008),(0x413c00200101d,0xec05f008),(0x400300200101d,0xec05f0f5)]) (
  TL [(0xf0004003077001,966751),(0x806f003002001,0xec05f07e),(0x8004003002001,0xec0f10e0),(0x41a5003002001,0xec05f008),(0xee06f003002001,0xec05f008),(0x40ee003002001,0xec183008),(0xf5004003002001,0xec05f0e0),(0x8004003002001,0xec05f1a6)])) (
  TL [(0x80fa003002001,0xec05f024),(0x8004003002001,0xec143104),(0x135003002001106,0xec05f008),(0x4174003002001,0xec05f00810a),(0x107003002001106,0xec05f008004),(0x107003002001106,0xec05f008),(0x175003002001106,0xec05f004),(0x176003002001106,0x5f008004)])) (TN (TN (
  TL [(0x8004003001020,0xec05f0f0),(0x4003002001155,0xec05f008),(0xfa003002001020,0xec05f008),(0x8004003002001,0xec05f156),(0x4003157002001,0xec05f008),(0x8004100002001,0xec05f0e0),(0x4158100002001,0xec05f008),(0x8004100002001,0xec15905f)]) (
  TL [(0x19d004003002001,0xec05f0080ef),(0x40ee114003002,0xec05f008),(0x40ee003002001,0xec0081250ef),(0x1be0040ee003001,0xec05f008),(0xee0031c2002001,0xec05f008004),(0x40030020011c3,0xec05f008),(0x40031c2002001,0xec05f008),(0x80fa003002001,0xec05f189)])) (
  TL [(0x800411a003001,0xec18e05f),(0x8004003002001,0xec18e0f1),(0x8004003002001,0xec05f193),(0x8004003002001,0xec05f194),(0x125004003002001,0xec05f110),(0x8004003002001,0xec05f195),(0x8004003002001,0xec05f196),(0x8004003001197,0xec05f0f0)]))) (TN (TN (TN (
  TL [(0x40f9003002001,0xec008146),(0xf9147003002001,0xec008004),(0x40f9003002001,0xec145008),(0xed0f9003002001,0xec008004),(0x40f9003002001,0xec07e008),(0x40fe003002001,0x5f008125),(0x40fe003002001,0x14305f008),(0x4148003002001,0xec05f008)]) (
  TL [(0x41b111a003001,0xec05f008),(0x411a1b2003001,0xec05f008),(0x800411a003001,0xec05f1b3),(0x411a1b4003001,0xec05f008),(0x800411a003001,0xec1b505f),(0x12500411a003001,0xec05f008),(0x800411a003001,0xec14305f),(0x40030020011b6,0xec05f008)])) (
  TL [(0x4003002001182,0xec05f008),(0x4003002001106,0xec183008),(0x4003002001106,0xec184008),(0x101003002001106,0xec05f008),(0x4003002001106,0xec05f153),(0x4003002001106,0x17105f008),(0x4185003002001,0xec05f008),(0x411a003001106,0xec05f008)])) (TN (TN (
  TL [(0x4166003002001,0xec05f008),(0x4003002001023,0xec05f110),(0x4167003002001,0xec05f008),(0x3052002001023,0xec05f0080ee),(0x4168003002001,0xec05f008),(0x4169003002001,0xec05f008),(0x411a003001023,0xec05f008),(0x16a004003002001,0xec05f008)]) (
  TL [(0x1d20fa003002001,0xec05f008),(0xfa003118002001,0xec05f008),(0x1d30fa003002001,0xec05f008),(0xfa1d4003002001,0xec05f008),(0x40030020011d5,0xec05f008),(0x40030020011d6,0xec05f008)])) (
  TL [(0x4003158002001,0xec115008),(0x40ee003002001,0xec115008),(0x116004003002001,966751),(0x4003052002001,0xec18105f008),(0x3077052002001,0xec05f0080ee),(0x4003052002001,0xec18705f008),(0xed003052002001,0xec05f0080ee),(0x3052002001018,0xec05f008)]))))) (TN (TN (TN (TN (TN (
  TL [(0x13500300200101d,0xec05f008),(0x135003002001136,0xec05f008),(0x8004003002001,0xec05f137),(0x4003002001106,0xec138008),(0x4139003002001,0xec05f008),(0x5200200102001d,0xec05f008),(0x805200200101d,0xec05f07e),(0xee05200200101d,0xec05f008)]) (
  TL [(0x119004003002001,0x14305f008),(0x760fa003002001,0xec05f008),(0x1a1004003002001,0xec05f008),(0x80041a2003001,966751),(0x40030020011a3,0xec05f008),(0x410e003002001,0xec05f008),(0x810e003002001,966751),(0x1a4004003002001,0xec05f008)])) (
  TL [(0x8004003002001,0xec0f1024),(0x4172003002001,0xec05f008),(0xee16d003002001,0xec05f008),(0x40ee003002001,0xec104008),(0xf5004003002001,0xec05f024),(0x8004003002001,0xec05f173),(0x24004003002001,0xec05f127),(0x24008004003001,0xec05f0f0)])) (TN (TN (
  TL [(0x4150003002001,0xec05f008),(0x40030020010bc,0xec05f008),(0x6f003002001020,0xec05f008),(0x4151003002001,0xec05f008),(0x4003002001152,0xec05f008),(0x101003002001020,0xec05f008),(0x4003002001020,0xec05f153),(0x8004003002001,0xec05f154)]) (
  TL [(0x80fa003002001,0xec05f07e),(0x8004003002001,0xec1430f1),(0x4003002001188,0xec0f1008),(0x8004003002001,0xec1c10f1),(0x40031aa002001,0xec0f1008),(0x8004003002001,0xec1170f1),(0x8004003002001,0xec1890f1),(0x40ee109002001,0xec05f008)])) (
  TL [(0x400318c002001,0xec05f008),(0x418d052002001,0xec05f008),(0xee003052002001,0xec18e05f008),(0x18f003052002001,0xec05f008),(0x190004003002001,0xec05f008),(0x119004003002001,0x18e05f008),(0x8004003002001,0xec05f191),(0x8004003002001,0xec05f192)]))) (TN (TN (TN (
  TL [(0x80f4003002001,0xec14305f),(0xee144003002001,0xec05f004),(0x8004003002001,0xec05f145),(0xee0f9003002001,0xec008004),(0x40f9003002001,0xec140008),(0x40f9003002001,0xec008125),(0x40f9003002001,0xec143008),(0xf9108003002001,0xec008004)]) (
  TL [(0x8004003002001,0xec05f1ac),(0x40ee003002001,0xec05f153),(0x8004003002001,0xec05f1ad),(0x101003002001152,0xec05f008),(0x1ae101003002001,0xec05f008),(0x8101003002001,0xec05f1ad),(0x153004003002001,0xec05f1af),(0x411a0030011b0,0xec05f008)])) (
  TL [(0x3052002001106,0xec0080040ee),(0x3052002001106,0xec05f0080ee),(0x3052002001106,0xec0080ee),(0x400300200117e,0xec05f008),(0x4003002001106,0xec00817f),(0x4003002001106,0x5f008119),(0x4180003002001,0xec05f008),(0x4003002001106,0xec181008)])) (TN (TN (
  TL [(0x102004003002001,0xec008161),(0x102004003002001,0xec160008),(0x103004003002001,0x14305f008),(0x15d0fa003002001,0xec05f008),(0x162004003002001,0xec05f008),(0x8004003163001,966751),(0x4003002001106,0xec164008),(0x4003165002001,0xec05f008)]) (
  TL [(0xf0008004003001,1892447),(0xf0008004003001,0xec05f1d0),(0xf0008004003001,0xec05f129),(0xf0008004003001,1220703),(0x8004003002001,0x1ce05f1cf),(0xfa0030020011d1,0xec05f008),(0xfa003122002001,0xec05f008),(0xfa003002001155,0xec05f008)])) (
  TL [(0x4114003052002,0xec05f008),(0x400317d002001,0xec115008),(0x411400317d002,0xec05f008),(0x8004003002001,0xec05f19b),(0x305200200119c,0xec05f008004),(0xee003052002001,0xec115008),(0x4003052002001,0xec05f116),(0x400300200119c,0xec05f008)])))) (TN (TN (TN (TN (
  TL [(0x8004003002001,0xec05f13d),(0x800400300101d,0xec05f0f0),(0x400300200113e,0xec05f008),(0x412200200101d,0xec05f008),(0xfa00300200101d,0xec05f008),(0x8004003002001,0xec05f13f),(0x4108003002001,0xec05f008),(0xed0f4003002001,0xec05f008)]) (
  TL [(0xf0008004003001,0xec05f0e0),(0x80fa003002001,0xec05f0e0),(0x135003158002001,0xec05f008),(0x4114003158002,0xec05f008),(0x41a2003158001,0xec05f008),(0x40030020011a7,0xec05f008),(0x41a8003002001,0xec05f008),(0x1a9004003002001,0xec05f008)])) (
  TL [(0x174003002001106,0xec0080040ee),(0x4109002001106,0xec05f008),(0x10a00300200114c,0xec05f008),(0x3177002001106,0xec05f008004),(0xee003002001106,0xec00810a),(0x4003002001106,0xec05f10b),(0x4003163001106,0xec05f008),(0x4178002001106,0xec05f008)])) (TN (TN (
  TL [(0x8004100002001,0xec05f156),(0x4100157002001,0xec05f008),(0x8004100002001,0xec15a05f),(0x8004100002001,0xec14305f),(0x15b004003002001,0xec05f0e0),(0x15c004003002001,0xec05f008),(0x102004003002001,0xec0e0008),(0x4003158002001,0xec05f15b)]) (
  TL [(0x80040ee003001,0xec05f0f0),(0x80040ee003001,966896),(0xee003122002001,0xec05f008004),(0x8004003002001,0xec05f1c4),(0x8004003002001,0xec05f1c5),(0xf5004003002001,0xec05f1c6),(0xf5004003002001,0xec05f1c7),(0xf5004003002001,1867871)])) (
  TL [(0xfa003002001197,0xec05f008),(0x4003052002001,0xec130008),(0x403b003002001,0xec11505f008),(0x111003052002001,0xec05f004),(0x10d003052002001,0xec05f008004),(0x10d003052002001,0xec008004),(0x3b003052002001,0xec05f0080ee),(0x4112003052002,0xec05f008)]))) (TN (TN (TN (
  TL [(0x401e003002001,0xec0f1008),(0x4149003002001,0xec05f008),(0x401e003002001,0xec05f0f5),(0x800401e003001,0xec05f0f0),(0x414a003002001,0xec05f008),(0xfa01e003002001,0xec05f008),(0x4003002001020,0xec130008),(0x8003052002001,0xec05f012)]) (
  TL [(0x123004003002001,0xec14305f),(0x8004003002001,0xec05f1b7),(0x40030020011b8,0xec05f008),(0x80040031b9001,0xec05f0f0),(0x8004003002001,0xec05f1ba),(0x41b9122002001,0xec05f008),(0xfa0031b9002001,0xec05f008),(0x1bb004003002001,0x1bc05f008)])) (
  TL [(0x186004003002001,0xec05f008),(0x4003002001106,0xec187008),(0xed003002001106,0xec0080ee),(0x4003002001188,0xec05f008),(0x4003002001106,0xec0f1008),(0xee003002001106,0xec0080ef004),(0x4003002001106,0xec189008),(0x4003002001106,0xec05f0f5)])) (TN (
  TL [(0x400316b002001,0xec05f008),(0x416c052002001,0xec05f008),(0x16d003052002001,0xec05f008),(0xee003052002001,0xec05f024008),(0x16e004003002001,0xec05f008),(0x119004003002001,0x5f024008),(0x400316f002001,0xec05f008),(0x415816c002001,0xec05f008)]) (
  TL [(0x8003052002001,0xec05f0f1),(0x8003052002001,966897),(0xee003052002001,0xec05f00819d),(0x1010ee003002001,0xec05f008),(0xef0ee052002001,0xec05f008),(0xee003052002001,0xec05f189008),(0x8003052002001,0xec05f189),(0xee003052002001,0xec05f008125)])))))
noncomputable def s62_st8 (i : Nat) : List Nat := getW swAt (s62_stT8.get (0,0) i)
noncomputable def s62_hT8 : BTree (List Nat) := TN (TN (TN (TN (TN (TN (
  TL [[0x1009008007005006,10,0xfa201403e91c4,4100306],[0x1005012011001010,40969,0xfa403c03e9004,4100115],[0x1009010008001013,10],[0xa009008005006,4100548],[0x1006007008009005,0x1500a014],[0x1c00b01e00d,0xfaa35c03ea9c5],[0x100100200e008028,0x1009005012010029,143370],[0x100800100202a012,0xa009010005007]]) (
  TL [[0x1c07200807601a,0x277a82803ea882,0xfc674803ee18f],[331781,10344723],[0x101204b06707601a,0x7807002104c005,0xfaa20403ea080,0x277835003ec082,10348820],[0x100100200501a076,0x101200700b00800d,40969,4104324],[0x10100080010020f8,0x106c00a009005012,1024249,0xfd270403e8881,0xfb020c03ea882,0xfd264003f4885,0x277635c03ee9d6],[0x106b0090530050ee,0x10f200a023010008,28,0xfaa20803ea081,0xfcc21403e9083,0xfcc64003f480e],[0x100100b009010002,0x1005012007024011,10],[0x1002009005011010,0xa00b051001023,4100228]])) (
  TL [[143378,0xfbe44403eea10,4135190],[0x101002e08e012002,11],[0x1009008024005094,10,4100115],[0x101a02402100504b,0xa009008],[0x1001009091002005,0xa008007,4100243],[0x100807a024005099,40969],[0x9a0a20a107a024,0xfa223c03ed18e,4098265],[0xb07a011024010]])) (TN (TN (
  TL [[0x102900100200d07e,0x1005012010008007,40969],[0x105f002010009012,0x100500702e07f001,10,4112525],[0x901203407500e,0xfa671403e9004],[0x902308202e012,0xfa425403e9092],[0x1005012011001010,40969,0xfa423403e9004,0xfa404c03e900f],[0x8100900b083,0xfa400c03e9002,0xfa422403e91c4],[0x9002005,4098196],[0x102900100200d005,0xa009008007,4098181]]) (
  TL [[0x101c01a02104b008,10,4100099],[0x4b02101a008,4098048],[0x100800708c001005,0xa009002,4098050],[0x10f800100200a005,0x9008007,0xfaa20803e8881,4126853],[0x1c00806c,10381601],[0x106c06b008023005,10,10344590],[0x7206e01b076008,0xfb850403ea841,0x279c82403ea943,10381644],[0x4b02101a008,0xfb850003ea840,10383632]])) (
  TL [[0x109901a068008012,188449],[0x6c00a008023005,4106691],[0x230020be,0xfaa22403eb982,0xfaa36003f48d3],[0x80050020230c4,0xfaa61003ea983,0xfd224803ea80a,0xfaa64c03f3093,4106266],[40965,0xfae05003ea00b],[0x100a0080c4005023,107,0xfaa50c03eb942,0xfaa02003ea847,0xfd203c03ea00a,0xfaa04c03ea851],[0x102d001025002005,0xa009008081],[0x8102d002009005]]))) (TN (TN (TN (
  TL [[0x105e00205c05d054,0x5b00900d,0x271846403ee8d9],[0x100805701c002056,372745,0xfba75803e88d6,4120729],[0x106205d002060061,372745,0x271a45c03ed817],[0x100900205905805a,91,0xfb675003e88d4,0xfbe35c03e9015,4120793],[0x100900205c05e054,91,0xfba36403e9019,10252569],[0x5b009002057056,0xfba74c03e88d3,0xfb826403ef8d6],[0x1009002060062061,91,0x271e45c03ed817],[0x1009002065067066,91,0x272082403ec1c9,0xfb864803e8892,0xfb825003ee093,4112408]]) (
  TL [[0x102e00100210b012,0xa009010008007],[0x102e01105f10c012,0x1d00b010008007,4122770],[0xa06400801b005],[0x109901a067008012,188449],[0xa00806b023005,4106702],[0x1001009010005002,40977,4100115],[0x105400d099005090,0xa009008,0x278246403e9004],[0x1090055099011008,114714,0x278245003ea805]])) (
  TL [[0x101d007099008012,46,4112834],[0x100800100204e0b2,0xa009005012010,4100110],[0x100106b00208c0b3,0x1009005012010008,143370,0xfa423803e900d],[0x108102d002009005,8],[33587245,0xfcc47c03ec104],[0x2901a00b,0xfcc47c03f4113],[0x10b70090020050b8,0x100b0b90a700d001,0xbb00a010008007,0xfb020c03ea881,0x274a24803f4090,0x275425009d4893,0x275625c03ee9d6,0x275a45c09d60d7,4147609],[0x2302e0bc012002]])) (TN (TN (
  TL [[0x100702e08e002012,118819],[0x100803b005092090,45065,0xfa235c09ce90e,10287383],[0x109000208f095091,602138,10287380],[0x109008f091002005,0x9300803b001,4130838],[0x101a02104b002027,0x1d01c008],[0x1023011002005010,0xa009001,4110351],[0x100206900506a023,0x1d01c01a,0x274045003eb810],[0x100702e08e002012,0x1d02300d]]) (
  TL [[0x100209c00101d020,0x8009005012],[0x102305101104f010,45139,10391828],[0x109d00200904a012,0x10d001d01109c001,0x500700a01b078,0x1605809e9a0a,0x100680008197],[0x100801d02d001005,0xa009002],[0x107800506b00a053,0x1000806c0fa09a,0x27a485803ea885],[0x104806702101a008,75,4106377],[0x1a04b008021,4098063],[0x106706802101a008,307272,4106372]])) (
  TL [[0x804b07807601a,0xfa420403e9000,0xfac02c03e9083,4108503],[106501,0xfd244c03f4912,0x276c47009da91b],[0x800507807601a,0xfa420803e9001,0xfd234003e9083,10336471],[0x1a0590dd008,0xfac82009da201,0x276a84c09db211],[0x4b02101a008,4100096],[0x1a00a008005,4100097],[0x100e00800d0010e1,0x1005012010002007,40969],[0x102e0010020e2012,0x1010005007055008,40969]])))) (TN (TN (TN (TN (
  TL [[0x100100b00800203d,0x1005012010007028,40969],[0x100800700400103f,0xa009005012010],[0xb01c00d002040],[0x101000800d011041,0x1d01c012,0xfa404803ea9c5,10242322],[0x100100500200b043,0xd010008007009,0xfac03403ea885,0xfaa34c09c510d,0xfaa26403ea818],[0x100800d004001045,0xa009005012010,4098053],[0x101c00d005002046,11],[0x101b00800d047005,40988,0xfaa01403ea9c4,4106650]]) (
  TL [[0x4b02101a008,4112385],[0x2300d011009010,0x278046403e9084],[0x101201a055011010,28,0x278044c03e9004],[0x10010020080f5012,0xa00901002e],[0x101c0cb0090f5023,0x1a01000800500b],[0x102e0080090f5012,0xb00d057],[0x102104b005063008,0xa01c01a,4106372],[0x1001002005076008,0xa00900700b,4104324]])) (
  TL [[0x1011005023008010,37,0xfaa04c03ec00f,10293529],[0x10002005011,0xfaa05003eb890,10293524],[0x10070a70a6023012,0x2e0a801d],[0x8f01c01a00701b,0x274645803f1115,0xfbe47803f311c],[18,0xfa441009d1a03,0x274847c03f1204],[0x940090340a902d,0x274a70c03e90c3,0xfa222003ec004,0xfae66409d3097],[0x101a03402d099008,135177,0xfce26403ec0c4],[0x10090340810a902d,170,0xfa866c03ea005]])) (TN (TN (
  TL [[0x104b00806807601a,0x2104c005012,0xfb023403ea0c1],[0x101000800100908c,0xa005012,0xfa424803e88c2],[0x100800206c00508d,0xa053023010,0xfaa00c03ea0c2,0xfb024803ea88b],[0x101100101000200b,0xa009005012007],[0x102e00100208e012,0x100901000800d007,10],[0x107600202703b01a,0x1d01c01b],[0x100d06e08e00201b,118810,4129235],[0x109100208f09003b,114714,10283284]]) (
  TL [[0x10020430940340ac,0x85009090,4135183],[0x102302e002056012,228,4108425],[0x72055008,0xfc644009e8a0c,10381596],[0x2e021076008012,0xfa461c03e8981,4108424],[32786,0xfba85409dd911],[0x100708c00100913c,0xa005012010002,0xfa424803e88c2],[0x10070f800100213d,0x1009005012010008,1019914,0xfaa20803e8881,4110469],[0x1011005023008010,37,0xfba23403ea804,0x279e46403eb88f]])) (
  TL [[0x980a208509a031,0x275e44003e8810],[0x108501801100805f,28,0xfba04003ee88d],[0x100d00900805e002,0xa08500700105c,0xfa223c03ee88d],[0x100900200d008010,0xa011001023,0xfae23c03ee88d],[0x104a0d0009098021,0x2307201c,10322441],[0x109d00200a009012,0x100704a02e0d1001,0x801000b005],[0x100a00500204a021,0x100b0720d0098001,18],[0x101a06809802104c,0x7000501204b008,10322435]]))) (TN (TN (TN (
  TL [[0x106106200206001b,9,0x272c46403ed8d9],[0x101b00902e002012,0x6f06600b067,10271240],[0x105100206906a023,9,0x273045c03ef017],[0x101205900205805a,0x6f00901b023,0xfa406003ed992],[0x105e00205c05401b,36882,10275092],[0x1002065066067072,303113,0x273482803ea1ca,0x273684c03ea1d3],[0x100905100206906a,340047,0x273846003ea0d8],[0x100200905e00d054,0xa012001,0x273245003e9014]]) (
  TL [[0x109809b0091160a2,1150987,0x278845003e88d4],[0x111a0a209c009098,0xd103409a01c,10365456],[0x111e0a211d11c11f,0x90d109b,0xfb460c03ed081,0xfae75c03e9084,4153369],[0x9098122120121,0xfa220803e8801,0xfa263c03e8885,0x278c83c03f61cf,4098452],[0x109b12a12812909a,0xb0980d1009,0x278e41403e8805,4098191],[0x10a200904a072098,155,0x279083803ed18e],[0x5105304f09a,0xfa221403ea884,0xfae63809e490b,0x279445003e8890],[0x100102012c00812b,0x900501200200c]])) (
  TL [[0x10070a9001008012,0x2e00a00901000d],[0x100b0a9002009012,143406],[0xbe0020c0023,4124823],[0xa00900802d005,0xfc470c03e90c3,4139159],[0x100900801a02d005,10,0xfca25c03eb0c3],[0x100900808102d005,10],[0x108102d0020050c2,0x100800900a0010c1,16,4104601],[0xa20980b408102d,0xfa471003e8802,0xfa225003e88c8,4106649]])) (TN (TN (
  TL [[0x100208c008009005,40961,0xfa223403e9885,4108430],[0x101c009098020021,120],[0x100800d00101a076,0x100900501200700b,10,4100098],[0x2001a008,4133380],[0x1005001099002008,0xa009007,0xfa821403e9082,4098258],[0x1098001008021020,0x101200b00207800a,36869],[0x100909a01c020098,639131,4116930],[0x1001009076002008,0xa01a007005,0xfaa21403e9083,0xfa223803f108d]]) (
  TL [[0x102300800506d06b,83,0x27aa43803f080e,0x27ac46009d0117],[0x101000806b005146,0xfa06c00a053023,0xfd270403ea081,0xfaa20809eba01,0xfd221403ec083,0xfaa35403f4990,0x277635c03ee9d6],[0x101000800514706c,340003,0xfaa21403ea803,10404120],[0x100506b09a00a053,0x100080fa06c,0x27b284c03ea885],[0x100808102d001005,0xa009002],[0x112c09a00100a020,0x800900b002]])) (
  TL [[0x80e70b7005,4098181],[0x10e70900b7008005,106732,4102277],[0x6300a01a008005,4108353],[45061,0x276c47003f4913],[0x1a00b008,4123158],[0xd0ee005,4147475],[0x10dd0ee059023008,26],[0x1c07c0090f0,0xfb031403e91c2,4100233]]))))) (TN (TN (TN (TN (TN (
  TL [[0x102301a01800d02c,0x1d01c012,4098501],[0x1d02302c012],[0x1005012011001010,40969,0xfa403c03e9004,4100115],[0xa008007002005,4102295],[0x100200e009008005,0xa029001,0xfac23803e9885],[0xe01c03300b,0xfa432c03e91ca],[0xb01c03700d,0xfaa36403e908a,10242329],[0xb01c039,0x271480c03ea803,0xfaa22c03e9089,0xfaa75803eb194,4106393]]) (
  TL [[0x101a01809f051076,0x1d00904f,0xfa421803ea885,0x277c45403ea8d5],[0x100806c01a005076,0x53023010,0xfaa21403ea803,10350872],[0x1001002009005076,0xa00b010008051,0xfaa21403e9083,4106258],[0x4b02101a008,4098048],[0x100704e001009005,0xa002008,4100291],[0x100a00901a008005,0xf8001002,0xfb020c03e9082,0x276c23803f3885],[0x6c00a008005,0xfb010803eb801,0x275c21003f0942,10352715],[0x1001002009076008,40965,0xfba21403e9083,0xfae23803ee88d]])) (
  TL [[0x1c01201a011010,0xfa403c03e908d],[0x1056001002009012,0xa01000802e,4100238],[0x1008005056002023,26,4126861],[0x102e056008012002,53264,4108430],[0x101a02100500804b,40988,4120591],[0x1001009062002005,0xa008007,4100239],[0xb078011010024],[0x4802301a021008,4112393]])) (TN (TN (
  TL [[0x100100d009002076,0x101201000800707e,40965,4100238],[0x1010004001008075,0xa009005012],[0x101000b002009075,57379],[0x100d009005002089,0x100b010008007001,10,0xfac23803e9885],[0x100800400100e075,0xa009005012010,4100485],[0x100900807500500e,10,0xfa431403e91c4],[0x101a00800500e075,40969,4108293],[0x100d005009076002,0xa012010007001,0xfa223c03ec08d]]) (
  TL [[0x1011005023008010,37,0xfba23403ea804,0x279e46403eb88f],[0x101a023010011008,28,0xfba23403e9085,0x279e45003ee810],[0x1007055136011012,0x105f01d01000800d,143406,0xfba24809e8202],[0x100808501801105f,114704,0xfba04003ee88d],[0x102e01105f137012,0x1d010008007,4122770],[0x10080f3011090055,114714,0x277443403ea805,10357012],[0x1c01a023011010,0xfba23403e9085,0x279e45003ee810],[0x105700902e0f5012,704547]])) (
  TL [[0x1001002004029033,0x1009005012010008,10,4098064],[0x100200d02900b033,200712,0xfac64803eb190,0xfac35c03ee9d6],[0x1c031005039,4108568],[0x100b00e009029033,0x1c085008002,0xfba75803eb190],[0x109e03100b0cc002,0x1010008007009001,5],[0x10850180cd03109f,106505],[0x102700b099002008,0xa009007001,4098195],[0x102300b002008010,0xa009007011001,4124819]]))) (TN (TN (TN (
  TL [[0x900206905106a,0x272245003ef014],[0x1009002057008056,33],[0x1009011002005010,0xa001023,0x272444c03ef013],[0x100902e056002012,0x8057023],[0x106106200206001b,9,0x272646403ed819],[0x101b00902e002012,0x6f066067,10265098],[0x100206900506a023,36945,0x272a45c03ef017],[0x100902e056002012,0x5700b023]]) (
  TL [[0x1001008005009099,0xa09000d054,4106244],[0x100910e057008005,10,0xfca21403eb082],[0x100100800900d010,0xa005054011,4100100],[0x100900800e075005,10,0xfa401403e91c4],[0x100803b005092094,45065,0xfa235c09ce90e,10287383],[0x1009008005054099,10,0xfa406403e9004,10357017],[0x101a02402100504b,0xa009008],[0x909810f110,0xfa471003e8984,0xfa201409e1204,0xfa232c09e1a05,0xfa235003ed1d3]])) (
  TL [[73741,10312194],[0x2d005083,10314242],[0x8100801a01c0bd,0x275a80803f3002,0xfca74c03ea889,0xfba76403f19d6],[0x100b0a9001009012,0x100a01000800d007,184366],[0x102e00b0a9002012,143405],[0x100b0a901800901b,0x106e09f01a01d00d,45,0xfaa66c03e91c5],[0x1001009002005099,0xa0080070b2,4100306],[0x100200a00801a005,190,0x275c45c03f3817]])) (TN (TN (
  TL [[0x109000208f095091,602138,10287379],[0x101a00206906a023,118812,0x274045003eb810],[0x101a05100206906a,118793,0x274245403ea0d5],[0x100800506b01a06d,340003,0x273c43803f080e,0x274246009d0117],[0x106900200501a06a,0xa009001,0xfaa04803f080e],[0x6704b02101a008,4106305],[8197,0xfa625c03e8894],[0x100700100204e005,0xa009008,0xfa233803e8885]]) (
  TL [[0x4b02101a008,0xfb050003ea840],[0x101202300807604b,0x2104c005,4114442],[0x109800806807604b,0x2104c005012,0x27a886003ec004],[0x9907602e04b021,0xfb650003ed040,10396040],[0x10710d002101a008,75,4106372],[0xa0c400806c005,0xfaa00c03ea0c2,0xfa822c03ea005],[0x806b00a005,0xfaa20803ea081,0xfd203803eb885],[0x101000806c005145,0xa053023,0xfaa22c03ea0c2,4112530]])) (
  TL [[0x10120020e4033029,938030,0xfac02c03f480a,0xfc475809dc20b,4108503],[749799,0x277080403eb1c1,0xfd073c03e8885,0xfac36403eb0d7],[0x2300202e0120ea,4098197],[0x1001023002011010,0x1009005012007008,10,0xfae23c03e9084,4124819],[0x1500e0b8004,0xfcc47c03e8918],[0x1a0930080050ec,0xfac20803f3181,0xfac74803f3085,0xfac36403f31d6,10340633],[0x800507807601a,0xfb860403eb081,0xfac20c03eb082,0xfac35c03eb010,10340631],[0x100e00d001009005,0xa002008007,0xfa625c03e8894]])))) (TN (TN (TN (TN (
  TL [[0x100100b005049002,0x1009012010007008,10,0xfa224c03ea8cd],[0x101204b02301a008,135244,0xfb271003ea0c2,0xfaa33403ea805,0xfaa24803ec08e,0xfb466803ea894],[0x101000800700104e,0xa009005012,4098243],[0x51005002050,0xfaa34803ea88b],[0x1023010008005052,41043,0xfaa70c03ea0c3,0xfaa34803ea88b],[0x100100900200d010,0xa012054011,10246425],[0x1001002009056012,0x101000805700b02e,143370],[0x102300205905a058,372745,0xfb675c03e88d7,0xfb836403e9018]]) (
  TL [[0x4802101a023008,4106372],[0x1011005023008010,37,0xfbc24c03ea884],[0x100702e0a8102012,118819],[0x102e02f08e002012,143387],[0x102101a099008012,46,4098432],[0x100700804e001107,0x1009005012010002,10,4098243],[0x1001002010008108,0x100900501206c0f8,0xfa02300a,0xfb020c03e8882,4124805],[0x1005001002099008,0xa009007108,0xfb621403e8883]])) (
  TL [[0x8101208f,0x274846c03f3205,4143388],[0x10a902300902d012,0x2e0ac01b,10304003],[0x102e0230a70ad012,27,0xfa424809d3a02],[18,0xfa441009d1a02,4141343],[0x102302e01200d0af,32795,0xfcc24c03f31c2,10305817],[0x101d09901800801b,110,0x275045c03ef9c2],[0x102101a099008012,46,4112834],[0x101a099009008012,188449]])) (TN (TN (
  TL [[0x101b00202707601a,118812,4100569],[0x100d06e08e00201b,118810,4129231],[0x101a00208f091090,147,0x273a45003eb0d4,4108311],[0x101c00201a06906a,29,0xfaa35003f0810,10285332],[0x101a02104b002027,0x1d01c008],[0x100107600200b01a,0xa009005012007],[0x101a076002027023,0x1d01c012],[0x106e08e00800201b,29]]) (
  TL [[0x1076068067012008,188449,10346632],[0x102e07601200801a,112,0xfb850003ea840,0x27a251803ea941,0x279c43c09de887],[0x5101a012,10344721],[0x1011001010005002,0xa009007,4100111],[0x1005011010001008,0xa00900700b,4100100],[0x101a02100500804b,40988,4120591],[0x102104b005063008,0xa01c01a,4106372],[0x4b01a00a008,0xfb650403ea841]])) (
  TL [[0x106c00509a05300a,65544,0xfa822c03ea9c3],[0x10b7006005009015,0xd300a008,0xfa420c03e9082,0xfa234003e91cf,0xfac35c03e91d6],[0x10080610900050b7,0x3b0930020b8,0xfcc46c03f2917,4120863],[0x100807803302901a,2,0x276236403ef0d0],[0x570b8029012,0x276447c03f2a13],[0x10120020d9033029,0xda09502e,0xfa404009d51ce,0xfa476409d9896],[0x5703901c03b,0x276246c03f3213,10326300],[0x100807802903301a,2,0x276835c03f48cb]]))) (TN (TN (TN (
  TL [[0x105d05f018011055,0x1c01201a008,0x273245009c6112],[0x1002060009062005,0xa008001061,4118547],[0x100805d064005063,114715,0x272645009c6912,4118938],[0x101204b008068067,76,0x272043403ee0cd,0x273444409ca110,0xfb825003ee092,4118938],[0x100200900505106a,0xa001069,0xfbc34803eb812,10258706],[0x100800506c06d06b,340003,0x272244803ef0d2,0x273845409ca914],[0x1008006009014005,10,0xfa431403e91c4,4100242],[0x107a05401c00907c,125,0xfb036403e9082]]) (
  TL [[0x105104f023011010,45139,10377492],[0x100104a002008012,0x101b00a09d02e0d1,0x900b005007,10379786],[0x1001008081009005,0x2d00a00200c],[0x101a06707002104c,0x501209804b008,10371594],[0x100100507204a021,0x101200b00800a098,9,0xfaa72803ea804,10371594],[0xf900509a05100a,0x279282003ea885],[0x100506b09a00a053,65544,0x279481c03ea885,0x279683c03ea9ce,4106450],[0x101a02112e04b008,40988,4100110]])) (
  TL [[0x1008009002005099,0xa0070b3001,4100238],[0xc40020c3005,4126868],[0xc401a099023008],[0x10c6001008009012,0x105f00a01000700b,143406,4112530],[0x10550c7011002012,0x101d01000800d007,143406,4122770],[528528,0xfca47803f1916],[0xc40020c9023,0xfae25003ee892],[0xa06300801b005]])) (TN (
  TL [[0x1001029002004033,0x1009005012010008,10,0xfbe35c03e9190],[0x100d02900b002033,147491,0xfa475803e9192,4135127],[0x100e029009002033,0x7c07a02300b,4100311],[147464,0xfc645c03ef912,0xfac48403e911b],[0x100100b009076002,0x1012010008007024,40965],[0x100901a018024076,0x9f01b01d],[0x102e08e001002012,0xa009010008007],[0x508e002023]]) (
  TL [[0x100b01801c0090f1,106738,0xfb021003ea882,0xfc463c03ee805,0xfba74c03f1010,0xfba65c03ee814],[0x105501a0f101c018,118,0xfa400803e9001,0xfa450c09c4882,0xfa453003ee804,0xfba04003f100d,0xfba54809dd1d0],[0x9403901c,0xfac45803f1a15],[0x101c057094008005,40969,0xfca21403e9082],[0x10e80090340570f5,28,0xfc660803e9082,0xfc621403ea883,0xfa434c03eb190,0xfc626403ee9d3],[114696,0xfba85409dd912],[0x1c0f60530090f2,0xfa421003ea882,0xfba03c03ee885,0xfba06403f3190],[0x101c057066008005,221,10347019]])))))
noncomputable def s62_h8 (i : Nat) : List Nat := s62_hT8.get [] i
noncomputable def s62_chk8 (j : Nat) : Bool := stOKF false s62_T s62_t 7 81 s62_st7 (s62_st8 j) (s62_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_0 : sp s62_chk8 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_1 : sp s62_chk8 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_2 : sp s62_chk8 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_3 : sp s62_chk8 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_4 : sp s62_chk8 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_5 : sp s62_chk8 32 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_6 : sp s62_chk8 32 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_7 : sp s62_chk8 32 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_8 : sp s62_chk8 32 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_9 : sp s62_chk8 32 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_10 : sp s62_chk8 32 320 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C8_11 : sp s62_chk8 22 352 := span_ok (by decide +kernel)
private theorem s62_C8 : sp s62_chk8 374 0 := (range_split s62_C8_0 (range_split s62_C8_1 (range_split s62_C8_2 (range_split s62_C8_3 (range_split s62_C8_4 (range_split s62_C8_5 (range_split s62_C8_6 (range_split s62_C8_7 (range_split s62_C8_8 (range_split s62_C8_9 (range_split s62_C8_10 s62_C8_11)))))))))))
theorem s62_I8 : LevelNF false s62_T 8 374 s62_st8 := levelStepF s62_B s62_W s62_I7 s62_C8
noncomputable def s62_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x300200101d04a,0xec05f008004),(0x400300200104a,0xec05f008),(0x400300200101d,0xec05f008094),(0x300200101d1d7,0xec05f008004),(0x40030020011d7,0xec05f008),(0x400300200101d,0xec05f04c008),(0x8004003002001,0xec05f04c),(0x300200101d136,0xec05f008004)]) (
  TL [(0x4003002001106,0xec05f1dc008),(0x4003052002001,0xec18e05f008),(0x76004003002001,0xec18e05f008),(0x8004003002001,0xec18e05f0e0),(0x4003158002001,0xec18e05f008),(0x400318d002001,0xec05f008),(0x40031b9002001,0xec18e05f008),(0x8004003002001,0xec18e05f07e)])) (TN (
  TL [(0x15b004003002001,0xec05f008),(0x15b004003002001,966751),(0x102004003002001,0xec05f008),(0x102004003002001,966664),(0x103004003002001,389128),(0x15d004003002001,0xec14305f008),(0x1d9003002001023,0xec05f008004),(0x40030020011da,0xec05f008)]) (
  TL [(0xee003158002001,0xec05f008004),(0x4003158002001,0xec14005f008),(0x4003158002001,0xec05f008125),(0x4003158002001,0xec14305f008),(0x40030020011e5,0xec05f008),(0x8004003002001,0xec15905f07e),(0x40ee003002001,0xec15905f008),(0x4101003002001,0xec05f008)]))) (TN (TN (
  TL [(0x401e003002001,0xec05f07e008),(0xee01e003002001,0xec05f008004),(0x401e003002001,0xec14005f008),(0x401e003002001,0xec05f008125),(0x401e003002001,0xec14305f008),(0x300200102004a,0xec05f008004),(0xab003002001020,0xec05f008004),(0x30020010201d8,0xec05f008004)]) (
  TL [(0xee003052002001,0xec05f008),(0x4003052002001,0xec05f008125),(0x4003052002001,0xec14305f008),(0x4003002001007,0xec05f008),(0x65004003002001,0xec05f008),(0x17f004003002001,0xec05f008),(0x119004003002001,389128),(0x76004003002001,0xec14305f008)])) (TN (
  TL [(0x125004003002001,0xec05f024008),(0x8004003002001,0xec14305f024),(0x1db004003002001,0xec05f024008),(0x8004003002001,0xec05f104),(0x8004003002001,0xec05f1dc024),(0x3002001106136,0xec05f008004),(0x174003002001106,0xec05f008004),(0x300200110614c,0xec05f008004)]) (
  TL [(0xee00317d002001,0xec05f008004),(0x40ee003002001,0xec05f0080ef),(0xee1e7003002001,0xec05f008004),(0x40ee003002001,0xec05f189008),(0x8004003002001,0xec05f189),(0x40ee003002001,0xec05f008125),(0x40ee003002001,0xec008125),(0x40ee003002001,0xec14305f008)])))) (TN (TN (TN (
  TL [(0x307700200101d,0xec05f008004),(0x315800200101d,0xec05f008004),(0xed00300200101d,0xec05f008004),(0x400300200101d,0xec05f07e008),(0xee00300200101d,0xec05f008004),(0x400300200101d,0xec14005f008),(0x400300200101d,0xec05f008125),(0x400300200101d,0xec14305f008)]) (
  TL [(0x4003002001197,0xec14305f008),(0x305200200104a,0xec05f008004),(0x3b003052002001,0xec05f008004),(0x3052199002001,0xec05f008004),(0x4003199002001,0xec05f008),(0x4003052002001,0xec05f039008),(0x8004003002001,0xec05f039),(0x305217d002001,0xec05f008004)])) (TN (
  TL [(0xed003002001023,0xec05f004),(0xee003002001023,0xec05f008004),(0x4003052002001,0xec05f024008),(0x76004003002001,0xec05f024008),(0x4003077002001,0xec05f024008),(0x8004003002001,0xec05f0e0024),(0x400316c002001,0xec05f008),(0x4003158002001,0xec05f024008)]) (
  TL [(0x40031b9002001,0xec14305f008),(0x40ed003002001,0xec05f0081bb),(0x40ed003002001,0xec05f0081bd),(0x41e7003002001,0xec05f008),(0x8004003002001,0xec18705f),(0x40ed003002001,0x1bc05f008),(0xee0ed003002001,0xec05f008004),(0xee0ed003002001,0xec05f008)]))) (TN (TN (
  TL [(0x3002001106020,0xec05f008004),(0x3052002001020,0xec05f008004),(0x3052002001020,0xec05f008),(0x3077002001020,0xec05f008004),(0x4003002001020,0xec05f0e0008),(0x3158002001020,0xec05f008004),(0x4003002001020,0xec15905f008),(0xed003002001020,0xec05f008004)]) (
  TL [(0x8004003002001,0xec05f07e0e0),(0x406f003002001,0xec05f008),(0x40ee003002001,0xec05f0e0008),(0x8004003002001,0xec14005f0e0),(0x125004003002001,0xec05f0e0008),(0x8004003002001,0xec14305f0e0),(0x8004003002001,0xec05f183),(0x3158002001136,0xec05f008004)])) (TN (
  TL [(0x3077002001106,0xec05f008004),(0x4003002001106,0xec05f0e0008),(0x3158002001106,0xec05f008004),(0x3158002001106,0xec008004),(0x4003002001106,0xec15905f008),(0x31b9002001106,0xec05f008004),(0xed003002001106,0xec05f008004),(0x4003002001106,0xec05f07e008)]) (
  TL [(0x8125004003001,0xec05f0f0),(0xf0008004003001,966751),(0x125004003002001,0xec05f1cf008),(0x125004003002001,0x1ce05f008),(0x40030020011d1,0xec14305f008),(0x40030020011d1,0xec05f008),(0x4003122002001,0xec14305f008),(0x4003122002001,0xec05f008)]))))) (TN (TN (TN (TN (
  TL [(0x4003002001136,0xec05f008),(0x400300200101d,0xec13805f008),(0x8004003002001,0xec13805f),(0x300200102001d,0xec05f008004),(0x300200102301d,0xec05f008004),(0x300200110601d,0xec05f008004),(0x305200200101d,0xec05f008004),(0x405200200101d,0xec05f008)]) (
  TL [(0x40ee003002001,0xec18e05f008),(0x418f003002001,0xec05f008),(0x41cc003002001,0xec18e05f008),(0x1df004003002001,0xec05f008),(0x8004003002001,1966175),(0x8004003002001,0xec05f110),(0x8004003002001,0xec17c05f),(0x4003002001197,0xec05f008125)])) (TN (
  TL [(0x8004003002001,0xec16405f),(0x3002001106023,0xec05f008004),(0x3002001197023,0xec05f008004),(0x3052002001023,0xec05f008004),(0x3077002001023,0xec05f004),(0x4003002001023,0xec05f0e0008),(0x3158002001023,0xec05f008004),(0x31b9002001023,0xec05f008004)]) (
  TL [(0x8101003002001,966751),(0x153004003002001,0xec05f008),(0x153004003002001,966751),(0x8004003002001,1511519),(0x800411a003001,966751),(0x8004003002001,0xec05f123),(0x8004003002001,0xec1e605f),(0x40031b9002001,0xec05f008125)]))) (TN (TN (
  TL [(0x40030020011d8,0xec05f008),(0x4003002001020,0xec05f012008),(0x8004003002001,0xec05f012),(0x300200102014c,0xec05f008004),(0x400300200114c,0xec05f008),(0x4003002001020,0xec14e05f008),(0x8004003002001,0xec14e05f),(0x3002001023020,0xec05f008004)]) (
  TL [(0x1e1003077002001,0xec05f008004),(0x40031e2002001,0xec05f008),(0x8004003002001,0xec18105f),(0x3158077002001,0xec05f008004),(0xee003077002001,0xec05f008004),(0x4003077002001,0xec05f125),(0x400300200108c,0xec05f008),(0x40ed003002001,0xec05f0e0008)])) (TN (
  TL [(0x4003002001106,0xec05f00810a),(0x30020011061da,0xec05f008004),(0x4003002001106,0xec05f1dd008),(0x8004003002001,0xec05f1dd),(0x30020011061de,0xec05f008004),(0x3002001197106,0xec05f008004),(0x3052002001106,0xec05f008004),(0x4003002001106,0xec05f008076)]) (
  TL [(0x40030020011e8,0xec05f008),(0x400313c002001,0xec05f008),(0xf5004003002001,0xec05f008),(0xf5004003002001,966751),(0x8004003002001,0xec05f127),(0x8004003002001,0xec1e905f),(0x41cc003002001,0xec14305f008),(0x125004003002001,0xec05f1cd008)])))) (TN (TN (TN (
  TL [(0x40f4003002001,0xec05f008),(0x80f4003002001,966751),(0x4144003002001,0xec05f008),(0x4144003002001,966751),(0x40f9003002001,0xec05f008),(0x40f9003002001,966664),(0x40fe003002001,389128),(0xed01e003002001,0xec05f008004)]) (
  TL [(0x400317d002001,0xec05f008),(0x4003052002001,0xec11505f008),(0x8004003002001,0xec11505f),(0x3077052002001,0xec05f008004),(0x3158052002001,0xec05f008004),(0xed003052002001,0xec05f008004),(0x8003052002001,0xec05f07e),(0xee003052002001,0xec05f008004)])) (TN (
  TL [(0x8004003002001,0xec15905f024),(0x40031b9002001,0xec05f024008),(0x40ed003002001,0xec05f024008),(0x8004003002001,0xec05f07e024),(0x416d003002001,0xec05f008),(0x40ee003002001,0xec05f024008),(0x8004003002001,0xec14005f024),(0x41cc003002001,0xec05f024008)]) (
  TL [(0x40ed003002001,0xec05f125),(0x4003002001018,0xec05f008),(0x4003069002001,0xec05f008),(0x8004003002001,0xec14305f07e),(0x8004003002001,0xec05f0f1),(0x8004003002001,966897),(0xee00300200114c,0xec05f008004),(0x40ee003002001,0xec05f00819d)]))) (TN (TN (
  TL [(0xee003002001020,0xec05f008004),(0x4003002001020,0xec05f008125),(0x4003002001020,0xec14305f008),(0x4003100002001,0xec05f008),(0x8004100002001,966751),(0x15d004003002001,0xec05f0e0008),(0x4003158002001,0xec05f00815d),(0x15d004003002001,0xec15905f008)]) (
  TL [(0x1e3003158002001,0xec05f008004),(0x315817d002001,0xec05f008004),(0x4003158002001,0xec05f0081e4),(0x31581e2002001,0xec05f008004),(0x4003158002001,0xec05f184008),(0x8004003002001,0xec05f184),(0xed003158002001,0xec05f008004),(0x4003158002001,0xec05f07e008)])) (TN (
  TL [(0xee003002001106,0xec05f008004),(0xee003002001106,0xec008004),(0x4003002001106,0xec14005f008),(0x1cc003002001106,0xec05f008004),(0x4003002001106,0xec05f008125),(0x4003002001106,0xec14305f008),(0x4003002001106,0xec143008),(0x4003002001106,0xec05f0081db)]) (
  TL [(0x40fa003002001,0xec14305f008),(0x40fa003002001,0xec05f008),(0x80fa003002001,0xec14305f),(0x80fa003002001,966751),(0x8004003002001,0xec18b05f),(0x8004003002001,0xec1ea05f)])))))
noncomputable def s62_st9 (i : Nat) : List Nat := getW swAt (s62_stT9.get (0,0) i)
noncomputable def s62_hT9 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x100d00c00b002004,61454,0xfa471403e88c5,0x271281803e8806,0xfa473003e88cc,0xfa436803e880d],[0x100800d00f00e004,0x17016005,0xfa451003e8844,0xfa201409c51c4,0x271861409c58c5,0xfa402809c6a05,0xfa404c03e880b,0xfa405803e8814,0xfa806403e9817],[0x101800b01900200d,0x1d01c01b01a,0xfaa71803e91c5,0x271c45403e9015,0xfa407803e90db,4106271],[0x100c00b00d00201f,0x2102001a,0xfa201803e88c4,0xfa473003e88cb,0xfa436803e880d],[0x100d02001a01f008,135178],[0x102301100200b022,0xc026025024,0xfa431003e9003,0xfa435403ea9c6,0xfaa08403e901b],[0x1025023024011022,0x100102701000200b,0xa00502600d,0xfa400c03e9002,0xfa403403e9004,0xfa403c03e900e,0xfa404c03e9012,0xfaa55009c7893,10256601],[0x100c00b00d00202b,0x2e02d02301b,0x272281003e8804,0xfa471403e88c5,0xfa233003e88cb,0xfa436803e89cd]]) (
  TL [[0x100800900200a012,0x102301b09a00502d,11],[0x1015002031033029,0x108500a005008017,45082,0xfa234803ea1d1,0xfac04c03f4192,0xfac0600a28913,0xfba7680a29118,0xfac0700a298db,10658076],[0x10180020cc09e031,0x1a008085,0x28aa47003e981b,10662173],[0x1011002027031008,0xb009099034,0xfd206003e9896,10664223],[0x100200a00802f005,0xb085034,0xfa206003e88d0,4102172],[0x100d00a031008002,20491,0x28a233803e884e,0xfb053c03eb14e,0xfa20400a2c1cf,0x28a434803eb012,0xfba55803e8814,4108311],[0x100b00208503100a,0x109d00803409a0a2,135177,10668552],[0x103105e05c085008,0x1c00a018011002,0xfa224403ee88f,0x28b447803ee813,10672415]])) (TN (
  TL [[0x100d01c01a008002,40971,10430863],[0xd00801c002,0x27d013409f694c],[0x102301a01201c002,32779,0xfa253809ee88e,0xfa254009f4890,0x27dc75809f5990,10451353],[0x1a01c002,0x27e253009f804c,0x27e454809f394d],[0x1c01a00b002,10459476],[0x100200506906a01a,0x1d01c04f023008,0x27c844003f0810,0xfaa36003f0813,0x27de46c09fa118,0x27ea47003ea8dc,10459421],[0x100204b01a020008,33,4100106],[0x100b02104b01a008,0x6500c00a01c00d,0xfaa12009fb201]]) (
  TL [[0x100500800b10d012,0x102e02f05600a023,53478,4108438],[0x6000a00801b005,0xfac06003e8886,10836255],[0x100b099005012008,0x101a02e02f06500a,1064987,10838539],[0x101a06900a023005,8,0xfae06003e8886,0x295a47003ef01c],[0x100a03400800500b,0x8f00200d,0x27aa30c03e9803,0x295c71003ea144,0xfa602403e8805,0xfaa55803e880b,4102167],[0x100508f054090008,0x100a00901a099011,28,0xfaa01803ec084,0x29604780a57918,10848543],[0x108f00a057008005,114697,0xfca21403eb082,0xfac07003e9886,0x296447c0a4211c],[0x100a03400800500b,0x9001c002,0x27aa20803e9002,0x27ac20c03e9003,0xfa451009f5183,0xfa454c03f2805,0xfac0500a599d3,0xfac05c0a579d6,10756311]]))) (TN (TN (
  TL [[0x101801105c05d054,0x101b01a00805e002,0x5b00901c,0x278045c09d4915,0xfba38409de918,10357025],[0x1042005012057056,0x5b00901c008002,0xfac35809d3915,0x276445c09d5116,0xfa236c09da118,0xfbe37803ee9db,4120737],[0x100200506105d060,0x100901c01b008062,91,0x276a45c09d5915,0xfb607c09e1118,10361119],[0x1005008067066065,0x105d04a012002048,471049,0x278882c03ec1cb,0x276045403ee0d5,0x277c46409db118,0xfb826c03e889a,0xfb008003ee09c],[0x100200506906a051,0x9023008,0x276245403ef0d5,0xfae36009db917,0x277e46409e2918,0x278c47003ef01c],[0x101d01a00200e016,61444,0xfa401803e91c5,0x278e81803e99c6,0xfa473003e88cc,0xfa273403e90cd,4100250],[0x103401c07500200e,106505,0xfa431803e9005,0xfa637003eb1c6],[0x101d00200e07601a,0x7800804b077,0xfa232803e99c6,0xfa433403e91ca,4100250]]) (
  TL [[0x10570dd03901c0f4,32779,0x28ce50403eb041,0x273020803eb042,0x279c20c03eb043,0x27f81100a41943,0x28641140a02144,0x28a65140a19885,0x290873803eb00e,0xfd653c0a3604f,0x28ec64003eb010,0x290a74803eb012,0xfac0500a3e853,0x290c55803eb056,0x29101640a439d6,0x29145640a44899],[0x106500b00507601a,0x100a04a012015029,0xdb01d07801c072,0xfaa20803ea081,0x291682c03ec083,0x291884403ee191,0x29124700a440dc],[0x10290690510050f7,0x104f023010008015,0x1d00b05300a,0xfaa20803ea081,0xfd221403ec083,0xfd264803e9086,0x291a44c03f4813,0xfba76803f4818,0xfd20700a450db,10776860],[0x101c01a03401800b,647173,0x291e71003e9144,0x286831403e9045,0xfaa02c03ea945,4106585],[0x101a01803400b008,0xa00d021002],[0x101802303401200b,0x100d00100201c01a,8,0xfa650c0a1a083,0xfa65140a1a885,10781142],[0x1c01a03401800b,0x286c1140a03144,0x29225500a2b145],[0x109e05100507601a,0x104f023010008018,118793,0xfaa21403ea803,0xfaa36003e9086,0xfaa3700a49118,0x29224740a4991c]])) (TN (
  TL [[0x102300201a021008,0xa102400504b,0xfb00480a0c20a],[0x1069023002008010,0x240250a3011005,0xfb004c03ec011,0xfaa06003ea816,0x28344780a0c918],[0x101a024025002008,0xa00902104b],[0x100b023012008002,0x102e0a306e00d01b,10,0x280e23c03eb00d,0x281424003e894f,0x282424c03e8811,0x283465c0a0a094],[0x109d005002024023,0x101000801a07a00b,36882],[0x102e01b0a5023012,0x2f02d00a008002,10541572],[0x10090340020a902d,0x802301b08f,0x283871003ec0c4,0xfa222403ec005,0x283a36803e880a,0x283e46c0a0f11a,0x284227c0a1011d,4110753],[0x100202e0ab023012,0x5601b00a00802d,0xfb07280a11203,0xfb02680a11a0b]]) (
  TL [[0x105602e02313b012,0x5700a008005,0xfa260c0a6d201,4108438],[0x10090340050f5057,0x1c0120230080e8,0x29b260803e9082,0x288c21803ea804,0x290a44003eb0d0,0xfba75c03e90d7,0x290846803eb01a,0x29b62840a668db],[0x1005056076012008,0x2113000a05702e,0x29b882403e8983,0xfac24403e9190],[0x101101c008134023,0xa01a0250cb005,0xfaa01403ea982,0x290c24003ee98f,0xfaa06c0a6e892,10907931],[0x1023010134011008,0x101a00200b053025,0x1c13e00d12f001,0xfba50403ea841,0xfaa01003ea802,0x288e2140a6f084,0x290e23403f480d,0x29be23c03ee80f,0x29c034c03ea813,0xa7640a6b899,20954],[0x100a076005012008,0x105706602e056065,0x13000d01c,0x29102400a70a0b],[0x102e01207600801a,114802,0xfb850403ea841,0x29c482803ea942,0x29122380a6d94d,10909975],[0x106900a008023005,81,0x291424003e9886,0xfaa0700a71893,10907932]])))) (TN (TN (TN (
  TL [[0x1f00b002008034,0xfa401003e91c2,0xfa431803e91c5,0xfa405803e908c,0xfae76003e88d8,0xfb037003e90da,4112609],[0x101202b005002034,0xd02300801b00b,0xfa231003e89c2,0xfa235803e888d,0xfb075c03e88d7,0xfb036c03eb0da],[0x101a01800200803c,0xc00b01d01c,0xfa400c03e8883,0xfa401009cca03,0xfa431803e91c5,0xfa423003e888a,0xfa435803e9015,0xfaa77003e88dc,0xfaa37c03e901d,4106465],[0x101001100803e00d,0x100b00201d01c01b,12,0x273441403e8885,0xfa405403e900c,0xfa225c09cb915,0xfaa38409cd917,10281249],[0x100b002012005042,0x100a01c02300800d,12,0x271640c03e8883,0x273a80c03ea803,0xfa422803e98c4,0xfa225403ea88d,0x273045803eb016,0xfaa76c03e88db,0xfaa28403ea8de],[0x100800204400500d,0xc00b00a01c01b,0xfaa01403ea9c4,0x273c41803e8886,0xfa426003e888d,0xfaa07c09cf918,10289439],[0x101a00500b008048,0x100200a04a012023,49165,0xfa221003ea0c3,0x274281003ea804,0xfaa02c03ea806,0x274484403ea9d1,0xfa225803ea8d5,0xfa226803ec097,0xfaa27003ea89b,4106272],[0x100801a00200504d,0x100b00a04f023010,12,0xfa221803ea0c3,0x274641803ea006,0xfaa23003ea986,0xfaa35403e888d,0x274846003eb818,0x274a47003ea81c]]) (
  TL [[0x100b05109a04f00a,0x101000801a005002,339977,0xfa223403ea08c,10684700],[0x100b01a01500e017,0xd400f00402901d,0xfa401803e91c5,0x28c481803eb1c6,0xfa422c03e908a,0xfa236003e9017,0xfa477803eb1d8,4108511],[0x100200b0d5033029,0x103b01c0d6017015,106711,0xfbc34c03e9012,0x28c846c0a319d3,0x28cc4700a328dc,0x28ce37c03e91de],[0x101502907807601a,0x80db01d00b04b,0xfa40080a34201,0xfa421003e9083,0x28d474c0a34a08,0xfd23600a35a13,10707167],[0x100202101a04b008,49162,0x28da81c03e9002,10711568],[0x101101c0df00b0de,0x105402502301a015,0x1d00d0e0,0xfa420803e9001,0xfa401403e9083,0xfa476803f51d3,0xfd637003e91db,4151329],[0x10100230de01101a,0x10020540df00b025,0x507800d01c001,0xfa400803e9001,0x28de21003e9004,0xfa403c03ea145,0x28e036403e9013,20954],[0x10bc0150290e80e6,0x105702e01d00b01a,233,0xfac70403e9081,0xfa22080a38a01,0xfac20c03ef182,0xfd221803eb084,0xfd205c03f49d2,0x28e486003eb018,0xfac37c03f11de]])) (TN (
  TL [[0x202104b01a008,4100104],[0x1005020002076008,0x2100a01a00d057,0x280080c03ea9c3,0xfaa23403e908a,0x27f825803ea095],[0x1008002024033029,0x107a021023010015,118795,0x280244803e9012,0x280445c03e9017,0xfa406c03e91da,0x28083700a0191b,4108513],[0x100802407609e01a,0x101b023010018002,118793,0x280c4740a0291b],[0x101a00202104b008,45108,4100119],[0x1023024002011010,0x9022027,0xfa405c03e9016],[0x100800d0a0024002,20514,0x280233803e900e,0xfa414003e900f,0xfb05400a038d0,0x280434803e9012,0xfb005003e9013,0xfa40580a040d4,0xfb855c0a04857,4112409],[0x101a00508e002023,0x100b021012010008,10,0xfb005c0a03912,0xfc806c0a04117,10506529]]) (
  TL [[0x105300b09a04f00a,0x100801a034005069,0x51009010,0xfa221803ea885,0x29828440a5fa08,0x298e4700a63118],[0x100205802104b008,0x1d01c01a018,0xfa404403e918f,10895897],[0x101a01802104b008,118812,0xfa401003e9182,10897945],[0x100202104b01a008,0xc00a00b,0x299482003e8801],[0x112f01a00a008005,28,0xfb650403ea841,0x288421003ea802,0x28fc1340a65885,10903696],[0x2101a04b008,0x299060803e9001,10897805],[0x105601c01a076008,0x1059057018005058,0x13000a12f,0xfaa01003e9083,0xfd224003ea886,0xfaa7540a3f891],[0x102307801c099008,1241206,0xfbe50403ea841,0x288621403ea943,0x299c7480a6694e,10909977]]))) (TN (TN (
  TL [[0x102d01c012080002,0x101a00a02300800e,29,0xfa230c03e89c0,0x279e81803e9806,0xfa602c03e90ca,0xfb026803e91cc,0xfa627c03e989c,4106657],[0x100e00b00208601c,0x3301501a017016,0xfa431803e91c5,0xfa422803eb1c6,0xfa636003e91d7,0xfa407803eb1d8,4108319],[0x100b08708603300e,0x1c029002,0xfa400c03e9002,0x279071003e9004,0x279c31403e9045,0xfa402003eb145,0x272c22403e9009,0xfb002c03e900a,0xfac05003e9013,0xfac05c03e9016,4112409],[0x103400200807601a,0x1d00e02100b,0x27a280803e9182,0xfa431803e9003,0xfa426803ec1d8],[0x101001100807500e,0x200902300b,0x27a441403e9005,0xfa406c03e900c,0xfb008409e991b],[0x100200b012005088,0x100e01a00a023008,29,0x271640803e9082,0x27a880803e9802,0xfa422403e88c3,0xfa605803e988d,0xfac26803ec1d7],[0x100800207500500e,0x1c01a00a009,0xfac01403ec1c4,0x27aa41803e9086,0xfa427003e988d,0x27ae47c09eb11c],[0x101c00800207601a,0x7701800e,0xfa431803e9002,0xfaa77003e9096,4106463]]) (
  TL [[0x10de01a054011010,0x102301c00801b00b,9,0xfa401403e9004,0x29364840a4d116],[0x10de00201a03400b,5,0x27a420803e9002,0x27a620c03e9003,0xfa601403e9144,0xfa605003e9153,0x29347580a4e0d4,0x293a35c03e9817,4125017],[0x10270080090f5023,0x10100570cb005011,0x1c01a02100b012,0x293845c03ea885,0x293a46c03e989b,0x147880a4f121],[0x1011005060061008,0x900a01c01a076,0xfb001803ea884,0x294047c0a4f91c],[0x102702301a021008,0xfe00900504b,0x294282803ea885],[0x1023011005008010,0x90250ff051,0xfa421803ea884,0xfd206003ef096,10817816],[0x101b03401200800b,0xff00d001002023,0x287221003ec042,0x287421403ea144,0x293c2500a4e093],[0x102e02301b101012,0x2f00a00b008005,10820100]])) (TN (
  TL [[0x103400200b099008,0xa01b02101a,0x286e80803ec182,0xfa431003e90c3,0xfb02700a1c218,4143263],[0x100200b0090a9023,0x101201000801a011,0x2d01b027021,0xfaa2300a1c905,0x287448403e989b],[0x102301b0020bf012,0x100502e00a00800b,0x2d02f02b],[0x102e02301b02d012,0x2f00b0020bf08e,0xfa602803e8809,0x286034c03ea00b,0xfd20580a1d9d4,0xfbe16403ec017],[0x109000a00802d005,8201,0xfa203403eb0c3,0xfca07003f289b,0x287a47c0a1e11c,10613027],[0x10020120b408102d,0x102100b0090340b0,0x502300801b0a2,0x287e80803e8802,0x288083c03e91c5,4106657],[0x1059018002099008,0x100a02d01d01c00d,176,0xfaa60c03e90c2,0xfa43100a20a03,0x288487003ef898,0x288647c03ea81f],[0x10540c501100d01b,0x105c01d012010008,0xa02d02306e002,0xfaa0300a22105,0xfa225c03ee895,10627361]]) (
  TL [[0x4b02101a008,0xfb050003ea840,0x29e06200a77182,10979861],[0x107802101a04b008,157,0x278850009d1040,0x283050809ec841,0x28921100a79143,0x29161180a30045,0x294251c0a4c887,0x29581240a79948,0x29a022c0a6204a,0x29c42340a7084d,10985875],[0x106604b02101a008,20581,0xfaa21403ec183,0x29ea8740a7820a],[0x2104b01a008,0xfb050403ea841,0x29e28240a77983,10987918],[0xb100805100a005,0xfaa00c03ea0c2,0xfa823003ea005,0xfaa07003eb818,10989852],[0x100b00a097008005,0x20a300d069,0x274630803e8802,0x27b430c03e9003,0xfa201403e9144,0xfa202003e8806,0xfa202c03e9009,0xfa404803e880c,0xfa205003e9153,0xfa455803e8815,0xfa406003e9817],[0x806900a005,0xfaa20803ea081,0xfae01803eb885,0xfd207003f4810,10991900],[0x100a0510080fc005,0xb0ff00d099002,0x274620403eb801,0x274820803eb802,0xfc250c03ec043,0xfae01403ec144,0xfd20380a25885,0xfb053c0a468ce,0xfd204803eb810,0x298c35403eb814,0x29c615c03ee956]]))))) (TN (TN (TN (TN (
  TL [[0x102301b02d02b012,0x100801c00d00102e,0x2f00a00b,0x272460c09c58c3,0xfa402409c99c4,0xfa404803e900a,0xfa405803e9013],[0x100800500200b030,0x3200a031,0xfaa70c03e88c3,0xfa231403ea9c4,0xfaa35403e888c,0xfaa07003ea99b,0xfaa07c03ea89e,4098083],[0x103000b00a008005,8241,0x272821003e9802,0x272a25003eb00d],[0x101c01600400200b,0xc01d00e01a00d,0xfa431803e91c5,0xfa233003e99c6,0xfa433403e91cc,0xfa406803e89cd,10268954],[0x102001f00200b008,0xc00d021,0xfa401003e91c0,0xfa431803e91c5,0xfaa03403e88cb,0xfa426c03e90da,4100254],[0x101b01202b00b002,0x100d00a02d023008,12,0xfa231003e89c0,0x272881803e8806,0xfa432c03e880a,0xfaa36803ea80c,0xfaa27c03e889c,4106657],[0x101700400203400b,0x1e01a01501c,0xfa471403e9004,0xfac71803e90c6,0xfa405c03e908b,0xfac76003e88d8,0xfac07003e901b,0xfac37c03e91de],[0x102903603501e00b,0x1c00200d,0xfa400c03e9002,0xfa401009c7183,0xfaa51403e9045,0xfa402403e9008,0xfa402809cb089,0xfa404c03ea80b,0xfa405803eb014,0xfaa05c09cb9d6,0xfaa06409cc0d7]]) (
  TL [[0x100200a056008005,0x1c031042,0x28a624003e888f,0xfa607003eb013],[0x100500a085008002,114699,0x28a223403e984d,0xfac03803ea94d,0xfd253c0a2a08e,0xfaa54c03e9850,0xfa60500a2e1d3,4102167],[0x10ca00b00203100a,0x109d00809b01809a,0x1a085009],[0x102100b01a008002,40973],[0xa01c00800b002],[0x102101c0a101100b,0x500109d023010,0x28ba35c09fd083,10678489],[0x101c00a00b008005,8204,10576004],[0x109800500904a021,0x101201a066002008,0xc07201c,0x28ba8140a2fa04,10682897]])) (TN (
  TL [[0x209700a008005,0xfa600803e8801,0xfac03409fb884,0x27f225009fc090],[0x102d097020002008,0x2101a00a01b,0x27ee81803e89c0,0xfa432c03e90ca,0xfaa27c03ea09c],[0x1009008002021020,0x1a00a01c00c,10473996],[0x102000b00807601a,0x102100201d01c015,120,0x27f680803e91c2,0xfa402403eb1c6,0xfa422c03e908a,0x27f837c03ea0d8],[0x102102004b01a008,2,4100105],[0x100904b01a020008,135170,4100108],[0x100b005002099008,0x2102001a00a01b,0x27fa80803ea1c2,0xfa823403e9089,4104406],[0x1009098008021020,0x101a00c00a01c002,120,0x27fe83c09ff202]]) (
  TL [[0xa03400800b005,0x296a5080a5a042,0x28781100a05943,0x29081400a5b14f],[0x101a03400500b008,0xd02100200a,10510724],[0x101a03400800b005,10,0x296e50c09eb842,0x29641400a1e844],[0x103401c00800500b,10,0x287c1100a07143],[0x9b01c00b,0x29725040a5c041,0x281e50c09ff843,0x28b25100a20044,0x29765300a5d04c,0x297a5340a5e04d,0x297e5480a5f052],[0x102111f01c01100b,0x100100209d023010,20734,0xfa40100a08183,0x298275c0a60084,10883289],[0x1c00a00800b005,10885253],[0x109800500904a021,0x101a0a2065072008,0xc01c012,0x298882c0a5f208,10889745]]))) (TN (TN (
  TL [[0x100b02104b01a008,49162,4098056],[0x102301a011002079,0x107b00d01c02507a,118798,0xfaa71803e9002,0xfa405c03e9095,4106273],[0x102502307901101a,0x100b07a00205c010,0x7b07800d00101c,0xfa401003e9001,0x279023403e900d,0x279223c03e900f,0xfa404c03ec150,0xa76409e50d9,20954],[0x101d00e01a002080,0x2e081056,0x279680c03e9003,0xfa402803e91c5,0xfa673403e900c,4100250],[0x102302e080056012,0x100800100b08101b,450570,0xfa450809c58c2,0x279a71009e6182,0xfa402803e9008,0x279c24803e9012,0xfac55003e9013,4100118],[0x100800500e002084,0x101a00d01c00a085,29,0xfac70803e88c2,0xfa631403ea9c4,0xfac25403e988c,0xfa626003eb197,4106655],[0x106008400a008005,8220,0x279e21003e8801,0x27a024003eb00d],[0x101c00e00800201a,0x1d021020,0xfa431803e9003,0xfa426803e99cd]]) (
  TL [[0x100202104b01a008,45108,4100117],[0x100202104b01a008,0xc00a00d,0x292881c03e8802],[0x10fc01a00a008005,11,0xfb010803eb801,0x292a2140a1c084,0x292c2500a3e04d,10795284],[0x10fd02f00b034008,0xa01b0fc005,0xfb020c03e9082,0xfae73c03ec086,4147222],[0x10fd05600b076008,0x102100a00d034005,26,0xfce21803e9083,0x293084003f39d0,0x28fa25803f4895],[0xb02104b01a008,0x293282803ec002],[0x102200200d03400b,5,0x27a430c03e9003,0xfaa01403e9004,0xfa40240a1c8c5,0xfaa02c03e900a,0xfaa05c03e9016,4106265],[0x101802702104b008,0x1d01c01a0fe009,4100101]])) (TN (
  TL [[0x10ae01806e00201b,0x100806001d01a012,41005,0x284640c0a0e1c2,0xfa622803ea9c5,0x284825803e888b,0x284c4780a1291c,4106657],[0x102d002099012008,0x102101a0b000a01b,46,0x285080c0a13a02,0xfb07280a14a04],[0x10080110a3002023,0xa02d0b1069025,0xfaa70c03ec1c2,0xfb005c03e888c,4106267],[0x10a3023010011008,0x109706900b025002,0xa00500d001,0xfa400803e9001,0xfa401803e9004,0xfa403c03e900d,0xfa40440a1508f,0x285624c03e9013,4100117],[0x101b02d0b4023012,0x10b500a009008002,46],[0x10b000901200202d,0x101b00a02100b081,84029448,0x285883403e91c5,4104609],[0x100200b01202d0b6,0x102901d01a00d015,0x8100a005023008,0x271640803e90c2,0x285c7080a16982,0xfa430c0a17a02,0xfa431003ec084,0xfa471409e7104,0xfaa22803e8889,0xfd226003ec08b,0xfd22700a18118,0x286227c03ee9de,0x286647c0a190df,4147617],[0x101802d00b00901b,0x101d01a01200d0a9,0x806e00209e,0xfa47140a1a104,0x286a47c03ea80b,0xfaa6840a1b120]]) (
  TL [[0x100a14000801c005,0x7600200b00d060,0x273c30803e8802,0x29c871003ea144,0xfa202003e8805,0xfb054c03e880b,4098068],[0x100a14100801c005,0xb07600200d061,0x273c20403e9001,0x273e20803e9002,0xfbe01403e9144,0x29ca73c03e914f,0xfac05003eb010],[0x100d01a04b005008,0x100b02100201c00a,12,0xfb650403ea841,0x293e63c0a0a984],[0x100a14200801c005,307213,0x278650409d0041,0x28901100a73143,0x29561340a7394c,10961299],[0x101d01a01c01100b,0x109d02301009c,0x29d22100a0b983,0x29d63640a751d7],[0x101c00b00a008005,12,10969221],[0x106900905104f00a,0x100801809a078005,0x5300b010,0xfa421803ea885,0x29da4700a75216],[0x100204b01a021008,413701,0xfb06400a7720a,0x29de87403ea892]])))) (TN (TN (TN (
  TL [[0x500800b002,0x274c74c03e9013,0x274e35003eb014,0x275035803e9016,0xfac05c09d49d6,0x275675c09d50d7,0xfbc56403ee059],[45058,0x275a53c09d604f,0x275e54009d7050,0x276254809d8052],[0x100a00d00b008002,26],[0x1a00800b002,10326098],[0x102301b01200b002,32781,0x276674c09d38d2,0x276825c03ef856,0x276c26409da997,10336665],[45058,0x277253c09dc04f,0x277654009dd050,0x277a54809de052],[0x1c00b002,0x277e55009df054],[0x101800805905a058,0x7300901c00203c,0x275045803e90d6,0x277846003ef8d8,0xfb677003e88dc,0xfbe37c03e901d,4120801]]) (
  TL [[0x101b02e0e60bc012,0x10010020570e8023,0xcb06e00a00b008,0xfa250409c5881,0xfa20080a399c1,0xfa801003e9803,0xfa25140a18085,0xfd204c0a3a1cf,4147222],[0x100502909300b0eb,0x101c06100a008015,0x1d01a0ed,0x28c660403eb081,0xfac20c03eb082,0x28ea21803f4185,0xfac04803f51d1,0xfac25c0a39112,0xfac06c03f11da,0xfac0700a3b11b,0xfac07c03f499e,10729759],[0x109006100a008005,0xb01c0eb,0xfac10803eb041,0x28f223c0a3c085,0x28f645c0a3d093],[0x100801c03400b01a,86057,0xfa420c03e9001,0xfd234c03e9084,0x28fa37c0a3e1d8],[0x101c0120e603400b,0x100801500502902f,106531,0xfa420803e8881,0xfac21003eb083,0xfac73c03f4886,0x28f284c03eb013,0xfd275c03eb016,0xfac37c03ee9de],[0x100800b01c07601a,0xdb015018029,0xfa420803e9001,0xfd234c03e9084,0x28fe37c0a3f1dc],[0x105401a0ef01801c,118,0xfa400803e9001,0xfa450c09cb882,0xfba0140a40084,0xfc404003e914e,0xfba55c03ee814,0x29044640a408d9],[0x10120e600b0f401c,0x101500502905601a,0x23008039,0xfaa20803e9881,0xfac21003e9083,0xfac7400a18886,0x28f484c03eb013,0xfd276c03eb1d5,10746078]])) (TN (
  TL [[0x100502409108f008,0xa009002,0xfa426003f2816,0x28184700a05918,0x281c48c0a0691f],[0x107a0080020a1024,0x102300901001a034,10,0x28208440a07a08,4098273],[0x101802100204b008,0x1d01c01a0a1024,4100114],[0x101a05c002011010,0x102301c00801b079,36,0xfa404403e908f,0x282248403e9012],[0x100b07a07801a002,20601,0x280223403e900d,0x280623803e900e,0xfc814003e914f,0xfa454c03f2950,0x282435003e9054,0xfaa05c03ea954,0xfaa5640a098d7],[0x1005008056002023,0x101a021012010024,40988,0x28122480a02090,0xfaa06c0a09117,0x28284840a0991b],[0x1002005062060008,0x2400a01c01a,0xfa424c03ee011,0x282c47c0a0a91c],[0x100809c078002024,0x106e023009010018,10,10533398]]) (
  TL [[0x1c02104b01a008,0xfb850403ea841,0x299e45c0a6820a],[0x105c13201a01801c,0x7600507900b,0x273430803e9002,0xfaa01403e9144,0xfa40200a220c5,0x290024803ea80b,0xfb005003e9153,4106585],[0x105413301a01801c,0x50de076002,0x273420403e8801,0x273620803e8802,0xfa201403e9144,0xfa204003e914f,0xfa20500a548d0,4110681],[0x1023011005008010,0x1c02513401a,0xfa421803ea804,0xfae24403ee88f,0x29a246003ee813,10916126],[0x113501801200801c,0x100d00100200b023,106804,0xfba50403ea841,0xfaa5100a22084,0x28b46140a22885,0x295223c0a4088d,0x295424003ee94f,0x29a465c0a58190],[0x7613501a01801c,0x278250409ce041,0x29a61100a08943,0x290422c0a6a144,0x29aa1340a4d94c,0x29ae5480a6b14d],[0x100502e023139012,0x5600a008057,0xfa46540a6c202,4108438],[0x104200500201c056,0x1202300813a085,0x29b263c03e888f,0xfac2440a41890,0xfaa75c03e88d7,0xfaa36c03e981a,4106401]]))) (TN (TN (
  TL [[0x101208000500208a,0x100805701a00e01c,35,0xfa670c03e98c2,0xfa625403e988d,0xfaa76c03eb096,4106462],[0x100e00200507601a,0x100a04a012008066,487453,0xfaa61003ea0c2,0x27b284409ec204,4112533],[0x100805100200508b,0x100e00a04f023010,29,0xfa421803ea0c2,0x27b441803ea806,0xfa423403ea88c,0xfb006003ec095,0x27b647003ea81c],[0x3b00501a01c002,0x27b873c03e914f,0x27ba34003eb010,0xfac05009ef1d3,0x27c075009ef8d4,4131161],[0x1a01c002,0x27c413409f094c,0x27c854809f194d],[0x103401102703b01a,0x100b009023076002,0x1d01c01b,0x27ca46809ef110,0x27ce47009f311b],[0x103400508e00201b,0x101d01a01200d06e,45064,0xfc074809ee911,0x27be45803eb096,0x27d247c09f411e],[0x100200509003b08f,0x101a00b009008091,28,0x27d446009f0110,0x27d646c03e88db,10445084]]) (
  TL [[0x100201b00b08e02f,0x1008103031034005,35,0xfa674403e88d1,0xfa874803e88d2,0xfa606803e8815],[0x102f02302e105012,0x1b00a00b008005,0xfa26080a52201],[0x101800b00510601b,0xa00801d01a06e,0xfa601003e9981,0xfac25403f49d2,4108310],[0x100502f099012008,0x101a10400a01b02e,33,0x294a82003e8982],[0x10110050ff00b023,0xa01b0250080cb,0xfa801403ea181,0xfae25c03f49d0,4124827],[0x10230100ff011008,0x100100200b025051,0xa00510900d0fc,0xfb010803ec001,0xfa801003f0142,0x28762140a53084,0xfb003c03f480d,0x294e24c03f4813],[0x101802f058099008,0x100a00b01d01c005,260,0xfbe21803e9081,0x295084003ed990,4147217],[0x101105c00b10a01b,0x101201000806e005,0xa01d00d,0x295244803ec085,0xfa225c03ee895,10834209]])) (TN (
  TL [[0x10230080020c8012,0x108005700502e00a,0x1b02d05601c00d,0xfca6600a19096],[0x10c802e023056012,0x101a01c00208101b,110,0x284a6100a10942,0xfa602803ea848,0x286024803ea80b,0x286214c0a23152,0xfce1500a19893,0xfaa0640a239d7,10623193],[0x100200a00801b005,97,0xfbe06003e888d,10633503],[0x100200901206e02d,0x101c01d00b0b4018,0x230080ca00a01a,0xa77003e91c5,4106657],[0x100a099002012008,0x102d02e01a066005,720923,10635793],[0x100200800a023005,106577,0xfae06003e888d,0x289447003ea81c],[0x100a0080b1005023,8297,0xfaa50c03eb942,0xfaa02403ea848,0xfa803003ea00b,0xfae05003f4812,0xfaa1540a25894,0x289825c03ea817,0x289c45c0a268d7,4106264],[0x100208102d099008,0x1b00a0090cb04b,0x28a087c0a27a04]]) (
  TL [[0x800a005,0xfaa00c03ea802,0xfaa01803ea885,0xfd204003f480f,4147219],[0x105300800a12f005,0x113400b07600201a,28,0xfbc50403ea841,0x27b420803ea802,0x27b620c03ea803,0xfaa51009fa183,0x289821403ea805,0x291a23403f480d,0x291c23803f480e,0xfd253c0a4918e,0xfaa54c03ef050,0x29a275803ea814,0x299c35c03ea817,10971352],[0xa008005,0xfae50403ea841,0x289a21003ea802,0xfd20340a7b085,10991760],[0x9900800a12f005,0x278c50409d2841,0x29f25080a7c042,0x28941100a0c943,0x28c21140a27084,0x29f652c0a7d04b,0x295a1340a5114c,0x29c053c0a6384e,0x29f81440a67050],[0x1c00b00a008005,0x29fa2140a28084],[0x101101c00800b00a,0x109d01009a,11006085]])))))
noncomputable def s62_h9 (i : Nat) : List Nat := s62_hT9.get [] i
noncomputable def s62_chk9 (j : Nat) : Bool := stOKF false s62_T s62_t 8 374 s62_st8 (s62_st9 j) (s62_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C9_0 : sp s62_chk9 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C9_1 : sp s62_chk9 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C9_2 : sp s62_chk9 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C9_3 : sp s62_chk9 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C9_4 : sp s62_chk9 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C9_5 : sp s62_chk9 32 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C9_6 : sp s62_chk9 32 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C9_7 : sp s62_chk9 30 224 := span_ok (by decide +kernel)
private theorem s62_C9 : sp s62_chk9 254 0 := (range_split s62_C9_0 (range_split s62_C9_1 (range_split s62_C9_2 (range_split s62_C9_3 (range_split s62_C9_4 (range_split s62_C9_5 (range_split s62_C9_6 s62_C9_7)))))))
theorem s62_I9 : LevelNF false s62_T 9 254 s62_st9 := levelStepF s62_B s62_W s62_I8 s62_C9
noncomputable def s62_stT10 : BTree (Nat × Nat) := TN (TN (
  TL [(0x400300200101d,0xec05f008),(0x401e003002001,0xec05f008),(0x4003002001020,0xec05f008),(0x15d004003002001,0xec05f008),(0x4003002001023,0xec05f008),(0x8004003002001,0xec05f024),(0x4003002001106,0xec05f008),(0x8004003002001,0xec18e05f)]) (
  TL [(0x40ed003002001,0xec05f008),(0x8004003002001,0xec05f07e),(0x40ee003002001,0xec05f008),(0x8004003002001,0xec14005f),(0x41cc003002001,0xec05f008),(0x125004003002001,0xec05f008),(0x8004003002001,0xec14305f),(0x1db004003002001,0xec05f008)])) (TN (
  TL [(0x4003002001197,0xec05f008),(0x4003052002001,0xec05f008),(0x76004003002001,0xec05f008),(0x4003077002001,0xec05f008),(0x8004003002001,0xec05f0e0),(0x4003158002001,0xec05f008),(0x8004003002001,0xec15905f),(0x40031b9002001,0xec05f008)]) (
  TL [(0x8004003002001,0xec05f1dc)]))
noncomputable def s62_st10 (i : Nat) : List Nat := getW swAt (s62_stT10.get (0,0) i)
noncomputable def s62_hT10 : BTree (List Nat) := TN (TN (
  TL [[0x1c00c00300b002,0x271430c09c4843,0x271811009c5943,0x271c51009c68c4,0x272011409c79c4,0x272451409c88c5,0x272812409c99c5,0x272c12c09ca84a,0x273034809cb852,0x273415009cc853,0x273855809cd856,0x273c55c09ce857,0x274056409cf859],[16822274,0x274444809d08d2,0x274844c09d18d3,0x274c45009d28d4,0x275015809d3915,0x275415c09d4956,0x275816409d5957,10316121],[0xb07707401c002,0x271430809d7042,0x276011009d7942,0x276451009d88c4,0x276811409d99c4,0x276c51409da8c5,0x272812009db9c5,0x277212c09dc04a,0x277624809dd052,0x277a54c09de053,0x277e55009df054,0x278215c09e0056,0x278656409e1059],[0xb00101a01c002,0x278a43809e208e,0x278e14009e314f,0x279235809e4150,0x279635c09e5116,0x279a46009e6117,10383705],[0x109602101a008002,0x107800c01c00b04b,157,0x279e50809c68c2,0x27a031409d88c3,0x272a12009e89c5,0x27a412c09dc049,0x27a814809e984c,0x27ac54c09ea893,0x27b015409eb854,0x27b415c09ec896],[0xb0a1002,0x27b853409ed84d,0x27bc53809ee84e,0x27c014009ef88f,0x27c414409f0950,0x27c854809f1852,0x27cc15009f2893,0x27d015409f3954,0x27d455c09f4857,0x27d836409f5858,10446939],[0x1c00b0b00a4002,0x272230809f7042,0x27e010c09f7942,0x27e250c09da8c3,0x27a031009f9044,0x27e871009f9944,0x272c12009fa846,0x27a412809dc849,0x27ee14809fb04c,0x27f214c09fc152,0x27f615009fd153,0x27fa55009fe094,0x27fe15809ff055,0x280215c0a00156,0x280655c0a01097,0x280a1640a02058,0x280e6640a03159,0x281216c0a0405a],[0x100100500a008002,11,0x28165340a0504d,0x281a13c0a0614e,0x281e1440a07090,0x282214c0a08152,0x28261540a09094,0x282a46c0a0a097]]) (
  TL [[0x103c02101c12d008,0x100100200b04b01a,634892,0x275050409cd841,0x28b450809d8882,0x27b221009e0043,0x27fe11409f1944,0x28b65340a0e88d,0x287053c0a1304e,0x28b83500a23850,0x28bc6540a2e9d4,0x28c035c0a2f857,10684633],[0x107613101a01801c,1,0x275250409ce041,0x28c421009f2143,0x28205140a00045,0x28725380a1388d,0x28901400a3188f,0x28c855c0a27150,0x28cc4640a328d9],[0x100213013804201c,11,0x275450409ce841,0x276a2080a33842,0x278210c0a34142,0x27cc51009ed044,0x28042140a00845,0x28d21340a08945,0x28d45340a1088d,0x28522380a1404e,0x287653c0a1a84f,0x289e5400a24850,0x28b834c0a35853,0x28da74c0a36153,0x28c03580a2f856,0x28de2640a37059,10715481],[0x113f00a00800501c,0xc00b00107600d,0x275650409cf041,0x280611009f3943,0x28785380a38885,0x28e42400a2504f,0x28e845c0a39897],[0x207801c09b00b,0x280811409f4144,0x28ea74c0a09945,0x28ee5640a3b1d4],[0x114302101a048008,0x101c00100200b04b,0x9d09b00c078,0x275850409cf841,0x27a020c09e1042,0x27d25100a3c143,0x28301180a02845,0x28f48240a3c9c9,0x28642380a1504d,0x286c23c0a3d94e,0x28961400a1e94f,0x28b82480a2c051,0x28dc1500a30893,0x28f86600a37894],[0x100b00800a144005,0xc01c001099002,0x275a50409d0041,0x279c50809e1842,0x280c11009f5143,0x28fa1140a03884,0x28321180a3f085,0x28605340a1584d,0x289813c0a1f14e,0x29002400a3f850,0x28c85480a2c851,0x29021500a38053,0x29063500a41094,0x28ee1540a42114],[0x109b04b01c00800b,0x1a001002,0x281011409f5944,10758615]])) (TN (
  TL [[0x1c09b00200b,0x282e7140a0b1c4,0x27ec12c09e984a,0x28325640a0c059],[0x10db01c0170d200b,2,0x27142040a0d041,0x272e1080a0d941,0x277410c09cc082,0x27a811009dd883,0x27ee11409ed944,0x283813c0a05145,0x283c53c0a0e8cf,0x28401400a0f9cf,0x28445400a108d0,0x284814c0a119d0,0x284c1580a12854,0x285015c0a139d6,0x28541640a148d7,10574169],[0x101c01a03401800b,1,0x27b85100a16083,0x281651409fc045,0x285c35c0a168d6,0x28605640a17918],[0x10fb03401a00b008,0x101c00100204b021,12,0x286250409c6881,0x277810c09cc842,0x27ba51009ea884,0x283a33809fc845,0x28667400a190d0,0x28681500a12052,0x286c3640a1a857],[16990219,0x278c50809de842,0x27bc50c09eb043,0x27f41140a1b884,0x28701480a06145,0x287424c0a1c952,0x28785500a1d854,0x287c55c0a1e857,10615001],[0x100210410003400b,28,0x27222040a20041,0x27341080a20941,0x278e50c09df043,0x27c051009eb844,0x27f821409fd845,0x28841380a06945,0x28865380a108ce,0x286433c0a2204f,0x288c73c0a2294f,0x286814c0a12852,0x28905580a23856,0x289455c0a24857,0x28985640a25859],[0x100a03400800500b,1,0x279050809df842,0x27fa11009f0943,0x289c5480a26885,0x28a02500a27853,0x28a425c0a28914,0x28a846c0a29917],[0x203401c09b00b,0x27c451009ec044,0x281e51409ff045,0x28ac73c0a2aa07,0x28b01640a2b9d0,10668377]]) (
  TL [[0x109d09a09b01c00b,8202,0x281211409f6943,10760598]]))
noncomputable def s62_h10 (i : Nat) : List Nat := s62_hT10.get [] i
noncomputable def s62_chk10 (j : Nat) : Bool := stOKF false s62_T s62_t 9 254 s62_st9 (s62_st10 j) (s62_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C10 : sp s62_chk10 25 0 := span_ok (by decide +kernel)
theorem s62_I10 : LevelNF false s62_T 10 25 s62_st10 := levelStepF s62_B s62_W s62_I9 s62_C10
noncomputable def s62_stT11 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,966751)]
noncomputable def s62_st11 (i : Nat) : List Nat := getW swAt (s62_stT11.get (0,0) i)
noncomputable def s62_hT11 : BTree (List Nat) := 
  TL [[634881,0x271450409c4841,0x271850809c5842,0x271c50c09c6843,0x272051009c7844,0x272412c09c8845,0x272813009c994b,0x272c13409ca94c,0x273013809cb94d,0x273453c09cc84f,0x273854009cd850,0x273c14809ce851,0x274014c09cf952,10291284]]
noncomputable def s62_h11 (i : Nat) : List Nat := s62_hT11.get [] i
noncomputable def s62_chk11 (j : Nat) : Bool := stOKF false s62_T s62_t 10 25 s62_st10 (s62_st11 j) (s62_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s62_C11 : sp s62_chk11 1 0 := span_ok (by decide +kernel)
theorem s62_I11 : LevelNF false s62_T 11 1 s62_st11 := levelStepF s62_B s62_W s62_I10 s62_C11
theorem s62_L : LowN false s62_R s62_T 12 := lowSearchF s62_B s62_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 11 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 384219214553503575 384274327575951223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r (neg graph) = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out; rw [nrm_neg] at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 12 := s62_L
theorem hmon_step (r1 r2 : Row) (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hnm : ∀ g ∈ gs, isNot g = false)
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) :
    ∀ a ∈ execute gs w, bit r1 a = true → bit r2 a = true := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g]) (fun x hx => hleg x (by simp [hx])) (fun x hx => hnm x (by simp [hx]))
    intro a ha h1; rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha h1
    · rw [List.mem_singleton.mp ha] at h1 ⊢
      have hgl := hleg g (by simp); have hgn := hnm g (by simp)
      have hgd : ∀ i, bit r1 (w.getD i zero) = true → bit r2 (w.getD i zero) = true := by
        intro i hi; rw [List.getD_eq_getElem?_getD] at hi ⊢; cases hx : w[i]? with
        | none => rw [hx] at hi; simp [bit_zero] at hi
        | some v => rw [hx] at hi; exact hw v (List.mem_of_getElem? hx) hi
      obtain ⟨op, ins⟩ := g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgl
      rcases hgl.1 with rfl | rfl | rfl
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_one]
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact ⟨hgd i h1.1, hgd j h1.2⟩
        · have := hgl.2; simp at this
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_zero] at h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; rcases h1 with h1 | h1; exact Or.inl (hgd i h1); exact Or.inr (hgd j h1)
        · have := hgl.2; simp at this
      · simp [isNot] at hgn
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) := by
  induction gs1 generalizing w with
  | nil => rfl
  | cons g gs1 ih => exact ih (w ++ [gv w g])
theorem split_one_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧ (∀ q ∈ pre, isNot q = false) ∧ (∀ q ∈ post, isNot q = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    cases hg : isNot g
    · rw [List.countP_cons, hg] at h; simp at h
      obtain ⟨pre, g', post, rfl, hg', hpre, hpost⟩ := ih h
      refine ⟨g :: pre, g', post, rfl, hg', ?_, hpost⟩
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hg; exact hpre q hq
    · rw [List.countP_cons, hg] at h; simp at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      exact h
theorem getD_mon {w : List Sig} {r1 r2 : Row} {i : Nat}
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) (h1 : bit r1 (w.getD i zero) = true) :
    bit r2 (w.getD i zero) = true := by
  rw [List.getD_eq_getElem?_getD] at h1 ⊢; cases hx : w[i]? with
  | none => rw [hx] at h1; simp [bit_zero] at h1
  | some v => rw [hx] at h1; exact hw v (List.mem_of_getElem? hx) h1
theorem in_0_false : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = false := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_0_le (r : Row) : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = true → bit r a = true := fun a ha h1 => by rw [in_0_false a ha] at h1; exact Bool.noConfusion h1
theorem in_127_true : ∀ a ∈ theInputs, bit ⟨127,by omega⟩ a = true := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_le_127 (r : Row) : ∀ a ∈ theInputs, bit r a = true → bit ⟨127,by omega⟩ a = true := fun a ha _ => in_127_true a ha
theorem g_bit0 : bit ⟨0,by omega⟩ graph = false := by unfold graph; rw [bit_W]; decide
theorem g_bit127 : bit ⟨127,by omega⟩ graph = true := by unfold graph; rw [bit_W]; decide
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 12 := hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable r).symm)
  have hsum : C.gates.countP isNot + C.gates.countP (fun g => !isNot g) = C.gates.length := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih => cases hg : isNot g <;> simp [List.countP_cons, hg] <;> omega
  by_cases hge2 : 2 ≤ C.gates.countP isNot
  · obtain ⟨k,hk,run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run
  · by_cases h0 : C.gates.countP isNot = 0
    · have hnm : ∀ g ∈ C.gates, isNot g = false := by
        intro g hg; cases hgn : isNot g; rfl; exfalso
        have := List.countP_pos_iff.mpr ⟨g, hg, hgn⟩; omega
      have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨127,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit127] at h2; exact Bool.noConfusion h2
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, hgs, hgn, hpre, hpost⟩ := split_one_not C.gates h1
      have hlen_pre : pre.length ≤ 11 := by
        have := congrArg List.length hgs; simp at this; omega
      have hleg_pre : ∀ q ∈ pre, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_post : ∀ q ∈ post, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_g : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := legal g (hgs ▸ by simp)
      have hg_op : g.op = GateOp.not := by cases ho : g.op <;> simp [isNot, ho] at hgn ⊢
      have hex : execute C.gates theInputs = execute post (execute pre theInputs ++ [gv (execute pre theInputs) g]) := by
        rw [hgs, execute_append]; rfl
      obtain ⟨op, ins⟩ := g; simp only [] at hg_op; subst hg_op
      cases ins with
      | nil =>
        have hstep : ∀ a ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩], bit ⟨0,by omega⟩ a = true → bit ⟨127,by omega⟩ a = true := by
          intro a ha h0a; rcases List.mem_append.mp ha with ha | ha
          · exact hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_0_le ⟨127,by omega⟩) a ha h0a
          · rw [List.mem_singleton.mp ha]; simp [gv, neg_laws, bit_one]
        have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ post _ hleg_post hpost hstep
        have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩])).getD C.output zero) = true := by
          rw [←hex, goalEq, bit_neg, g_bit0]; rfl
        have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
      | cons i rest =>
        have hgv : gv (execute pre theInputs) ⟨.not, i :: rest⟩ = neg ((execute pre theInputs).getD i zero) := rfl
        have heq_a : (execute pre theInputs).getD i zero = graph := by
          apply bit_ext; intro r
          have h0r := hmon_step ⟨0,by omega⟩ r pre theInputs hleg_pre hpre (in_0_le r)
          have hr63 := hmon_step r ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_le_127 r)
          cases hgr : bit r graph
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · rfl
            · exfalso
              have ha63 := getD_mon hr63 har
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit r v = true → bit ⟨127,by omega⟩ v = true := by
                intro v hv hrv; rcases List.mem_append.mp hv with hv | hv
                · exact hr63 v hv hrv
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har] at hrv; exact Bool.noConfusion hrv
              have hout := hmon_step r ⟨127,by omega⟩ post _ hleg_post hpost hstep
              have hb1 : bit r ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, hgr]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · exfalso
              have ha0 : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero) = false := by
                cases h0a : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero)
                · rfl
                · have := getD_mon h0r h0a; rw [har] at this; exact Bool.noConfusion this
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit ⟨0,by omega⟩ v = true → bit r v = true := by
                intro v hv h0v; rcases List.mem_append.mp hv with hv | hv
                · exact h0r v hv h0v
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har]; rfl
              have hout := hmon_step ⟨0,by omega⟩ r post _ hleg_post hpost hstep
              have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, g_bit0]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, hgr] at hb2; exact Bool.noConfusion hb2
            · rfl
        have b := baseOK_ok stopB
        have out := get_rep (u:=false) (execute pre theInputs) i
        rw [heq_a] at out; unfold Repr at out; simp only [nrm_false] at out
        obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) pre theInputs hleg_pre (fun _ => hpre) graph_proper (out.resolve_right (fun h => h graph_proper))
        have ns : theInputs.all plainWord = true := b.plainR
        rw [nrm_map ns] at sub
        have eq : S = theInputs.toFinset := by
          ext a; constructor
          · exact fun h => List.mem_toFinset.mpr (sub a h)
          · intro ha; obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
        have le := List.countP_le_length (p := fun g => !isNot g) (l := pre)
        exact excludes (u:=false) (L:=12) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩], 19⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_96720__k13_aux

theorem PEqualNP.Outside.V_meta_96720__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087593519070180778484524482678978423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087593519070180778484524482678978423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96720__k13_aux.upper, PEqualNP.Outside.V_meta_96720__k13_aux.lower⟩
