import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78726__k12_aux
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

def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 64 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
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
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 64)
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
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub pm acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    sepFold ub pm acc l < 2 ^ 64 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 64
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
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
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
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
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 64 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 64 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 64 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 64 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
  TL [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff88ff88ff88ff88,0x44cc44cc44cc44cc,0xff00ff00ff00ff00,0xc8c8c8c8c8c8c8c8,0xee00ee00ee00ee]) (
  TL [0xaa00aa0000000000,0xfcfccccc00000000,0xfffffffff0000000,0xaaa0aa00aaa0aa00,0xaaaaaa00aaaa0000,0xf0f0f000f0f00000,0xff00f000ff00f000,0xffffffffff00ff00])) (
  TL [0xf000f000,0xffffffffffff0000,0xaaaa0a0aaaaa0a0a,0xaa000000aa000000,0xaaaaaa00aaaaaa,0xffff00000f0f0000,0xff000000ff00,0xaa00aa00aa00aa00])) (TN (
  TL [0xf000f000f000,0xaaaaaaaaaaaa0000,0xf000f000f0000000,0xf0f0f0f0f0f00000,0xf0000000f000f000,0xf0f00000f0f0f0f0,0xf00000f0f00000,0xf0ff00ff00000000]) (
  TL [0xffff888888888888,0xeeee000000000000,0xeeee0000eeee0000,0xffffaa00ffffaa00,0xffffaaaaffff0000,0xfa00fa00fa00fa00,0xfafafafafafafafa,0xffffaaaaffffaaaa]))) (TN (TN (TN (
  TL [0xffaaaaaaaaaaaaaa,0xf0f0f0f000000000,0xf0f0f0f0,0xf0f0f000f0f0f0,0xff000000ff000000,0xcccccc00cccccc,0xa0a0a0aaaaaaaaa,0xffffffff000000]) (
  TL [0xa0a0a0a000000000,0xcccc0000cccc0000,0xffffffffcccccccc,0xffffffffaaaaaaaa,0xffffccccffff0000,0xaaaaaaaa88888888,0xffaaffaaff00ff00,0xfffff000fffff000])) (
  TL [0xfcccccccfccccccc,0xaaa0aaa0a0a0a0a0,0xfafaaaaaaaaaaaaa,0xffcccccccccccccc,0xffccccccffcccccc,0xfffff0f0fffff0f0,0xfff0f0f0fff0f0f0,0xfffff0f0f0f0f0f0])) (TN (
  TL [0xffff0f0f00000000,0xf0f0ff00fff0,0xf0f00000f0f0,0xf0f0000ffff0000,0xffff0000ff00ff00,0xcccccccccccc,0xffffffffff000000,0xff000000]) (
  TL [0xa8a8a8a8a8a8a8a8,0xfcfc000000000000,0xfcfc0000fcfc0000,0xfcfcfcfc00000000,0xaaaa8888aaaa0000,0xf0f0c0c0f0f00000,0xf0f0f0f0a0a00000,0xff00aa00ff00aa00])))) (TN (TN (TN (TN (
  TL [0xcc00cc00cc00cc,0xffff0000ffff0000,0xf0f0f0a0f0f0f0,0xffffffff00000000,0xf000f000f000f000,0xfff0ff00f0f00000,0xf0f00000f0f00000,0xff00ff0000000000]) (
  TL [0xf0f0f00000000000,0xffffff00ffffff00,0xfffffffff0f0f0f0,0xa0a0a000a0a0a000,0xfffffffff0f0f000,0xffffff00f0f0f000,0xaaaaaa0000000000,0xffffff00fff0ff00])) (
  TL [0xa0a00000a0a00000,0xf0c0f0c0f0c0f0c0,0xfac8c8c8fac8c8c8,0xfafac8c8c8c8c8c8,0xff00c000ff00c000,0xffffffffaa00aa00,0xffffc0c000000000,0xfaf0faf0aa00aa00])) (TN (
  TL [0xffffff00000000,0xaaaaaaaaa0a00000,0xf0f0f0f00000f0f0,0xf0f00000,0xf0fffff00000000,0xf0000000ff00ff00,0xfffff0f0ffff0000,0xffff00ff00000000]) (
  TL [0xffccffcc00000000,0xfafa0000fafa0000,0xffcc0000ffcc0000,0xfafafafafa00fa00,0xf0f0a000f0f0a000,0xffff0000c0c00000,0xffffc0c0ffffc0c0,0xf0f0f0f0a000a000]))) (TN (TN (
  TL [0xaa00ff000000ff00,0xf0f0303000000000,0xff0000aaff0000,0xf0f03030f0f03030,0xc0c0f0f0f0f0,0xf0f0fcfc0000cccc,0xaaa0aaaaaaaaaaa,0xf000f00000000000]) (
  TL [0xaaaaaaa0a0a0a0a0,0xeeeeaaaaaaaaaaaa,0xffff0000aaaa0000,0xa0a0a0a0a0a0a0a0,0xffff8888ffff8888,0xf0f08080f0f08080,0xf0f0f0f080808080,0xffffffff88888888])) (TN (
  TL [0xaa00aaaaaaaa,0xf000f0f0f0f0,0xff00f0f0fff0,0xff00ff00ff00,0xf0f000f000f000f0,0xf000f000f0f0f0,0xff00ff00ff000000,0xf0f0f000f000f0]) (
  TL [0xeeeeaaaacccc0000,0xfaaafaaaf000f000,0xfafaaaaaf0f00000,0xfcfcf0f0cccc0000,0xaaaa8888aaaa8888,0xf0f0c0c000000000,0xffff0000f0000000,0xfff0ff00fff0ff00]))))) (TN (TN (TN (TN (TN (
  TL [0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xff0cff0cff0cff0c,0xc0ccc0ccc0ccc0cc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xaa00aa00aa00aa,0x4444444444444444]) (
  TL [0xfffff0f000000000,0xaaaaaa00aaaaaa00,0xf0f00000f0000000,0xf0f0f0f0f000f000,0xffff0000ff000000,0xfffff0f0ff00f000,0xffaaaaaaffaaaaaa,0xf0f0f0f0f0000000])) (
  TL [0xaaaa0000aaaa0000,0xcccccccc,0xffc8c8c8ffc8c8c8,0xffffc8c8c8c8c8c8,0xfac8c8c8aa888888,0xaa88aa88aa88aa88,0xcccccccc00000000,0xfafafafa00000000])) (TN (
  TL [0xff00ff00,0xf00ff000f00ff00,0xf0f0f0f0f0f0,0xfffffffff0f00000,0xff0000ffff0000,0xff00000000000000,0xfcfccccccccccccc,0xfff0ff00ff00ff00]) (
  TL [0xfaf8faf8faf8faf8,0xffffaa88ffffaa88,0xfac8fac8fac8fac8,0xfafafafac8c8c8c8,0xffccffccffccffcc,0xf0c00000f0c00000,0xf0c0f0c000000000,0xfafa000000000000]))) (TN (TN (TN (
  TL [0xffffaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xf00ff00ff00ff00,0xf0005000f0005000,0xf0f05050f0f05050,0xf000f0c0f0c0f0,0xff00ff0033003300,0xaaff000000ff0000]) (
  TL [0xfcfcccccfcfccccc,0xffffff00ffff0000,0xaaaaaaaaaa00aa00,0xfcfcfcfccccccccc,0xfff0fff0ff00ff00])) (
  TL [0xfafafafaaaaaaaaa,0xaaaaaaaaa0a0a0a0,0xcccccc00cccccc00,0xf0f0f000f0f0f000,0xffffff0000000000,0xff00ff00f000f000,0xffff0000f0f00000,0xaaaaaaaaa0a0a000])) (TN (
  TL [0xf0f0f000000000,0xf0ff000000ff0000,0xf0000000f0f0f0f0,0xfff0f0f0ff000000,0xf0f0fff00000ff00,0xf0f000f000000000,0xf0f000f0f0f000f0,0xff0000f0ff0000]) (
  TL [0xffffaaaa00000000,0xffffaaaacccc8888,0xf0f00000c0c00000,0xf0f0f0f0c0c0c0c0,0xffff0000cccc0000,0xffffaaaaff00aa00,0xf0f0a0a0f0f00000,0xf0f0f0f0c0c00000])))) (TN (TN (TN (TN (
  TL [0xffff000000000000,0xffff00ffff0000,0xf0f0000000000000,0xff00ff00f0000000,0xaaaaaaaaaaaaaa,0xcccccccccccccc,0xfff0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0]) (
  TL [0xeeeecccccccccccc,0xaaaa000000000000,0xcccccccccccc0000,0xfff0fff0fff0ff00,0x8080808080808080,0x8888000088880000,0xffffccccffffcccc,0xa000a000a000a000])) (
  TL [0xffc0c0c0ffc0c0c0,0xa8a88888a8a88888,0xffffc0c0c0c0c0c0,0xfff0ff0000000000,0xfff00000fff00000,0xfff0fff000000000,0xaaaaaaaaaaa00000,0xaaaaaaa0aaaa0000])) (TN (
  TL [0xf0f00000fff0ff00,0xf0f0000000f00000,0xf0f0f0f000f000f0,0xffff000000ff0000,0xffffcccccccccccc,0xff000000ff00ff00,0xfff0ff00000000,0xf000ff00ff00]) (
  TL [0xffff0000aa000000,0xcccccccc88888888,0xf0f0f0f0a0a0a0a0,0xeac0eac0eac0eac0,0xeaeaeaeac0c0c0c0,0xfaf0aa00faf0aa00,0xffaaffaaaaaaaaaa,0xffffaa00aa00aa00]))) (TN (TN (
  TL [0xf0000000f0000000,0xf000f0f0f0f0f0,0xf000000000000000,0xfff0000ffff0000,0xaaaa0aaaaaaa0aaa,0xf0000000ffff0000,0xfff00000fff0000,0xffff0000]) (
  TL [0xffff000088880000,0xcc00cc00cc00cc00,0xf0f0c0c0f0f0c0c0,0xff00cc00ff00cc00,0xffffcccc00000000,0xf888f888f888f888,0xf8f88888f8f88888,0xf8f8f8f888888888])) (TN (
  TL [0xf000f0f0f000f0,0x3f3f3f3f00000000,0xf0f0f0f030303030,0x3030f0f03030f0f0,0x3333ffff00000000,0xaaaaaaaa00000000,0xffff000055550000,0xaaaaaaaa]) (
  TL [0xfffff000f000f000,0xaaa0aaa0aaa0aaa0,0xfff0000000000000,0xfffffffffff00000,0xfff0fff0fff0fff0,0xfff0fff0fff00000,0xffc0ff00ffc0ff00,0xffffffffc0c00000])))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s18_T : Nat := 0xeaa8eaa8eaa8eaa8
def s18_R : List Nat := [0, 1, 2, 3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 0, SliceN true s18_R s18_T (s18_zAt i) := by omega
noncomputable def s18_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
noncomputable def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s18_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
noncomputable def s18_t : FTabs := ⟨0, s18_cutAt, [(3,8),(5,32),(14,16384),(9,512),(7,128),(11,2048),(13,8192)], 0, s18_kwAt, 6, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s18_st2 (_ : Nat) : List Nat := []
theorem s18_I2 : LevelNF true s18_T 2 0 s18_st2 := by intro j hj; omega
noncomputable def s18_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0),(0x6003001005,0),(0x6003007001,0),(0x3002001008,0),(0x600a009001,0),(0xb003002001,0),(0x600300c001,0)]
noncomputable def s18_st3 (i : Nat) : List Nat := getW swAt (s18_stT3.get (0,0) i)
noncomputable def s18_hT3 : BTree (List Nat) := 
  TL [[],[],[],[],[],[],[]]
noncomputable def s18_h3 (i : Nat) : List Nat := s18_hT3.get [] i
noncomputable def s18_chk3 (j : Nat) : Bool := stOKF true s18_T s18_t 2 0 s18_st2 (s18_st3 j) (s18_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C3 : sp s18_chk3 7 0 := span_ok (by decide +kernel)
theorem s18_I3 : LevelNF true s18_T 3 7 s18_st3 := levelStepF s18_B s18_W s18_I2 s18_C3
noncomputable def s18_stT4 : BTree (Nat × Nat) := 
  TL [(0x600300200100d,0),(0x600300e002001,0),(0x600300200100f,0),(0x6003002001010,0),(0x6003002009001,0),(0x600a003002001,0),(0x6003002001011,0)]
noncomputable def s18_st4 (i : Nat) : List Nat := getW swAt (s18_stT4.get (0,0) i)
noncomputable def s18_hT4 : BTree (List Nat) := 
  TL [[0,0x272700809c5202,0x272900c09c4a03],[0,0x2738c1c09cb907,0x2736c2009cc108],[],[],[0,10291719],[0,10291460],[0,0x276300809d4202]]
noncomputable def s18_h4 (i : Nat) : List Nat := s18_hT4.get [] i
noncomputable def s18_chk4 (j : Nat) : Bool := stOKF true s18_T s18_t 3 7 s18_st3 (s18_st4 j) (s18_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C4 : sp s18_chk4 7 0 := span_ok (by decide +kernel)
theorem s18_I4 : LevelNF true s18_T 4 7 s18_st4 := levelStepF s18_B s18_W s18_I3 s18_C4
noncomputable def s18_stT5 : BTree (Nat × Nat) := 
  TL [(0x6003002001,0)]
noncomputable def s18_st5 (i : Nat) : List Nat := getW swAt (s18_stT5.get (0,0) i)
noncomputable def s18_hT5 : BTree (List Nat) := 
  TL [[0,0x271e50009c4840,0x2736d0009cca40,0x272250409c5841,0x273ad0409cb241,0x272450809c6042,0x273cd0809caa42,0x274e50c09d0843,0x2762d0c09d7243,0x275051009d1044,0x2764d1009d6a44,0x275651409d2845,0x2760d1409d7a45]]
noncomputable def s18_h5 (i : Nat) : List Nat := s18_hT5.get [] i
noncomputable def s18_chk5 (j : Nat) : Bool := stOKF true s18_T s18_t 4 7 s18_st4 (s18_st5 j) (s18_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5 : sp s18_chk5 1 0 := span_ok (by decide +kernel)
theorem s18_I5 : LevelNF true s18_T 5 1 s18_st5 := levelStepF s18_B s18_W s18_I4 s18_C5
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchF s18_B s18_I5 (by omega) (by decide +kernel)

def s13_T : Nat := 0xeaa8c080eaa8c080
def s13_R : List Nat := [0, 1, 2, 3, 4]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s13_B s18_B s18_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 1, SliceN true s13_R s13_T (s13_zAt i) := by
  intro i hi; interval_cases i
  · exact s13_S0
noncomputable def s13_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s13_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s13_cT.get (0,[]) i
noncomputable def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
noncomputable def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_permAt (_ : Nat) : List Nat := []
noncomputable def s13_t : FTabs := ⟨1, s13_cutAt, [(7,128),(14,16384),(19,524288),(25,33554432),(21,2097152)], 0, s13_kwAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st5 (_ : Nat) : List Nat := []
theorem s13_I5 : LevelNF true s13_T 5 0 s13_st5 := by intro j hj; omega
noncomputable def s13_stT6 : BTree (Nat × Nat) := 
  TL [(0x12006003002001,0)]
noncomputable def s13_st6 (i : Nat) : List Nat := getW swAt (s13_stT6.get (0,0) i)
noncomputable def s13_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s13_h6 (i : Nat) : List Nat := s13_hT6.get [] i
noncomputable def s13_chk6 (j : Nat) : Bool := stOKF true s13_T s13_t 5 0 s13_st5 (s13_st6 j) (s13_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C6 : sp s13_chk6 1 0 := span_ok (by decide +kernel)
theorem s13_I6 : LevelNF true s13_T 6 1 s13_st6 := levelStepF s13_B s13_W s13_I5 s13_C6
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchF s13_B s13_I6 (by omega) (by decide +kernel)

def s8_T : Nat := 0xe8e8e8e8e8e8e8e8
def s8_R : List Nat := [0, 1, 2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s8_Y : ∀ i < 0, SliceN true s8_R s8_T (s8_zAt i) := by omega
noncomputable def s8_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s8_cutAt (i : Nat) : CutV := mkCutF true s8_zAt (s8_cAt i)
noncomputable def s8_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s8_permAt (_ : Nat) : List Nat := []
noncomputable def s8_t : FTabs := ⟨0, s8_cutAt, [(3,8),(5,32),(6,64)], 0, s8_kwAt, 0, s8_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_W : FTabsP true s8_R s8_T s8_t :=
  ⟨cutsGoodF s8_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s8_T (s8_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s8_T (s8_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s8_st2 (_ : Nat) : List Nat := []
theorem s8_I2 : LevelNF true s8_T 2 0 s8_st2 := by intro j hj; omega
noncomputable def s8_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s8_st3 (i : Nat) : List Nat := getW swAt (s8_stT3.get (0,0) i)
noncomputable def s8_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s8_h3 (i : Nat) : List Nat := s8_hT3.get [] i
noncomputable def s8_chk3 (j : Nat) : Bool := stOKF true s8_T s8_t 2 0 s8_st2 (s8_st3 j) (s8_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s8_C3 : sp s8_chk3 1 0 := span_ok (by decide +kernel)
theorem s8_I3 : LevelNF true s8_T 3 1 s8_st3 := levelStepF s8_B s8_W s8_I2 s8_C3
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchF s8_B s8_I3 (by omega) (by decide +kernel)

def s2_T : Nat := 0xe8a8e8a8e8a8e8a8
def s2_R : List Nat := [0, 1, 2, 3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s2_B s8_B s8_L (by decide +kernel)
def s2_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 1, SliceN true s2_R s2_T (s2_zAt i) := by
  intro i hi; interval_cases i
  · exact s2_S0
noncomputable def s2_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s2_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s2_cT.get (0,[]) i
noncomputable def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
noncomputable def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s2_permAt (_ : Nat) : List Nat := []
noncomputable def s2_t : FTabs := ⟨1, s2_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s2_kwAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st3 (_ : Nat) : List Nat := []
theorem s2_I3 : LevelNF true s2_T 3 0 s2_st3 := by intro j hj; omega
noncomputable def s2_stT4 : BTree (Nat × Nat) := 
  TL [(0x6003002001,0)]
noncomputable def s2_st4 (i : Nat) : List Nat := getW swAt (s2_stT4.get (0,0) i)
noncomputable def s2_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s2_h4 (i : Nat) : List Nat := s2_hT4.get [] i
noncomputable def s2_chk4 (j : Nat) : Bool := stOKF true s2_T s2_t 3 0 s2_st3 (s2_st4 j) (s2_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s2_C4 : sp s2_chk4 1 0 := span_ok (by decide +kernel)
theorem s2_I4 : LevelNF true s2_T 4 1 s2_st4 := levelStepF s2_B s2_W s2_I3 s2_C4
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchF s2_B s2_I4 (by omega) (by decide +kernel)

def s1_T : Nat := 0xa8808880a8808880
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) s1_B s2_B s2_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 1, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt (_ : Nat) : List Nat := []
noncomputable def s1_t : FTabs := ⟨1, s1_cutAt, [(7,128),(11,2048),(29,0x20000000),(23,8388608),(27,0x8000000)], 0, s1_kwAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st4 (_ : Nat) : List Nat := []
theorem s1_I4 : LevelNF true s1_T 4 0 s1_st4 := by intro j hj; omega
noncomputable def s1_stT5 : BTree (Nat × Nat) := 
  TL [(0x12006003002001,0)]
noncomputable def s1_st5 (i : Nat) : List Nat := getW swAt (s1_stT5.get (0,0) i)
noncomputable def s1_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s1_h5 (i : Nat) : List Nat := s1_hT5.get [] i
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 0 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5 : sp s1_chk5 1 0 := span_ok (by decide +kernel)
theorem s1_I5 : LevelNF true s1_T 5 1 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
theorem s1_L : LowN true s1_R s1_T 6 := lowSearchF s1_B s1_I5 (by omega) (by decide +kernel)

def s14_T : Nat := 0xeae8eae8eae8eae8
def s14_R : List Nat := [0, 1, 2, 3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s14_B s8_B s8_L (by decide +kernel)
def s14_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s14_Y : ∀ i < 1, SliceN true s14_R s14_T (s14_zAt i) := by
  intro i hi; interval_cases i
  · exact s14_S0
noncomputable def s14_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s14_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s14_cT.get (0,[]) i
noncomputable def s14_cutAt (i : Nat) : CutV := mkCutF true s14_zAt (s14_cAt i)
noncomputable def s14_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s14_permAt (_ : Nat) : List Nat := []
noncomputable def s14_t : FTabs := ⟨1, s14_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s14_kwAt, 0, s14_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_W : FTabsP true s14_R s14_T s14_t :=
  ⟨cutsGoodF s14_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s14_T (s14_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s14_T (s14_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s14_st3 (_ : Nat) : List Nat := []
theorem s14_I3 : LevelNF true s14_T 3 0 s14_st3 := by intro j hj; omega
noncomputable def s14_stT4 : BTree (Nat × Nat) := 
  TL [(0x6003002001,0)]
noncomputable def s14_st4 (i : Nat) : List Nat := getW swAt (s14_stT4.get (0,0) i)
noncomputable def s14_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s14_h4 (i : Nat) : List Nat := s14_hT4.get [] i
noncomputable def s14_chk4 (j : Nat) : Bool := stOKF true s14_T s14_t 3 0 s14_st3 (s14_st4 j) (s14_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s14_C4 : sp s14_chk4 1 0 := span_ok (by decide +kernel)
theorem s14_I4 : LevelNF true s14_T 4 1 s14_st4 := levelStepF s14_B s14_W s14_I3 s14_C4
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchF s14_B s14_I4 (by omega) (by decide +kernel)

def s23_T : Nat := 0xeac8e8c8eac8e8c8
def s23_R : List Nat := [0, 1, 2, 3, 4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,9,25)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s23_B s14_B s14_L (by decide +kernel)
def s23_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 1, SliceN true s23_R s23_T (s23_zAt i) := by
  intro i hi; interval_cases i
  · exact s23_S0
noncomputable def s23_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s23_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s23_cT.get (0,[]) i
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s23_permAt (_ : Nat) : List Nat := []
noncomputable def s23_t : FTabs := ⟨1, s23_cutAt, [(3,8),(13,8192),(6,64),(25,33554432),(11,2048),(19,524288),(22,4194304)], 0, s23_kwAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st4 (_ : Nat) : List Nat := []
theorem s23_I4 : LevelNF true s23_T 4 0 s23_st4 := by intro j hj; omega
noncomputable def s23_stT5 : BTree (Nat × Nat) := 
  TL [(0x12006003002001,0)]
noncomputable def s23_st5 (i : Nat) : List Nat := getW swAt (s23_stT5.get (0,0) i)
noncomputable def s23_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s23_h5 (i : Nat) : List Nat := s23_hT5.get [] i
noncomputable def s23_chk5 (j : Nat) : Bool := stOKF true s23_T s23_t 4 0 s23_st4 (s23_st5 j) (s23_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C5 : sp s23_chk5 1 0 := span_ok (by decide +kernel)
theorem s23_I5 : LevelNF true s23_T 5 1 s23_st5 := levelStepF s23_B s23_W s23_I4 s23_C5
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchF s23_B s23_I5 (by omega) (by decide +kernel)

def s16_T : Nat := 0xeac8eac8eac8eac8
def s16_R : List Nat := [0, 1, 2, 3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s16_Y : ∀ i < 0, SliceN true s16_R s16_T (s16_zAt i) := by omega
noncomputable def s16_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s16_cutAt (i : Nat) : CutV := mkCutF true s16_zAt (s16_cAt i)
noncomputable def s16_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s16_permAt (_ : Nat) : List Nat := []
noncomputable def s16_t : FTabs := ⟨0, s16_cutAt, [(3,8),(6,64),(9,512)], 0, s16_kwAt, 0, s16_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_W : FTabsP true s16_R s16_T s16_t :=
  ⟨cutsGoodF s16_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s16_T (s16_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s16_T (s16_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s16_st2 (_ : Nat) : List Nat := []
theorem s16_I2 : LevelNF true s16_T 2 0 s16_st2 := by intro j hj; omega
noncomputable def s16_stT3 : BTree (Nat × Nat) := 
  TL [(0x6003002001,0)]
noncomputable def s16_st3 (i : Nat) : List Nat := getW swAt (s16_stT3.get (0,0) i)
noncomputable def s16_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s16_h3 (i : Nat) : List Nat := s16_hT3.get [] i
noncomputable def s16_chk3 (j : Nat) : Bool := stOKF true s16_T s16_t 2 0 s16_st2 (s16_st3 j) (s16_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C3 : sp s16_chk3 1 0 := span_ok (by decide +kernel)
theorem s16_I3 : LevelNF true s16_T 3 1 s16_st3 := levelStepF s16_B s16_W s16_I2 s16_C3
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchF s16_B s16_I3 (by omega) (by decide +kernel)

def s12_T : Nat := 0xa880a880a880a880
def s12_R : List Nat := [0, 1, 2, 3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s12_B s8_B s8_L (by decide +kernel)
def s12_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s12_Y : ∀ i < 1, SliceN true s12_R s12_T (s12_zAt i) := by
  intro i hi; interval_cases i
  · exact s12_S0
noncomputable def s12_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s12_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s12_cT.get (0,[]) i
noncomputable def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
noncomputable def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s12_permAt (_ : Nat) : List Nat := []
noncomputable def s12_t : FTabs := ⟨1, s12_cutAt, [(7,128),(11,2048),(13,8192)], 0, s12_kwAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st3 (_ : Nat) : List Nat := []
theorem s12_I3 : LevelNF true s12_T 3 0 s12_st3 := by intro j hj; omega
noncomputable def s12_stT4 : BTree (Nat × Nat) := 
  TL [(0x6003002001,0)]
noncomputable def s12_st4 (i : Nat) : List Nat := getW swAt (s12_stT4.get (0,0) i)
noncomputable def s12_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s12_h4 (i : Nat) : List Nat := s12_hT4.get [] i
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C4 : sp s12_chk4 1 0 := span_ok (by decide +kernel)
theorem s12_I4 : LevelNF true s12_T 4 1 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchF s12_B s12_I4 (by omega) (by decide +kernel)

def s20_T : Nat := 0xeaa8c888eaa8c888
def s20_R : List Nat := [0, 1, 2, 3, 4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s20_B s18_B s18_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 1, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
noncomputable def s20_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s20_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s20_cT.get (0,[]) i
noncomputable def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
noncomputable def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s20_permAt (_ : Nat) : List Nat := []
noncomputable def s20_t : FTabs := ⟨1, s20_cutAt, [(3,8),(14,16384),(21,2097152),(25,33554432),(7,128),(11,2048),(19,524288)], 0, s20_kwAt, 0, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s20_st5 (_ : Nat) : List Nat := []
theorem s20_I5 : LevelNF true s20_T 5 0 s20_st5 := by intro j hj; omega
noncomputable def s20_stT6 : BTree (Nat × Nat) := 
  TL [(0x12006003002001,0)]
noncomputable def s20_st6 (i : Nat) : List Nat := getW swAt (s20_stT6.get (0,0) i)
noncomputable def s20_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s20_h6 (i : Nat) : List Nat := s20_hT6.get [] i
noncomputable def s20_chk6 (j : Nat) : Bool := stOKF true s20_T s20_t 5 0 s20_st5 (s20_st6 j) (s20_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C6 : sp s20_chk6 1 0 := span_ok (by decide +kernel)
theorem s20_I6 : LevelNF true s20_T 6 1 s20_st6 := levelStepF s20_B s20_W s20_I5 s20_C6
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchF s20_B s20_I6 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfff0c800a0800000
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,21,29),(4,7,23),(5,11,43)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,7,[4, 3, 5, 1, 2]) := mkSlice (w:=1) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0xcccccccccccccccc,7,[5, 2, 4, 0, 3]) := mkSlice (w:=2) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0xa0a0a0a0a0a0a0a0,6,[4, 1, 3, 5]) := mkSlice (w:=5) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0xcc00cc00cc00cc00,6,[5, 0, 2, 4]) := mkSlice (w:=10) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0x5555555555555555,6,[5, 4, 2, 3, 1]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xffff0000ffff0000,6,[2, 5, 3, 0, 1]) := mkSlice (w:=16) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0x3333000033330000,5,[5, 2, 3, 0]) := mkSlice (w:=16) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xffffffff00000000,6,[3, 4, 2, 1, 0]) := mkSlice (w:=32) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0x5555555500000000,5,[4, 2, 3, 1]) := mkSlice (w:=32) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xc0c0c0c0c0c0c0c0,4,[4, 5, 3, 0]) := mkSlice (w:=6) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xaaaa0000aaaa0000,5,[2, 3, 5, 1]) := mkSlice (w:=17) s0_B s14_B s14_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0x4444444444444444,5,[5, 2, 3, 4]) := mkSlice (w:=2) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0xcccccccc00000000,5,[3, 2, 4, 0]) := mkSlice (w:=34) s0_B s14_B s14_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,7,[5, 4, 0, 2, 1]) := mkSlice (w:=8) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0xcccc0000cccc0000,4,[2, 5, 3, 0]) := mkSlice (w:=18) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0xaaaaaaaa00000000,4,[3, 4, 2, 1]) := mkSlice (w:=33) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0x2222222222222222,5,[4, 2, 3, 5]) := mkSlice (w:=1) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,7,[4, 5, 1, 3, 0]) := mkSlice (w:=4) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0x2222000022220000,4,[2, 3, 5]) := mkSlice (w:=17) s0_B s8_B s8_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xf000f000f000f000,4,[4, 5, 1, 0]) := mkSlice (w:=12) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0xaa00aa00aa00aa00,4,[4, 5, 1, 2]) := mkSlice (w:=9) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0x4444444400000000,4,[2, 3, 4]) := mkSlice (w:=34) s0_B s8_B s8_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[4,3,5,1,2])
  | 1 => (0xcccccccccccccccc,7,[5,2,4,0,3])
  | 2 => (0xa0a0a0a0a0a0a0a0,6,[4,1,3,5])
  | 3 => (0xcc00cc00cc00cc00,6,[5,0,2,4])
  | 4 => (0x5555555555555555,6,[5,4,2,3,1])
  | 5 => (0xffff0000ffff0000,6,[2,5,3,0,1])
  | 6 => (0x3333000033330000,5,[5,2,3,0])
  | 7 => (0xffffffff00000000,6,[3,4,2,1,0])
  | 8 => (0x5555555500000000,5,[4,2,3,1])
  | 9 => (0xc0c0c0c0c0c0c0c0,4,[4,5,3,0])
  | 10 => (0xaaaa0000aaaa0000,5,[2,3,5,1])
  | 11 => (0x4444444444444444,5,[5,2,3,4])
  | 12 => (0xcccccccc00000000,5,[3,2,4,0])
  | 13 => (0xff00ff00ff00ff00,7,[5,4,0,2,1])
  | 14 => (0xcccc0000cccc0000,4,[2,5,3,0])
  | 15 => (0xaaaaaaaa00000000,4,[3,4,2,1])
  | 16 => (0x2222222222222222,5,[4,2,3,5])
  | 17 => (0xf0f0f0f0f0f0f0f0,7,[4,5,1,3,0])
  | 18 => (0x2222000022220000,4,[2,3,5])
  | 19 => (0xf000f000f000f000,4,[4,5,1,0])
  | 20 => (0xaa00aa00aa00aa00,4,[4,5,1,2])
  | 21 => (0x4444444400000000,4,[2,3,4])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 22, SliceN true s0_R s0_T (s0_zAt i) := by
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
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(3,[(3,0,2)]),(17,[(2,0,1)]),(2,[(0,0,3),(1,4,1)]),(20,[]),(3,[(0,0,3),(3,4,2)]),(17,[(3,0,1)]),(13,[(0,0,1)]),(13,[(3,0,1)])])) (TN (
  TL [(14,[]),(3,[(2,2,3)]),(3,[(2,0,3)]),(15,[]),(16,[]),(13,[(0,0,2)]),(3,[(0,2,3)]),(17,[(3,0,2)])]) (
  TL [(3,[(0,0,3),(1,4,1)]),(17,[(0,0,1),(3,5,2)]),(13,[(0,0,1),(3,5,2)]),(2,[(1,0,3)]),(13,[(1,0,1),(0,5,2)]),(13,[(1,0,1),(0,5,3)]),(2,[(2,0,3)])]))) (TN (TN (
  TL [(8,[]),(9,[]),(3,[(2,0,2)]),(10,[]),(11,[]),(12,[]),(3,[(0,0,2)]),(13,[(3,1,2),(3,5,3)])]) (
  TL [(17,[(0,0,3)]),(13,[(1,0,1)]),(17,[(3,1,3)]),(2,[(2,2,3)]),(21,[]),(17,[(0,0,3),(3,5,2)]),(3,[(0,0,3)]),(2,[(0,0,2)])])) (
  TL [(18,[]),(2,[(0,0,3)]),(13,[(3,0,2)]),(17,[(3,0,3)]),(19,[]),(2,[(0,2,3)]),(13,[(0,0,1),(3,5,3)]),(17,[(0,0,1),(3,5,3)])]))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2,4]
  | _ => []
noncomputable def s0_t : FTabs := ⟨55, s0_cutAt, [(23,8388608),(43,0x80000000000),(29,0x20000000),(46,0x400000000000),(52,0x10000000000000),(56,0x100000000000000),(53,0x20000000000000),(60,0x1000000000000000),(54,0x40000000000000),(31,0x80000000),(57,0x200000000000000),(58,0x400000000000000),(47,0x800000000000),(59,0x800000000000000)], 0, s0_kwAt, 2, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s0_st4 (_ : Nat) : List Nat := []
theorem s0_I4 : LevelNF true s0_T 4 0 s0_st4 := by intro j hj; omega
noncomputable def s0_stT5 : BTree (Nat × Nat) := TN (TN (
  TL [(0x12006002001013,20),(0x12016015002001,20),(0x18017015002001,25),(0x600300200101a,20),(0x1c00301b002001,18),(0x1200600301e01d,20),(0x1201f00600101e,20),(0x1200600102001e,20)]) (
  TL [(0x12006001020026,20),(0x12006003027026,20),(0x6003002001028,18),(0x29012006002020,20),(0x1200300202b02a,20),(0x1200600202002a,20)])) (
  TL [(0x12021006002020,20),(0x1201f00600201d,20),(0x1200600202001d,20),(0x1c022017002001,18),(0x1c003017002001,25),(0x18002001024023,18),(0x25022017002001,24),(0x1200600302601d,20)])
noncomputable def s0_st5 (i : Nat) : List Nat := getW swAt (s0_stT5.get (0,0) i)
noncomputable def s0_hT5 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[],[],[]])) (
  TL [[],[],[],[],[],[],[],[]])
noncomputable def s0_h5 (i : Nat) : List Nat := s0_hT5.get [] i
noncomputable def s0_chk5 (j : Nat) : Bool := stOKF true s0_T s0_t 4 0 s0_st4 (s0_st5 j) (s0_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C5 : sp s0_chk5 22 0 := span_ok (by decide +kernel)
theorem s0_I5 : LevelNF true s0_T 5 22 s0_st5 := levelStepF s0_B s0_W s0_I4 s0_C5
noncomputable def s0_stT6 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x602d02c002001,81938),(0x2f00300200102e,81938),(0x6003002030001,81938),(0x6003002001031,81938),(0x6003032002001,81938),(0x6003002001033,81938),(0x6022034002001,81938),(0x6003002001035,81938)]) (
  TL [(0x6003002001072,81938),(0x6003002001073,81938),(0x29012019006003,82013),(0x5d029012006003,20),(0x1200600301b001,82013),(0x1200600300104b,82013),(0x1900600306602a,81938),(0x1200600306602a,20)])) (
  TL [(0x18003002001024,81938),(0x6022017002001,82007),(0x25003002001051,73752),(0x25022017002001,81926),(0x25003002001023,73752),(0x18022017002001,73734),(0x22017002001049,73734),(0x6022017002001,81945)])) (TN (
  TL [(0x6003002001047,81938),(0x6048003002001,81938),(0x300200104a049,81938),(0x602200200103a,81938),(0x601800300101e,81938),(0x601700200104b,81938),(0x6018002001020,81938),(0x600301b002001,311314)]) (
  TL [(0x3002001064049,73734),(0x19006003002001,73829),(0x19006003002049,167954),(0x6003001066049,73753),(0x300200104b049,73734),(0x6003039001026,81938),(0x6003001024026,81938),(0x604e003001026,81938)]))) (TN (TN (TN (
  TL [(0x600301500203d,81938),(0x600303e002001,81938),(0x1800300200103f,81938),(0x1801500200103a,81938),(0x18017015002001,81938),(0x6017015002001,81945),(0x3015002001040,73752),(0x600301500202a,81938)]) (
  TL [(0x77003002001076,81938),(0x6003002001078,81938),(0x6003002001079,81938)])) (
  TL [(0x600305a002001,81938),(0x605b017002001,81938),(0x6003017002001,82012),(0x3017002001049,102406),(0x600301700202a,81938),(0x600301700202a,81945),(0x19006003017001,82013),(0x601800300202a,73753)])) (TN (
  TL [(0x12006002001020,20),(0x4e003002001051,73734),(0x1800301b002001,73734),(0x301b002001049,73734),(0x6003017002052,81938),(0x6022017002001,311314),(0x1c003017002001,81938),(0x6003017002001,311321)]) (
  TL [(0x602500300201d,81938),(0x602200200104b,81938),(0x6025002001020,81938),(0x600301b002001,82007),(0x6022046002001,81938),(0x3002001051068,73734),(0x600306b002001,81938),(0x6003002001051,73753)])))) (TN (TN (TN (TN (
  TL [(0x6036003002001,81938),(0x6003015002037,81938),(0x6003038002037,81938),(0x6039002001024,81938),(0x603800200103a,81938),(0x600303b002001,81938),(0x600300200103c,81938),(0x18003039002001,81938)]) (
  TL [(0x600301b00202a,81938),(0x600300204b02a,81938),(0x604e00300202a,81938),(0x600300207402a,81938),(0x19006002001020,81938),(0x6003075002001,81938),(0x6003002001076,81938),(0x6044043002001,81938)])) (
  TL [(0x25003002001040,73752),(0x25003017001026,81926),(0x25017002001024,81926),(0x3017002001051,81926),(0x6003017002001,82008),(0x16006003002001,81938),(0x18003017002001,102406),(0x6003059002001,81938)])) (TN (
  TL [(0x4e00300200104d,81926),(0x604e00300101e,81938),(0x604f00301b001,81938),(0x604e00300201d,81938),(0x601b00200104b,81938),(0x5000301b002001,81938),(0x604e002001020,81938),(0x6003002001020,81938)]) (
  TL [(0x12006003001026,421908),(0x6003001026068,81938),(0x6003001051026,81938),(0x6003022001026,81938),(0x6003001026023,81938),(0x6003002001069,81938),(0x606a003002001,81938),(0x6002001024023,81938)]))) (TN (TN (
  TL [(0x6003002001041,81938),(0x6003015002042,81938),(0x6003043002001,81938),(0x6044015002001,81938),(0x6003045002001,81938),(0x6046015002001,81938),(0x6017002001024,81938),(0x1802200200103a,73734)]) (
  TL [(0x601700200104b,81945),(0x1800300200104b,73734),(0x5e003017002001,81926),(0x600300200105f,81938),(0x6003002001060,81938),(0x6003002001049,397330),(0x6003002001062,81938),(0x3002001063049,102406)])) (TN (
  TL [(0x6053017002001,81938),(0x3002001055054,73734),(0x2500300200104d,81944),(0x1800300200104d,102406),(0x6003056002001,81938),(0x600300200104d,81945),(0x3002001055040,73734),(0x18025003001026,81938)]) (
  TL [(0x3002001051040,73734),(0x6c006003002001,81938),(0x606d003002001,81938),(0x600306e002001,81938),(0x602206f002001,81938),(0x602500300202a,81938),(0x6003002001070,81938),(0x12006003002071,82008)]))))
noncomputable def s0_st6 (i : Nat) : List Nat := getW swAt (s0_stT6.get (0,0) i)
noncomputable def s0_hT6 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[],[],[],[],[0x4007005001,10245132],[],[24588],[]]) (
  TL [[],[0x2007001005],[86029],[0x31023019],[0x3200400d019,10322951],[],[53269],[]])) (
  TL [[0,10296081],[],[19],[12,10299668],[14,10296079],[0,10299668],[],[50356236]])) (TN (
  TL [[],[0x20007002005001],[94240],[122881],[],[1],[],[0,0x272244c09c840e]]) (
  TL [[],[7],[184345],[7],[],[10],[],[0x2e01500e,0x2752c2c09d3b07]]))) (TN (TN (TN (
  TL [[],[],[],[],[0,0x271a45009c5a0f],[0,10250515],[],[]]) (
  TL [[],[],[]])) (
  TL [[32],[6],[3],[7],[],[9],[143370],[12]])) (TN (
  TL [[],[1],[4],[4],[],[0,10287379],[8,0x273e44409c890e,10291476],[7,10291475]]) (
  TL [[13,10304263],[1],[37,10308363],[0,10318861],[4108],[0,10316288],[],[1]])))) (TN (TN (TN (TN (
  TL [[],[],[1],[1],[122881],[0x101f007002005001,32],[],[32772]]) (
  TL [[0x3301900d003,10325004],[],[0x1a01900d024,10328843],[],[37,0x2766c2009d7a08,10326796],[32],[6],[]])) (
  TL [[24590],[4],[],[],[],[0x1006002007001005,67121160,10246411],[0,10250512],[4]])) (TN (
  TL [[1],[86018,0x272a82c09c9b07,10271499],[0x400700d023,10277896],[53249,0x273682c09c9b07,10283787],[126977],[0x2001f004024,0x2738c1809cb301],[151555,0x273ac1c09cca07,10271499],[]]) (
  TL [[7],[47],[],[21,10312454],[],[20481],[32],[31,10295571]]))) (TN (TN (
  TL [[],[],[],[4],[28674],[4],[1],[]]) (
  TL [[],[31],[],[20481],[],[7],[],[36871]])) (TN (
  TL [[4099],[0,10256896],[],[],[28674],[1],[],[28676]]) (
  TL [[],[],[],[0x20007002005001],[24588],[102413],[],[0x1900d001]]))))
noncomputable def s0_h6 (i : Nat) : List Nat := s0_hT6.get [] i
noncomputable def s0_chk6 (j : Nat) : Bool := stOKF true s0_T s0_t 5 22 s0_st5 (s0_st6 j) (s0_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C6_0 : sp s0_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C6_1 : sp s0_chk6 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C6_2 : sp s0_chk6 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C6_3 : sp s0_chk6 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C6_4 : sp s0_chk6 19 128 := span_ok (by decide +kernel)
private theorem s0_C6 : sp s0_chk6 147 0 := (range_split s0_C6_0 (range_split s0_C6_1 (range_split s0_C6_2 (range_split s0_C6_3 s0_C6_4))))
theorem s0_I6 : LevelNF true s0_T 6 147 s0_st6 := levelStepF s0_B s0_W s0_I5 s0_C6
noncomputable def s0_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x600300200107a,81938),(0x600307b002001,81938),(0x1200602d002001,20),(0x600300200107c,81938),(0x600300200107d,81938),(0x2500300200107e,0x14012006),(0x6003034002001,81938),(0x7f006003002001,81938)]) (
  TL [(0x600301b002001,0x14012019),(0x600300200104b,0x14012019),(0x600300200104b,81938),(0x12006003002042,20),(0x6003044002001,81938),(0x12006044002001,20),(0x6003053002001,81938),(0x6003046002001,81938)])) (
  TL [(0x6003017002001,0x14012019),(0x6003017002001,81945),(0x3017002001040,0x14012006),(0x18003002001040,73734),(0x12006003002083,20),(0x600305b002001,81938),(0x5c006003002001,81938),(0x3002001063049,0x14012006)])) (TN (
  TL [(0x3015002001040,0x14012006),(0x3017039002001,0x14012006),(0x1800300200103a,0x14012006),(0x600300200103a,81938),(0x301701b002001,0x14012006),(0x600301b002001,81938),(0x6003017002001,0x4c014012),(0x3017002001054,0x14012006)]) (
  TL [(0x6003002001024,81938),(0x302201b002001,0x14012006),(0x6003022002001,0x14057012),(0x25003002001068,0x14012006),(0x25003002001051,0x14012006),(0x6003002001051,81938),(0x25003022002001,0x14012006),(0x25003002001023,0x14012006)]))) (TN (TN (TN (
  TL [(0x25003002001080,0x14012006),(0x3015039002001,0x14012006),(0x6003039002001,81938),(0x3015002001081,0x14012006),(0x600300200103f,81938),(0x6017015002001,81938),(0x6003015002001,0x14012019),(0x6003015002001,0x82014012)]) (
  TL [(0x19006003002001,81938)])) (
  TL [(0x3022002001049,73734),(0x6003002001049,73753),(0x6025003001026,81938),(0x12006003001026,20),(0x25003002001084,0x14012006),(0x25003002001085,0x14012006),(0x25003039002001,0x14012006),(0x25003002001024,0x14012006)])) (TN (
  TL [(0x1800300200104d,0x14012006),(0x600300200104d,81938),(0x6022017002001,81938),(0x25003017002001,0x14012006),(0x25003017002001,81926),(0x18003002001023,73734),(0x18003017002001,0x14012006),(0x3017002001049,0x14012006)]) (
  TL [(0x6003022002001,0x14012019),(0x25003002001040,0x14012006),(0x600306f002001,81938),(0x86006003002001,81938),(0x3002001087023,0x14012006),(0x12019006003001,82013),(0x1900600300202a,81938),(0x1200600300202a,20)])))
noncomputable def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stT7.get (0,0) i)
noncomputable def s0_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x100500200300a007,0xb004001],[0x1009001005008007,0x200300f00e],[0x10009006007003,0x2718d2409c4849],[0x1001005002011007,0x8003012004006,10253253],[0x1005011002006007,0x13004003001,10257346],[0x1500d014005],[0x100501700600c007,0x18008002003001,0x2728f3809c88ce,10266833],[0x100701a00800c005,0x100600401900d002,1,0x2730a3c09c908f]]) (
  TL [[0x100700e00900c01a,12327,0x29228280a4cb04,0x29450380a4f30a,0x28090440a3c410,10423059],[0x600800301a,0x292683c0a4db0a,0x27c244c0a5030f,10602772],[0x100700100500301a,0x1f006008004002,0x277230c09f0b82,0x27a63400a523c3,0x287624c0a358d1,10652307],[0x1034008007006005,53,10344521],[0x1005003007008006,0x36034004009001,0x294cf3009de8cc,10352847],[0x36009008007006,0x2954d240a53849],[0x1001005022009008,0x101a004002007037,24579,0x2958f3009e10cc,0x287c24c09fc8d0],[0x1001005007026006,0x1a00300400c,0x295cf3009e08cc,0x28e234409e18cf]])) (
  TL [[0x1007017006008003,26,0x28090440a18b04,10394387],[0x100800300600701a,49161,0x286a7240a19ac4,0x27ee6380a1c2c9,0x276633c0a0038e,0x282e3440a1cad0,0x2878a4809f7092,0x285ea4c0a12893],[0x1a003008,0x280b05409fcc03],[0x102700402a028008,0x600e007009,0x276a2400a1f3c2,10537172],[0x9007006005003],[0x100900100500f008,0x1004003006002007,43,0x2880f340a148cd,10574032],[0x1009001005027008,0x4006003002007,0x2884a300a1488c,0x2888a340a1688d],[0x1014007011008006,9,0x28890140a22a00,0x288e46c0a21c0c]])) (TN (
  TL [[67227656,0x278901009e1402,10332442],[0x1d004007017,0x274504c09e2c0e],[0x1e003004008,0x275e44c09d0912,10369301],[0x100100502100301e,0x100600800f002007,4,0x279231009d0b82,0x279cb4009e63c4,10385617],[0x22008007003017,0x27a703809e9301,0x27ae85409eb40f,10408981],[0x100200700100501a,0x26022004,0x27ba71809ee2c1,0x27c2e2c09f02c6,0x27c663009d18cc,0x27d0f3009f338c,0x27d8e3409f540c,0x27da24c09ed38e,10451603],[0x1008007006017003,38,0x27ae44009f8906,0x27ea46009f9914,10467609],[32794,0x27f705409fcc03]]) (
  TL [[0x1001005029012003,0x1004006017002007,196616,0x28c631409cfb82,0x278a3400a333c5,0x281234c0a33ad1],[0x100600e01a009003,155663,0x28d4c1c0a2c302,0x28dd03c0a35c0e,0x27d90500a37a14],[0x300802200600c,0x28de43c0a2d301,10508563],[0x800e007004027,0x28b6c380a39404,10722328],[0x13004006008,0x27d64600a2eb0e,0x281a4680a39b18],[0x1007001005004006,0x13027003002,0x28eaf080a318c2,0x283e24009f5b85,0x28ee2500a25290,10734228],[57356,0x28bec240a30301,0x28f683809d190e,0x28c90380a31b0e,0x28204680a07914],[0x300e004008,0x290100c0a3f203,0x28c2c380a41404,0x28224680a33b12]]))) (TN (TN (TN (
  TL [[0x1500d001004005,0x272500c09cd203,10269700],[0x1d01c012006004,10281735],[0x1002007001005017,0x801d012,0x273ee2c09cf2c6,0x274633809d138c,0x274e34c09d33ce],[0x1d00801e00400f,10310657],[0x100100500300401d,0x8017002007,0x275a34c09d63c5],[0x1004007006017003,29,0x275cf3809d40ce,0x276234c09d838f,0x276cf5009d98d4],[0x1d004003,0x2770c2809dbb04,0x2772c3c09d190f,0x276846009d9914],[0x1d006004003,0x277843009dd906,0x277e45409de911,10354968]]) (
  TL [[0x100802701a007009,0xe00c001005006]])) (
  TL [[0x100f00301d009008,0x2b00402c,0x2892f4409f78d1,10528979],[0x1006027007009008,16398,0x289a7240a259c4,0x27de2400a27acd,0x285e2440a28a90,10631825],[0x2e019007004,0x28aaa2c0a2988b,0x28ae3440a0d88d,0x28b6b440a2c9d1,0x280e34c0a2ebd1],[0x2e015004007,0x28c292c0a2f84b],[0x102400100700400c,0x1900d005],[0x1900d00c005001],[0x101d003017007004,41,0x27a103c0a29b09,10287890],[0x29012006004003,0x273e4480a2ab0e,10545428]])) (TN (
  TL [[0x6004008,0x27f8c5c09ec917,0x27fe46c09fe919],[0x1002007001005004,0x28006027008003,0x2804f0809e48c2,0x280635009ecb84,10499028],[0x7008006003,0x27e66380a042c2,0x275033c09ff38e,0x28166400a053cf,0x281e2480a07390,0x282624c0a09292,0x282e3500a0aa93,10539988],[0x4007006003017,0x278ac4809e840f],[0x1029003006007017,16396,0x2790e340a0dac8,0x281e3440a0eacf,0x283ef4c09f70d3,10526932],[0x100900401d00f008,0x2101e00300e,0x28223500a113c5],[0x6003008004,0x284683809d190e,0x279503809e4b0e,0x27da44409d390f,0x276244c09d4112,0x27dc45c0a09915,0x284a46c0a0a119],[0x1006003007017008,4,0x28530080a13a02,0x285b0140a15c03,0x27de45409e6c13,0x285e46c0a0a918]]) (
  TL [[0x100e00c006003009,26,0x28f10400a4230a,0x282e4500a35b13],[0x700e027004008,0x28f30600a39404,10537242],[0x1001005017006007,0x1c00800400300c,0x290cf380a3f8ce,10750161],[0x100100500901a008,0x100600400e002007,3,0x290023c0a442c8,0x28442440a4528f],[32774,10770944],[0x100d02f02d00700e,40985,0x291e8080a469c2,0x2926a1c0a48887,0x289ca200a1a888],[0x102d00d01900c009,208922,0x292ec200a4aac8,0x2936a300a4c88c,0x28a0a340a1988d,0x293ea3c0a4e88f,10598545],[0x103301a00d009005,12,0x286212809db849,10754124]])))
noncomputable def s0_h7 (i : Nat) : List Nat := s0_hT7.get [] i
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 147 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7_0 : sp s0_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7_1 : sp s0_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7_2 : sp s0_chk7 9 64 := span_ok (by decide +kernel)
private theorem s0_C7 : sp s0_chk7 73 0 := (range_split s0_C7_0 (range_split s0_C7_1 s0_C7_2))
theorem s0_I7 : LevelNF true s0_T 7 73 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_stT8 : BTree (Nat × Nat) := TN (
  TL [(0x600300200100d,81938),(0x6003002001088,81938),(0x6003002001089,81938),(0x600300200108a,81938),(0x600300200107e,81938),(0x6003002001080,81938),(0x6003015002001,81938),(0x6003017002001,81938)]) (
  TL [(0x6003002001049,81938),(0x6003022002001,81938),(0x6003002001023,81938),(0x19006003002001,81938),(0x12006003002001,532500),(0x6003002001040,81938)])
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := TN (
  TL [[0x1005004003002001,0x9008006007],[0x1009005003001004,32774,10245060],[0x1009007003001005,0xd00800400200c],[0x1001008004002007,0x9003005,0x271d00c09c5bc2],[0x100d009003005001,0x100c006004007002,22,0x2724f1009c83c3,10262610],[0x100d008003001005,0x100c006004007002,27,0x272ef1009cb3c3,10274898],[0x800601d004003,0x273a33409cd84d,0x2742f3409d024d,0x273c33809ce04e,0x2744f3809cfa4e,0x274834c09d18d0,0x274e55009d2854,0x2754d5009d4a54],[0x8006007017003,0x273a33009d584c,0x2760f3009d734c,0x276633809d884e,0x276e93809da94e,0x2778f3809dd34e,0x277a34409d18cf,0x278224809df852,0x278a14c09e2292,0x279215009e3a53,0x279a95009e58d4,10388436]]) (
  TL [[0x1005001009008004,0x2b006003,0x27a6f0809e9401,0x278e14009eabc4,0x27b224409eba50,10410132],[0x100700e00800f003,6,0x27c0c0409ef2c1,0x27c891809f1046,0x273492409ca049,0x273c33009f304c,0x27d4f3009f434c,0x276633409f584d,0x27e093409f694d,0x27e8f3409f934d,0x27ea14809de8d0,0x278014c09fc252,0x27b2a4c09e1093,0x27f8d5009fc854],[0x100700200e008003,0x21006004,0x27fef1009ff3c3,0x280294809fb852,10360979],[0x100800600c009007,0x200102701a00e,0x280ab0c0a021c3,0x28067200a03b03,0x2810c200a032c8,0x281213009d284b,0x281693009d988c,0x27921340a06a8c,0x27b8a3409e588d,0x281413c09fc84e,0x281893c09da08f,0x27f41400a0728f,0x279824409e5051,10410641],[0x1005009008007006,0x100303402a002001,4,0x28204280a07905,0x282223809d384b,0x28242440a0990e,10526993],[0x100e009006007008,0x1002005001028022,16387,0x2830f0c0a0abc2,0x275213c0a0cbc4,0x27f614809e6850,10385555]])
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 73 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8 : sp s0_chk8 14 0 := span_ok (by decide +kernel)
theorem s0_I8 : LevelNF true s0_T 8 14 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := 
  TL [(0x12006003002001,20)]
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := 
  TL [[0x2001004003,0x271610809c4840,0x272090c09c6843,0x272691009c8844,0x272411c09c6045,0x271c12009ca247,0x272a12409c7a48,0x273492809cb84a,0x273a92c09cd84b,0x273c93009ce04c,0x273293409cc04d,0x274253809cf84e,0x2748d3809d1a4e]]
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 14 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : sp s0_chk9 1 0 := span_ok (by decide +kernel)
theorem s0_I9 : LevelNF true s0_T 9 1 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
theorem s0_L : LowN true s0_R s0_T 10 := lowSearchF s0_B s0_I9 (by omega) (by decide +kernel)

def s25_T : Nat := 0xa8808880a8808880
def s25_R : List Nat := [0, 1, 2, 3, 4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_L : LowN false s25_R s25_T 6 := lower_down s1_L

def s44_T : Nat := 0xeaa8c888eaa8c888
def s44_R : List Nat := [0, 1, 2, 3, 4]
def s44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_L : LowN false s44_R s44_T 7 := lower_down s20_L

def s47_T : Nat := 0xeac8e8c8eac8e8c8
def s47_R : List Nat := [0, 1, 2, 3, 4]
def s47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,9,25)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_L : LowN false s47_R s47_T 6 := lower_down s23_L

def s42_T : Nat := 0xeaa8eaa8eaa8eaa8
def s42_R : List Nat := [0, 1, 2, 3]
def s42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
theorem s42_L : LowN false s42_R s42_T 6 := lower_down s18_L

def s36_T : Nat := 0xa880a880a880a880
def s36_R : List Nat := [0, 1, 2, 3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_L : LowN false s36_R s36_T 5 := lower_down s12_L

def s26_T : Nat := 0xe8a8e8a8e8a8e8a8
def s26_R : List Nat := [0, 1, 2, 3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_L : LowN false s26_R s26_T 5 := lower_down s2_L

def s32_T : Nat := 0xe8e8e8e8e8e8e8e8
def s32_R : List Nat := [0, 1, 2]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_L : LowN false s32_R s32_T 4 := lower_down s8_L

def s38_T : Nat := 0xeae8eae8eae8eae8
def s38_R : List Nat := [0, 1, 2, 3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 5 := lower_down s14_L

def s37_T : Nat := 0xeaa8c080eaa8c080
def s37_R : List Nat := [0, 1, 2, 3, 4]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_L : LowN false s37_R s37_T 7 := lower_down s13_L

def s40_T : Nat := 0xeac8eac8eac8eac8
def s40_R : List Nat := [0, 1, 2, 3]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_L : LowN false s40_R s40_T 4 := lower_down s16_L

def s24_T : Nat := 0xfff0c800a0800000
def s24_R : List Nat := [0, 1, 2, 3, 4, 5]
def s24_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,21,29),(4,7,23),(5,11,43)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN false s24_R s24_T (0x5555555555555555,6,[5, 4, 2, 3, 1]) := mkSlice (w:=0) s24_B s25_B s25_L (by decide +kernel)
theorem s24_S1 : SliceN false s24_R s24_T (0xff00ff00ff00ff00,7,[5, 4, 0, 2, 1]) := mkSlice (w:=8) s24_B s44_B s44_L (by decide +kernel)
theorem s24_S2 : SliceN false s24_R s24_T (0xffff0000ffff0000,6,[2, 5, 3, 0, 1]) := mkSlice (w:=16) s24_B s47_B s47_L (by decide +kernel)
theorem s24_S3 : SliceN false s24_R s24_T (0xffffffff00000000,6,[3, 4, 2, 1, 0]) := mkSlice (w:=32) s24_B s47_B s47_L (by decide +kernel)
theorem s24_S4 : SliceN false s24_R s24_T (0xa0a0a0a0a0a0a0a0,6,[4, 1, 3, 5]) := mkSlice (w:=5) s24_B s42_B s42_L (by decide +kernel)
theorem s24_S5 : SliceN false s24_R s24_T (0x3333333333333333,6,[4, 5, 2, 3, 0]) := mkSlice (w:=0) s24_B s25_B s25_L (by decide +kernel)
theorem s24_S6 : SliceN false s24_R s24_T (0x4444444444444444,5,[5, 2, 3, 4]) := mkSlice (w:=2) s24_B s36_B s36_L (by decide +kernel)
theorem s24_S7 : SliceN false s24_R s24_T (0x3333000033330000,5,[5, 2, 3, 0]) := mkSlice (w:=16) s24_B s26_B s26_L (by decide +kernel)
theorem s24_S8 : SliceN false s24_R s24_T (0x5555555500000000,5,[4, 2, 3, 1]) := mkSlice (w:=32) s24_B s26_B s26_L (by decide +kernel)
theorem s24_S9 : SliceN false s24_R s24_T (0xcc00cc00cc00cc00,6,[5, 0, 2, 4]) := mkSlice (w:=10) s24_B s42_B s42_L (by decide +kernel)
theorem s24_S10 : SliceN false s24_R s24_T (0x2222000022220000,4,[2, 3, 5]) := mkSlice (w:=17) s24_B s32_B s32_L (by decide +kernel)
theorem s24_S11 : SliceN false s24_R s24_T (0xcccccccc00000000,5,[3, 2, 4, 0]) := mkSlice (w:=34) s24_B s38_B s38_L (by decide +kernel)
theorem s24_S12 : SliceN false s24_R s24_T (0x4444444400000000,4,[2, 3, 4]) := mkSlice (w:=34) s24_B s32_B s32_L (by decide +kernel)
theorem s24_S13 : SliceN false s24_R s24_T (0xcccccccccccccccc,7,[5, 2, 4, 0, 3]) := mkSlice (w:=2) s24_B s37_B s37_L (by decide +kernel)
theorem s24_S14 : SliceN false s24_R s24_T (0xf000f000f000f000,4,[4, 5, 1, 0]) := mkSlice (w:=12) s24_B s40_B s40_L (by decide +kernel)
theorem s24_S15 : SliceN false s24_R s24_T (0xf0f0f0f0f0f0f0f0,7,[4, 5, 1, 3, 0]) := mkSlice (w:=4) s24_B s44_B s44_L (by decide +kernel)
theorem s24_S16 : SliceN false s24_R s24_T (0xaa00aa00aa00aa00,4,[4, 5, 1, 2]) := mkSlice (w:=9) s24_B s40_B s40_L (by decide +kernel)
theorem s24_S17 : SliceN false s24_R s24_T (0xc0c0c0c0c0c0c0c0,4,[4, 5, 3, 0]) := mkSlice (w:=6) s24_B s40_B s40_L (by decide +kernel)
theorem s24_S18 : SliceN false s24_R s24_T (0xcccc0000cccc0000,4,[2, 5, 3, 0]) := mkSlice (w:=18) s24_B s40_B s40_L (by decide +kernel)
theorem s24_S19 : SliceN false s24_R s24_T (0xaaaaaaaa00000000,4,[3, 4, 2, 1]) := mkSlice (w:=33) s24_B s40_B s40_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,6,[5,4,2,3,1])
  | 1 => (0xff00ff00ff00ff00,7,[5,4,0,2,1])
  | 2 => (0xffff0000ffff0000,6,[2,5,3,0,1])
  | 3 => (0xffffffff00000000,6,[3,4,2,1,0])
  | 4 => (0xa0a0a0a0a0a0a0a0,6,[4,1,3,5])
  | 5 => (0x3333333333333333,6,[4,5,2,3,0])
  | 6 => (0x4444444444444444,5,[5,2,3,4])
  | 7 => (0x3333000033330000,5,[5,2,3,0])
  | 8 => (0x5555555500000000,5,[4,2,3,1])
  | 9 => (0xcc00cc00cc00cc00,6,[5,0,2,4])
  | 10 => (0x2222000022220000,4,[2,3,5])
  | 11 => (0xcccccccc00000000,5,[3,2,4,0])
  | 12 => (0x4444444400000000,4,[2,3,4])
  | 13 => (0xcccccccccccccccc,7,[5,2,4,0,3])
  | 14 => (0xf000f000f000f000,4,[4,5,1,0])
  | 15 => (0xf0f0f0f0f0f0f0f0,7,[4,5,1,3,0])
  | 16 => (0xaa00aa00aa00aa00,4,[4,5,1,2])
  | 17 => (0xc0c0c0c0c0c0c0c0,4,[4,5,3,0])
  | 18 => (0xcccc0000cccc0000,4,[2,5,3,0])
  | 19 => (0xaaaaaaaa00000000,4,[3,4,2,1])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 20, SliceN false s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
  · exact s24_S1
  · exact s24_S2
  · exact s24_S3
  · exact s24_S4
  · exact s24_S5
  · exact s24_S6
  · exact s24_S7
  · exact s24_S8
  · exact s24_S9
  · exact s24_S10
  · exact s24_S11
  · exact s24_S12
  · exact s24_S13
  · exact s24_S14
  · exact s24_S15
  · exact s24_S16
  · exact s24_S17
  · exact s24_S18
  · exact s24_S19
noncomputable def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(16,[]),(17,[]),(18,[]),(1,[(0,0,2)]),(9,[(0,2,3),(1,2,3)]),(4,[(1,2,3)]),(9,[(1,2,3)]),(15,[(0,0,2)])])) (TN (
  TL [(14,[]),(4,[(1,1,2)]),(9,[(1,1,2)]),(1,[(0,1,3)]),(1,[(0,0,3)]),(15,[(0,0,1)]),(1,[(0,0,1)]),(4,[(0,0,3)])]) (
  TL [(19,[]),(9,[(0,0,2),(1,4,1)]),(1,[(1,0,1),(0,5,2)]),(9,[(1,0,2),(0,4,1)]),(9,[(1,0,2)]),(9,[(1,0,2),(0,4,3)]),(9,[(0,0,3),(1,4,1)]),(1,[(1,0,1),(0,5,3)])]))) (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(4,[(1,0,1)]),(4,[(1,1,3)]),(11,[]),(12,[]),(13,[(0,1,2)])]) (
  TL [(9,[(0,2,3)]),(9,[(1,0,3)]),(4,[(1,0,3)]),(1,[(0,1,2)]),(9,[(1,1,3)]),(4,[(0,0,2),(1,4,1)]),(9,[(0,0,2)]),(4,[(0,0,3),(1,4,1)])])) (
  TL [(9,[(0,0,3)]),(1,[(0,2,3)]),(4,[(0,2,3)]),(15,[(0,0,3)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(1,0,2),(0,4,1)]),(4,[(1,0,2),(0,4,3)])]))
noncomputable def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF false s24_zAt (s24_cAt i)
noncomputable def s24_kwT : BTree KwD := TN (TN (TN (
  TL [(29,42,28,43,13,56),(23,44,21,46,7,52),(46,21,44,23,14,52),(29,35,11,23,21,43),(23,45,21,46,7,29),(23,41,21,43,7,56),(29,39,21,43,15,23),(43,28,42,29,11,56)]) (
  TL [(23,42,22,43,21,46),(23,42,22,43,19,46),(23,42,22,43,21,56),(23,41,21,43,15,56),(23,41,21,43,3,52),(46,21,44,23,22,29),(43,21,41,23,3,56),(43,22,42,23,3,46)])) (TN (
  TL [(29,51,25,23,21,56),(56,15,24,43,40,23),(46,27,42,23,14,43),(43,21,41,23,42,29),(43,21,41,23,42,52),(52,25,51,29,20,56),(29,42,20,43,45,56),(56,38,48,46,44,52)]) (
  TL [(23,44,21,46,15,52),(43,28,42,29,15,52),(29,42,28,43,45,56),(29,42,28,43,21,46),(46,21,44,23,30,52),(46,21,38,29,14,52),(46,21,38,29,30,52),(29,42,28,43,21,56)]))) (TN (TN (
  TL [(43,30,42,29,11,46),(46,51,42,52,38,43),(52,27,48,23,20,43),(52,27,48,23,20,56),(56,39,48,43,40,23),(43,21,35,29,11,52),(29,51,25,23,21,43),(52,15,36,23,20,43)]) (
  TL [(23,41,21,43,3,29),(43,30,42,23,11,56),(43,30,42,23,11,46),(43,21,41,23,11,56),(46,21,44,23,22,52),(29,42,25,46,45,56),(56,39,48,43,40,52),(23,41,21,43,39,56)])) (TN (
  TL [(43,21,40,23,35,29),(23,42,20,43,19,46),(43,21,41,23,35,29),(29,42,22,43,21,46),(46,21,41,23,42,52),(29,42,22,43,45,56),(29,42,22,43,21,56),(52,25,49,29,28,56)]) (
  TL [(46,21,44,23,42,52),(43,28,42,29,27,52),(43,21,41,23,51,29),(23,44,21,46,39,52),(23,42,22,43,51,46)])))
noncomputable def s24_kwAt (i : Nat) : KwD := s24_kwT.get (0,0,0,0,0,0) i
def s24_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2,4]
  | _ => []
noncomputable def s24_t : FTabs := ⟨56, s24_cutAt, [(23,8388608),(43,0x80000000000),(29,0x20000000),(46,0x400000000000),(52,0x10000000000000),(56,0x100000000000000)], 61, s24_kwAt, 2, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP false s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 61 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s24_st4 (_ : Nat) : List Nat := []
theorem s24_I4 : LevelNF false s24_T 4 0 s24_st4 := by intro j hj; omega
noncomputable def s24_stT5 : BTree (Nat × Nat) := 
  TL [(0x1408b006017001,0),(0x1408c006017001,0),(0x1401200608d003,0)]
noncomputable def s24_st5 (i : Nat) : List Nat := getW swAt (s24_stT5.get (0,0) i)
noncomputable def s24_hT5 : BTree (List Nat) := 
  TL [[0x800b022,0xfa661003e98c0,4100296],[32779,4147392],[61451]]
noncomputable def s24_h5 (i : Nat) : List Nat := s24_hT5.get [] i
noncomputable def s24_chk5 (j : Nat) : Bool := stOKF false s24_T s24_t 4 0 s24_st4 (s24_st5 j) (s24_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C5 : sp s24_chk5 3 0 := span_ok (by decide +kernel)
theorem s24_I5 : LevelNF false s24_T 5 3 s24_st5 := levelStepF s24_B s24_W s24_I4 s24_C5
noncomputable def s24_stT6 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x600301708f08e,81938),(0x1900600308f08e,18),(0x6090003002089,25),(0x1200600300708e,20),(0x1800301700208e,81938),(0x1208b006003001,20),(0x1800302200208e,18),(0x12006017007091,20)]) (
  TL [(0x60180220020a2,18),(0x25003017002001,156),(0x1200604f0a3003,20),(0x1201f0a4006001,20),(0xa60a5006017001,20),(0xa605d006017001,20),(0xa5018003017001,81938),(0xa5018003022001,18)])) (TN (
  TL [(0x97006017002001,20),(0x6098017002001,81938),(0x99006017002001,20),(0x1200601700909a,20),(0x9b006017002001,20),(0x9c017015002001,18),(0x12016015002001,20),(0x18017015002001,25)]) (
  TL [(0x5d0120060a9003,20),(0x120060030ab0aa,20),(0x120060ac0020aa,20),(0x120060030020aa,173),(0x120ae0ac002001,20),(0xaf0060ac002001,20),(0x120060ac0020b0,20),(0xaf006003002001,173)]))) (TN (TN (
  TL [(0x1901800300208e,18),(0x8c012006003001,20),(0x18022092002001,18),(0x6090017002001,25),(0x12006093003001,20),(0x12006094003001,20),(0x6095017002001,20),(0x18003017002001,614418)]) (
  TL [(0x190a5018003001,18),(0x25022017002001,24),(0xa70a5006017001,20),(0x5d029006003017,20),(0xa805d006017001,20),(0x1200604f0a9003,20),(0x1201f0a5006001,20),(0x120a50060a9003,20)])) (TN (
  TL [(0x9d006003002042,20),(0x9e006003002042,18),(0x9d006044002001,20),(0x9e006044002001,18),(0x9d00600300209f,20),(0x9e0060030020a0,18),(0x180a1003017001,81938),(0x9c003039002001,18)]) (
  TL [(0x120060030020b1,173),(0x5d0120060030b2,20),(0x5d0290b3006003,20),(0x5d0120060a3003,20),(0x2901200604f003,20),(0x5d01201f006001,20),(0x5d029012006003,20)])))
noncomputable def s24_st6 (i : Nat) : List Nat := getW swAt (s24_stT6.get (0,0) i)
noncomputable def s24_hT6 : BTree (List Nat) := TN (TN (TN (
  TL [[40974,4114708],[0xe00700b009,0xfb222c03ec9c3],[0x300f00800b009,4106444],[0xf00700b],[10,0xfa243803f3a0c,0xfb245003ec111],[0xb008022,0xfa432c09c4907],[33611785,0x271480403e89c1,0xfa232c03e88c7,0xfb033403e89cc],[11,0xfa672403f49c4,0xfa623003ef8cb,4147406]]) (
  TL [[0x500f00901b,0xfa433803e898a],[8233,0xfa473003e9182,4100301],[0,4098189],[34],[0x25008022,0xfa433803e90cb],[0x22025008,4104398],[0,0xfb042803fea07,0xfb043803e920d,4114708],[0xa00f00e,0xfb032003e91c0,0xfb032c03e91c9]])) (TN (
  TL [[45064,0xfb062803ea1c7,0xfa823003f598b,4180109],[20489,4155667],[0x300c025022008,0xfa833803f60cd],[0x2900700b,4110542],[0x300c022008,4104332],[8233,0x100673003e9882,4106382],[0,0x100631804018c2,0x10062300401809,4200589],[0,0xfaa72003ea9c4,4106699]]) (
  TL [[204811],[],[],[],[],[],[],[]]))) (TN (TN (
  TL [[33611785,0x271880c03ec9c3,0xfa222803f50c6,4114571],[0xb022008,10246406],[0x200400e009,0xfa231c03e89c2,0xfb032c03e89ca,4098253],[50364427,0xfa872003f58c1,0xfa423803ea8cc],[0xf00b007],[45063],[0xb008025,0xfea33803ea0cd],[0,0xfac43803fb20c,0xff045003fb911]]) (
  TL [[0xa00f00e,0xfb021c03ec9c3,0xfe462c03ec888],[0,0xfa471c03e91c2],[0xb025022,0xfa433803e90cb],[45104,0xfae31c03ea8c5,0xfaa22c03ea0c8,4110478],[45090,0xfa833803ea88a],[0x3203000f,4112579],[34,4100296],[61451,10250502]])) (TN (
  TL [[],[],[],[],[],[],[0,0xfac42803fea08,0xfb245003ec10e],[41001,0xfa472803e9081]]) (
  TL [[],[8],[0x3000f00b,0xfaa22003ea886],[11,4098187],[61495],[34],[0x3703000b]])))
noncomputable def s24_h6 (i : Nat) : List Nat := s24_hT6.get [] i
noncomputable def s24_chk6 (j : Nat) : Bool := stOKF false s24_T s24_t 5 3 s24_st5 (s24_st6 j) (s24_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C6_0 : sp s24_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C6_1 : sp s24_chk6 31 32 := span_ok (by decide +kernel)
private theorem s24_C6 : sp s24_chk6 63 0 := (range_split s24_C6_0 s24_C6_1)
theorem s24_I6 : LevelNF false s24_T 6 63 s24_st6 := levelStepF s24_B s24_W s24_I5 s24_C6
noncomputable def s24_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (TN (
  TL [(0x120060030020b4,82101),(0x6003017002001,82101),(0x60030b6002001,81938),(0x60030b7002001,81938),(0x6003017002001,0xb8014012),(0xb9006003002001,81938),(0x60030ba0b400d,81938),(0x600300908800d,81938)]) (
  TL [(0x1200600300211a,81961),(0x29012006003001,82013),(0x29012019006003,82013),(0x5d029012006003,20),(0x1200600301b001,82013),(0x5d012006003001,82088),(0x1200604e003001,82013),(0x12019006003001,381117)])) (
  TL [(0x60bb0f6002001,81938),(0x190060bb002001,81938),(0xbc003022002001,81938),(0x6003022002001,774162),(0x190060db002001,81938),(0x60030f6002001,774162),(0x60a1003039001,81938),(0x600303b002001,81938)])) (TN (
  TL [(0x60030d8002001,81938),(0x6003017002001,0x96014012),(0xd9006003002001,81938),(0x120060030da088,20),(0x120060db002088,20),(0xb3006003002088,81938),(0xb3006003002088,20),(0x60030dc002001,81938)]) (
  TL [(0x12006017002001,82185),(0x600301b002001,81938),(0xa5018025003001,81938),(0x120a5018003001,20),(0x6044022002001,81938),(0x25022017002001,81926),(0x18022017002001,0x14012006),(0x18022017002001,73734)]))) (TN (TN (
  TL [(0x301700200108e,0x14012006),(0x60c900300208e,81938),(0x1200600300208e,82122),(0x600301700208e,81938),(0x1200600300208e,82086),(0x600302200208e,81938),(0x1201800300208e,20),(0x1900600300208e,81938)]) (
  TL [(0xdf006003002101,81938),(0x600301700209a,81938),(0x102003017002001,0x14012006),(0x60a1003017001,81938),(0x6003017002001,0x103014012),(0xf8003039002001,81938),(0x3017039002001,0x14012018),(0x6003017002104,81938)])) (TN (
  TL [(0x3022002001089,0x12006018),(0x18003002001089,102406),(0x19006003002001,82099),(0x19006003002089,81961),(0x12006003002001,82154),(0x120a5006003001,82120),(0x60030eb002001,81938),(0x60ec017002001,81938)]) (
  TL [(0xa5006003039001,81938),(0xa70a5006003001,81938),(0xa500604e003001,81938),(0xa5006003022001,81938),(0x190a5006003001,81938),(0x604f003022001,81938),(0x50003022002001,81938),(0x6003110002001,81938)])))) (TN (TN (TN (TN (
  TL [(0x12006003002001,82113),(0x60030c2002001,81938),(0x60030c3002001,81945),(0x120060030020b4,82116),(0x120060030020b4,82117),(0x180220020010b4,73734),(0x60030ab0010b4,81938),(0x60ac0020010b4,81938)]) (
  TL [(0x12006044002042,20),(0x6077003002042,81938),(0x12077003002042,20),(0x77003044002001,81938),(0x12077044002001,20),(0x6044043002001,81938),(0x11c006044002001,81938)])) (
  TL [(0x6017015002001,81945),(0x12006003002001,82169),(0x6003015002042,81938),(0x6003043002001,81938),(0x6044015002001,81938),(0x190060030020fa,81938),(0xfb006003002001,81938),(0x9d006003002001,81945)])) (TN (
  TL [(0x18003002001088,73753),(0x12006003002001,82144),(0x190060030020e1,81938),(0x60e2003002001,81938),(0x60e3003002001,81945),(0x60e4003002001,73753),(0x120060030020e5,20),(0x12006003002042,20)]) (
  TL [(0x18003017002001,102406),(0x600310b002001,81938),(0x610c017002001,81938),(0x6003017002001,82189),(0x12006003017001,82013),(0x19006018003001,380946),(0x19006003017001,82013),(0x19006003002001,82095)]))) (TN (TN (
  TL [(0x60030ce002001,81938),(0x60030cf002001,81938),(0x6017092002001,81938),(0x6022092002001,81938),(0x60d0003002001,81938),(0x6003022002001,73937),(0x60d2003002001,81945),(0x6003017002001,82131)]) (
  TL [(0x5000301b002001,81938),(0x1800301b002001,73734),(0x6003017002052,81938),(0x6018003002105,81938),(0x6044017002001,81938),(0x1c003017002001,81938),(0x12006003002105,20),(0x12006003002052,20)])) (TN (
  TL [(0xb300600300207e,20),(0x60030f1002001,81938),(0x60f2003002001,81938),(0x60f3003002001,81938),(0x60f4003002001,81938),(0x60030ab00107e,81938),(0x60ac00200107e,81938),(0x600300200107e,708626)]) (
  TL [(0x6025003002042,81938),(0x77003022002001,81938),(0x1900600300210a,81938),(0x120060030020aa,82194),(0x190060030020aa,81938),(0x120060ac002001,1126420),(0x60ac002001114,81938),(0x60ac111002001,81938)]))))) (TN (TN (TN (TN (TN (
  TL [(0x301700208800d,0x14012006),(0x60030bb00100d,81938),(0x120060bb00100d,20),(0x120bc00300100d,20),(0x1200600300100d,189),(0x60be003002001,81938),(0x60bf003002001,81938),(0x60c0003002001,81938)]) (
  TL [(0x12019006003001,82013),(0x190a4006003001,81938),(0x1900604f003001,81938),(0x19050003002001,81938),(0x19006003002042,81938),(0x19006044002001,81938),(0x1200600311b042,20),(0x6003044002042,81938)])) (
  TL [(0x18003039002001,81938),(0xf7006003002001,81938),(0x6003039002001,81938),(0x3017015002001,0x14012018),(0x60ac017002001,81938),(0xf8017015002001,81938),(0x25017015002001,81926),(0x18017015002001,81938)])) (TN (
  TL [(0x60030dd002001,81938),(0x60de003002001,81938),(0x22017002001088,0x14012006),(0x3017002001088,0x14012018),(0x6098003002001,81938),(0x3022002001088,73752),(0x60bb017002001,81938),(0xdf018003002088,81938)]) (
  TL [(0x6022017002001,81945),(0xa5006003017001,81938),(0x6025003017001,82085),(0x6025017002001,82087),(0x600301700210a,81938),(0x60180030020aa,81938),(0x6003017002001,708626),(0x16006003002001,81938)]))) (TN (TN (
  TL [(0x60cb003002001,81938),(0x60cc003002001,81938),(0x60c7017002091,81938),(0x18003092002001,81938),(0x6090017002001,81938),(0x250c7017002001,81926),(0x18003017002001,0x140120cd),(0x60c7017002001,81945)]) (
  TL [(0x60180030020a2,81938),(0x25003017002001,82168),(0x6003017002001,0x1401209c),(0x6003017002001,73884),(0x604f003017001,81938),(0x50003017002001,81938),(0xa400604e003001,81938),(0x604f00301b001,81938)])) (TN (
  TL [(0x6003017002001,82157),(0x12006003002001,82158),(0xc8012006003001,82013),(0x19006003002001,81938),(0x60030ef002001,81938),(0x60030f0002001,81938),(0x120060db00207e,20),(0xb300600300207e,81938)]) (
  TL [(0x6c006003002001,81938),(0x600302200210a,81938),(0x60250030020aa,81938),(0x6003111002001,81938),(0x60220ac002001,81938),(0x6003022002001,708626),(0x12006003022001,82013),(0x6003022002042,81938)])))) (TN (TN (TN (
  TL [(0x60030020010b4,708626),(0x1200600308f08e,20),(0x60c6003002089,81938),(0x6090003002089,81938),(0x180c7003002089,0x14012006),(0x60c7003002089,81945),(0x60c700300208e,81938),(0x1200600300208e,82120)]) (
  TL [(0x9d006003002001,532500),(0xfb006003002001,82077),(0x9d006003002001,1032212),(0xfd006003002042,81938),(0xfd006044002001,81938),(0xfe006003002001,81938),(0xff003017002001,81938),(0x6003017002001,0x100014012)])) (TN (
  TL [(0x60030e6002001,81938),(0x120060e6002001,20),(0x60030e7002001,81938),(0x120060e7002001,20),(0x60e8003002089,81938),(0x6018003002089,0x140c8012),(0x19006003002089,82120),(0x12006003002089,82153)]) (
  TL [(0x19006017002001,82088),(0x6003017002042,81938),(0x6018003002042,81938),(0x77003017002001,81938),(0x120a5006003001,82086),(0x12006003002001,82190),(0x5d012006003001,82086),(0xa510f006003001,81938)]))) (TN (TN (
  TL [(0x6090003002001,73753),(0xa50060c7003001,81938),(0x60d4003002001,81938),(0x120060c7003001,82013),(0x60030d5002001,81938),(0xd6006003002001,81938),(0x6003017002001,82135),(0xd7006017002001,20)]) (
  TL [(0x6003106002001,81938),(0x12006106002001,20),(0x6003044002001,81938),(0x12006044002001,20),(0x6025017002001,82086),(0x6107017002001,81938),(0x18003017002001,0x108014012),(0x19006017002001,82086)])) (TN (
  TL [(0x60030170020f5,81938),(0x60030220020f5,81938),(0x190060030020f5,81938),(0xbc003017002001,81938),(0x6003017002001,0x140bd012),(0x6003017002001,774162),(0x60030f6002001,81938),(0x60220bb002001,81938)]) (
  TL [(0x120060ac002001,1134612),(0x190060ac002001,81938),(0xaf006003002001,82194),(0x12006003002001,82198),(0x6003002001117,708626),(0x6003111002001,708626),(0xaf006003002001,82200),(0x19006003119001,81938)])))))
noncomputable def s24_st7 (i : Nat) : List Nat := getW swAt (s24_stT7.get (0,0) i)
noncomputable def s24_hT7 : BTree (List Nat) := TN (TN (TN (TN (TN (TN (
  TL [[0xc00b005001009,4100240],[0x800b00c003,0xfa633c03e98c1,0xfa424803ea0d1,4106452],[0x100700b001003005,16392,0xfa233803e900c,0xfac34403e98cf],[0x100d001009005004,50388999,0xfa203003e88c8,0xfa233c03e88cd,0xfa224c03ec0d0],[83914756,0xfb045403e8911,4114714],[0x100b008005001009,0x100200400e007006,3,0xfb223403e888c,0xfb224003e908f,4114577],[0xf00e00500700b],[0x100a00e00500700b,15]]) (
  TL [[0x2100500b009,10478080],[0xe03000b00f,0xfaa23803ea80c],[0,0xfaa20803ea801,0xfaa22803ea806,0xfae25003ea8cf],[0xf03703000b,0xfb200403ea800,0xfae00c09ef881,0xfb201403ea804,0xfaa02003ea806,0x27fa32409f0088,0xfaa12c03ec80a,0xfaa03403eb80c,10481806],[0xa00b007,0x27fe80003e89c0,0xfa224403e8807,4098196],[0xe00b007022,0x27c241c03ec8c7,0xfaa05003ea80d],[0x1902200b007,0x280480403ea9c1,0xfaa71803e8886,0xfaa2200a01a06],[0x102200b00701900f,14,0x27fc80803eb9c2,0xfae22003e8887,0xfb224c03eb88a]])) (
  TL [[0x100800b02f00700f,12302,0xfac33403eb1c1,4112592],[0x100e00701900b008,34,0xfae23403eb08c],[0x100b02f00700f00e,12296,0xfae31c03eb9c1,0xfae33403ec0c9,4112592],[0x100b02f00700f00e,12296,0xfa231c03e89c1,0xfa233403e88c9,4112592],[0xe00401800900b,0xfaa24403e900f],[0x100b02f00700f00e,12296,0xfa231c03e89c1,0xfa233403e88c9,4112592],[0x2902e007,0xfa434c03e900a],[0x7006005001,0xfa271803e89c1]])) (TN (
  TL [[0x1006026001005009,0x400300200e007,0xff434003eb0cd,0x274c44c03e9013],[84021252,0xff445403eb111,0xff646809d3917],[0x100600e005001009,0x300400200b007,0xfac23003ed1c3,0xfc624403fd88d,10309905],[0xf00b007005009,4100172],[0xf00b005009,4100172],[0x100500b009,4100240],[0xf00b005009,4100172],[0x100100f00500700b,2]]) (
  TL [[0x8003005,0xfd663803ec18d,0xfb624003e908f,0xfa83480404891,4104403],[0x1007006018005001,2,0xfa203003e89c6,4098195],[0xe00f00a,0xfa401803e9181,0xfa422803e9089,0xfa403803e900b,4114580],[0xe00f00a,0x27aa11c03e9005,0x27ae22003e9147,0xfe452803e904a,10406030],[0x500e00800b009,0xfb003003ec1c1,0xfb024c03ec00d],[83918859,0x27b080803e91c2,0xfb022403e91c8,0xfb063403ec18b,0xfa434003e91cf,0xfa405003e90d3,10410260],[4,0x100683809eb202,0xfa445c03ec112,0xfb086803e9119,4106523],[20489,0xff821003ec1c2,0xfb072c03ec189,0xfb023404019cc,0xfa424c03ec190,0xfb035003e9094,10410260]]))) (TN (TN (
  TL [[0x100700502100b001,2],[0xb007001011009,0xfcc33409c7907,4112592],[0x2100700b001009,4098189],[0x102100101000b014,36871,0x271232803f3182,0xfb034403e88ce,0xfb235009c88d3],[0x1100100b,0xfd005003f40d1],[0x100700100b015009,14,0x272880403e89c1,0xfb034003e88cd,10266899],[40969,0xfa202409cc0c6,0xfd052809c884a,0xfb413009ca88b,0x273223803f394c],[0x100100e00b017009,69639,0x273880c03ec9c3,0xfa223009c590a,0x273244403ec88d]]) (
  TL [[0x100b00501b009,4102354],[0x900700102900b,0xfa660803e9981,0xfa631c03e9984,0xfae33809d7907,0xfae35003ec0d1],[0x8016010,0xfe242003e8907,0xfae46c03ec112],[0x100e02e007029010,35,0xfac32803e9981,0x278a34c03ec0ce,4114644],[16404,0xfb045403fa20e,0xfb046803f5918],[0xa029014,0xfe873803e9881,0x278e44c03e90d3],[0,0xfd683c09e2a07,0xfac45403fea13,0xfb246c03ec118],[0x9021001029014,0xfa233803e9982,0xfb034403e99d0,4114644]])) (TN (
  TL [[20489],[0xb00800f009,0xfaa71c03ea9c5,0xfaa24003ea9ca,4106708],[0xe00401800900b,0xfaa24403e900f],[0x800f00500900b,0xfaa24403ea890],[0x1004003008001007,0x2d00d009005],[0x2d00b00f02e007],[0x1006005001010029,67198983,4098250],[0x1004003010005029,7,0xfae35003f88ca]]) (
  TL [[0xb007029,0xfa434403e900a],[0x102700b00702e022,10,0x27ba42403e98c9,0xfa404c03e90ce],[0xb007019,0x27c880403e91c1,0x27ca81803e9006,0xfa434403e9089],[0xf00b00702f00e,0x27ce80003e91c0,0xfb033403ec009,10402065],[0xf00b00701900e,0x27d480c03ec9c3,0xfb222403ec008,10406158],[0x2300e00702f00f,0x27c680003e89c0,0xfb033403e88c9],[0x2f021015,0x27cc80403e8801,0xfa233403e9082,0xfb034003ec1cd],[0x1006009005001004,0x301400e007,0xfb034003e900c]])))) (TN (TN (TN (TN (
  TL [[0x100b005001009008,0x300400200f007,0xfa223403eb88c,0xfc624403e9090],[0x100e00600b005001,102424],[0x101800800e00b009,0x19004005],[0x7005001009],[0x7005009001,4100240],[0x500f01b009,0xfa435003e9190],[0x1f00a00601a00b,0xfa632803e88c5,4126929],[0x1e00a00801a00b,0xfa632803e88c5,4100305]]) (
  TL [[0x9008004003,0xffc52403ed849],[0x1001004003008009,43,0xfb623003ed88b,4190604],[0x9008004003,0xffc52403ed849],[0x4003008009,0xffc73003e90cc,0xffc73c03ed8cf],[0x9008004003,0xffc52403ed849],[0x400e00800b009,0xfb033803ec00d,0xfba34c03ec0d0],[0x8009038,0x277a44803ec0d2,0x277e44c03f90d3]])) (
  TL [[83918859,0xfaa72403ea9c4,0xfb272c03ec88a,0xfa833803ea9cd,0xfa424803ec98f,0x276e44c03ea813],[0x1001003004002005,28678,0xfa434403ec0cc],[0x400700800b001,0xfb633803e980d,0xfba34c03e98d0],[0x1014007006005001,67194883,0xfa434c03ec0d0],[0x100200e00800b009,20484,0xfb003403ec00b,0xfba34c03ec0ce],[0x100500101701600f,36888],[0x1001017016019018,0x7006005],[0x18009017019016]])) (TN (
  TL [[0x200f00e009,0xfaa71003ea9c3,0xfaa72009d9204,0xfaa24003ea9c9,4106385],[0x1006021005001009,0x3004002007,0x276444403ea80d],[0x100500101901600b,0xe007009018],[0x1006018005001019,0x1600e007],[0x100800e018009019,67129366],[0x100e00800f018019,50352150],[0x8009007003001,4102153],[0x7004003001,4102153]]) (
  TL [[32777,0xfaa21003ea982,0xfb221c03ea9c5,0xfaa72803ec989,0xfaa73803ec88d,0xfaa04003ea8cf,0xfaa74409db910,0xfaa75003ea9d3],[0x1007006005001029,67198996,4108499],[0x1029009014003005,8200,0xfaa35004020d3],[0x1002005009014029,22,0xfb074003f8182,0x101034c03ec0d1],[0x103000700b029010,0x802200e,0x27a683003e88ca,0xfaa34c03ef8ce],[0xe00a00f019,0x27c080c03ea803,0xfa222003ea887,0xfb234003ea889],[0x2200e03000f,0xfaa70c03ea181,0xfb202009efa03,0xfaa73003ea8cb,0xfae33409f0a0c,0xfaa23c03ea0ce,0xfae25003ea891],[0x1801600e009,0xfaa24403e900f]]))) (TN (TN (
  TL [[0x1006005001014010,16391,0xfa233803ed0ca,0xfb434c03ec0d1,4114644],[0x1015007006005001,3,0xfa233403e89c1,4112592],[0x2003010014005,0xfb033803f88ca,0xfd834c03e88d1,4114644],[0x400900201500e,0xfb033403e89c2,0x273a44c03e88d0],[0x100700600b005001,22,0xfa203c03e89c7,4098195],[0x1500200500f,0xfa233803e89c1,4112593],[0x400501600900b,0xfa424803ea9c9,4106387],[0x100500800b010014,143362,0xfa233803f98ca,0xfde34c03ec0d1,4100308]]) (
  TL [[40993,0x27a080403e8801,0xfa224c03e8806],[2,0xfaa21003e89c1,0xfa262403e89c6,0xfa263403e880c,0xfb035003e8890],[200705,0xfb401803e9982,0xfa60300403087,0xfa633c03ee80e,0xfd634403e99d0,0xfd635003e9892],[0x100f007008001009,3,0xfa662c03ed88b,0x1006238040188c,0xfb434803e98d0,4135060],[0x100400b009008005,3,0xfb033803ec00c,0xfb024803ec0cf,4114644],[67309577,0xfb401803f5982,0xfa43300403887,0xfaa33804019cc,0xfd674004028cf,0xfa424803f58d1,4106452],[0x9007003001,4102153],[0x7004001,0xfa602803e9809,4102156]])) (TN (
  TL [[0xe00900400b005,4100172],[0x100300100b005007,16386,0xfa433003e88cb],[0x1006026011005001,0x31004003002007,0xfa633403e98c4,4100304],[0x100603100502b001,0x4002003007,0xfa433c03e98c4],[0x1004023007003005,1,0xfa232803e88c8,4098063],[0x2401100a00600b,0xfa631c03e88c2],[0x2401100a00800b,0xfa631c03e88c2],[0x2401100a00800b,0xfa431c03e88c2]]) (
  TL [[0x400700b001008,0xfa602c03e99c7,0xfa634403e988d,4116691],[0x300e00800b009,0xfa403003e91c1,0xfbe34003ea8cd,4100243],[0x100b001017008009,69647,0xfb223403e888c],[0x34001011,0x27da43409f5909,0x27de45003e88d4],[0x101800500101600e,9,0xfaa24403e900f],[0x801e011,0x27e244409f6905,0x27e644c03e9813],[0xa00801a00b,0xfd671403e88c5,0xfbe34403e98ca],[0x300a00800b015,0xfbe20803e8801,0xfb034003e88cd]]))))) (TN (TN (TN (TN (TN (
  TL [[0xa00b007010001],[0x100600b00f00a007,8],[0xf00b00a008007],[0x100b00e00800a007,15],[0x100b00e00800a007,15],[0x1013012005001011,67121154,0xfb832803ed8c4,0xfb034003ed8cd,0xfba34c03e90d1],[0x100b00c005008001,12295,0xfa403c03e9802,4106257],[0x100f00d005001009,50339844,0xfbe33403f08c8,0xfa234003e90cf,4133011]]) (
  TL [[0x102200f00b007019,14,0x280a80803ea9c2,0xfaa22003e8887],[0x2200700e01900f,0x280080c03ea9c3,0xfaa22403e8888],[0x2200701900e00f,0x280280c03ea9c3,0xfaa22403e8888],[0x11021017019,0xfaa70c03e8883,0xfaa2100a02203,0xfaa23403e888c],[0x100e00b001008009,208939,0xfd623403ee88c,0xfc624403e988f],[0xe00b008009,0xfb223403ec00c,0xfb224403ec80f],[0x9008004003,0xffc52403ed849],[0x1001004003008009,51,0xfb633c03ed8cc,4190671]])) (
  TL [[0xa009004,0xfa403003e91c6,0xfb225003e9091],[0x100900100400e005,0x100201c014007006,3,4112525],[0x1029007006005001,4,0xfa434c03e88ce],[5,0x100684c03e910d,0xfb046003e8915,4106523],[0x300b014008005,0xfd673803e88ce,0xfb235003ec0d1],[33722388,0x100674403e9882,0x276644c04020d3,4114644],[0x500800b014029,0xfa473003e9084,0xfa434c03e90ce,4100308],[20482,0x276a83c040200f,0xfa424803ec091,0xfaa35003ec894,10336532]])) (TN (
  TL [[0x100200100500700b,4,4106444],[0x100602100501e001,0x4002003007,0xfaa34403e98c4],[20489,0xff846809d5a03],[20489,0xffa84c09d3a06,0xff846003ea915,4106523],[0x1006021005001009,0x3002004007,0xfac34009d58cd,10318099],[0x200e01b009,0x275c80803e91c2,0xff834c03ea8d1],[0x100b007005008029,12302,0xfb034403eb0ce,4110548],[0xf00500901b,0xfc834809d8108,4106388]]) (
  TL [[0x500800b009,0x27b480803ea1c2,0xfa821403ea1c4,0xfa822803ea1c9,0xfd663803ec98b,0xfa874003ea0cf,0xfaa24c03e9092],[0x102e00700b029010,0x802200e,0x27a283403ec0ca,0x27aa34403ec0ce,4114644],[0x2202e029,0xfa472c03e9181,0xfa433809eea0b,0xfa434c03e90d1],[0x500802200b,0x27ba81c03e91c7,0xfa663003ec088,0xfa424803e90d1,0xfa435003e90d3],[0x100900100800b014,3,0xfb034403e88ce,4114644],[0x100900500100e01b,4,0x100674003e90d0,0xfaa25003e90d2],[0x300800b014,0x100673803e88ce,0xfaa35003ec0d1],[0x1005004003006001,2,0xffa2080402981,0x10062180401803,0x100602003f7187,0x276a42c040180b,0x100a734040180c,0x100603c04018ce,0x100674403fe8d0,0x100604c0401812]]))) (TN (TN (
  TL [[0x100200500100700b,15],[0x100900100500700b,77828],[20491,0x272e41c03f59c5,0xfbe33803e99cc,0xfd634403e98cf,0xfd635003e9892],[0x400e00900a,0xfa273003e88c8,0xfa273c03ed0cd,0xfa204403f60d0,0xfb225009ce911],[0x300800b005,0xfd662c03f58c1,0xfa424803ee0cf,0xfa835003f6893,10287380],[83918859,0x272c41c03e98c1,0xfa663403e91c8,0x273c44003e90d0,0xfa434c03e90d1,4100308],[10,0xfdc83809c8904,0xfa244403ed10f,0xfb045403f6113,0xfb246c03f7919],[83918859,0x273441c03f58c1,0xfaa33c03ea1c9,0x273e44403ea0d1,0xfaa24c03e9092]]) (
  TL [[0x500100f01b009,0xfa434009e490e,0xfa434804019d0,4106388],[0x2008029014,0x279442403e9982,0xfb034403e99cf,0x279645003e90d4],[81942,0x100683c03e910e,0x100084403e8911,0xfb044c0402112,0xfa445c03ec115,4106523],[167956,0xfa660803e9801,0xfa603003e9883,0xfa233409e390c,0xfa603c04019cd,0xfb034009d990f,0xfa634c03e99d1,0xfaa25009e5913],[0x100e030007010029,35,0xfa232803ef981,0xfaa35003ec0ce],[167956,0xfbe60803f5801,0xfba73803e88ce,0xfb034403ec1d0,4106452],[139271,0x279c80403e9001,0xfa471803e8886,0xfa422409e7a06],[0xa030007,0x279a80003e89c0,0xfa224c03e8808]])) (TN (
  TL [[0x100800b007010029,0x16023004005,0xfbe34403f98ca],[0x1005002003001009,0x4026007006],[0xf02d00b030007],[0x100b005001017016,0x800e007006009],[0x100600b001003005,0x4002008007,0xfa633c03e90cc,4112593],[0x1006009005001004,0x301000e007,0xfa203003e88c8,0xfb034003e88cf],[0xe00900400b005,4100172],[0x400100500b009,4100240]]) (
  TL [[0x1001002003004005,28678,0xfb021c03e9081,0xfa434403ec0cd],[0x100800b001015009,12295,0xfa233403e89c1,4112592],[0x700500101c,0xfa471c03e8887,0xfa404403ed088,4100307],[0x1007006005001015,12310,0xfa420803e89c1,4112592],[0x100a00800b009015,12293,0xfa234003e8802],[0x300a00800b015,0xfa420803e8801,0xfb034003e88cd],[0x100f00b00700e02f,8,0x27d280003e89c0,0xfbe33003e88c8],[0x100700800b001009,12339,0xfb633003ee9c1,0xfbe34003ee8cd,4194451]])))) (TN (TN (TN (
  TL [[0x2000a00801a00b,0xfa432803e88c5,4100305],[0xe00a00b007009,0x271623809c484a],[0x300100800500b,0xfc834c03ee0d1,4106452],[0x100100800500b009,3,0xfca24c03ee0cf,10250516],[20491,0xfb844809c5108,0xfca45403f2113,4106523],[0xf00800500900b,0xfaa33c09c6107,0xfaa24c09c6911],[0x1100700100b009,10254599],[0x101200b007001009,33]]) (
  TL [[172075,0x277241403f58c5,0x277842803f58ca,0x277a43803f58ce,0x278044403f58d1],[0x17016019018],[172075,0x278241403f58c5,0x278842803f58ca,0x277a43803f58ce,0x278044403f58d1],[0x800102b,0x277244803e98d2,0x277644c03f90d3],[0x800902b,0x277a44803ec0d2,0x277e44c03f90d3],[0x600102a003,0xffc02003ff003,0xffc03c03ff00c],[0x2900600b014008,0xfb473803e88ce,0xfb235003ec0d1],[0x401000800e,0xfb246803ec115]])) (TN (
  TL [[0x100500100e003008,0x200700600b,0xfb003c03eb0cc],[0xe00b008003,4112393],[0x100100500400900b,0x2b003002007006,0xfba33c03e90cc],[0x900400b,0xffc52403ee849],[0x300100800b005,0xfc834c03e98d1,4106452],[11,0xfc845c03e9914,0xfca46c03ea91a],[0x100f00b005008009,3,0xfaa24403ea890],[0x800b005009,0xfca24403e9890]]) (
  TL [[0x500802200b018,0x27c282003ea9c8,0xfa423c03eb88a,0xfaa24403ea890,4104404],[0x300100800b,0xfba03803e980c,0xfbe34403e98cf,0xfd635003e9892],[0x100e007008001009,67121195,0xfba23003ed88b,0xfa6340040008e,0xfc625003ed0d2],[0x300400900800b,0xffc73003e90cc,0xfb633c03ea8ce,0xfa424803ef8d1,4106452],[0x27007008022,0xfa433809e8908,4100116],[0x1006001005003002,16391,0xfa434403ec0cc],[0x27007022008,0xfaa05009e9907],[0x700a00b02d02e,0xfa404403e90ce]]))) (TN (TN (
  TL [[0x100500800901600b,3,0xfaa72409c6905,0xfaa33c09cf90e,4100242],[0x1300f00b007,10291468],[0x1006002001005009,67121159,0xfac34003f80cd],[0xf01300b007,10295565],[0x100600b001003005,33587207,0xfa233c03e880e,4098257],[0x1009001004008005,0x100201000e007006,3,0xfa423c03ec88d,4114576],[50376712,0xfae04403ec00f,0xfae35003ec092],[0x2500b003008,0xfae12c03ec009,0x274a23003f594b,0x275233809d404d]]) (
  TL [[0x100600b005001003,0x4015002008007,0xfb003c03e90cc,0xfd674403ec0d1],[0xb008003,0xfb012c03ec009,0xfe403403f594b],[0x1009005001004003,0x2008007006,0xfb003c03e90cc],[0x9008004003,4112393],[83898376,0x27a281c03e91c7,0xfa434403e998c,0xfa434c03e9092,4100308],[50364421,0xfa663003e998b,0xfb634403e9090,0x100834c03e9092,4106452],[0,0xfa24400401a0e,0xfb045003eb111,0xfaa4640402115,4210970],[0x500300b008,0x27a682003ea9c8,0xfaa24003e908f,0xfa835003ea891]])) (TN (
  TL [[0x100100800300b029,9,0xfb034403eb8ce,4110548],[0x100800b00102f009,12295,0xfa431c03e91c1,0xfb034003eb8cd],[0x100b001019009008,14,0xfae23403eb80c],[0x101000b029003008,57351,0xfb034403eb8ce,4110548],[0x300e016010008,0xfb045003e8911,0xfae46803ec115],[0x101000b029003008,57351,0xfb034403e88ce,4110548],[0x100600500102f00f,0x301600e007,0xfb034003e89c1],[0x100b00900f02f007,0x300500e008,0xfac34003eb1c2]]) (
  TL [[32785,0x27ea41403e9805,0xfa604c09f8911,10459411],[0x1101901700800b,0xfb223403e888c],[0x36009011,0x27e643409f8109,0x27ee45003e88d4],[0x6001004002011],[0x2401100a00800b,0xfa431c03e88c2],[0x300a00800b015,0xfa420803e8801,0xfb034003e88cd],[0x36009011,0x27e643409fd109,0x27ee45003e88d4],[0x2200101900e009,0x27f880c03ea9c3,0xfaa23403e888c]])))))
noncomputable def s24_h7 (i : Nat) : List Nat := s24_hT7.get [] i
noncomputable def s24_chk7 (j : Nat) : Bool := stOKF false s24_T s24_t 6 63 s24_st6 (s24_st7 j) (s24_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_0 : sp s24_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_1 : sp s24_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_2 : sp s24_chk7 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_3 : sp s24_chk7 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_4 : sp s24_chk7 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_5 : sp s24_chk7 32 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_6 : sp s24_chk7 32 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_7 : sp s24_chk7 32 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7_8 : sp s24_chk7 23 256 := span_ok (by decide +kernel)
private theorem s24_C7 : sp s24_chk7 279 0 := (range_split s24_C7_0 (range_split s24_C7_1 (range_split s24_C7_2 (range_split s24_C7_3 (range_split s24_C7_4 (range_split s24_C7_5 (range_split s24_C7_6 (range_split s24_C7_7 s24_C7_8))))))))
theorem s24_I7 : LevelNF false s24_T 7 279 s24_st7 := levelStepF s24_B s24_W s24_I6 s24_C7
noncomputable def s24_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x600300200111d,81938),(0x600300200111e,81938),(0x12006003002001,82101),(0x60030020b400d,81938),(0x600300208800d,81938),(0x600300208900d,81938),(0x1200600300100d,82207),(0x301500200100d,0x14012006)]) (
  TL [(0x6003017002001,0x14112012),(0x18003017002001,0x14012006),(0x6003017002001,0x108014012),(0x6003017002001,0x14012019),(0x6003017002001,81945),(0x6003017002001,0x82014012),(0x600300200112b,81938),(0x6003022002001,0x108014012)])) (
  TL [(0x3022002001089,0x14012006),(0x25003002001089,0x14012006),(0x18003002001089,0x14012006),(0x6003002001089,0x14012019),(0x6003002001089,81945),(0x6003002001126,81938),(0x12006003002001,0x1230140c8),(0x6003022002001,0x123014012)])) (TN (TN (
  TL [(0x60d2003002001,81938),(0x6090003002001,81938),(0x6003022002001,0x140120cd),(0x6003017002001,0x140120cd),(0x60c7003002001,0x108014012),(0x60c7003002001,0x14012019),(0x6003002001084,81938),(0x6003002001088,0x140c4012)]) (
  TL [(0x19006003002001,0x14112012),(0xaf006003002001,81938),(0xaf006003002001,20),(0x600300200111a,0x14012019),(0x19006003002001,0x14029012),(0x12019006003001,82013),(0x5d012006003001,20),(0x600301b002001,0x14012019)])) (
  TL [(0x19006003002001,0x1411f012),(0xb3006003002001,81938),(0xb3006003002001,20),(0x3015002001120,0x14012006),(0x3015039002001,0x14012006),(0x6003039002001,81938),(0x6003015002001,0x14128012),(0x12006003002001,82216)]))) (TN (TN (TN (
  TL [(0x60030020880b4,81938),(0x600300207e0b4,81938),(0x30020ba0010b4,0x14012006),(0x30021220010b4,0x14012006),(0x60220020010b4,81938),(0x250030020010b4,0x14012006),(0x60030020010b4,0x14112012),(0x180030020010b4,0x14012006)]) (
  TL [(0x12c003022002001,0x14012006),(0x25003039002001,0x14012006),(0x6003022002001,0x1401212d),(0x302201b002001,0x14012006),(0x6003022002001,0x14057012),(0x12006003002001,82007),(0x25003022002001,0x14012006),(0x6003022002001,0x14112012)])) (
  TL [(0x1200600300207e,1196052),(0x300212200107e,0x14012006),(0x301500200107e,0x14012006),(0x301700200107e,0x14012006),(0x302200200107e,0x14012006),(0x2500300200107e,0x14012006),(0x600300200107e,0x14112012),(0x1800300200107e,0x14012006)])) (TN (TN (
  TL [(0x3017002001088,0x14012006),(0x3022002001088,0x14012006),(0x25003002001088,0x14012006),(0x18003002001088,0x14012006),(0x18003002001088,81938),(0x6003002001088,0x14012019),(0x120060030020e1,20),(0x60e3003002001,81938)]) (
  TL [(0x12006044002001,20)])) (
  TL [(0xfd006003002001,0x14012019),(0xfd006003002001,0x82014012),(0x3017002001091,0x14012006),(0x18003002001101,0x14012006),(0x129003017002001,0x14012006),(0x3017039002001,0x14012006),(0x6003017002001,0x140120f8),(0x301701b002001,0x14012006)])))) (TN (TN (TN (TN (
  TL [(0x301700200100d,0x14012006),(0x302200200100d,0x14012006),(0x600300200100d,0x14012019),(0x60030c3002001,81938),(0x600300e002001,0x14012019),(0x6003002001120,81938),(0x6003002001091,81938),(0x6003002001121,81938)]) (
  TL [(0x600310c002001,81938),(0x12006003002001,0x1080140a6),(0x19006003002001,0x140a6012),(0x10d006003002001,81938),(0x3022002001121,0x14012006),(0xa5006025003001,81938),(0x120a5006003001,20),(0x25003002001084,0x14012006)])) (
  TL [(0x60030ec002001,81938),(0x6003017002001,0x123014012),(0x12006003002001,0x1080140c8),(0x19006003002001,0x140c8012),(0xed006003002001,81938),(0x600300200107e,0x14012127),(0x600300200107e,0x140c5012),(0x12006003002001,82117)])) (TN (TN (
  TL [(0x12006003002001,82116),(0x6003002001101,81938),(0x12006003002001,82135),(0x6003002089088,81938),(0x12006003002088,1196052),(0x3002009001088,0x14012006),(0x3002122001088,0x14012006),(0x3015002001088,0x14012006)]) (
  TL [(0x19006003002001,0x140a8012),(0x19006003002001,0x82014012),(0x6003002001042,81938),(0x12006003002042,532500),(0x12006003002042,20),(0x6003044002001,0x82014012),(0x6003044002001,81938),(0x12006044002001,532500)])) (
  TL [(0x3017015002001,0x14012006),(0x6017015002001,81938),(0x3022015002001,0x14012006),(0x6003015002001,0x14012019),(0x6003015002001,0x82014012),(0x120060030020fa,20),(0x9d006003002001,81938),(0x9d006003002001,20)]))) (TN (TN (TN (
  TL [(0x60030020010b4,0x14012019),(0x60c7003002089,81938),(0x600300200108e,81938),(0x1200600300208e,20),(0x60c7003002001,0x140120cd),(0x60c7003002001,0x123014012),(0x60c7017002001,81938),(0x6003092002001,81938)]) (
  TL [(0x6003022002001,0x14012019),(0x6003022002001,0x82014012),(0x600300200110a,81938),(0x1200600300210a,20),(0x120060030020aa,20),(0x60030ac002001,81938),(0x120060ac002001,20),(0x12006003002001,0x113014112)])) (
  TL [(0x600300200107e,0x14012019),(0x60030020010f5,81938),(0x120060030020f5,20),(0x6003017002001,0x1411f012),(0x60030bb002001,81938),(0x120060bb002001,20),(0x6003022002001,0x1411f012),(0x120060db002001,20)])) (TN (
  TL [(0x60e4003002001,81938),(0x600a003002001,0x14012019),(0x600300200111a,81938),(0x12006003002001,82213),(0x12006003002089,82120),(0x600300207e089,81938),(0x3015002001089,0x14012006),(0x3017002001089,0x14012006)]) (
  TL [(0x600301b002001,81938),(0x6003017002001,0x4c014012),(0x12006003002001,82218),(0x12006017002001,82086),(0x3022017002001,0x14012006),(0x6022017002001,81938),(0x25003017002001,0x14012006),(0x25003017002001,81926)]))))
noncomputable def s24_st8 (i : Nat) : List Nat := getW swAt (s24_stT8.get (0,0) i)
noncomputable def s24_hT8 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x1002008006005001,0x9007004003],[0x1005009008006001,0x7004002,4098063],[0x100600b007001003,0x500800a009,0xfa602c09c48c1,0x271a23409c588c,0x272024003eb80e,0x272835009c9051],[0xb007009005001,0x272a33009c49c4,4116562],[0x100200a007009001,5,0x273214009cb8cb],[0x1005007009008001,12298,4118607],[0x100f00800a006007,45070,0x273a43409cd88d,0x274245009cf910],[0x100700600100a005,36872,0xfb600803e88c2,0xfa231409d1a02,0xfa431803e99c5,0xfb602003e89c6,0xfac33403ed8cb,0xfb435003ee0d1,0xfb635c03eb8d5,4122842]]) (
  TL [[0x301400800b,0x2a4842c0a90905,0x100674403e88d1,0x294245003e9814,0xfb236803ec0d5,0x2a4a46c04058db],[0x100800a01b009005,0x3004002010,0xfa620c09f3182,0xfa221c0a0f884,0x27ca6280a10088,0xfa233803e988e,0x100a6380a4b90e,0x2a4e83804019ce,0xfa433c0a6a88f,0xfb02440a4c90f,0x29d644403e88d1,0x29ac34803ec092,0x293e24c0a4d112,0x294e44c0a500d3,0xfb02540a831d4,0x2a2e4540a8a8d5,0xfa635c03e9097,0xfa42640a76117,0x2a304640a8b0d9,0xfb226c0a829da,0x2a5246c03ea8db],[0x1008021009029014,33570832,0xfa601803f8182,0xfb004403e88d0,0xfb074c0a95911,0xfb005403ec0d4,0x2a0a35c0a96915,0xfb006803ea8d9,11106586],[0x100e00900b005008,0x14003016004010,0xfb271003e9804,0xfb272803f5805,0xfb202c0a98a0a,0xfb003c03ec80e,0x2a1643c03ea8cf,0xfaa34403ec9cf,0xfb004c03ec8d2,0x2a0e85003ec9d3,0xfa625803ef8d5,0xfb226003ec817,4151771],[83984393,0xfd600403eb800,0xfaa00c09f3982,0x2a6871003ea804,0xfb201803ea805,0x285421c03eb807,0xfaa12403ec808,0x2a6a72403eb949,0x289822803eb80a,0xfaa13403ec80c,0x2a6e73403ec94d,0xfd653803ea84e,0x295233c03ea80f,0x2a7274003ea810,0x2a3234403ea811,0x29d824803ea812,0x2a5224c03ea813],[0x2a00900300800b,0x2a7c4300a9d906,0xfba04003ed0ce,0xfbe35003ed8d2,0x29e245403ec095,0x100a0600402896,0xfd63640a9f918],[0x1004009007002001,12293,4102160],[0x401500e009,0x2a8480403e89c1,0xfb073c03e88cf,0xfa205403ec0d3,0xfb00680a81117]])) (
  TL [[0x100b00e001005009,0x2c007008015,0xfb634c03ee9c2,0xfbe35c03ef814,10635418],[0x100200500100b008,0x900700300a,0xfa430c03e9802,0xfa431803e90c4,0xfa633003e98ca,0xfa604803e99ce,0xfa636003e9894,0xfb436c03ed0da],[0x100b01b00a001009,0x100500f007008002,3,0x278272003ff1c3,0xfb62480a219cb,0x289225403ff893,0xfb436403e98d7,0x289646c03f189b],[0x100500100800900b,0x2c00f007003,0xfbe24c0a22a0b,0xfa625803f5814,0xfc626003ed097],[0x500f00b009,0x278671c0a269c4,0xfaa03c0a279c9,0xfaa04803ea810,10639507],[0x100400a009007001,50339845,4124688],[0x102d00d009008007,0x6005001,10651930],[0x100e00600700902f,32772,0x28a880403e89c1,0xfbe34c03e88cf,0xfbe06803e8815]])) (TN (TN (
  TL [[45061,0x27e234409f60cf,0xfe404c09fa092,10463444],[0x200900f00b005,0x27c233409df8c4,0x27d433c03e900f,0x27e234003ea850,0xfa404c03e9052,0xfaa15009fc093,10471572],[0x100f00b00701500e,0x8002006009,0x27f880403e89c1,0xfa203c09e9904,0xfa234009f590f,0x27de44c03e8813,0x27c846003ec0d4,0x27e646803ec019],[0x100800b007014010,0xe002006,0x279e41009e4884,0xfb003c09e10cc,0xfa234409f490f,0x27da44c03ec013,0x27ca36003ec0d5,0x27ee46403ec0d9,0xfb236c03f58da],[0x100f005001011009,33583115,0xfe033c09e9108,0x27fa45403ec0d3,4161562],[0x100900500101600b,8,0x27b042009e1905,0x27fe82803ea9ca,0xfaa04809f3910,0x27e244c03ea8d3,0xfaa35409fa914,0xfa405809fc915,4106392],[0x100500a009007001,45060,0xfa604003e900f,4100178],[0x100501e007009001,2,4102164]]) (
  TL [[0x100901700300b008,69657,0x2ae442c0ab6905,0xfb223c03e888e,0x2af644003ec810,0x2a7046c03ea8db],[0x100700600400e005,2,0xfb002003ec007,0x28f022403ec009,0x2ac023c03e980f,0x2ac824003e9810,0x101a0440abe990,0x28be34c03ec853,0x2a6e35003ec854],[67166213,0x2b0411c09dd046,0x2b0a5300ac204c,0x2a6e1380a9304d],[0x101600e00800b009,0x1800f007017,0xfaa7280ac3a01,0xfa224c0ac4a0a,0xfa405803ea894,4106392],[0x2100800901800b,0xfaa30c03ea802,0x289e4100ac4903,0xfaa72403ea806,0xfa62480ac5a09,0xfaa25403ea814,0xfaa06c0a26919],[0xa00e01900f,0xfaa50803ea940,0x2b1a7080ac5982,0xfaa50c0ac7a02,0xfaa01c03ea806,0x2b2661c0ac8887,0x2a6a22003ec808,0xfaa02803eb809,0x2b2a22c03ea80b,0xfaa03803ec80c,0xfb20480a9988e,11319444],[0xe00700a,0x28ba50809ff940,0x2a8a5180a98846,0x2b321340ab2848],[0x100e00801800b009,22,0x2b3880403ea9c1,0xfaa71003e8884,0xfaa2140acb204,0x2b3a81c03ea9c7,0xfaa72803e880a,0xfae2300ac8a0a,0x2b3e83803ea80e,0xfaa05803ea894,4106392]])) (
  TL [[0x100701900300800e,0x600900b,0xfae0380a3e905,0xfae04003eb88f,0x29244500a45910,10645787],[67153925,0x28ce3140a098c2,0x29202400a4308f,0x28be34c0a41051,10643668],[0xe00400b005,0x282a30809d10c0,0x29281300a348c4,0x289a1380a4204d],[0x700500a,0xfa431403e88c1,0xfa231803e99c5,0xfb631c03e91c6,0xfa435003eb08d,0xfa405403e99d4,0xfa436803e98d7],[167946,0xfa400803e9001,0xfa471c03e8887,0xfa234403eb088,0xfa675003e91d1,0xfa635c03e9015,4100314],[0x100601d005001029,0x1400400a,0xfa400403ed000,0xfa601003e9003,0xfa411803e9005,0xfb001c0a4a9c6,0xfb402803ec009,0x292e33803e900e,0xfa604003e900f,0xfa414803e9011,0x293234c03e9013,0xfb455003ec854],[0x5008002011,0xfa601403e9801,0xfa633c03e880b,0xfa634c03ec0d1,0xfa436c04008d8],[0x100101100b008003,83894278,0x100204403ec04e,10805460]]))) (TN (TN (TN (
  TL [[0x1002009007005001,26,0xfa414809d79c9],[0x4009007005001,0xfa414809d89c9,4102482],[0x100500600100b007,0x100900e00800200a,15,10266888],[0x100600100500700b,0x100901a00e00300a,15],[0xf009005,0xfaa14003e900f,0xfa414803ef950,0x276624c03ef952],[0x100800b00500101d,0x701c00a,0xfa401003e9003,0xfa401803e9805,0xfa432803ed0c7,0xfa473803e90cc,0xfa406003e90d5,4100314],[0x100801e00101a00b,10,0xfa633003e88c6,0x276e45009da910,0xfa436c03ef8d5,10340635],[0x100a00b00101b009,0xf007002,0xfa435c09d9915,0xfaa26c03e90d9]]) (
  TL [[0x100d00700502f00e,0x402300900f,0x2a9080403e89c1,0xfa204803e88d0,0xfa235c03ec0d4],[0x1c02900a008,0xfa400c03e9001,0xfa402403e91c7,0xfb02280aa4a09,0xfa425003e9011,0xfa436803e9018],[0x902100502f015,0x2a9880403e8801,0xfa234003e9082,0xfa204c03ec1d0,0xfa236003ec0d4,0xfb00640a90118],[0x18005009,0xfa200803e89c1,0xfaa20c0aa7202,0x2aa681c03e8807,0xfa203c03e8808,0xfa204c0aaaa0f,0xfb035c03ec1d4,4098202],[0x102300800900b005,67194894,0xfbe20803ec001,0xfb003803e888b,0xfb034c03ec0cf,0x2a2245003ec014,0xfb026003e9097],[0x100600100b008003,20523,0x29fa23403ec00b,0xfb01380a7f90d,0x10180440aac090],[0xe00a008005009,0x2aa080403e9001,0xfa222403e9082,0x2a9e82403e91c9,0xfa223803ec08a,0x292e43803e900e,0xfa403c0aaca0e,0xfa404803ec010,0xfb035003e9094,0xfa40600a89914,0x2a2846803e901a],[0x100a00800900b015,33566767,0xfbe20803e8801,0x2abc42c0aad905,0xfa204003e88cf,0xfb034c0aaf910,0x2ac245003e8814,0x2ac646c03e88db]])) (
  TL [[0x100900b001005004,7,0xfa413c0a3290e,0x28d244c0a33893],[0x100500600100b007,0x402400300a028,10705409],[0x103100a00b001005,28689,0xfa230803e90c1,0xfa40100a36a02,0xfa671403e88c5,0xfa435003e98cb,0xfa635c03e9015,4100314],[0x101000800b001005,67256327,0x28de80803e9802,0xfa601403e9804,0xfa632c03e9808,0xfaa35403e90d3,0xfbe36003e98d6,0xfaa36c03e9099],[0x100e00b001005009,0x7004015,0xfa404c03ef9c5,0xfbe35c03ea8d4,0xfaa26c03e909a],[0x100300a00800b001,28677,0xfa400c03e9002,0xfa40100a39203,0xfa432003e90c5,0xfa473003e98cb,0xfa404803e91ce,0xfa406003e9094,4100314],[0x101100a00800100b,36,0xfa632003e88c2,0xfa60500a39910,0xfa436c0a3a914,10729755],[0x100b004002001009,0xe00700501b00a,0xfa472404001c5,0xfa424c03e9012,0xfa435c03e9095,0xfaa26c03e90d9]])) (TN (TN (
  TL [[0x101000800b001005,0x9002007,0x283680803e9802,0xfa631803e9805,0x273231c0a059c6,0xfa632c03e9808,0xfa604c03e90d3,0xfa635803ea8d5,0xfa42640a0e8d8,0xfaa36c0a0f8da],[0x100e00b001005009,7,0x284280803e91c2,0xfa404c03ef9c5,0x283a35c03ea8d4,0x284646803e901a],[0x100300800500100a,2,0xfa400c03e9002,0xfa401803e90c5,0xfa632c03e90c8,0xfa404803e91cc,0xfa425003e9093,0xfa436803e9018],[0x100500100200a009,45083,0xfe871403e91c3,0xfa47240a03206,0xfa404c03e9012,0xfa435c03e9095,0xfaa26c03e90d9],[0x1b00500a00f009,0x28108140a131c3,0xfa403c0a139c8,0x28462440a0f850,0xffc54803e9052,10569876],[0x100e00800b001009,0xf007005003016,0x285681003ea9c4,0xfaa04c03ea9ca,0xfa405803ea894,0x285246003ea818],[0x900a001005,10577998],[0xe00a007008005,0x285e34403ec051,0x286235003ec854]]) (
  TL [[0x100400b003009008,14,0x2b6a5240ad9849,0x2a2212c0a7884a,0x2a801340ab604c,11343950]])) (
  TL [[0x1009017019018016,8,0x29684240a59903,0x296a45803ea8d6,0x296e45c03ec8d7,0x297046003ea8d8],[0x800902b02a,0x297e41803ff0c6,0x298043003ff0cc,0x298244403ff0d1,0x298445403ff0d5,0x297245803f58d6,0x297445c03f90d7,0x298646003ff0d8],[0x701000800b005,0xfa631803e9804,0xfbc31c03f59c6,0xfa632809eea09,0xfa604c03e98cc,0xfa635803f5815,0xfa626403f58d8,4151515],[0x1b00a00f009,0x29907140a63202,0x299282403e91c9,0xfa424c03e9012,0xfa435c03e9095,0xfa436403ee1d7,4106395],[0x100700b008029010,50352142,0xfa620c03ef080,0xfb031c0a65903,0xfb03200a65107,0xfb032c0a14108,0xfb004803eb8d1,0xfb03540a12912,0xfae36c0a668d8],[65544,0xfa600803e9801,0xfa671c03e9983,0xfb00200a67a07,0xfa634403ec089,0xfa604c0a689d1,0xfac3540a69a13,0xfa635803ed1d5,0xfb036003e99d7,0x29aa36803e9099,4114651],[0x5008029014,0xfa660803e9801,0xfa601003e9883,0x29b44280a6b904,0x29a643803e980e,0x100674403e88d1,0x294644803e9812,0x294244c03e9813,0xfb035403e99d4,0x29b645c03e98d7,0x29be4680a6e8da,4114651],[0x10008005,0xfb070403e9801,0xfbe60c03f5802,0x29c281c03ec1c7,0xfae62003e8888,0xfa633c03ec089,0x29c683c03ec00f,0xfa274c03eb0d3,0xfb035803ee9d5,0xfb036003ec1d7,0xfb026803ec099,4106459]])))) (TN (TN (TN (TN (
  TL [[0x1006014001005008,0x900a007,0x274a80803e99c2,0x272271809c5a05,0x273232803ef008,0xfb434c03ef1cd,0xfb635803eb8d5,0xfc026403ef8d8,4110555],[0x1006015001005009,0x800a00f007,0x274e80803eb9c2,0xfac33403eb9c5,0xfae34c03f08cf,0xfbe35c03eb8d4,4133018],[0x1017016001009008,0x100700600b005004,40975,0x275281003eb9c4,0xfae25003eb813,0xfc626003eb896],[0xb00a007008005,0x275a35009d58ce],[0x100100e01901800b,0x8007006009005,0x275643c03ea8cf,0x275c44409d6910],[0x1003009005007001,106500,4100178],[0x1002009007005001,4,4102162],[0x1002009005007001,3,0xfa254803e9052]]) (
  TL [[0x100501100a009002,50487300,0x2a5633403eb04d,0xfb004003e880e,0xfa20440a968d0,0xfaa1500a820d3],[0x1008027026009011,2,0xfa435003ec0ce,0xfa406403ec018,11147546],[0x901600300b008,0x2a8a82403ea9c9,0xfa40480a8390f,0xfaa25403ea814,4106267],[0x500400a009002,0xfb450c03f8141,0xfb003003ed144,0xfb00340a9588c,0xfb01380a9788d,0xfb214c0a850d1,0xfb21500a2f8d3],[0xf01500e005009,0xfa204c03ec1c5,0xfb075003e88d4,0xfa226803ec0d7],[0xe00700a,0xfa400403e9000,0xfa60100aa3981,0xfa401803e9005,0x2a966180aa4886,0x2a3a22403e9809,0xfa403803e900a,0x2a1a3440aa68ce,0xfb455003ec854],[0xe00700a,0x28a650c09fd940,0x2a8251c0a8d847,0x2a1e32c0aa7848,11176014],[0x700a00800b,0xfa400803e9181,0xfb431c03e9006,0xfa404803e91ce,0xfa406003e9094,4100314]])) (
  TL [[0x102200d00400700a,20483,0xfa21340a210ca,0xfa20380a2a8cd,0x28ae34003ec010,0xfae15003e8811],[0x100800b007010029,16390,0x288832c03ef006,0xfb004403e88d0,0xfbe3500a2a911,0x28ae45403ec015,0xfb206803eb8d9,10668314],[0x1005001021026009,0x200700800f,0x28b646803ed018],[0x100500100b008018,0x21003009,0xfaa7240a22904,0xfa62480a2ea09,0xfaa25403ea814,4106267],[0x100b00400800a007,5,0xfb20300a240ca,0xfb20340a2a88c,0xfbe1380a2c88d,0x28be34c03ec853,4114516],[0x1031011009007001,67129355,0xfa436403e9013],[0x100903102b007001,67129355,0xfa425c03e9814],[0x100900800b001003,83910663,0x286e41009d88c1,0x28c223403e980b,0x28c824003ef84e,4194321]])) (TN (TN (
  TL [[0x100900800b001003,0x5006002007,0xfa602c09d78c1,0xfbe1380a0088d,0x280835003fa011],[0x1003005009007001,36,0xfa604003e900f,4100178],[0x100100b008006003,0x2700a005,0x280a23003ec00b,0xfae0380a0390c,0x28181440a05090,10514644],[0x1005002007009001,3,0xfa604003e980f,4102162],[0x100700b001009005,15,0x28224380a0790a,0x282624c03e904f,10529043],[0x100600100500b007,0xf00900e00800a,0x272e4200a0ba01],[0x100a00600100b007,0x100900500e003028,15,10539521],[0x200b00100a005,0xfa671403e90c5,0xfa632c03e9006,0xfa405403e90d4,0xfa436403e98d7,4100314]]) (
  TL [[0x102200b009018016,57352,0xfaa72403e9089,0xfae2300ac9a09,0x2a7243c03ec8cf,0xfaa05003e9012,0xfb206403ea895,0xfaa06c0a9b919],[0x100e00b003008009,172075,0x2b444300ad0906,0xfd623c03ee88e,0x2b4644403ec891,0xfe425003ed092,0x2b4845403ea895],[0x100300900b007001,33574916,4102159],[0x9004008003,0xfb612c0ad290a,0x2b4e23803ff14b,0x2b562440ad490e,11364625],[0x1007008004003001,11,0x297e5240a56849,0x2ace12c0a9d84a,0x2a7a1340ab484c,11339854],[0x2a004003008009,0x2b584300ad3906,0xfb634803ed8ce,0x100006003ff1d2,11368728],[0x100e00300b009008,33574916,0x295e33003ec00c,0xfb013803ec00d,0x296233c03ec00f,0xfb00400a609cf,0xfb01440a788d0,0xfb00480a888d1,0xfb21500400013],[0x9004008003,0x2b5c4280ad4905,0xffc52c03ed84b,0x2b624440ad8091]])) (
  TL [[0xa010008002005,0xfb002403e8888,0xfa603403e908d,0xfa60400a4e90d,0x100474403ec0d1,0xfa604c03e90d3,0xfba75403e88d5,0xfa426403ec0d8,0xfaa36c0a4f8da],[0x1003002008029005,20,0xfa600403ed800,0xfa600c03e9802,0xfa611403e9804,0xfb001c03ec006,0xfb812803ec009,0x294272c03e980b,0xfb013803e980d,0x10045380a4d0ce,0x294663c03e980f,0x100a54403ec051,0x294a24803e9812,0x294e34c0a50053,0x295235003ec854,4118868],[8197,0xfa202003e8807,0xfa203403e8889,0xfa43400a4f10d,0xfa204403ec1d0,0xfa235003e8813,0xfb035c03ec1d4,0x294c46803e881a],[0x100e00800b009005,10,0xfaa71003e8884,0xfa202803ea885,0xfb223003ea9ca,0xfaa03c03e888f,0x295683c0a4b90f,0xfaa04403ec810,0xfaa25003e8893,0x295245003ec8d4,0xfaa06003e9016,10834200],[0x100e00800b009003,4,0xfb601803e9886,0xfa22300a56906,0x295c43003ed80c,0xfb634003ed0cf,0xfb604403e9091,0xfb634c0a57911,0xfb605403ec095,0xfba35c0a58915,0xfb606003e9098,10850584],[0x900a002001005,10852430],[0x400a002005,0x296a34c03ec853,0xfb215003f5953,0xfd65500a5b8d4,10865108],[0xa002005,0x297a5380a5d84e]]))) (TN (TN (TN (
  TL [[0x100800b001018009,0x100501600301700e,61447,0xfaa26003e9016],[0x100700900100b005,8,0x277a33c09de107,0x278214c09df8d1,10361044],[0x1005009007002001,0xb004003,0x278e72409e29c7,10373200],[0x700a009002001,0x279a50c09e5941,0x279e12809dd8c8,0x27a612c09e894a,0x27ae13809ea8cd],[0x100101100f00700b,6,0x278c42009e2904,10406163],[0x100101300900700b,0xd006005,0x27b645409e4108],[0x800b005,0x27ac41c09ee8c1,0xfbe13803e980c,0x27c033c03f594e,0x27c624809f08d1,0xfe054c09f3053,10434772],[0x100e01100a007002,0x4003012005,0xfb003409df0ca,0xfa203809f48cd,0xfb004009f58ce,0xfa204409f68d0,0x27be34c09f78d1,4114516]]) (
  TL [[0x100e00800b005009,3,0x2aa480403ea9c1,0xfaa21803ea9c4,0xfaa72803e880a,0xfae2300ab2a0a,0xfa223c03ea80e,0x2a1643c03ea80f,0xfa224c03ea8d0,0xfbe35003ea894,0xfa40580a8c914,4106392],[0x100800b00400e009,12330,0x2ace41803ee9c1,0xfb63380ab510c,0xfbe34c03ee8cf,0x2a2245403ec095,0xfa42600400097,11229464],[0x1003009007002001,67129355],[0x1008003007002001,45065,0x2ab612c0a9084a,11233358],[0xe007004001005,0x28e811c09db046,0x2ade5300aae84c,0x2ae21380a9184d],[0x100300b00a008002,0x401e001005,0x276e20803e9801,0xfa603403e9845,0x2abe33803e880e,0x294234003e9810,0x2ac234403e8811,0xfb21500ab99d1],[0x300b00a008002,0x28ea1100aba841,0x2aee12c0a5084a,0x2af61380abc94b],[0x100803501e009011,2,0x2ae04280ab7906,0x2ae84540ab990f,0x2afa46003e9818,0x2afc46403e88d9,11270426]])) (
  TL [[0x100800b005001009,0x100400301701600e,61447,0xfaa72803ea9c4,0xfaa25003ea813,0xfa405803ea895,4106392],[0x100a00b009007001,0x4002005003],[0x100300800a007001,45065,0x28f21280a080c5,0x28fa1380a3d84b],[0x101000b008029003,0xe006007,0xfae3440a3c905,0x284a45003ec014,0x28fe45c03ec0d5,0x290236c03eb8da,10754331],[0x100b00300800a007,0xe004005,0xfb003409cd880,0x290a33803eb00e,0x284a34003ec010,0x290e34403eb011,4110420],[0x100b00300800a007,14,0x284a12809ce880,0x29161380a4484b],[0x100b00700f02f00e,50356233,0x28f641403eb9c1,0xfb032803eb8c8,0xfa224003eb8cf,0xfb034c0a42910,0x290e45003eb094,0x291e46c0a46917],[0xe00400b005,0x282230809d00c0,0x291c1300a328c4,0x29221380a4004d]])) (TN (
  TL [[0xe00a005,0x28662500a178d0],[0x100901600701900e,0x800600f018005,0xfaa34c0a16902,0xfb23500a17913,0x28664540a18914],[0x100500a009007001,45058,0xfa604003e880f,4100178],[0x100b00e008006003,0xa02a001,0x28704240a1a904,0x287223403ed84b,0x287c2400a1d90d,10617104],[0x100b008005001003,28681,0x28861440a20890,0x288e3500a228d3],[0x1005004009007001,3,0xfa603c0a1ba00,0xfa604803e9810],[0x101100b00a001005,0x9007008002,0xfa430803e88c1,0xfa231803e90c4,0xfb631c03ee9c6,0xfa633003e98ca,0xfb635403e9814,0xffe36803e98d7,4106459],[0x100300100b005008,36871,0xfa631803e9804,0xfa633003e98ca,0xfbe35403e9813,0xfbe36003e98d6,0xfd636c03e9899]]) (
  TL [[0x1007006005001018,8202,0xfa210403eb800,0xfaa00c0a731c1,0xfaa01403ef804,0x29ce71803e8806,0xfa202003e8807,0xfae52403e8849,0xfa203003e880a,0x29d26300a4b8cc,0xfb004003e880f,0xfb004803e8811,0x29d624c03e8813,0xfba55003ea854],[0x500802b009,0xfa621803f5982,0x29da41803f5806,0x100e22003ed007,0x29e043003f580c,0x100673803ed0ce,0x100a34803ee8d0,0xfd635003f59d3,0xfd605403ec095,0x100a2580a78915,0x29e64600402818,0xfd606803f58d9],[0x100600100b008003,8234,0x29f04240a7a904,0x29f223403ed84b,0xfbe1380a7d90d,0x29fc240040194e,0xfe40440a80110],[0x8005003,0xfb013803e980b,0x2a0223c03f594e,0x2a0c1440a81890,0x2a0e34c03ec151,11028692],[0x101501000800e005,4,0xfb002403e8887,0x2a1643403ec00d,0xfa433c0a7ea0d,0xfb004c03e88d1,0xfb005803ec014,0xfb026803e9099,4106459],[0x3008009005,0xfd600403ef800,0x2a1c70803ec042,0x283a10c0a88202,0xfbe01403ef804,0xfb001c03ec006,0xfb002403ec008,0xfb002c03ef80a,0x2a2272c0a7898b,0xfb00300a7fa0b,0xfd653803ec04e,0x293433c03ec00f,0xfb004803ec010,0x2a2a14c0a89892,0xfb054c0a8b893,0x2a3235003ef814],[0x101000a00b002008,0x1400301c005,0xfa600c03e9801,0xfa672403e9805,0xfb002c0a8da09,0x293a43803e980e,0xfa603c03e90cf,0xfb474403ec0d1,0xfa634c03e9812,0xfb03540a80a14,0x101476003e98d8,0xfb236c0a8b0da,4205019],[0x1400200501d029,0xfa600403f0000,0xfa400c09f1982,0xfa401403e9004,0xfb001c03ec006,0xfa41200a12087,0x27682240a8e9c8,0xfa41300a2504a,0xfa413403e994c,0xfb01380a6d98d,0xfa403c040294e,0xfa40400a8f9cf,0xfa40440a528d0,0xfa404c0a898d1,0xfa40500a760d3,11059412]]))))
noncomputable def s24_h8 (i : Nat) : List Nat := s24_hT8.get [] i
noncomputable def s24_chk8 (j : Nat) : Bool := stOKF false s24_T s24_t 7 279 s24_st7 (s24_st8 j) (s24_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C8_0 : sp s24_chk8 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C8_1 : sp s24_chk8 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C8_2 : sp s24_chk8 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C8_3 : sp s24_chk8 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C8_4 : sp s24_chk8 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C8_5 : sp s24_chk8 17 160 := span_ok (by decide +kernel)
private theorem s24_C8 : sp s24_chk8 177 0 := (range_split s24_C8_0 (range_split s24_C8_1 (range_split s24_C8_2 (range_split s24_C8_3 (range_split s24_C8_4 s24_C8_5)))))
theorem s24_I8 : LevelNF false s24_T 8 177 s24_st8 := levelStepF s24_B s24_W s24_I7 s24_C8
noncomputable def s24_stT9 : BTree (Nat × Nat) := TN (TN (
  TL [(0x600300200100d,81938),(0x600300e002001,81938),(0x60030020010b4,81938),(0x60c7003002001,81938),(0x6003002001088,81938),(0x600a003002001,81938),(0x6003002001089,81938),(0x12006003002001,82120)]) (
  TL [(0x19006003002001,81938),(0x12006003002001,532500)])) (
  TL [(0x600300200107e,81938),(0x12006003002001,82207),(0x6003015002001,81938),(0xfd006003002001,81938),(0x6003017002001,81938),(0x12006003002001,82086),(0x6003022002001,81938),(0x12006003002001,82194)])
noncomputable def s24_st9 (i : Nat) : List Nat := getW swAt (s24_stT9.get (0,0) i)
noncomputable def s24_hT9 : BTree (List Nat) := TN (TN (
  TL [[0x1007008006001005,40969,0x271430c09c48c2,0x271a71009c58c4,0x271c71409c60c5,0x272232009c78c7,0x272c72809c98c9,0x272033009c90cb,0x272833809ca9cd,0x273214009cb84f,0x273814809cd851,0x273a15009cd053],[0xb00a005,0x274033809cf8cd,10291284],[0xf009007001005,0x274630c09c48c1,0x274e31409d28c4,0x275232009c78c6,0x275a13009d58ca,0x276234409d784d,0x276a54809d9852,0x277215009db853],[45061,0x277c21c09dd8c4,0x278252009e0107,0x278a33409e194a,0x279234009e40cf,0x279c14809e58d1,0x27a254c09e8053,10393684],[0x100a007002005001,61449,0x274630809c50c1,0x27ae51009ea8c4,0x27b631409ec9c4,0x272231809ef1c5,0x27be32409d48c7,0x27c612c09f09ca,0x27ce13c09f284d,0x27d614409f4850,0x27de14c09f6852,0x27e615009f88d3],[0xe00a005,0x27ee34009fa902,0x27f615009fc8d1],[0x100900700b001005,8202,0x274a30809c58c1,0x27fa31409ea8c3,0x27263180a001c5,0x27be32009dd9c7,0x28063280a009c9,0x280e1400a0284f,0x28161480a04851,0x281e1500a06853,10520788],[50364421,0x278851c0a008c3,0x282a5280a0a089,0x28342400a0c04f,0x283a5440a0e051,0x28443500a0f853]]) (
  TL [[33595397,0x274250009ce840,0x27a650409dc841,0x27f850809f9842,0x27fa20c0a67843,0x29a870c0a68943,0x281e1100a6b203,0x283e5100a08884,0x28945140a1c845,0x27f651809fa046,0x27a851c09dd047,0x27fc2200a68048,0x29a67200a69148,0x28741240a6aa08,0x28201280a24949,0x28405280a0908a,0x28d252c0a2f84b,0x28f22300a6b84c,0x291e1340a6c94c,0x293a5340a4888d,0x29945380a5c84e,0x28f423c0a6c04f,0x29741400a6d14f,0x29201440a64950,0x293c5440a49091,10934612],[0x100400b003009008,0x200a00e005,0x29be3140a6e885,0x29bc2280a70905,0x29c44280a700ca,0x28d652c0a3084b,0x29761340a4984c,0x29ca2380a7184e,0x29d24380a738ce,0x29281400a5e04f,0x29cc2440a72051,0x29d44440a740d1,10934354]])) (
  TL [[0x100a009007001005,61442,0x274e30809c60c1,0x284650c09ed8c3,0x284a51009fe8c4,0x275631c0a139c4,0x28527280a018c9,0x276013009f304b,0x285a13c0a1584d,0x28621440a17850,0x286a5480a19852,0x28721500a1b853],[0x100b00300800700a,14,0x287621009ca880,0x27c43180a1e904,0x287e1300a150c8,0x28864340a2088d,0x28904400a2284e,0x28983500a24853,10645780],[0xa002005,0x289e10409cb840,0x27ce10c09d1881,0x285a1140a02844,0x27482180a28046,0x285c12409f4047,0x28a21340a0304a,0x28aa5340a298cd,0x28a41380a2b9cd,0x28ac5380a2a0ce,0x28b21400a2c1ce,0x28ba1440a2d8d0,0x28b414c0a2f052,0x28be1500a2e0d3,10684756],[0xa005002,0x28c84200a31903,0x28ce4480a328d2,0x28d044c0a330d3,0x28d65500a34854],[33595397,0x28da10409cc840,0x278a60809d2881,0x280e11009f4843,0x28e01180a17845,0x28e251809ee086,0x27e421c09f8047,0x279e52009dc048,0x287e5240a1c049,0x28365280a0704a,0x28a63300a3984c,0x28ee1380a3a94c,0x28f65380a3c8ce,0x28b213c0a3f1ce,0x28fe7400a2d8cf,0x29063440a40851,0x290e2480a42852,0x291614c0a44952,0x291e1500a46953,0x29265500a488d4],[50364421,0x292c22409e9147,0x28fe3300a0f14a,0x29342400a4c04f,0x29365440a47051,0x29403500a4e853],[33595397,0x294210409cd840,0x294870409d3881,0x27622080a53201,0x281211009f5843,0x29501180a18845,0x295251809eb086,0x276812009f7047,0x286812409e6948,0x28181280a22949,0x29581300a0b94a,0x295a5300a2a0cc,0x28f23340a5784d,0x29667340a5894d,0x29021400a2e84f,0x296a1480a418d0,0x290c14c0a5b952,0x292e54c0a44093,0x29765500a5c854],[0x300b00a008002,0x297a21009da841,0x286a1140a5f904,0x29121300a61109,0x298a4340a6188d,0x298e5380a5b84e,0x29983500a64853,10907924]])
noncomputable def s24_h9 (i : Nat) : List Nat := s24_hT9.get [] i
noncomputable def s24_chk9 (j : Nat) : Bool := stOKF false s24_T s24_t 8 177 s24_st8 (s24_st9 j) (s24_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C9 : sp s24_chk9 18 0 := span_ok (by decide +kernel)
theorem s24_I9 : LevelNF false s24_T 9 18 s24_st9 := levelStepF s24_B s24_W s24_I8 s24_C9
noncomputable def s24_stT10 : BTree (Nat × Nat) := 
  TL [(0x12006003002001,20)]
noncomputable def s24_st10 (i : Nat) : List Nat := getW swAt (s24_stT10.get (0,0) i)
noncomputable def s24_hT10 : BTree (List Nat) := 
  TL [[0,0x271650009c4840,0x271e50409c6841,0x272850809c8842,0x272e50c09ca843,0x273851009cc844,0x272651409c9045,0x272051809c7046,0x273651c09cd047,0x273052009cb048,0x273e52409ce849,0x274652809d084a,0x275052c09d284b,0x274e53009d304c,0x274853409d104d,0x275653809d484e]]
noncomputable def s24_h10 (i : Nat) : List Nat := s24_hT10.get [] i
noncomputable def s24_chk10 (j : Nat) : Bool := stOKF false s24_T s24_t 9 18 s24_st9 (s24_st10 j) (s24_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C10 : sp s24_chk10 1 0 := span_ok (by decide +kernel)
theorem s24_I10 : LevelNF false s24_T 10 1 s24_st10 := levelStepF s24_B s24_W s24_I9 s24_C10
theorem s24_L : LowN false s24_R s24_T 11 := lowSearchF s24_B s24_I10 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 10 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (4283694609072127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r (neg graph) = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 11 := s24_L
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
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_0_le (r : Row) : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = true → bit r a = true := fun a ha h1 => by rw [in_0_false a ha] at h1; exact Bool.noConfusion h1
theorem in_63_true : ∀ a ∈ theInputs, bit ⟨63,by omega⟩ a = true := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_le_63 (r : Row) : ∀ a ∈ theInputs, bit r a = true → bit ⟨63,by omega⟩ a = true := fun a ha _ => in_63_true a ha
theorem g_bit0 : bit ⟨0,by omega⟩ graph = false := by unfold graph; rw [bit_W]; decide
theorem g_bit63 : bit ⟨63,by omega⟩ graph = true := by unfold graph; rw [bit_W]; decide
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable r).symm)
  have hsum : C.gates.countP isNot + C.gates.countP (fun g => !isNot g) = C.gates.length := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih => cases hg : isNot g <;> simp [List.countP_cons, hg] <;> omega
  by_cases hge2 : 2 ≤ C.gates.countP isNot
  · obtain ⟨k,hk,run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=10) stopL k (by omega) run
  · by_cases h0 : C.gates.countP isNot = 0
    · have hnm : ∀ g ∈ C.gates, isNot g = false := by
        intro g hg; cases hgn : isNot g; rfl; exfalso
        have := List.countP_pos_iff.mpr ⟨g, hg, hgn⟩; omega
      have hout := hmon_step ⟨0,by omega⟩ ⟨63,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨63,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit63] at h2; exact Bool.noConfusion h2
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, hgs, hgn, hpre, hpost⟩ := split_one_not C.gates h1
      have hlen_pre : pre.length ≤ 10 := by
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
        have hstep : ∀ a ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩], bit ⟨0,by omega⟩ a = true → bit ⟨63,by omega⟩ a = true := by
          intro a ha h0a; rcases List.mem_append.mp ha with ha | ha
          · exact hmon_step ⟨0,by omega⟩ ⟨63,by omega⟩ pre theInputs hleg_pre hpre (in_0_le ⟨63,by omega⟩) a ha h0a
          · rw [List.mem_singleton.mp ha]; simp [gv, neg_laws, bit_one]
        have hout := hmon_step ⟨0,by omega⟩ ⟨63,by omega⟩ post _ hleg_post hpost hstep
        have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩])).getD C.output zero) = true := by
          rw [←hex, goalEq, bit_neg, g_bit0]; rfl
        have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit63] at hb2; exact Bool.noConfusion hb2
      | cons i rest =>
        have hgv : gv (execute pre theInputs) ⟨.not, i :: rest⟩ = neg ((execute pre theInputs).getD i zero) := rfl
        have heq_a : (execute pre theInputs).getD i zero = graph := by
          apply bit_ext; intro r
          have h0r := hmon_step ⟨0,by omega⟩ r pre theInputs hleg_pre hpre (in_0_le r)
          have hr63 := hmon_step r ⟨63,by omega⟩ pre theInputs hleg_pre hpre (in_le_63 r)
          cases hgr : bit r graph
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · rfl
            · exfalso
              have ha63 := getD_mon hr63 har
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit r v = true → bit ⟨63,by omega⟩ v = true := by
                intro v hv hrv; rcases List.mem_append.mp hv with hv | hv
                · exact hr63 v hv hrv
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har] at hrv; exact Bool.noConfusion hrv
              have hout := hmon_step r ⟨63,by omega⟩ post _ hleg_post hpost hstep
              have hb1 : bit r ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, hgr]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit63] at hb2; exact Bool.noConfusion hb2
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
        exact excludes (u:=false) (L:=11) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_78726__k12_aux

theorem PEqualNP.Outside.V_meta_78726__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4283694609072127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4283694609072127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_78726__k12_aux.upper, PEqualNP.Outside.V_meta_78726__k12_aux.lower⟩
