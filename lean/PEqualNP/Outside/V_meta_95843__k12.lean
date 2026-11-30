import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95843__k12_aux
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

noncomputable def swT : BTree Nat := TN (TN (TN (TN (TN (
  TL [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff88ff88ff88ff88,dup64 0x44cc44cc44cc44cc,dup64 0xff00ff00ff00ff00,dup64 0xc8c8c8c8c8c8c8c8,dup64 0xee00ee00ee00ee]) (
  TL [dup64 0xffffffffeeeeeeee,dup64 0xa0a0a0a0a0a0a0a0,dup64 0xfffafffafffafffa,dup64 0xfffffffffafafafa,dup64 0xaa00aa00aa00aa00,dup64 0xffffffffffaaffaa,dup64 0xffffffffaaaaaaaa,dup64 0xfffffafafffffafa])) (
  TL [dup64 0xff00ffccff00ffcc,dup64 0xffffffff00000000,mk128 0xffffffffffffffff 0,dup64 0xaaaaaaaa,dup64 0xfafafafafafafafa,dup64 0xfac8fac8fac8fac8,dup64 0xcccccccceeeeeeee,dup64 0xcccc0000eeee])) (TN (
  TL [dup64 0xee00ee00ee00ee00,dup64 0xeeee0000eeee,dup64 0xe000e000e000e00,dup64 0xf0e0f0e0f0e0f0e,dup64 0xffee0000ffee,dup64 0xff220000ff22,dup64 0xffff0044ffff0044,dup64 0xc0c0e0e0c0c0e0e]) (
  TL [dup64 0xffffffffa0a0a0a0,mk128 0xffffffffffffffff 0xaaaaaaaaaaaaaaaa,dup64 0xfff0fff0fff0fff0,dup64 0xf0f0a0a0f0f0a0a0,dup64 0xfafafafa00000000,dup64 0xffffffaaffffffaa,dup64 0xfafafafac8c8c8c8,dup64 0xeecceecceecceecc]))) (TN (TN (
  TL [dup64 0xcc00cc00cc00cc,dup64 0xfff8fff8fff8fff8,dup64 0xfffff8f8fffff8f8,dup64 0xe0e00000e0e,dup64 0xe000e000e000e,dup64 0x2222222222222222,dup64 0xf8f8f8f8f8f8f8f8,dup64 0xffff0000ffff0000]) (
  TL [dup64 0xfcfcececfcfcecec,dup64 0xfff0ffa0fff0ffa0,dup64 0xfffffffff0f0a0a0,mk128 0xffffffffffffffff 0xffffaaaaffffaaaa,dup64 0xffffff00ffffcc00,dup64 0xfefefefefefefefe,dup64 0xfffffffff0f0f0f0,dup64 0xffffffffff00ff00])) (TN (
  TL [dup64 0x222200002222,dup64 0xff44ff44ff44ff44,dup64 0x444400004444,dup64 0xaaaa0000aaaa,dup64 0xffffaaaaffffaaaa,dup64 0xffffccccffffcccc,dup64 0xcc88cc88cc88cc88,dup64 0x3322332233223322]) (
  TL [mk128 0xffffffffffffffff 0xffaaffaaffaaffaa,dup64 0xfcfca8a8fcfca8a8,dup64 0xffffeeeeffffeeee,dup64 0xffffffffff00aa00,dup64 0xf0f0f0a0f0f0f0a0,dup64 0xf0f0f0f0f0f0a0a0,dup64 0xffa8ffa8ffa8ffa8,dup64 0xffffa8a8ffffa8a8])))) (TN (TN (TN (TN (
  TL [dup64 0xc0c0c0c0c0c0c0c0,dup64 0xfcfcfcfcfcfcfcfc,dup64 0xff0cff0cff0cff0c,dup64 0xc0ccc0ccc0ccc0cc,dup64 0x8888888888888888,dup64 0xeeeeeeeeeeeeeeee,dup64 0xaa00aa00aa00aa,dup64 0x4444444444444444]) (
  TL [dup64 0xff00aa00ff00aa00,dup64 0xffffffffffffaaaa,dup64 0xfffcfffcfffcfffc,dup64 0xfffffffffcfcfcfc,dup64 0xa8a8a8a8a8a8a8a8,dup64 0xaaaaaaaa88888888,dup64 0xf0f0f0f0c0c0c0c0,dup64 0xfffffffffff0fff0])) (
  TL [dup64 0xfa00fa00fa00fa,dup64 0xffff0000ffffaaaa,dup64 0xf0c0f0c0f0c0f0c,dup64 0xffffffffffccffcc,dup64 0xffffffffcccccccc,dup64 0xffffffffffff0000,dup64 0xfaaafaaafaaafaaa,dup64 0xfeaafeaafeaafeaa])) (TN (
  TL [dup64 0xccee0000ccee,dup64 0xfaf8faf8faf8faf8,dup64 0xffffaa88ffffaa88,dup64 0x888800008888,dup64 0xffccffccffccffcc,dup64 0xcccc0000cccc,dup64 0xffeeffeeffeeffee,dup64 0xff22ff22ff22ff22]) (
  TL [dup64 0xfefcfefcfefcfefc,dup64 0xffffffffeecceecc,dup64 0xfaf0faf0faf0faf0,dup64 0xffffaa00ffffaa00,mk128 0xffffffffffffffff 0xffffaa00ffffaa00,dup64 0xffffffffaa00aa00,dup64 0xffaaffaacc88cc88,dup64 0xffaaffaa00000000]))) (TN (TN (
  TL [dup64 0xffff8888ffff8888,dup64 0x7700770077007700,dup64 0x700070007000700,dup64 0xf0f0f8f8f0f0f8f8,dup64 0xffff0088ffff0088,dup64 0x6666666666666666,dup64 0xffff00ccffff00cc,dup64 0xe0e0e0e0e0e0e0e]) (
  TL [dup64 0xf000f000f000f000,dup64 0xecececececececec,dup64 0xfc00fc00fc00fc00,dup64 0xffffffffecececec,mk128 0xffffffffffffffff 0xff00ff00ff00ff00,dup64 0xffa0ffa0ffa0ffa0,mk128 0xffffffffffffffff 0xffa0ffa0ffa0ffa0,dup64 0xffffa0a0ffffa0a0])) (TN (
  TL [dup64 0xffaa0000ffaa,dup64 0xffaaffaaffaaffaa,dup64 0xcccceeeecccceeee,dup64 0xcc44cc44cc44cc44,dup64 0xaa88aa88aa88aa88,dup64 0x5544554455445544,dup64 0xaaaaeeeeaaaaeeee,dup64 0xaa22aa22aa22aa22]) (
  TL [dup64 0xffffffffa8a8a8a8,dup64 0xfe00fe00fe00fe00,dup64 0xfafafafaf8f8f8f8,dup64 0xffaaffaaff88ff88,dup64 0xffffaaaaffff8888,dup64 0xff00ff00ee00ee00,dup64 0xfcccfcccfcccfccc,dup64 0xff00ff00cc00cc00]))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s34_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s34_R : List Nat := [0, 1, 2, 3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s34_Y : ∀ i < 0, SliceN true s34_R s34_T (s34_zAt i) := by omega
noncomputable def s34_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s34_cutAt (i : Nat) : CutV := mkCutF true s34_zAt (s34_cAt i)
noncomputable def s34_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s34_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
noncomputable def s34_t : FTabs := ⟨0, s34_cutAt, [(3,8),(5,32),(14,16384),(9,512),(7,128),(11,2048),(13,8192)], 0, s34_kwAt, 6, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s34_st2 (_ : Nat) : List Nat := []
theorem s34_I2 : LevelNF true s34_T 2 0 s34_st2 := by intro j hj; omega
noncomputable def s34_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0),(0x6003001005,0),(0x6003007001,0),(0x3002001008,0),(0x600a009001,0),(0xb003002001,0),(0x600300c001,0)]
noncomputable def s34_st3 (i : Nat) : List Nat := getW swAt (s34_stT3.get (0,0) i)
noncomputable def s34_hT3 : BTree (List Nat) := 
  TL [[],[],[],[],[],[],[]]
noncomputable def s34_h3 (i : Nat) : List Nat := s34_hT3.get [] i
noncomputable def s34_chk3 (j : Nat) : Bool := stOKF true s34_T s34_t 2 0 s34_st2 (s34_st3 j) (s34_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C3 : sp s34_chk3 7 0 := span_ok (by decide +kernel)
theorem s34_I3 : LevelNF true s34_T 3 7 s34_st3 := levelStepF s34_B s34_W s34_I2 s34_C3
noncomputable def s34_stT4 : BTree (Nat × Nat) := 
  TL [(0x600300200100d,0),(0x600300e002001,0),(0x600300200100f,0),(0x6003002001010,0),(0x6003002009001,0),(0x600a003002001,0),(0x6003002001011,0)]
noncomputable def s34_st4 (i : Nat) : List Nat := getW swAt (s34_stT4.get (0,0) i)
noncomputable def s34_hT4 : BTree (List Nat) := 
  TL [[0,0x272700809c5202,0x272900c09c4a03],[0,0x2738c1c09cb907,0x2736c2009cc108],[],[],[0,10291719],[0,10291460],[0,0x276300809d4202]]
noncomputable def s34_h4 (i : Nat) : List Nat := s34_hT4.get [] i
noncomputable def s34_chk4 (j : Nat) : Bool := stOKF true s34_T s34_t 3 7 s34_st3 (s34_st4 j) (s34_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C4 : sp s34_chk4 7 0 := span_ok (by decide +kernel)
theorem s34_I4 : LevelNF true s34_T 4 7 s34_st4 := levelStepF s34_B s34_W s34_I3 s34_C4
noncomputable def s34_stT5 : BTree (Nat × Nat) := 
  TL [(0x6003002001,0)]
noncomputable def s34_st5 (i : Nat) : List Nat := getW swAt (s34_stT5.get (0,0) i)
noncomputable def s34_hT5 : BTree (List Nat) := 
  TL [[0,0x271e50009c4840,0x2736d0009cca40,0x272250409c5841,0x273ad0409cb241,0x272450809c6042,0x273cd0809caa42,0x274e50c09d0843,0x2762d0c09d7243,0x275051009d1044,0x2764d1009d6a44,0x275651409d2845,0x2760d1409d7a45]]
noncomputable def s34_h5 (i : Nat) : List Nat := s34_hT5.get [] i
noncomputable def s34_chk5 (j : Nat) : Bool := stOKF true s34_T s34_t 4 7 s34_st4 (s34_st5 j) (s34_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C5 : sp s34_chk5 1 0 := span_ok (by decide +kernel)
theorem s34_I5 : LevelNF true s34_T 5 1 s34_st5 := levelStepF s34_B s34_W s34_I4 s34_C5
theorem s34_L : LowN true s34_R s34_T 6 := lowSearchF s34_B s34_I5 (by omega) (by decide +kernel)

def s25_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s25_R : List Nat := [0, 1, 2]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 0, SliceN true s25_R s25_T (s25_zAt i) := by omega
noncomputable def s25_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
noncomputable def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt (_ : Nat) : List Nat := []
noncomputable def s25_t : FTabs := ⟨0, s25_cutAt, [(3,8),(5,32),(6,64)], 0, s25_kwAt, 0, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s25_st2 (_ : Nat) : List Nat := []
theorem s25_I2 : LevelNF true s25_T 2 0 s25_st2 := by intro j hj; omega
noncomputable def s25_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s25_st3 (i : Nat) : List Nat := getW swAt (s25_stT3.get (0,0) i)
noncomputable def s25_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s25_h3 (i : Nat) : List Nat := s25_hT3.get [] i
noncomputable def s25_chk3 (j : Nat) : Bool := stOKF true s25_T s25_t 2 0 s25_st2 (s25_st3 j) (s25_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C3 : sp s25_chk3 1 0 := span_ok (by decide +kernel)
theorem s25_I3 : LevelNF true s25_T 3 1 s25_st3 := levelStepF s25_B s25_W s25_I2 s25_C3
theorem s25_L : LowN true s25_R s25_T 4 := lowSearchF s25_B s25_I3 (by omega) (by decide +kernel)

def s24_T : Nat := dup64 0xeae8eae8eae8eae8
def s24_R : List Nat := [0, 1, 2, 3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s24_B s25_B s25_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 1, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
noncomputable def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
noncomputable def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s24_permAt (_ : Nat) : List Nat := []
noncomputable def s24_t : FTabs := ⟨1, s24_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s24_kwAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st3 (_ : Nat) : List Nat := []
theorem s24_I3 : LevelNF true s24_T 3 0 s24_st3 := by intro j hj; omega
noncomputable def s24_stT4 : BTree (Nat × Nat) := 
  TL [(0x6003002001,0)]
noncomputable def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stT4.get (0,0) i)
noncomputable def s24_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s24_h4 (i : Nat) : List Nat := s24_hT4.get [] i
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 0 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C4 : sp s24_chk4 1 0 := span_ok (by decide +kernel)
theorem s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchF s24_B s24_I4 (by omega) (by decide +kernel)

def s33_T : Nat := dup64 0xeeeaeae8eeeaeae8
def s33_R : List Nat := [0, 1, 2, 3, 4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (dup64 0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s33_B s34_B s34_L (by decide +kernel)
theorem s33_S1 : SliceN true s33_R s33_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s33_B s24_B s24_L (by decide +kernel)
theorem s33_S2 : SliceN true s33_R s33_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) s33_B s24_B s24_L (by decide +kernel)
theorem s33_S3 : SliceN true s33_R s33_T (dup64 0xff000000ff,4,[0, 1, 2]) := mkSlice (w:=0) s33_B s25_B s25_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | 1 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | 2 => (dup64 0xffff0000ffff,5,[0,1,2,3])
  | 3 => (dup64 0xff000000ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 4, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
  · exact s33_S1
  · exact s33_S2
  · exact s33_S3
noncomputable def s33_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (
  TL [(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(1,[]),(0,[(0,0,1),(1,4,3)]),(2,[]),(0,[(0,0,1),(1,4,2)])]) (
  TL [(0,[(2,0,3)]),(0,[(1,1,2)]),(0,[(2,1,3)]),(0,[(2,1,2),(1,4,3)])])) (
  TL [(0,[(0,0,1),(3,4,2)]),(3,[]),(0,[(1,0,1)]),(0,[(1,0,1),(2,4,2)]),(0,[(1,0,1),(0,4,2)]),(0,[(1,0,1),(2,4,3)]),(0,[(1,0,2)]),(0,[(1,0,2),(2,4,3)])])
noncomputable def s33_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s33_cT.get (0,[]) i
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s33_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | _ => []
noncomputable def s33_t : FTabs := ⟨20, s33_cutAt, [(3,8),(5,32),(6,64),(9,512),(17,131072),(26,67108864),(14,16384),(22,4194304),(11,2048),(19,524288),(25,33554432),(13,8192),(21,2097152)], 0, s33_kwAt, 2, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s33_st2 (_ : Nat) : List Nat := []
theorem s33_I2 : LevelNF true s33_T 2 0 s33_st2 := by intro j hj; omega
noncomputable def s33_stT3 : BTree (Nat × Nat) := 
  TL [(0x13012002001,0),(0x2001015014,0)]
noncomputable def s33_st3 (i : Nat) : List Nat := getW swAt (s33_stT3.get (0,0) i)
noncomputable def s33_hT3 : BTree (List Nat) := 
  TL [[],[]]
noncomputable def s33_h3 (i : Nat) : List Nat := s33_hT3.get [] i
noncomputable def s33_chk3 (j : Nat) : Bool := stOKF true s33_T s33_t 2 0 s33_st2 (s33_st3 j) (s33_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C3 : sp s33_chk3 2 0 := span_ok (by decide +kernel)
theorem s33_I3 : LevelNF true s33_T 3 2 s33_st3 := levelStepF s33_B s33_W s33_I2 s33_C3
noncomputable def s33_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0x18006017002016,0),(0x18006017001010,0),(0x19006003001010,0),(0x19006017002001,0),(0x1801700200101a,0),(0x1800601700e001,0),(0x1800601700e002,0),(0x13006017002001,0)]) (
  TL [(0x1f00600300e001,0),(0x18021002001020,0),(0x6002001020022,0),(0x18002001020023,0),(0x6002001020014,0),(0x3021002001022,0),(0x18006002001024,0),(0x6003002001025,0)])) (TN (
  TL [(0x1801700200101b,0),(0x19004003002001,0),(0x1900300200101a,0),(0x1900600300e001,0),(0x1800601c002001,0),(0x1d006003002001,0),(0x1800600300101e,0),(0x1800600300201e,0)]) (
  TL [(0x3002001008022,0),(0x6003002001026,0),(0x27006003002001,0),(0x1f006003001010,0),(0x18006002001028,0),(0x6003002001029,0),(0x1800602a002001,0),(0x2b006003002001,0)]))
noncomputable def s33_st4 (i : Nat) : List Nat := getW swAt (s33_stT4.get (0,0) i)
noncomputable def s33_hT4 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[0,10242567]]) (
  TL [[],[],[],[],[0,10246918],[],[],[]])) (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[],[],[],[],[]]))
noncomputable def s33_h4 (i : Nat) : List Nat := s33_hT4.get [] i
noncomputable def s33_chk4 (j : Nat) : Bool := stOKF true s33_T s33_t 3 2 s33_st3 (s33_st4 j) (s33_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C4 : sp s33_chk4 32 0 := span_ok (by decide +kernel)
theorem s33_I4 : LevelNF true s33_T 4 32 s33_st4 := levelStepF s33_B s33_W s33_I3 s33_C4
noncomputable def s33_stT5 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x600300200d016,24),(0x600300100d010,24),(0x601700200100d,24),(0x18006017002001,0),(0x600300200100d,25),(0x4006003002001,24),(0x19006003002001,0),(0x600300200102c,24)]) (
  TL [(0x6003002037001,24),(0x6003002001038,24),(0x6003002001039,58),(0x6003002001039,0),(0x600303b002001,24),(0x600300203c001,24),(0x300200102e034,6),(0x600300200103d,24)])) (
  TL [(0x18006002001020,0),(0x300e021002001,24),(0x2f006003002001,24),(0x300e002001022,6),(0x6003002001022,24),(0x6003002001022,0),(0x30006003002001,24),(0x6003002001031,24)])) (TN (TN (
  TL [(0x300200100d01a,24),(0x600300e00100d,24),(0x600300e00200d,24),(0x600300e001016,24),(0x600300e002010,24),(0x2d00600300e001,24),(0x600300e00102e,24),(0x600e002001020,24)]) (
  TL [(0x600300200103e,24),(0x600300200102e,54),(0x600300203f001,24),(0x6003002001040,24),(0x4100300200102e,24),(0x1f006003002001,0)])) (
  TL [(0x6003001010016,24),(0x6003002010016,24),(0x32006003002001,24),(0x6003002001033,24),(0x2d006003001010,24),(0x600300101002e,24),(0x6003002001034,53),(0x35006003002001,54)]))
noncomputable def s33_st5 (i : Nat) : List Nat := getW swAt (s33_stT5.get (0,0) i)
noncomputable def s33_hT5 : BTree (List Nat) := TN (TN (TN (
  TL [[1,10242566],[1,0x271c81c09c5a06,10250760],[1,0x271700409c4c00,0x272300c09c8203,0x272501009c7a04],[0,0x272a70009c9980,0x2716e0009c4ac0,0x2732e1c09cc187,0x2734e2009cb988],[28678,0x271e80809c6c01,0x273b00c09cda03],[],[6,0x271ae0009cf980],[0x6005001,0x274880c09d0a02]]) (
  TL [[8],[],[7],[16],[0xe005001,0x2788c2809e0b09],[],[40974],[0x7008001005,0x278e81009e2a02]])) (
  TL [[0,0x2764a0809d7882,0x2762a0c09d8083],[0xa00d00c,0x2766c3409d5b0c],[0x700c001,0x276ec3809dac0a],[57351,0x276643409d6b0c,10341133],[],[14],[7,10345230],[]])) (TN (TN (
  TL [[0xa009008,0x273a82009c8a07],[0,0x272680809d2c01,0x273e81009d0203],[0,0x272a80809d3c01],[1],[1],[5],[7,10310147],[1,0x275cc3009d590c,0x275ac3409d610d]]) (
  TL [[],[4106],[14],[5],[5],[20,0x277ee0009d4980]])) (
  TL [[0,10299904],[0,10304000],[],[5,10351107],[],[7,10355203],[40961],[24586]]))
noncomputable def s33_h5 (i : Nat) : List Nat := s33_hT5.get [] i
noncomputable def s33_chk5 (j : Nat) : Bool := stOKF true s33_T s33_t 4 32 s33_st4 (s33_st5 j) (s33_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C5_0 : sp s33_chk5 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C5_1 : sp s33_chk5 14 32 := span_ok (by decide +kernel)
private theorem s33_C5 : sp s33_chk5 46 0 := (range_split s33_C5_0 s33_C5_1)
theorem s33_I5 : LevelNF true s33_T 5 46 s33_st5 := levelStepF s33_B s33_W s33_I4 s33_C5
noncomputable def s33_stT6 : BTree (Nat × Nat) := 
  TL [(0x600300200100d,24),(0x600300e002001,24),(0x6003002001016,24),(0x6003002001010,24),(0x3a006003002001,24),(0x6003002001034,24),(0x2d006003002001,24),(0x600300200102e,24)]
noncomputable def s33_st6 (i : Nat) : List Nat := getW swAt (s33_stT6.get (0,0) i)
noncomputable def s33_hT6 : BTree (List Nat) := 
  TL [[0x1005001003002004,7,0x2716e0409c4b80,0x271e80809c6982,0x272670c09c9183,0x2730b0c09cb203,0x272261009ccb83,0x272a81009ca1c4,0x2734e1009cbac4,0x273a71409cd985,0x2716e1409c4ac5],[0x700500200300b,0x273a30009cd880,0x2742f0009cfa80,0x273ef1409d0bc1,0x274cb1c09d19c7,0x274ab2009d21c8,0x2752c2409d3a89,0x275a72809d588a,0x2764b2809d828a,0x275822c09da30a,0x275ea2c09d71cb,0x2766c2c09d8acb],[0x100500100b004002,7,0x273e60409c4b80,0x2770b0c09da9c3,0x276eb1009db1c4,0x273e61409c48c5,0x2776f1409dcb85],[0x100500100400b003,7,0x2716e0409d0980,0x2780b0c09de9c3,0x277eb1009df1c4,0x274271409c5885,0x2776b1409dca85,0x2788b2809e09ca,0x2786b2c09e11cb],[0x100a00f005,0x279061809e3282,0x275a61c09e4887,0x2796e1c09e0287,0x279aa3809e33cc,10386190],[0x500100a011007,0x27a270409cb8c1,0x27a8f0409dbac1,0x278a62009e2984,10398347],[0x700100a012005,0x2782e0009d1980,0x27ae20c09e4182,0x2770a0c09d6983,0x27b8a1809ecb83,10413004],[0x500100a013007,0x27ba70009cb8c0,0x27c0f0009dfac0,0x27c880c09f0983,0x274a61409ed984,0x27aaa2009e1b85,10410379]]
noncomputable def s33_h6 (i : Nat) : List Nat := s33_hT6.get [] i
noncomputable def s33_chk6 (j : Nat) : Bool := stOKF true s33_T s33_t 5 46 s33_st5 (s33_st6 j) (s33_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C6 : sp s33_chk6 8 0 := span_ok (by decide +kernel)
theorem s33_I6 : LevelNF true s33_T 6 8 s33_st6 := levelStepF s33_B s33_W s33_I5 s33_C6
noncomputable def s33_stT7 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s33_st7 (i : Nat) : List Nat := getW swAt (s33_stT7.get (0,0) i)
noncomputable def s33_hT7 : BTree (List Nat) := 
  TL [[0xa007005001,0x271650009c4840,0x271ed0009c6a40,0x272890809c8942,0x272690c09c9143,0x273091409ca945,0x272e91809cb146]]
noncomputable def s33_h7 (i : Nat) : List Nat := s33_hT7.get [] i
noncomputable def s33_chk7 (j : Nat) : Bool := stOKF true s33_T s33_t 6 8 s33_st6 (s33_st7 j) (s33_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C7 : sp s33_chk7 1 0 := span_ok (by decide +kernel)
theorem s33_I7 : LevelNF true s33_T 7 1 s33_st7 := levelStepF s33_B s33_W s33_I6 s33_C7
theorem s33_L : LowN true s33_R s33_T 8 := lowSearchF s33_B s33_I7 (by omega) (by decide +kernel)

def s32_T : Nat := dup64 0xfeeeeeeafcecece8
def s32_R : List Nat := [0, 1, 2, 3, 4, 5]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18),(5,1,33)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_S0 : SliceN true s32_R s32_T (dup64 0xffffffff,8,[1, 2, 0, 3, 4]) := mkSlice (w:=0) s32_B s33_B s33_L (by decide +kernel)
def s32_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,8,[1,2,0,3,4])
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 1, SliceN true s32_R s32_T (s32_zAt i) := by
  intro i hi; interval_cases i
  · exact s32_S0
noncomputable def s32_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s32_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s32_cT.get (0,[]) i
noncomputable def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
noncomputable def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s32_permAt (_ : Nat) : List Nat := []
noncomputable def s32_t : FTabs := ⟨1, s32_cutAt, [(3,8),(5,32),(10,1024),(18,262144),(33,0x200000000),(28,0x10000000),(6,64),(13,8192),(21,2097152),(38,0x4000000000),(41,0x20000000000),(42,0x40000000000),(49,0x2000000000000),(50,0x4000000000000)], 0, s32_kwAt, 0, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s32_st7 (_ : Nat) : List Nat := []
theorem s32_I7 : LevelNF true s32_T 7 0 s32_st7 := by intro j hj; omega
noncomputable def s32_stT8 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,66)]
noncomputable def s32_st8 (i : Nat) : List Nat := getW swAt (s32_stT8.get (0,0) i)
noncomputable def s32_hT8 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s32_h8 (i : Nat) : List Nat := s32_hT8.get [] i
noncomputable def s32_chk8 (j : Nat) : Bool := stOKF true s32_T s32_t 7 0 s32_st7 (s32_st8 j) (s32_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C8 : sp s32_chk8 1 0 := span_ok (by decide +kernel)
theorem s32_I8 : LevelNF true s32_T 8 1 s32_st8 := levelStepF s32_B s32_W s32_I7 s32_C8
theorem s32_L : LowN true s32_R s32_T 9 := lowSearchF s32_B s32_I8 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xfefefeeefefceeec 0xfefefeaafefceea8
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,2,18),(5,1,33),(6,2,66)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0xffff0000ffff,9,[1, 0, 3, 2, 5, 6]) := mkSlice (w:=0) s0_B s32_B s32_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff,9,[1,0,3,2,5,6])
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
noncomputable def s0_t : FTabs := ⟨1, s0_cutAt, [(3,8),(5,32),(9,512),(18,262144),(33,0x200000000),(66,mk128 4 0),(10,1024),(20,1048576),(44,0x100000000000),(14,16384),(25,33554432),(28,0x10000000),(42,0x40000000000),(69,mk128 32 0),(49,0x2000000000000),(50,0x4000000000000),(70,mk128 64 0),(73,mk128 512 0),(84,mk128 1048576 0),(97,mk128 0x200000000 0),(98,mk128 0x400000000 0)], 0, s0_kwAt, 0, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s0_st8 (_ : Nat) : List Nat := []
theorem s0_I8 : LevelNF true s0_T 8 0 s0_st8 := by intro j hj; omega
noncomputable def s0_stT9 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,274498)]
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 0 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : sp s0_chk9 1 0 := span_ok (by decide +kernel)
theorem s0_I9 : LevelNF true s0_T 9 1 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
theorem s0_L : LowN true s0_R s0_T 10 := lowSearchF s0_B s0_I9 (by omega) (by decide +kernel)

def s41_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s41_R : List Nat := [0, 1, 2, 3, 4]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
theorem s41_S0 : SliceN true s41_R s41_T (dup64 0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s41_B s34_B s34_L (by decide +kernel)
def s41_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | _ => (0,0,[])
theorem s41_Y : ∀ i < 1, SliceN true s41_R s41_T (s41_zAt i) := by
  intro i hi; interval_cases i
  · exact s41_S0
noncomputable def s41_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s41_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s41_cT.get (0,[]) i
noncomputable def s41_cutAt (i : Nat) : CutV := mkCutF true s41_zAt (s41_cAt i)
noncomputable def s41_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s41_permAt (_ : Nat) : List Nat := []
noncomputable def s41_t : FTabs := ⟨1, s41_cutAt, [(3,8),(6,64),(9,512),(17,131072),(26,67108864),(13,8192),(14,16384),(22,4194304),(21,2097152)], 0, s41_kwAt, 0, s41_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s41_W : FTabsP true s41_R s41_T s41_t :=
  ⟨cutsGoodF s41_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s41_T (s41_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s41_T (s41_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s41_st5 (_ : Nat) : List Nat := []
theorem s41_I5 : LevelNF true s41_T 5 0 s41_st5 := by intro j hj; omega
noncomputable def s41_stT6 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s41_st6 (i : Nat) : List Nat := getW swAt (s41_stT6.get (0,0) i)
noncomputable def s41_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s41_h6 (i : Nat) : List Nat := s41_hT6.get [] i
noncomputable def s41_chk6 (j : Nat) : Bool := stOKF true s41_T s41_t 5 0 s41_st5 (s41_st6 j) (s41_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s41_C6 : sp s41_chk6 1 0 := span_ok (by decide +kernel)
theorem s41_I6 : LevelNF true s41_T 6 1 s41_st6 := levelStepF s41_B s41_W s41_I5 s41_C6
theorem s41_L : LowN true s41_R s41_T 7 := lowSearchF s41_B s41_I6 (by omega) (by decide +kernel)

def s82_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s82_R : List Nat := [0, 1, 2, 3, 4]
def s82_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s82_B : baseOK s82_T s82_R s82_E = true := by decide +kernel
theorem s82_L : LowN false s82_R s82_T 7 := lower_down s41_L

def s2_T : Nat := dup64 0xfeeefaeafeeefaea
def s2_R : List Nat := [0, 1, 2, 3, 4]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 0, SliceN true s2_R s2_T (s2_zAt i) := by omega
noncomputable def s2_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
noncomputable def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s2_permAt (_ : Nat) : List Nat := []
noncomputable def s2_t : FTabs := ⟨0, s2_cutAt, [(6,64),(1,2),(12,4096),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s2_kwAt, 0, s2_permAt⟩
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
  TL [(0x18006003002001,0)]
noncomputable def s2_st4 (i : Nat) : List Nat := getW swAt (s2_stT4.get (0,0) i)
noncomputable def s2_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s2_h4 (i : Nat) : List Nat := s2_hT4.get [] i
noncomputable def s2_chk4 (j : Nat) : Bool := stOKF true s2_T s2_t 3 0 s2_st3 (s2_st4 j) (s2_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s2_C4 : sp s2_chk4 1 0 := span_ok (by decide +kernel)
theorem s2_I4 : LevelNF true s2_T 4 1 s2_st4 := levelStepF s2_B s2_W s2_I3 s2_C4
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchF s2_B s2_I4 (by omega) (by decide +kernel)

def s3_T : Nat := dup64 0xeac8eac8eac8eac8
def s3_R : List Nat := [0, 1, 2, 3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s3_Y : ∀ i < 0, SliceN true s3_R s3_T (s3_zAt i) := by omega
noncomputable def s3_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s3_cutAt (i : Nat) : CutV := mkCutF true s3_zAt (s3_cAt i)
noncomputable def s3_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s3_permAt (_ : Nat) : List Nat := []
noncomputable def s3_t : FTabs := ⟨0, s3_cutAt, [(3,8),(6,64),(9,512)], 0, s3_kwAt, 0, s3_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_W : FTabsP true s3_R s3_T s3_t :=
  ⟨cutsGoodF s3_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s3_T (s3_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s3_T (s3_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s3_st2 (_ : Nat) : List Nat := []
theorem s3_I2 : LevelNF true s3_T 2 0 s3_st2 := by intro j hj; omega
noncomputable def s3_stT3 : BTree (Nat × Nat) := 
  TL [(0x6003002001,0)]
noncomputable def s3_st3 (i : Nat) : List Nat := getW swAt (s3_stT3.get (0,0) i)
noncomputable def s3_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s3_h3 (i : Nat) : List Nat := s3_hT3.get [] i
noncomputable def s3_chk3 (j : Nat) : Bool := stOKF true s3_T s3_t 2 0 s3_st2 (s3_st3 j) (s3_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s3_C3 : sp s3_chk3 1 0 := span_ok (by decide +kernel)
theorem s3_I3 : LevelNF true s3_T 3 1 s3_st3 := levelStepF s3_B s3_W s3_I2 s3_C3
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchF s3_B s3_I3 (by omega) (by decide +kernel)

def s17_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s17_R : List Nat := [0, 1, 2, 3, 4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (dup64 0xf0f0f0f0f0f0f0f,4,[0, 3, 1, 4]) := mkSlice (w:=0) s17_B s3_B s3_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,4,[0,3,1,4])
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
noncomputable def s17_t : FTabs := ⟨1, s17_cutAt, [(5,32),(6,64),(9,512),(17,131072),(10,1024)], 0, s17_kwAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st3 (_ : Nat) : List Nat := []
theorem s17_I3 : LevelNF true s17_T 3 0 s17_st3 := by intro j hj; omega
noncomputable def s17_stT4 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s17_st4 (i : Nat) : List Nat := getW swAt (s17_stT4.get (0,0) i)
noncomputable def s17_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s17_h4 (i : Nat) : List Nat := s17_hT4.get [] i
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 0 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C4 : sp s17_chk4 1 0 := span_ok (by decide +kernel)
theorem s17_I4 : LevelNF true s17_T 4 1 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchF s17_B s17_I4 (by omega) (by decide +kernel)

def s15_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s15_R : List Nat := [0, 1, 2, 3, 4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_S0 : SliceN true s15_R s15_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s15_B s3_B s3_L (by decide +kernel)
def s15_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2,4])
  | _ => (0,0,[])
theorem s15_Y : ∀ i < 1, SliceN true s15_R s15_T (s15_zAt i) := by
  intro i hi; interval_cases i
  · exact s15_S0
noncomputable def s15_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s15_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s15_cT.get (0,[]) i
noncomputable def s15_cutAt (i : Nat) : CutV := mkCutF true s15_zAt (s15_cAt i)
noncomputable def s15_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s15_permAt (_ : Nat) : List Nat := []
noncomputable def s15_t : FTabs := ⟨1, s15_cutAt, [(3,8),(6,64),(9,512),(17,131072)], 0, s15_kwAt, 0, s15_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_W : FTabsP true s15_R s15_T s15_t :=
  ⟨cutsGoodF s15_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s15_T (s15_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s15_T (s15_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s15_st3 (_ : Nat) : List Nat := []
theorem s15_I3 : LevelNF true s15_T 3 0 s15_st3 := by intro j hj; omega
noncomputable def s15_stT4 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s15_st4 (i : Nat) : List Nat := getW swAt (s15_stT4.get (0,0) i)
noncomputable def s15_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s15_h4 (i : Nat) : List Nat := s15_hT4.get [] i
noncomputable def s15_chk4 (j : Nat) : Bool := stOKF true s15_T s15_t 3 0 s15_st3 (s15_st4 j) (s15_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C4 : sp s15_chk4 1 0 := span_ok (by decide +kernel)
theorem s15_I4 : LevelNF true s15_T 4 1 s15_st4 := levelStepF s15_B s15_W s15_I3 s15_C4
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchF s15_B s15_I4 (by omega) (by decide +kernel)

def s19_T : Nat := dup64 0xeee0eae0eee0eae0
def s19_R : List Nat := [0, 1, 2, 3, 4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 0, SliceN true s19_R s19_T (s19_zAt i) := by omega
noncomputable def s19_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
noncomputable def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_permAt (_ : Nat) : List Nat := []
noncomputable def s19_t : FTabs := ⟨0, s19_cutAt, [(5,32),(6,64),(9,512),(21,2097152),(22,4194304),(25,33554432)], 0, s19_kwAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st3 (_ : Nat) : List Nat := []
theorem s19_I3 : LevelNF true s19_T 3 0 s19_st3 := by intro j hj; omega
noncomputable def s19_stT4 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s19_st4 (i : Nat) : List Nat := getW swAt (s19_stT4.get (0,0) i)
noncomputable def s19_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s19_h4 (i : Nat) : List Nat := s19_hT4.get [] i
noncomputable def s19_chk4 (j : Nat) : Bool := stOKF true s19_T s19_t 3 0 s19_st3 (s19_st4 j) (s19_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C4 : sp s19_chk4 1 0 := span_ok (by decide +kernel)
theorem s19_I4 : LevelNF true s19_T 4 1 s19_st4 := levelStepF s19_B s19_W s19_I3 s19_C4
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchF s19_B s19_I4 (by omega) (by decide +kernel)

def s11_T : Nat := dup64 0xeaaac888eaaac888
def s11_R : List Nat := [0, 1, 2, 3, 4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_S0 : SliceN true s11_R s11_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) s11_B s3_B s3_L (by decide +kernel)
def s11_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s11_Y : ∀ i < 1, SliceN true s11_R s11_T (s11_zAt i) := by
  intro i hi; interval_cases i
  · exact s11_S0
noncomputable def s11_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s11_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s11_cT.get (0,[]) i
noncomputable def s11_cutAt (i : Nat) : CutV := mkCutF true s11_zAt (s11_cAt i)
noncomputable def s11_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s11_permAt (_ : Nat) : List Nat := []
noncomputable def s11_t : FTabs := ⟨1, s11_cutAt, [(3,8),(14,16384),(17,131072),(7,128),(11,2048)], 0, s11_kwAt, 0, s11_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_W : FTabsP true s11_R s11_T s11_t :=
  ⟨cutsGoodF s11_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s11_T (s11_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s11_T (s11_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s11_st3 (_ : Nat) : List Nat := []
theorem s11_I3 : LevelNF true s11_T 3 0 s11_st3 := by intro j hj; omega
noncomputable def s11_stT4 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s11_st4 (i : Nat) : List Nat := getW swAt (s11_stT4.get (0,0) i)
noncomputable def s11_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s11_h4 (i : Nat) : List Nat := s11_hT4.get [] i
noncomputable def s11_chk4 (j : Nat) : Bool := stOKF true s11_T s11_t 3 0 s11_st3 (s11_st4 j) (s11_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s11_C4 : sp s11_chk4 1 0 := span_ok (by decide +kernel)
theorem s11_I4 : LevelNF true s11_T 4 1 s11_st4 := levelStepF s11_B s11_W s11_I3 s11_C4
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchF s11_B s11_I4 (by omega) (by decide +kernel)

def s1_T : Nat := dup64 0xeeeaeaeaeee0eae0
def s1_R : List Nat := [0, 1, 2, 3, 4, 5]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26),(5,1,33)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (dup64 0xcccccccccccccccc,5,[2, 0, 3, 4, 5]) := mkSlice (w:=2) s1_B s2_B s2_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s1_B s17_B s17_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (dup64 0xffff0000ffff,5,[0, 2, 1, 3, 5]) := mkSlice (w:=0) s1_B s15_B s15_L (by decide +kernel)
theorem s1_S3 : SliceN true s1_R s1_T (dup64 0xffffffff,5,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s1_B s19_B s19_L (by decide +kernel)
theorem s1_S4 : SliceN true s1_R s1_T (dup64 0xf0f0f0f0f0f0f0f,5,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s1_B s11_B s11_L (by decide +kernel)
theorem s1_S5 : SliceN true s1_R s1_T (dup64 0xff000000ff,4,[0, 2, 1, 5]) := mkSlice (w:=0) s1_B s3_B s3_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,5,[2,0,3,4,5])
  | 1 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | 2 => (dup64 0xffff0000ffff,5,[0,2,1,3,5])
  | 3 => (dup64 0xffffffff,5,[0,1,2,3,4])
  | 4 => (dup64 0xf0f0f0f0f0f0f0f,5,[0,3,1,4,5])
  | 5 => (dup64 0xff000000ff,4,[0,2,1,5])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 6, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
  · exact s1_S3
  · exact s1_S4
  · exact s1_S5
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s1_t : FTabs := ⟨6, s1_cutAt, [(5,32),(6,64),(9,512),(26,67108864),(33,0x200000000),(21,2097152),(22,4194304),(25,33554432),(11,2048),(14,16384),(38,0x4000000000),(58,0x400000000000000),(35,0x800000000),(49,0x2000000000000)], 0, s1_kwAt, 1, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s1_st4 (_ : Nat) : List Nat := []
theorem s1_I4 : LevelNF true s1_T 4 0 s1_st4 := by intro j hj; omega
noncomputable def s1_stT5 : BTree (Nat × Nat) := 
  TL [(0x18006003001010,66),(0x6003002001044,24)]
noncomputable def s1_st5 (i : Nat) : List Nat := getW swAt (s1_stT5.get (0,0) i)
noncomputable def s1_hT5 : BTree (List Nat) := 
  TL [[],[]]
noncomputable def s1_h5 (i : Nat) : List Nat := s1_hT5.get [] i
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 0 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5 : sp s1_chk5 2 0 := span_ok (by decide +kernel)
theorem s1_I5 : LevelNF true s1_T 5 2 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
noncomputable def s1_stT6 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,66)]
noncomputable def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stT6.get (0,0) i)
noncomputable def s1_hT6 : BTree (List Nat) := 
  TL [[0x1004005001003002,6,0x2714a1009c4b80]]
noncomputable def s1_h6 (i : Nat) : List Nat := s1_hT6.get [] i
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 2 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C6 : sp s1_chk6 1 0 := span_ok (by decide +kernel)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

def s44_T : Nat := dup64 0xeeeaeaeaeee0eae0
def s44_R : List Nat := [0, 1, 2, 3, 4, 5]
def s44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26),(5,1,33)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_L : LowN false s44_R s44_T 7 := lower_down s1_L

def s45_T : Nat := dup64 0xfeeefaeafeeefaea
def s45_R : List Nat := [0, 1, 2, 3, 4]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_L : LowN false s45_R s45_T 5 := lower_down s2_L

def s83_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s83_R : List Nat := [0, 1, 2, 3]
def s83_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s83_B : baseOK s83_T s83_R s83_E = true := by decide +kernel
theorem s83_L : LowN false s83_R s83_T 6 := lower_down s34_L

def s60_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s60_R : List Nat := [0, 1, 2, 3, 4]
def s60_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s60_B : baseOK s60_T s60_R s60_E = true := by decide +kernel
theorem s60_L : LowN false s60_R s60_T 5 := lower_down s17_L

def s46_T : Nat := dup64 0xeac8eac8eac8eac8
def s46_R : List Nat := [0, 1, 2, 3]
def s46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 4 := lower_down s3_L

def s27_T : Nat := dup64 0xeeeaece8eeeaece8
def s27_R : List Nat := [0, 1, 2, 3, 4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s27_B s24_B s24_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 1, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
noncomputable def s27_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s27_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s27_cT.get (0,[]) i
noncomputable def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
noncomputable def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s27_permAt (_ : Nat) : List Nat := []
noncomputable def s27_t : FTabs := ⟨1, s27_cutAt, [(3,8),(5,32),(10,1024),(17,131072),(6,64),(13,8192),(22,4194304),(25,33554432),(26,67108864)], 0, s27_kwAt, 0, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s27_st4 (_ : Nat) : List Nat := []
theorem s27_I4 : LevelNF true s27_T 4 0 s27_st4 := by intro j hj; omega
noncomputable def s27_stT5 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s27_st5 (i : Nat) : List Nat := getW swAt (s27_stT5.get (0,0) i)
noncomputable def s27_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s27_h5 (i : Nat) : List Nat := s27_hT5.get [] i
noncomputable def s27_chk5 (j : Nat) : Bool := stOKF true s27_T s27_t 4 0 s27_st4 (s27_st5 j) (s27_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C5 : sp s27_chk5 1 0 := span_ok (by decide +kernel)
theorem s27_I5 : LevelNF true s27_T 5 1 s27_st5 := levelStepF s27_B s27_W s27_I4 s27_C5
theorem s27_L : LowN true s27_R s27_T 6 := lowSearchF s27_B s27_I5 (by omega) (by decide +kernel)

def s70_T : Nat := dup64 0xeeeaece8eeeaece8
def s70_R : List Nat := [0, 1, 2, 3, 4]
def s70_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s70_B : baseOK s70_T s70_R s70_E = true := by decide +kernel
theorem s70_L : LowN false s70_R s70_T 6 := lower_down s27_L

def s37_T : Nat := dup64 0xfeeefac8feeefac8
def s37_R : List Nat := [0, 1, 2, 3, 4]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_S0 : SliceN true s37_R s37_T (dup64 0xf0f0f0f0f0f0f0f,5,[0, 1, 4, 3]) := mkSlice (w:=0) s37_B s24_B s24_L (by decide +kernel)
def s37_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,5,[0,1,4,3])
  | _ => (0,0,[])
theorem s37_Y : ∀ i < 1, SliceN true s37_R s37_T (s37_zAt i) := by
  intro i hi; interval_cases i
  · exact s37_S0
noncomputable def s37_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s37_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s37_cT.get (0,[]) i
noncomputable def s37_cutAt (i : Nat) : CutV := mkCutF true s37_zAt (s37_cAt i)
noncomputable def s37_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s37_permAt (_ : Nat) : List Nat := []
noncomputable def s37_t : FTabs := ⟨1, s37_cutAt, [(3,8),(6,64),(9,512),(17,131072),(12,4096),(18,262144),(21,2097152),(26,67108864),(28,0x10000000)], 0, s37_kwAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st4 (_ : Nat) : List Nat := []
theorem s37_I4 : LevelNF true s37_T 4 0 s37_st4 := by intro j hj; omega
noncomputable def s37_stT5 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s37_st5 (i : Nat) : List Nat := getW swAt (s37_stT5.get (0,0) i)
noncomputable def s37_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s37_h5 (i : Nat) : List Nat := s37_hT5.get [] i
noncomputable def s37_chk5 (j : Nat) : Bool := stOKF true s37_T s37_t 4 0 s37_st4 (s37_st5 j) (s37_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s37_C5 : sp s37_chk5 1 0 := span_ok (by decide +kernel)
theorem s37_I5 : LevelNF true s37_T 5 1 s37_st5 := levelStepF s37_B s37_W s37_I4 s37_C5
theorem s37_L : LowN true s37_R s37_T 6 := lowSearchF s37_B s37_I5 (by omega) (by decide +kernel)

def s22_T : Nat := dup64 0xeaeaeae8eaeaeae8
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s22_B s24_B s24_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 1, SliceN true s22_R s22_T (s22_zAt i) := by
  intro i hi; interval_cases i
  · exact s22_S0
noncomputable def s22_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s22_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s22_cT.get (0,[]) i
noncomputable def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
noncomputable def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s22_permAt (_ : Nat) : List Nat := []
noncomputable def s22_t : FTabs := ⟨1, s22_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(14,16384),(22,4194304)], 0, s22_kwAt, 0, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s22_st4 (_ : Nat) : List Nat := []
theorem s22_I4 : LevelNF true s22_T 4 0 s22_st4 := by intro j hj; omega
noncomputable def s22_stT5 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,0)]
noncomputable def s22_st5 (i : Nat) : List Nat := getW swAt (s22_stT5.get (0,0) i)
noncomputable def s22_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s22_h5 (i : Nat) : List Nat := s22_hT5.get [] i
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 0 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5 : sp s22_chk5 1 0 := span_ok (by decide +kernel)
theorem s22_I5 : LevelNF true s22_T 5 1 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
theorem s22_L : LowN true s22_R s22_T 6 := lowSearchF s22_B s22_I5 (by omega) (by decide +kernel)

def s36_T : Nat := dup64 0xfeeefaeafeeefac8
def s36_R : List Nat := [0, 1, 2, 3, 4, 5]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17),(5,1,33)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_S0 : SliceN true s36_R s36_T (dup64 0x3333333333333333,5,[0, 3, 2, 4, 5]) := mkSlice (w:=0) s36_B s15_B s15_L (by decide +kernel)
theorem s36_S1 : SliceN true s36_R s36_T (dup64 0x5555555500000000,4,[1, 2, 3, 4]) := mkSlice (w:=32) s36_B s3_B s3_L (by decide +kernel)
theorem s36_S2 : SliceN true s36_R s36_T (dup64 0x333300003333,4,[0, 3, 2, 5]) := mkSlice (w:=0) s36_B s3_B s3_L (by decide +kernel)
theorem s36_S3 : SliceN true s36_R s36_T (dup64 0xffffffff,6,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s36_B s37_B s37_L (by decide +kernel)
theorem s36_S4 : SliceN true s36_R s36_T (dup64 0xf0f0f0f0f0f0f0f,6,[0, 1, 4, 3, 5]) := mkSlice (w:=0) s36_B s22_B s22_L (by decide +kernel)
theorem s36_S5 : SliceN true s36_R s36_T (dup64 0xf000f000f000f,5,[0, 1, 4, 5]) := mkSlice (w:=0) s36_B s24_B s24_L (by decide +kernel)
theorem s36_S6 : SliceN true s36_R s36_T (dup64 0xf0f0f0f,5,[0, 1, 4, 3]) := mkSlice (w:=0) s36_B s24_B s24_L (by decide +kernel)
theorem s36_S7 : SliceN true s36_R s36_T (dup64 16711935,5,[1, 0, 4, 2]) := mkSlice (w:=0) s36_B s24_B s24_L (by decide +kernel)
theorem s36_S8 : SliceN true s36_R s36_T (dup64 983055,4,[0, 1, 4]) := mkSlice (w:=0) s36_B s25_B s25_L (by decide +kernel)
def s36_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,5,[0,3,2,4,5])
  | 1 => (dup64 0x5555555500000000,4,[1,2,3,4])
  | 2 => (dup64 0x333300003333,4,[0,3,2,5])
  | 3 => (dup64 0xffffffff,6,[0,1,2,3,4])
  | 4 => (dup64 0xf0f0f0f0f0f0f0f,6,[0,1,4,3,5])
  | 5 => (dup64 0xf000f000f000f,5,[0,1,4,5])
  | 6 => (dup64 0xf0f0f0f,5,[0,1,4,3])
  | 7 => (dup64 16711935,5,[1,0,4,2])
  | 8 => (dup64 983055,4,[0,1,4])
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 9, SliceN true s36_R s36_T (s36_zAt i) := by
  intro i hi; interval_cases i
  · exact s36_S0
  · exact s36_S1
  · exact s36_S2
  · exact s36_S3
  · exact s36_S4
  · exact s36_S5
  · exact s36_S6
  · exact s36_S7
  · exact s36_S8
noncomputable def s36_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(8,[])])
noncomputable def s36_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s36_cT.get (0,[]) i
noncomputable def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
noncomputable def s36_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s36_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s36_t : FTabs := ⟨9, s36_cutAt, [(3,8),(6,64),(17,131072),(9,512),(12,4096),(18,262144),(33,0x200000000),(28,0x10000000),(26,67108864),(21,2097152),(37,0x2000000000),(38,0x4000000000),(44,0x100000000000),(50,0x4000000000000),(35,0x800000000),(7,128),(11,2048),(49,0x2000000000000),(41,0x20000000000),(13,8192),(14,16384)], 0, s36_kwAt, 1, s36_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_W : FTabsP true s36_R s36_T s36_t :=
  ⟨cutsGoodF s36_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s36_T (s36_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s36_T (s36_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s36_st3 (_ : Nat) : List Nat := []
theorem s36_I3 : LevelNF true s36_T 3 0 s36_st3 := by intro j hj; omega
noncomputable def s36_stT4 : BTree (Nat × Nat) := 
  TL [(0x4201802d04500e,0),(0x42018046002001,0),(0x1802d003047001,0),(0x6003002001048,0)]
noncomputable def s36_st4 (i : Nat) : List Nat := getW swAt (s36_stT4.get (0,0) i)
noncomputable def s36_hT4 : BTree (List Nat) := 
  TL [[],[],[],[]]
noncomputable def s36_h4 (i : Nat) : List Nat := s36_hT4.get [] i
noncomputable def s36_chk4 (j : Nat) : Bool := stOKF true s36_T s36_t 3 0 s36_st3 (s36_st4 j) (s36_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s36_C4 : sp s36_chk4 4 0 := span_ok (by decide +kernel)
theorem s36_I4 : LevelNF true s36_T 4 4 s36_st4 := levelStepF s36_B s36_W s36_I3 s36_C4
noncomputable def s36_stT5 : BTree (Nat × Nat) := TN (
  TL [(0x1800604500e002,66),(0x1802d00300e001,66),(0x6003002001022,66),(0x1802d045002001,66),(0x18045002001049,66),(0x6003047002001,24),(0x18006003002001,74),(0x2d003002001044,24)]) (
  TL [(0x1802d00200104b,66),(0x1802d003002001,76)])
noncomputable def s36_st5 (i : Nat) : List Nat := getW swAt (s36_stT5.get (0,0) i)
noncomputable def s36_hT5 : BTree (List Nat) := TN (
  TL [[2,10242562],[3,10242561],[],[0,0x271442409c4a00],[],[0,0x2718c2c09c5a07],[],[0,10246657]]) (
  TL [[],[36872]])
noncomputable def s36_h5 (i : Nat) : List Nat := s36_hT5.get [] i
noncomputable def s36_chk5 (j : Nat) : Bool := stOKF true s36_T s36_t 4 4 s36_st4 (s36_st5 j) (s36_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s36_C5 : sp s36_chk5 10 0 := span_ok (by decide +kernel)
theorem s36_I5 : LevelNF true s36_T 5 10 s36_st5 := levelStepF s36_B s36_W s36_I4 s36_C5
noncomputable def s36_stT6 : BTree (Nat × Nat) := 
  TL [(0x600300e002001,270360),(0x18006045002001,66),(0x18006003002001,270389),(0x6003002001044,24),(0x1802d003002001,66),(0x18006003002001,77),(0x18006003002001,78)]
noncomputable def s36_st6 (i : Nat) : List Nat := getW swAt (s36_stT6.get (0,0) i)
noncomputable def s36_hT6 : BTree (List Nat) := 
  TL [[67121154,0x271482009c4a02,10246925],[0x5007006002,0x271861809c49c0,10250889],[16386],[32770,0x271e71009c71c1,10256778],[0x3008006001,0x271860409c5180,0x2722f2409c8284,10260877],[0x3008001002],[0x8007003002]]
noncomputable def s36_h6 (i : Nat) : List Nat := s36_hT6.get [] i
noncomputable def s36_chk6 (j : Nat) : Bool := stOKF true s36_T s36_t 5 10 s36_st5 (s36_st6 j) (s36_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s36_C6 : sp s36_chk6 7 0 := span_ok (by decide +kernel)
theorem s36_I6 : LevelNF true s36_T 6 7 s36_st6 := levelStepF s36_B s36_W s36_I5 s36_C6
noncomputable def s36_stT7 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,66)]
noncomputable def s36_st7 (i : Nat) : List Nat := getW swAt (s36_stT7.get (0,0) i)
noncomputable def s36_hT7 : BTree (List Nat) := 
  TL [[0x1005004003001002,6,0x271460409c4940,0x2718a1009c5943,0x271c62009c6986,10254734]]
noncomputable def s36_h7 (i : Nat) : List Nat := s36_hT7.get [] i
noncomputable def s36_chk7 (j : Nat) : Bool := stOKF true s36_T s36_t 6 7 s36_st6 (s36_st7 j) (s36_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s36_C7 : sp s36_chk7 1 0 := span_ok (by decide +kernel)
theorem s36_I7 : LevelNF true s36_T 7 1 s36_st7 := levelStepF s36_B s36_W s36_I6 s36_C7
theorem s36_L : LowN true s36_R s36_T 8 := lowSearchF s36_B s36_I7 (by omega) (by decide +kernel)

def s76_T : Nat := dup64 0xfeeefaeafeeefac8
def s76_R : List Nat := [0, 1, 2, 3, 4, 5]
def s76_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17),(5,1,33)]
theorem s76_B : baseOK s76_T s76_R s76_E = true := by decide +kernel
theorem s76_L : LowN false s76_R s76_T 8 := lower_down s36_L

def s31_T : Nat := dup64 0xfeeefaeafeccfac8
def s31_R : List Nat := [0, 1, 2, 3, 4, 5]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,2,18),(5,1,33)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
theorem s31_S0 : SliceN true s31_R s31_T (dup64 0x55555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) s31_B s3_B s3_L (by decide +kernel)
theorem s31_S1 : SliceN true s31_R s31_T (dup64 0x333300003333,4,[0, 3, 2, 5]) := mkSlice (w:=0) s31_B s3_B s3_L (by decide +kernel)
theorem s31_S2 : SliceN true s31_R s31_T (dup64 0xf0f0f0f0f0f0f0f,5,[0, 1, 4, 3, 5]) := mkSlice (w:=0) s31_B s15_B s15_L (by decide +kernel)
theorem s31_S3 : SliceN true s31_R s31_T (dup64 0xff00ff00ff00ff,5,[1, 0, 5, 2, 4]) := mkSlice (w:=0) s31_B s15_B s15_L (by decide +kernel)
def s31_zAt : Nat → SliceD
  | 0 => (dup64 0x55555555,4,[1,2,3,4])
  | 1 => (dup64 0x333300003333,4,[0,3,2,5])
  | 2 => (dup64 0xf0f0f0f0f0f0f0f,5,[0,1,4,3,5])
  | 3 => (dup64 0xff00ff00ff00ff,5,[1,0,5,2,4])
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 4, SliceN true s31_R s31_T (s31_zAt i) := by
  intro i hi; interval_cases i
  · exact s31_S0
  · exact s31_S1
  · exact s31_S2
  · exact s31_S3
noncomputable def s31_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s31_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s31_cT.get (0,[]) i
noncomputable def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
noncomputable def s31_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s31_permAt (_ : Nat) : List Nat := []
noncomputable def s31_t : FTabs := ⟨4, s31_cutAt, [(3,8),(6,64),(9,512),(18,262144),(33,0x200000000),(12,4096),(25,33554432),(26,67108864),(37,0x2000000000),(38,0x4000000000),(28,0x10000000),(44,0x100000000000),(49,0x2000000000000),(50,0x4000000000000)], 0, s31_kwAt, 0, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s31_st5 (_ : Nat) : List Nat := []
theorem s31_I5 : LevelNF true s31_T 5 0 s31_st5 := by intro j hj; omega
noncomputable def s31_stT6 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,66)]
noncomputable def s31_st6 (i : Nat) : List Nat := getW swAt (s31_stT6.get (0,0) i)
noncomputable def s31_hT6 : BTree (List Nat) := 
  TL [[0x4003002001]]
noncomputable def s31_h6 (i : Nat) : List Nat := s31_hT6.get [] i
noncomputable def s31_chk6 (j : Nat) : Bool := stOKF true s31_T s31_t 5 0 s31_st5 (s31_st6 j) (s31_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s31_C6 : sp s31_chk6 1 0 := span_ok (by decide +kernel)
theorem s31_I6 : LevelNF true s31_T 6 1 s31_st6 := levelStepF s31_B s31_W s31_I5 s31_C6
theorem s31_L : LowN true s31_R s31_T 7 := lowSearchF s31_B s31_I6 (by omega) (by decide +kernel)

def s74_T : Nat := dup64 0xfeeefaeafeccfac8
def s74_R : List Nat := [0, 1, 2, 3, 4, 5]
def s74_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,2,18),(5,1,33)]
theorem s74_B : baseOK s74_T s74_R s74_E = true := by decide +kernel
theorem s74_L : LowN false s74_R s74_T 7 := lower_down s31_L

def s58_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s58_R : List Nat := [0, 1, 2, 3, 4]
def s58_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s58_B : baseOK s58_T s58_R s58_E = true := by decide +kernel
theorem s58_L : LowN false s58_R s58_T 5 := lower_down s15_L

def s65_T : Nat := dup64 0xeaeaeae8eaeaeae8
def s65_R : List Nat := [0, 1, 2, 3, 4]
def s65_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s65_B : baseOK s65_T s65_R s65_E = true := by decide +kernel
theorem s65_L : LowN false s65_R s65_T 6 := lower_down s22_L

def s77_T : Nat := dup64 0xfeeefac8feeefac8
def s77_R : List Nat := [0, 1, 2, 3, 4]
def s77_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s77_B : baseOK s77_T s77_R s77_E = true := by decide +kernel
theorem s77_L : LowN false s77_R s77_T 6 := lower_down s37_L

def s67_T : Nat := dup64 0xeae8eae8eae8eae8
def s67_R : List Nat := [0, 1, 2, 3]
def s67_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s67_B : baseOK s67_T s67_R s67_E = true := by decide +kernel
theorem s67_L : LowN false s67_R s67_T 5 := lower_down s24_L

def s85_T : Nat := dup64 0xeeeaeae8eeeaeae8
def s85_R : List Nat := [0, 1, 2, 3, 4]
def s85_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s85_B : baseOK s85_T s85_R s85_E = true := by decide +kernel
theorem s85_L : LowN false s85_R s85_T 8 := lower_down s33_L

def s68_T : Nat := dup64 0xe8e8e8e8e8e8e8e8
def s68_R : List Nat := [0, 1, 2]
def s68_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s68_B : baseOK s68_T s68_R s68_E = true := by decide +kernel
theorem s68_L : LowN false s68_R s68_T 4 := lower_down s25_L

def s40_T : Nat := dup64 0xfefefeaafeeefca8
def s40_R : List Nat := [0, 1, 2, 3, 4, 5]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17),(5,1,33)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_S0 : SliceN true s40_R s40_T (dup64 0xff00ff00ff00ff,8,[0, 4, 1, 2, 5]) := mkSlice (w:=0) s40_B s33_B s33_L (by decide +kernel)
def s40_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,8,[0,4,1,2,5])
  | _ => (0,0,[])
theorem s40_Y : ∀ i < 1, SliceN true s40_R s40_T (s40_zAt i) := by
  intro i hi; interval_cases i
  · exact s40_S0
noncomputable def s40_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s40_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s40_cT.get (0,[]) i
noncomputable def s40_cutAt (i : Nat) : CutV := mkCutF true s40_zAt (s40_cAt i)
noncomputable def s40_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s40_permAt (_ : Nat) : List Nat := []
noncomputable def s40_t : FTabs := ⟨1, s40_cutAt, [(3,8),(5,32),(10,1024),(17,131072),(33,0x200000000),(12,4096),(18,262144),(52,0x10000000000000),(22,4194304),(25,33554432),(28,0x10000000),(42,0x40000000000),(41,0x20000000000),(44,0x100000000000),(50,0x4000000000000)], 0, s40_kwAt, 0, s40_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_W : FTabsP true s40_R s40_T s40_t :=
  ⟨cutsGoodF s40_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s40_T (s40_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s40_T (s40_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s40_st7 (_ : Nat) : List Nat := []
theorem s40_I7 : LevelNF true s40_T 7 0 s40_st7 := by intro j hj; omega
noncomputable def s40_stT8 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,66)]
noncomputable def s40_st8 (i : Nat) : List Nat := getW swAt (s40_stT8.get (0,0) i)
noncomputable def s40_hT8 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s40_h8 (i : Nat) : List Nat := s40_hT8.get [] i
noncomputable def s40_chk8 (j : Nat) : Bool := stOKF true s40_T s40_t 7 0 s40_st7 (s40_st8 j) (s40_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s40_C8 : sp s40_chk8 1 0 := span_ok (by decide +kernel)
theorem s40_I8 : LevelNF true s40_T 8 1 s40_st8 := levelStepF s40_B s40_W s40_I7 s40_C8
theorem s40_L : LowN true s40_R s40_T 9 := lowSearchF s40_B s40_I8 (by omega) (by decide +kernel)

def s80_T : Nat := dup64 0xfefefeaafeeefca8
def s80_R : List Nat := [0, 1, 2, 3, 4, 5]
def s80_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17),(5,1,33)]
theorem s80_B : baseOK s80_T s80_R s80_E = true := by decide +kernel
theorem s80_L : LowN false s80_R s80_T 9 := lower_down s40_L

def s75_T : Nat := dup64 0xfeeeeeeafcecece8
def s75_R : List Nat := [0, 1, 2, 3, 4, 5]
def s75_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18),(5,1,33)]
theorem s75_B : baseOK s75_T s75_R s75_E = true := by decide +kernel
theorem s75_L : LowN false s75_R s75_T 9 := lower_down s32_L

def s43_T : Nat := mk128 0xfefefeeefefceeec 0xfefefeaafefceea8
def s43_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,2,18),(5,1,33),(6,2,66)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
theorem s43_S0 : SliceN false s43_R s43_T (0x3333333333333333,7,[0, 2, 4, 3, 5]) := mkSlice (w:=0) s43_B s82_B s82_L (by decide +kernel)
theorem s43_S1 : SliceN false s43_R s43_T (dup64 0x5555555555555555,7,[1, 2, 4, 3, 5, 6]) := mkSlice (w:=0) s43_B s44_B s44_L (by decide +kernel)
theorem s43_S2 : SliceN false s43_R s43_T (dup64 0x5050505050505050,5,[4, 1, 3, 5, 6]) := mkSlice (w:=4) s43_B s45_B s45_L (by decide +kernel)
theorem s43_S3 : SliceN false s43_R s43_T (0x333300003333,6,[0, 2, 3, 5]) := mkSlice (w:=0) s43_B s83_B s83_L (by decide +kernel)
theorem s43_S4 : SliceN false s43_R s43_T (mk128 0x3333333333333333 0,7,[0, 2, 4, 3, 5]) := mkSlice (w:=64) s43_B s82_B s82_L (by decide +kernel)
theorem s43_S5 : SliceN false s43_R s43_T (dup64 0x5555555500000000,5,[1, 2, 3, 4, 6]) := mkSlice (w:=32) s43_B s60_B s60_L (by decide +kernel)
theorem s43_S6 : SliceN false s43_R s43_T (dup64 0x55005500000000,4,[1, 4, 2, 6]) := mkSlice (w:=32) s43_B s46_B s46_L (by decide +kernel)
theorem s43_S7 : SliceN false s43_R s43_T (mk128 0x333300003333 0,6,[0, 2, 3, 5]) := mkSlice (w:=64) s43_B s83_B s83_L (by decide +kernel)
theorem s43_S8 : SliceN false s43_R s43_T (dup64 0xf0f00000f0f,6,[0, 1, 3, 6, 5]) := mkSlice (w:=0) s43_B s70_B s70_L (by decide +kernel)
theorem s43_S9 : SliceN false s43_R s43_T (dup64 65535,6,[0, 1, 3, 6, 2]) := mkSlice (w:=0) s43_B s70_B s70_L (by decide +kernel)
theorem s43_S10 : SliceN false s43_R s43_T (dup64 0x505000005050,4,[1, 3, 5, 6]) := mkSlice (w:=4) s43_B s46_B s46_L (by decide +kernel)
theorem s43_S11 : SliceN false s43_R s43_T (dup64 0xffffffff,8,[1, 0, 2, 4, 3, 6]) := mkSlice (w:=0) s43_B s76_B s76_L (by decide +kernel)
theorem s43_S12 : SliceN false s43_R s43_T (dup64 0x555500000000,4,[1, 3, 2, 6]) := mkSlice (w:=32) s43_B s46_B s46_L (by decide +kernel)
theorem s43_S13 : SliceN false s43_R s43_T (dup64 5570645,4,[1, 4, 2, 6]) := mkSlice (w:=0) s43_B s46_B s46_L (by decide +kernel)
theorem s43_S14 : SliceN false s43_R s43_T (mk128 0x33003300330033 0,4,[0, 2, 4, 5]) := mkSlice (w:=64) s43_B s46_B s46_L (by decide +kernel)
theorem s43_S15 : SliceN false s43_R s43_T (0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s43_B s70_B s70_L (by decide +kernel)
theorem s43_S16 : SliceN false s43_R s43_T (dup64 0xff00ff00ff00ff,7,[0, 1, 4, 2, 6, 5]) := mkSlice (w:=0) s43_B s74_B s74_L (by decide +kernel)
theorem s43_S17 : SliceN false s43_R s43_T (dup64 0xf000f000f000f,5,[1, 0, 5, 4, 6]) := mkSlice (w:=0) s43_B s58_B s58_L (by decide +kernel)
theorem s43_S18 : SliceN false s43_R s43_T (dup64 0xf0f0f0f,6,[1, 0, 3, 4, 6]) := mkSlice (w:=0) s43_B s65_B s65_L (by decide +kernel)
theorem s43_S19 : SliceN false s43_R s43_T (0xffffffff,6,[0, 1, 4, 2, 3]) := mkSlice (w:=0) s43_B s77_B s77_L (by decide +kernel)
theorem s43_S20 : SliceN false s43_R s43_T (0xf0f0f0f,5,[1, 0, 3, 4]) := mkSlice (w:=0) s43_B s67_B s67_L (by decide +kernel)
theorem s43_S21 : SliceN false s43_R s43_T (0xf000f000f000f,4,[0, 1, 4, 5]) := mkSlice (w:=0) s43_B s46_B s46_L (by decide +kernel)
theorem s43_S22 : SliceN false s43_R s43_T (0xffff0000ffff,8,[0, 3, 1, 2, 5]) := mkSlice (w:=0) s43_B s85_B s85_L (by decide +kernel)
theorem s43_S23 : SliceN false s43_R s43_T (0xf0f00000f0f,5,[0, 1, 3, 5]) := mkSlice (w:=0) s43_B s67_B s67_L (by decide +kernel)
theorem s43_S24 : SliceN false s43_R s43_T (3855,4,[0, 1, 3]) := mkSlice (w:=0) s43_B s68_B s68_L (by decide +kernel)
theorem s43_S25 : SliceN false s43_R s43_T (0x33333333,4,[0, 2, 4, 3]) := mkSlice (w:=0) s43_B s46_B s46_L (by decide +kernel)
theorem s43_S26 : SliceN false s43_R s43_T (mk128 0x33333333 0,4,[0, 2, 4, 3]) := mkSlice (w:=64) s43_B s46_B s46_L (by decide +kernel)
theorem s43_S27 : SliceN false s43_R s43_T (0xffffffffffffffff,9,[0, 1, 2, 4, 3, 5]) := mkSlice (w:=0) s43_B s80_B s80_L (by decide +kernel)
theorem s43_S28 : SliceN false s43_R s43_T (dup64 0xffff0000ffff,9,[1, 0, 3, 2, 5, 6]) := mkSlice (w:=0) s43_B s75_B s75_L (by decide +kernel)
theorem s43_S29 : SliceN false s43_R s43_T (0x55555555,4,[1, 4, 2, 3]) := mkSlice (w:=0) s43_B s46_B s46_L (by decide +kernel)
def s43_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,7,[0,2,4,3,5])
  | 1 => (dup64 0x5555555555555555,7,[1,2,4,3,5,6])
  | 2 => (dup64 0x5050505050505050,5,[4,1,3,5,6])
  | 3 => (0x333300003333,6,[0,2,3,5])
  | 4 => (mk128 0x3333333333333333 0,7,[0,2,4,3,5])
  | 5 => (dup64 0x5555555500000000,5,[1,2,3,4,6])
  | 6 => (dup64 0x55005500000000,4,[1,4,2,6])
  | 7 => (mk128 0x333300003333 0,6,[0,2,3,5])
  | 8 => (dup64 0xf0f00000f0f,6,[0,1,3,6,5])
  | 9 => (dup64 65535,6,[0,1,3,6,2])
  | 10 => (dup64 0x505000005050,4,[1,3,5,6])
  | 11 => (dup64 0xffffffff,8,[1,0,2,4,3,6])
  | 12 => (dup64 0x555500000000,4,[1,3,2,6])
  | 13 => (dup64 5570645,4,[1,4,2,6])
  | 14 => (mk128 0x33003300330033 0,4,[0,2,4,5])
  | 15 => (0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5])
  | 16 => (dup64 0xff00ff00ff00ff,7,[0,1,4,2,6,5])
  | 17 => (dup64 0xf000f000f000f,5,[1,0,5,4,6])
  | 18 => (dup64 0xf0f0f0f,6,[1,0,3,4,6])
  | 19 => (0xffffffff,6,[0,1,4,2,3])
  | 20 => (0xf0f0f0f,5,[1,0,3,4])
  | 21 => (0xf000f000f000f,4,[0,1,4,5])
  | 22 => (0xffff0000ffff,8,[0,3,1,2,5])
  | 23 => (0xf0f00000f0f,5,[0,1,3,5])
  | 24 => (3855,4,[0,1,3])
  | 25 => (0x33333333,4,[0,2,4,3])
  | 26 => (mk128 0x33333333 0,4,[0,2,4,3])
  | 27 => (0xffffffffffffffff,9,[0,1,2,4,3,5])
  | 28 => (dup64 0xffff0000ffff,9,[1,0,3,2,5,6])
  | 29 => (0x55555555,4,[1,4,2,3])
  | _ => (0,0,[])
theorem s43_Y : ∀ i < 30, SliceN false s43_R s43_T (s43_zAt i) := by
  intro i hi; interval_cases i
  · exact s43_S0
  · exact s43_S1
  · exact s43_S2
  · exact s43_S3
  · exact s43_S4
  · exact s43_S5
  · exact s43_S6
  · exact s43_S7
  · exact s43_S8
  · exact s43_S9
  · exact s43_S10
  · exact s43_S11
  · exact s43_S12
  · exact s43_S13
  · exact s43_S14
  · exact s43_S15
  · exact s43_S16
  · exact s43_S17
  · exact s43_S18
  · exact s43_S19
  · exact s43_S20
  · exact s43_S21
  · exact s43_S22
  · exact s43_S23
  · exact s43_S24
  · exact s43_S25
  · exact s43_S26
  · exact s43_S27
  · exact s43_S28
  · exact s43_S29
noncomputable def s43_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(0,[(1,0,3)]),(2,[]),(3,[(1,0,2)]),(4,[(1,0,3)]),(5,[]),(6,[])]) (
  TL [(27,[(1,0,4),(1,4,5)]),(27,[(1,0,4),(0,5,6)]),(28,[(1,1,2),(0,4,6)]),(27,[(1,0,4),(1,6,5)]),(28,[]),(11,[(1,0,2),(1,1,3)]),(11,[(1,1,3),(1,0,2),(0,7,6)]),(22,[])])) (
  TL [(19,[]),(20,[]),(0,[(0,0,1),(1,5,4)]),(21,[]),(4,[(0,0,1),(1,5,3)]),(3,[(0,0,1)]),(7,[(0,0,1)]),(4,[(0,0,1),(1,5,4)])])) (TN (TN (
  TL [(3,[(1,0,1)]),(7,[(1,0,1)]),(13,[]),(14,[]),(11,[(1,0,1),(1,0,2)]),(15,[]),(4,[(0,0,1)]),(11,[(1,0,1)])]) (
  TL [(3,[(0,1,2)]),(3,[(1,2,3)]),(11,[(1,0,4)]),(3,[(1,1,2)]),(3,[(0,2,3)])])) (
  TL [(26,[]),(27,[(1,0,2),(1,6,4)]),(11,[(1,4,5)]),(3,[(0,0,2)]),(27,[(0,0,4),(1,6,1)]),(28,[(0,1,2),(1,6,0)]),(28,[(0,1,2),(1,6,3)]),(27,[(0,0,4),(1,6,2)])]))) (TN (TN (TN (
  TL [(3,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[(1,0,1),(1,0,2),(1,1,3)]),(11,[(1,1,3),(1,0,1)]),(12,[])]) (
  TL [(22,[(1,1,3)]),(22,[(0,0,1),(1,5,4)]),(22,[(1,1,4)]),(22,[(1,0,4)]),(11,[(1,1,3),(1,5,6)]),(4,[(1,0,4)]),(3,[(1,0,3)]),(27,[(1,0,5),(1,4,5)])])) (
  TL [(22,[(1,0,3)]),(11,[(1,1,3)]),(22,[(1,0,3),(1,1,3)]),(23,[]),(24,[]),(11,[(1,1,5)]),(11,[(1,0,2)]),(25,[])])) (TN (
  TL [(11,[]),(16,[]),(0,[(1,0,4)]),(4,[(1,1,3)]),(17,[]),(4,[(1,1,4)]),(18,[]),(4,[(1,3,4)])]) (
  TL [(28,[(0,1,2)]),(22,[(0,0,1)]),(29,[]),(28,[(0,1,2),(1,6,4)]),(27,[(0,0,4),(1,6,5)]),(28,[(1,1,2)]),(22,[(1,0,1)]),(27,[(1,0,4),(1,2,4)])])))
noncomputable def s43_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s43_cT.get (0,[]) i
noncomputable def s43_cutAt (i : Nat) : CutV := mkCutF false s43_zAt (s43_cAt i)
noncomputable def s43_kwT : BTree KwD := TN (TN (
  TL [(44,1,36,9,12,33),(44,1,40,5,12,33),(33,12,40,3,1,44),(3,24,12,9,1,20),(3,12,40,5,1,44),(33,12,40,5,1,44),(5,24,12,9,1,20),(44,1,40,5,36,9)]) (
  TL [(3,12,1,10,6,9),(9,2,1,10,12,18),(9,34,8,33,1,10),(33,12,32,9,1,44),(10,1,8,3,2,9),(33,12,40,9,1,44),(44,65,100,9,12,33)])) (
  TL [(33,12,48,10,34,20),(3,12,2,20,1,44),(3,100,48,66,2,20),(33,12,34,20,1,44),(10,100,12,66,34,44),(10,100,40,66,6,44),(44,1,38,9,12,33),(18,12,24,10,2,20)])
noncomputable def s43_kwAt (i : Nat) : KwD := s43_kwT.get (0,0,0,0,0,0) i
def s43_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s43_t : FTabs := ⟨85, s43_cutAt, [(3,8),(10,1024),(9,512),(5,32),(18,262144),(20,1048576),(66,mk128 4 0),(33,0x200000000),(44,0x100000000000)], 23, s43_kwAt, 1, s43_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_W : FTabsP false s43_R s43_T s43_t :=
  ⟨cutsGoodF s43_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s43_T (s43_kwAt j)) 23 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s43_T (s43_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s43_st5 (_ : Nat) : List Nat := []
theorem s43_I5 : LevelNF false s43_T 5 0 s43_st5 := by intro j hj; omega
noncomputable def s43_stT6 : BTree (Nat × Nat) := 
  TL [(0x1800600a04f00e,274498),(0x1800605000a00e,274498),(0x42035006051045,67),(0x42035052045002,67),(0x53035006045002,67),(0x3500605000a002,274498),(0x42006051003001,84),(0x4c055003002001,67)]
noncomputable def s43_st6 (i : Nat) : List Nat := getW swAt (s43_stT6.get (0,0) i)
noncomputable def s43_hT6 : BTree (List Nat) := 
  TL [[6],[6],[0x2c01000d,4131211],[0x2c01000d,4129163],[0x802c00700d],[],[0x2c01002700d,4098187],[81928]]
noncomputable def s43_h6 (i : Nat) : List Nat := s43_hT6.get [] i
noncomputable def s43_chk6 (j : Nat) : Bool := stOKF false s43_T s43_t 5 0 s43_st5 (s43_st6 j) (s43_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C6 : sp s43_chk6 8 0 := span_ok (by decide +kernel)
theorem s43_I6 : LevelNF false s43_T 6 8 s43_st6 := levelStepF s43_B s43_W s43_I5 s43_C6
noncomputable def s43_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x1803a00600a00e,274498),(0x1802d03a00300e,274498),(0x1803a00600300e,274509),(0x3500600a00e001,274498),(0x3500600300e001,274509),(0x3500600a00300e,274498),(0x4203500600a00e,67),(0x3502d00600300e,274498)]) (
  TL [(0x6003064002001,344130),(0x35006003002001,274548),(0x35006075002001,274498),(0x35006076002001,274498),(0x600a04f002001,0x43042018),(0x1807700a002001,274498),(0x7800600a002001,274498),(0x1800600a002001,274553)])) (
  TL [(0x35006045003002,274509),(0x35063006045002,274498),(0x35006045064002,274498),(0x42035006045002,274519),(0x6045065003002,274485),(0x35006045003002,0x43042066),(0x35006045003002,380994),(0x35006045003002,344130)])) (TN (TN (
  TL [(0x604f00300e002,0x43042018),(0x1800600305a001,274509),(0x18006003002001,274524),(0x1800600305a001,274524),(0x1800600305a001,380994),(0x1805e003002001,380994),(0x1805e00a002001,274498),(0x1805e003002001,274509)]) (
  TL [(0x18080003002001,274508)])) (
  TL [(0x6c00600a002001,274498),(0x6c006003002001,274509),(0x6c006003002001,446530),(0x1800600a002001,274542),(0x6f006003002001,274456),(0x70006003002001,462872),(0x600a059002001,0x43042035),(0x6072003002001,274498)]))) (TN (TN (TN (
  TL [(0x4203500600300e,274509),(0x4d03500600300e,67),(0x35006056003002,274498),(0x3500600300e002,0x43057042),(0x3500600300e002,0x43058042),(0x600a05900e001,0x43042018),(0x1800600a05a001,274498),(0x600a05b00e001,0x43042018)]) (
  TL [(0x1807a00a002001,274498),(0x605000a002001,0x43042018),(0x1800607b002001,274509),(0x1807c003002001,274509),(0x7d006003002001,274509),(0x1807e003002001,274509),(0x1800607f003001,274509),(0x55006003002001,274509)])) (
  TL [(0x6067003002001,274456),(0x1800600a068001,274498),(0x18006003068001,274509),(0x18006069002001,274498),(0x18006003002001,274538),(0x18006069068001,274498),(0x18006003068001,274538),(0x1800606b002001,274509)])) (TN (
  TL [(0x1805e003002001,389186),(0x6000600a002001,274498),(0x60006003002001,274509),(0x60006003002001,380994),(0x1800600a002001,274529),(0x18006003002001,381025),(0x35006045003002,401474),(0x3500600a045002,274498)]) (
  TL [(0x3500605600a002,274498),(0x7303500600a001,274498),(0x600a05b002001,0x43042035),(0x600a072002001,274498),(0x3500604f003002,274498),(0x35006051003001,274498),(0x35052003002001,274498),(0x35006003002001,274515)])))
noncomputable def s43_st7 (i : Nat) : List Nat := getW swAt (s43_stT7.get (0,0) i)
noncomputable def s43_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x4001006003005,0xfa873403e9081,4100240],[0x1006004002005003,7,4100237],[0x1001008005006003,7,4106630],[0xa009004,0xfb071003e91c2],[0x500a009008007,4098497],[0x100d00900200a004,20494,0xfb201c03e8800],[0x100a00d00e005009,4,0xfa400403e8800,0xfb201403ec143,0xfb252803e9149,4112716],[0x700400200a009,4100556]]) (
  TL [[0x102600901002700d,44,10254854],[0x804a00700d,4100544],[180235,0xfa461403e91c0,0xfa462403e9186,0xfa464c03e9191],[0x100d02c00b008007,16,0xfb061803ec1c0],[24597,0xfc481009c4a00],[0xd025004],[0x2702600d004],[0x2802300d004]])) (
  TL [[0x5007010012011,0xfa223403ef1c7],[0x202b00d004,0xfc063803ef184],[0x702c01000b00d,0x271680003e8800,0x271881c03f01c7,0xfc264409c6a09],[0x102d00d008007004,2],[0xc01302d00d004,0xfc064c03e8981],[0x1202d00500d00b],[0x9008011012,0xfc232003f01c7,0xfc023403f008b],[0x1100901200d]])) (TN (TN (
  TL [[0x6001008,10242561],[0x1008022017001007,16],[0x10008022023007],[0x10008022007,4098438],[0x24017008,4129159],[0x1024025008],[0x1602500b004],[0x10008022025007]]) (
  TL [[0x10008014007,10256911]])) (
  TL [[0xd014004],[0x10008005014007],[0x1000a01400d],[0x1400d004],[0x3100c007030008,4108683],[0x30008031,4108683],[10,0xfc480403eca00,4135187],[0x102600501000d004,39,4135116]]))) (TN (TN (TN (
  TL [[0x100900200800f007,83927044],[0xa010008005009,0xfa450403e8800,0xfb451403ec003,0xfb601c03e8946,4100425],[0x1200500d011004],[28676],[77831,4114945],[24596,0xfb281009c4a01],[0x1701600100b004,4098441],[24596,0xfb281009c5201]]) (
  TL [[0xd014004],[0x6015004,0x271c81009c5200],[0x1002f008030007],[0x10008030007],[0x10008005030007],[0x10008014007],[81928],[81928,0x272084003ef18b]])) (
  TL [[0xc030031,4098436],[0x101400d004],[0x8001010014007],[0x1400d004],[0x8010014007],[0x1400d004],[0x8010014007],[0x8010014007]])) (TN (
  TL [[0x24025008],[0x2701602600b004],[0x1008022026005007,16],[0x24027008],[0x2801602300b004],[0x23028008],[0x1100900d012004],[0x100500201100d004,18]]) (
  TL [[0x1200501100d004],[0x900a00d,4100491],[10,0x271c80403eca00,4137235],[0x104700502600d004,39,4137167],[0x500b00202c008,0xfb860403f1180,4139411],[0x2702c01000b00d,0xfa270409c5a00,0xfce64403f318f,10254867],[0xb02c01000d,0x271880403e89c0,4129169],[0x2c00b00800d007,0x271a80403e89c0]])))
noncomputable def s43_h7 (i : Nat) : List Nat := s43_hT7.get [] i
noncomputable def s43_chk7 (j : Nat) : Bool := stOKF false s43_T s43_t 6 8 s43_st6 (s43_st7 j) (s43_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C7_0 : sp s43_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C7_1 : sp s43_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C7_2 : sp s43_chk7 17 64 := span_ok (by decide +kernel)
private theorem s43_C7 : sp s43_chk7 81 0 := (range_split s43_C7_0 (range_split s43_C7_1 s43_C7_2))
theorem s43_I7 : LevelNF false s43_T 7 81 s43_st7 := levelStepF s43_B s43_W s43_I6 s43_C7
noncomputable def s43_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x3a00600300e002,0x43042018),(0x600300e002001,0x43042035),(0x3500600300e002,274498),(0x600a00300e001,0x43042018),(0x1800600a00e001,274498),(0x2d00600300e001,0x43042018),(0x1800600300e001,0x4304d042),(0x1800600300e001,274509)]) (
  TL [(0x63006003002001,0x43042035),(0x6003064002001,0x43042035),(0x35006003002001,0x43042088),(0x35006003002001,0x43057042),(0x6089003002001,0x43042035),(0x35006003002001,0x43042066),(0x35006003002001,0x43058042),(0x35006003002001,380994)])) (TN (
  TL [(0x45065003002001,0x43018006),(0x18006003002001,0x43084042),(0x6045003002001,0x5d042018),(0x6003068002001,0x43042018),(0x18006003068001,274498),(0x606b003002001,0x43042018),(0x1800606b002001,274498),(0x6c006003002001,274498)]) (
  TL [(0x18006003002001,0x4305704d),(0x18006003002001,0x4305804d),(0x600300200108e,0x4304d018),(0x18006003002001,0x4308104d),(0x6003059002001,0x4304d018),(0x63006003002001,0x4304d018),(0x600308f002001,0x4304d018),(0x18006003002001,0x4308c04d)]))) (TN (TN (
  TL [(0x1800600305a001,274498),(0x5e006003002001,0x43042018),(0x1805e003002001,274498),(0x60006003002001,274498),(0x18006003002001,274529),(0x600a002001082,0x43042018),(0x6003002001082,0x4304d018),(0x6003002001082,0x5d042018)]) (
  TL [(0x6003059002001,0x62042018),(0x63006003002001,0x62042018),(0x18006003002001,0x62057042),(0x18006003002001,0x62058042),(0x600a059002001,0x43042018),(0x6300600a002001,0x43042018),(0x1800600a002001,0x43057042),(0x8b006003002001,0x43042018)])) (
  TL [(0x3a006003002001,0x4304d018),(0x6303a003002001,0x43042018),(0x1803a003002001,0x43058042),(0x3a006003002001,0x5d042018),(0x70006003002001,0x4301803a),(0x18006003002001,0x43086042),(0x3a006003002001,0x71042018),(0x35006003002001,0x43087042)]))) (TN (TN (TN (
  TL [(0x6056003002001,0x43042018),(0x2f006003002001,0x43042018),(0x18006003002001,0x43081042),(0x305900e002001,0x43042018006),(0x600300e002001,0x43042018063),(0x600300e002001,0x43057042018),(0x600300e002001,0x43058042018),(0x600305a002001,0x43042018)]) (
  TL [(0x35006003002001,0x4308a042),(0x35006003002001,344130),(0x18006003002001,0x62087042),(0x1800600a002001,0x43087042),(0x18006003002001,0x4304d087),(0x18006003002001,0x43057087),(0x18006003002001,0x43058087),(0x18006003002001,0x5d087042)])) (TN (
  TL [(0x18006003002001,0x4306e042),(0x18006003002001,274542),(0x600a002001085,0x43042018),(0x6003002001085,0x4304d018),(0x3a006003002001,0x43042035),(0x3a006003002001,0x62042018),(0x3a00600a002001,0x43042018),(0x2d03a003002001,0x43042018)]) (
  TL [(0x6080003002001,0x4304d018),(0x18006003002001,0x4304c04d),(0x604f003002001,0x43042018),(0x607f003002001,0x43042018),(0x63006003002001,0x5d042018),(0x18006003002001,0x43090042),(0x18006003002001,0x5d057042),(0x18006003002001,0x5d058042)]))) (TN (TN (
  TL [(0x6045003002001,0x43042035),(0x35006045003002,274498),(0x6045003002001,0x62042018),(0x600a045002001,0x43042018),(0x6045003002001,0x4304d018),(0x63006045002001,0x43042018),(0x18006045002001,0x43057042),(0x83006003002001,0x43042018)]) (
  TL [(0x18006003002001,0x4308c042),(0x600a00200108d,0x43042018),(0x605600a002001,0x43042018),(0x600a05b002001,0x43042018),(0x8b00600a002001,0x43042018),(0x1800600a002001,0x4308c042),(0x1800600a002001,0x43058042),(0x18006003002001,0x4304c042)])) (
  TL [(0x35006003002001,401474),(0x600a003002001,0x43042035),(0x3500600a002001,274498),(0x2d006003002001,0x43042035),(0x35006003002001,0x43042073),(0x35006003002001,0x4304d042),(0x35006003002001,274509),(0x6003059002001,0x43042035)])))
noncomputable def s43_st8 (i : Nat) : List Nat := getW swAt (s43_stT8.get (0,0) i)
noncomputable def s43_hT8 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x1008005006003,0x271280403e99c1,0x271480803e91c2,0xfa422009c5a05,0xfae75003eb18d,4100247],[0x100700400a002009,0xc00800b,0xfa470c03e89c2,0x271882003ec1c5,0x271a82c03e91c9,4100558],[0xa00f005009,0x271e80409c71c1,0x272271009c81c2,0xfa201809c9204,0xfa401c09c99c6,0xfb802c03ec149,0x272853403e880c,0x272a54003e900f,4112722],[0x100200a009001004,86021,0x271c81003e99c3,0x272c33803e8807],[0x1015005001009004,10,0x271270803e9142,0x271e80c09c6183,0xfa201803ec144,0xfa401c09cb8c6,0x273012c03ec149,4122960],[0x101400200900100a,28676,0x271480803e9002,0x272081003e9004],[0x1018009008001007,0x500400200a,10258947],[0x1008007009005001,102410,0x271670803e8941,0x272480c09c6983,0xfa451c03e8806,0xfbc52c03ec009,4124685]]) (
  TL [[0x104900200500d004,12,0x275480403ee1c0,0xfc065403ef18b],[0x100900200500d00b,0x100a00700802c010,39,0x275680803e89c0,0x278c81c03e8807,0x278e83803f01ce,0xfcc65809e4210,0x279286803f3998],[0x100d008029005004,172044,0xfa262c03e89c0,4143509],[0x100d005007008004,184322,0x275880409ca1c0],[0x103a00200500d008,40964,0xfa462003e91c0,10375700],[0x101000b03f00500d,0xa02a00c008,0x275c70403e91c0,0xfa461c03e9186,0xfa462403e9188,0xfa462c03e918a,0xfa403c03f308e,0xfa465409e590f,0xfa406403e9198,4100122],[0x1002008010005007,0xd00400b01304b,0xfba70409ca9c0,4123015],[0x1300900a008,0x275e70403f0141,0xfce03003f014b,4100431]])) (TN (
  TL [[0x101302203000d004,135180,0xfa262009d6a05,4129178],[0x1022007008001004,53253],[0x101a008011001012,208901,0x275e81003f0184,0xfc004803f01ce,4128788],[0x1008004034002014,0x103501300d001007,0xc00500b,0x276682c09d9208,0x276a84009da20d],[0x100d004008014002,0x103501a007013036,29,0x276e62409db186],[0x100800100d002004,0x100501d013024014,106508,4108683],[0x100d004008014002,0x103801a007013037,29,0x277062409da186],[0x100d004008014002,0x1d03a01a007013,0xfa452009dc986,0x277664c09dd189]]) (
  TL [[0x100b01e008001007,0x6010005],[0x1008010020001007,0x600501a01f01d],[0x1010001030008007,0x6005019,0x27a680803ef1c2,0x27aa81009ea203],[0x100501f00801b007,4112,10400020],[0x1005007001014008,24621,10402311],[0x100500100705401c,24624,0xfbc60403ef180,0xfa260c03eb182,0xfbc35003ef184],[0x102d022001031030,0x1006005008019007,31,0xfbc60403ef180,0xfa473803ef184,4110743],[0x100501f01e008007,4112]]))) (TN (TN (
  TL [[0x100701300800200b,16406,0xfc051c09cb986,0x273a64409ce189],[0x101600100b002008,0x6005004,0xfac62003eb187,0x273c85403eb189],[0x100701300800200b,16406,0xfac51c09cf986,0x274264409d0189],[0x100701300800200b,16406,0xfc051c09d1186,0x274864409d1989],[0x100701300800200b,16406,0xfc051c09d2986,0x274c64409cd989],[0x101f00100b017004,90118,0xfac70c09cba01,0x274481009cfa03,10299909],[0x1010008001017007,24581,0x274080c09cd201,0x273681409d1a04],[0x1027005001017008,6,0x273c80c09cea01,0x274c81409d2204]]) (
  TL [[0x1005001002014008,24620],[0x100100200d01c004,77829],[0x100200700801e004,0xd005001],[0x1008010013020007,0x6005004001002],[0x100500400101400b,0x1600601f,0x279a60409cb180,10353028],[0x100501c00d001004,21],[0x101f00101e00d004,20500],[0x100500200d01c004,4108]])) (
  TL [[0x1001007006008003,5,0xfac63409c5a00,0x277a45c03e898e],[0x4000d002004,0xfac62c03eb1c0,0xfac65403eb094],[0x1041008010002007,16403,0xfae61c03eb9c0],[0x1005003001008006,208959,0xfa463803eb18d],[0x31042043008,0xfa461c03e91c0,0xfa462403e9188,0xfac63403e918a,0x277c86803e918f],[0x100400b044001007,0x6010005008,4098439],[0x3f005003008006,0xfa463803eb18d,10350871],[0x1008004005002007,0x1000900d00b03b,0xfba70403ec1c0,4112775]]))) (TN (TN (TN (
  TL [[0x101a00801100d004,0x1200100c005,10263044],[0x100400b005006003,12,0xfa405c03e9184],[0x100400b00801b007,0x101000501a],[0x6016014008,0xfb881409cca02,0x272c82803efa09,4127247],[0x1601d01c004,0xfb881403eb203,4125197],[0x1601f01e007004,10265092],[0x21013020007,0x272a81003eba03,4123145],[0x100700801700200b,0xc005013016,0xfc072409cba08,0xfac73809cd20b,0x273684003e8990]]) (
  TL [[0x100b04c005008007,65549,0xfba70403ec1c0,0x279844003ec187],[0x4d01000900d00a,0xfa450809d81c1,0x279223003f284b,4100431],[0x100400100204e007,0x101000501b008013,6],[0x100100404f04e01b,0x6005014,0xfb060c03ec180,0xfba64c03ee810,4098452],[0x100801b002001007,0x601000500401f],[0x1022008007002004,13],[0x1050008010002007,16403,4123015],[0x101b00101304e008,0x604c00501a]])) (TN (
  TL [[0x1001008013007002,0x100d00b03b010004,24581,4123015],[0x100d004008014002,0x103d01a00701303c,29,0x276a62409de186],[0x600100d014004,0x276880809d9201,0xfba71409dca04,10347013],[0x1005001010014007,32774,0xfac70809d9a01,0x277481009dc202,10332677],[0x103f004005002008,0xa02a03e007,0xfc070403e91c0,0xfa462003e9187,0xfa466803e9189],[0x1008004001002006,0x2e03f005007003],[0x1001004006005003,192533,0x271280003e9000,0xfac03803e9184,0xfa405c03eb9d4],[0x1004005006002003,28673,0x271480003e9000,0xfa425003e9184]]) (
  TL [[0x1005001007014008,24661,0xfbc63803e898d,0x27b285c09ec213],[0x101f008010020007,4101,0x27b244c03eb88f],[0x100201600100b008,0x600c005,0x278a81009cc9c0,0xfbe62009e6987],[0x100200800100b014,0x700c005,0xfbe60803ef980,0x27ae82c03ef984],[0x101604900100801c,0x601300501a,0xfac60803f0181,0xfc061003e9183],[0x100800d001007004,84025346],[0x501600101e008],[0x104b001013020008,0x600501a]]))) (TN (TN (
  TL [[0x101200d005002004,0x2a00c009008029,0xfc070c03e89c0,0x274e81803ee9c5,0xfc066003e898b],[0x101200d00b011004,0x902902d,0x272660409d4180,0xfa250c03f0142,0x275261003ef144,0x275632009d51c7,0xfc002c09d61c9,0x275c53c09d688d,0x275e64403ee950,0x276064c03ee952],[0x100200100d012004,0x2e013005008011,10304004],[0x100201100100d004,0x1202f015005014,10306052],[0x1008007001012011,0x6030005,0xfa201003e8980,0xfbc73809d4a04,0xfa205003e89d2,10324244],[0x202b00d004,0xfbc62c09d5204,4129173],[0x102200800700d004,2,10314243],[0x100c005032001004,13,0xfa465403e898b]]) (
  TL [[0x101e002007008004,16830469],[0x600100d017004,0xfac70c09cba01,0x279e81009e7203,0x27a081403ee9c5],[0x100501401100d004,0x1200102f015,0x27a244809e0a04],[0x1005001004051014,6,0x27a460409cc180,0xfae74009e1984,4110807],[0x101500501c00d004,1],[0x101402f01e00d004,4101],[0x102f001004052020,0x6005014,0xfae60803ee980,0xfba61003ee983,0xfae23403e8985,4098192],[0x1002008010020007,0x100500400b053]])) (
  TL [[0x100400900200800a,0x1300d007,0xfa453c09d39c1],[0x100a00d005009004,0xc008046002,0x275080409c7200,0x277e33809c9a02,10354963],[0x100d00a004005009,70,0x271e80009c6180,0xfa450809e09c1,0x278472003ec144,0x278823009e184b,0xfba54003e914f,4112722],[0x100400b00200a009,0x700c00d,0x272080003e9000,0xfa460803f01c1,0xfa474c03e9183,4100566],[0x100400b00d00a009,0x700c008,0x278481c03e89c1,0xfa464c03e9192],[0x1002008005009007,0x100d01000400b02a,10,0xfbc70409c8a00],[0x100a007008009005,16,0x272480009c6980,0x275270403e8941,0xfa253003ef14b,0xfa453c03ef00d],[0x102c00200500b008,10,0x278a80403ee1c0,0x277e62003ef987,0xfca66803f29cf]])))
noncomputable def s43_h8 (i : Nat) : List Nat := s43_hT8.get [] i
noncomputable def s43_chk8 (j : Nat) : Bool := stOKF false s43_T s43_t 7 81 s43_st7 (s43_st8 j) (s43_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C8_0 : sp s43_chk8 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C8_1 : sp s43_chk8 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C8_2 : sp s43_chk8 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C8_3 : sp s43_chk8 16 96 := span_ok (by decide +kernel)
private theorem s43_C8 : sp s43_chk8 112 0 := (range_split s43_C8_0 (range_split s43_C8_1 (range_split s43_C8_2 s43_C8_3)))
theorem s43_I8 : LevelNF false s43_T 8 112 s43_st8 := levelStepF s43_B s43_W s43_I7 s43_C8
noncomputable def s43_stT9 : BTree (Nat × Nat) := TN (TN (
  TL [(0x600300e002001,0x43042018),(0x6003002001082,0x43042018),(0x6045003002001,0x43042018),(0x6003002001085,0x43042018),(0x3a006003002001,0x43042018),(0x35006003002001,274498),(0x18006003002001,0x43087042),(0x18006003002001,401474)]) (
  TL [(0x18006003002001,0x43058042),(0x18006003002001,380994)])) (
  TL [(0x600a003002001,0x43042018),(0x1800600a002001,274498),(0x2d006003002001,0x43042018),(0x18006003002001,0x4304d042),(0x18006003002001,274509),(0x6003059002001,0x43042018),(0x63006003002001,0x43042018),(0x18006003002001,0x43057042)])
noncomputable def s43_st9 (i : Nat) : List Nat := getW swAt (s43_stT9.get (0,0) i)
noncomputable def s43_hT9 : BTree (List Nat) := TN (TN (
  TL [[0x1018005002009001,0x1a00b00a,0xfa450c03e8942,0x271461009c49c3,0xfb051409c5a04,0x271a82009c61c8,0x271e72c09c71c9,0xfa203409c820b,0xfa403809c89cd,0xfb054009c91ce,0x272814809c99d0,0x272c55009ca952,10271063],[0x100701300800b002,0x400a00601f016,0x273280409cc1c1,0x273680c09cd1c3,0x273a81409ce204,0xfc053809cf18d,0x274066009cf990],[0x102900200401100b,0x101901a00d01f012,6,0xfc050c03e8940,0x274481009d0984,0x274661803ee945,0x272262009d2187,0xfbc52c03f0149,0x274c73809d298b,0xfc004809d39d0,0x275225009d41d2,0xfba55c09d51d4,10312088],[0x100d004008014002,0x100601a007013039,0x1d03a03400a,0x275a80409d61c1,0x275e80809d71c2,0x276271409d8204,0x276663409d9205,10330512],[0x103e005002008003,0x100c01300b03f006,40985,0x271270003e9140,0x276a61003f0141,0xfac51c09db186,0xfa452009db987,0xfa452409dc188,0x277262c09c9189,0x277463403eb14d,0x275063803e914e,0x277865409dd9d4,0x277c75c09de897,10353048],[0x4802a00a002009,0x271670009c5140,0x274470409d0941,0x278051009da942,0x278451809e0985,0x278851c09e1986,0x278c52409e2948,0x279012c09e3989,0x279413009e494b,0x279853409e594c,0x279c53c09e684f,0x27a064409e7950,0x27a464c09e8952],[0x104c00200700800c,0x101002d00101301b,0x601a02200b03b,0xfba50403ec140,0x27a661809e0183,0x27a861c03ee947,0x27aa62803f0148,0xfbc53409c998b,0x275464009eb18f,0x277c65009eb993,10404245],[0x100600200900100a,46,0x276c50809d1941,0x27a651009e0983,0x27b452c09ec84b,0x27b854009ed94d]]) (
  TL [[0x102004b00800c007,0x101001900101f013,0x600b02d002,0xfba50409cb940,0x279e60c09dd982,0x277c61409eb984,0xfba51c09ee186,0xfae52009f3987,0x27d062c09f518a,0x27ec64003f014d,10469781],[0x103301a00900100a,6,0x275650409d0041,0x27a060c09de142,0x27ea52c09ec144,0x27f054009fb94d]])) (
  TL [[0x100a005009004001,0x1a02f00201f00b,0x273c20409c6180,0x272260809d2181,0x278461003eb143,0x27ba33803ee945,0x27be74009ef1ce,0x27c074803eb012,0xfba55c09f09d4],[0xa02f005009001,0x27c410409c6980,0x276610809f1941,0x278660c09db942,0x27c812c09ea144,0x27cc53409f294b,10434896],[0x1053005009014001,0xc00b00200a,0xfc000409c7180,0x277060803e9142,0x272460c03e9143,0xfc051409e2184,0xfac53803eb14d,0xfc054009f018e,0xfae55c03eb954,10437079],[0x1008005009007001,0x101f00c00200a019,26,0xfbc50409c7980,0x27aa61009e3183,0xfbc53409c9985,0x27c264009f498f,0x27d065009f5193],[0xa005009001,0x273e10409c8180,0x276810809d2941,0x278e60c09dc942,0x27d851009f5844,0x27dc52c09f684b,0x27e053409f784d,0x27e454009f8850],[0x101300101400b008,0x100601f005016002,106506,0x27e660409ca140,0x27b261809e4184,0x27ba62009fa187,10447243],[0x101604901c00b004,0x100c01d00d00201a,184326,0x274c60409ca940,0x277460803eb142,0x279261009d4183,0x27b461803ef145,0xfac52009ef187,0xfbc52c09f0189,0xfc055009f718b,0x27ec75c09fa995],[0x100702d00800b004,0x100200d01600c01e,0x601a019022,0x274e60409cb140,0x27ac61009e6183,0x27b661809d5185,0xfc052009ef987,0x27c262c09f498a,0x27ee65409fb194]])
noncomputable def s43_h9 (i : Nat) : List Nat := s43_hT9.get [] i
noncomputable def s43_chk9 (j : Nat) : Bool := stOKF false s43_T s43_t 8 112 s43_st8 (s43_st9 j) (s43_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C9 : sp s43_chk9 18 0 := span_ok (by decide +kernel)
theorem s43_I9 : LevelNF false s43_T 9 18 s43_st9 := levelStepF s43_B s43_W s43_I8 s43_C9
noncomputable def s43_stT10 : BTree (Nat × Nat) := 
  TL [(0x18006003002001,274498)]
noncomputable def s43_st10 (i : Nat) : List Nat := getW swAt (s43_stT10.get (0,0) i)
noncomputable def s43_hT10 : BTree (List Nat) := 
  TL [[0x101900a045009001,72,0x271410409c4940,0x271810809c5941,0x271c60c09c6942,0x272061409c7944,0x272461809c8946,0x272852409c9947,0x272c12c09ca989,0x273053409cb94b,0x273464409cc950]]
noncomputable def s43_h10 (i : Nat) : List Nat := s43_hT10.get [] i
noncomputable def s43_chk10 (j : Nat) : Bool := stOKF false s43_T s43_t 9 18 s43_st9 (s43_st10 j) (s43_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C10 : sp s43_chk10 1 0 := span_ok (by decide +kernel)
theorem s43_I10 : LevelNF false s43_T 10 1 s43_st10 := levelStepF s43_B s43_W s43_I9 s43_C10
theorem s43_L : LowN false s43_R s43_T 11 := lowSearchF s43_B s43_I10 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 10 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 72340241557688595 72340533615464791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 11 := s43_L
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
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11) : False := by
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
      have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨127,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit127] at h2; exact Bool.noConfusion h2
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
        exact excludes (u:=false) (L:=11) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩], 18⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_95843__k12_aux

theorem PEqualNP.Outside.V_meta_95843__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334441922245009512767376268422484311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334441922245009512767376268422484311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_95843__k12_aux.upper, PEqualNP.Outside.V_meta_95843__k12_aux.lower⟩
