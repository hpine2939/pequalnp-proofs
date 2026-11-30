import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95014__k12_aux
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
  TL [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff00ff00ff00ff00,dup64 0xffff0000ffff0000,dup64 0xeae0eae0eae0eae0,dup64 0xffffffff00000000,dup64 0xeec0eec0eec0eec0]) (
  TL [dup64 0x88aa88aa88aa88aa,dup64 0x3300330033003300,dup64 0xeeeeaaaaeeeeaaaa,dup64 0xf000f0f0f0f0f0,dup64 0xfcfcf0f0fcfcf0f0,dup64 0xaa00aaaaaaaaaa,dup64 0xffccccccffcccccc,dup64 0xcc00cccccccccc])) (TN (
  TL [dup64 0xf0f0f0faaaaaaaa,dup64 0xaaaaaaaaff00ff00,dup64 0xccccaaaaccccaaaa,dup64 0xffff00ffffff0000,dup64 0xff000000ff0000,dup64 0xccccccccf0f0f0f0,dup64 0xfff0ff50fff0ff50,dup64 0xf000f00af00af00]) (
  TL [dup64 0xf0f0f0f0a0a0a0a0,mk128 0xeeeeeeeeeeeeeeee 0xcccccccccccccccc,mk128 0xfafafafafafafafa 0xf0f0f0f0f0f0f0f0,mk128 0xffffffffaaaaaaaa 0xffffffff00000000,mk128 0xaaaaaaaaaaaaaaaa 0,dup64 0xc0c00000c0c00000,dup64 0xc0c0c0c000000000,mk128 0xc0c0c0c0c0c0c0c0 0]))) (TN (TN (
  TL [dup64 0xffffffff33003300,dup64 0xcc00cc00cc00cc,dup64 0xee00ee00ee00ee00,dup64 0xffffffff0000ff00,dup64 0xeeeeeeee,dup64 0xccc8ccc8ccc8ccc8,dup64 0xfe00fe00fe00fe,dup64 0xeeee0000eeee0000]) (
  TL [mk128 0xeeeeeeeeeeeeeeee 0,mk128 0xffffffffeeeeeeee 0,dup64 0xecececec00000000,mk128 0xecececececececec 0,dup64 0xececececcccccccc,mk128 0xffffffffa0a0a0a0 0,dup64 0xffffffffc8c8c8c8,dup64 0xccccccccc8c8c8c8])) (
  TL [dup64 0xecececececececec,dup64 0x4c4c4c4c4c4c4c4c,dup64 0xc8c8c8c8c8c8c8c8,dup64 0xfa00fa00fa00fa,dup64 0xdcdcdcdcdcdcdcdc,dup64 0x8c8c8c8c8c8c8c8c,dup64 0xf5f50000f5f50000,dup64 0xffaaffaaffaaffaa]))) (TN (TN (TN (
  TL [dup64 0xff80ff80ff80ff80,dup64 0x4ccc4ccc4ccc4ccc,dup64 0xaf00af00af00af00,dup64 0x3f003f003f003f00,dup64 0xf8f0f8f0f8f0f8f0,dup64 0x2aaa2aaa2aaa2aaa,dup64 0xaa22aa22aa22aa22,dup64 0xffff8888ffff8888]) (
  TL [dup64 0xaaaaaaaaaaaa,dup64 0xffffcccccccccccc,dup64 0xf0f0f0f0f0f0000,dup64 0xcccccccccccc0000,dup64 0xffff0000,mk128 0xffffffffffffffff 0,dup64 0xf0f0f000f0f0f0,dup64 0xaaaa0000aaaa])) (TN (
  TL [dup64 0xaaa0aaa0aaa0aaa,dup64 0x8800880088008800,dup64 0xfcccfcccfcccfccc,dup64 0x88008800880088,dup64 0xccc0ccc0ccc0ccc,dup64 0x8888888888888888,dup64 0xfafafafafafafafa,dup64 0xffccffccffccffcc]) (
  TL [mk128 0xfffffffff0f0f0f0 0xf0f0f0f0f0f0f0f0]))) (TN (TN (
  TL [dup64 0xffffffff0a0a0a0a,dup64 0xafafafaf00000000,dup64 0xffffffffc0c0c0c0,dup64 0x3f3f00003f3f0000,dup64 0xc0f0c0f0c0f0c0f0,dup64 0xffffaa00ffffaa00,dup64 0x3f3f3f3f00000000,dup64 0x3c3c3c3c3c3c3c3c]) (
  TL [mk128 0xeeeeeeee00000000 0xaaaaaaaa00000000,mk128 0xfc00fc00fc00fc00 0xf000f000f000f000,mk128 0xfcfc0000fcfc0000 0xf0f00000f0f00000,mk128 0xfcfcfcfc00000000 0xf0f0f0f000000000,dup64 0xfcfccccccccccccc,mk128 0xffffffffffffffff 0xf0f0f0f000000000,mk128 0xfcfcfcfccccccccc 0xcccccccccccccccc,dup64 0xcccc888888888888])) (
  TL [dup64 0xf0f0f0f000000000,dup64 0xcccc8888cccc8888,dup64 0xff00f000ff00f0,dup64 0xaaaaa0a0aaaaa0a0,dup64 0xf0f0a0a0f0f0a0a,dup64 0xff00aa00ff00aa,dup64 0xffff0000aaaa0000,dup64 0xffffaaaa])))) (TN (TN (TN (TN (
  TL [dup64 0xffffaaaaaaaa0000,dup64 0xffff00fff0f00000,dup64 0xffffffffaaaa0000,dup64 0xffffaaaaf0f00000,dup64 0xffff00ffaaaa0000,dup64 0xffffffff00ff0000,dup64 0xffffffff33330000,dup64 0xffff00ff33330000]) (
  TL [dup64 0xaaaa2222aaaa2222,dup64 0xaaaaaaaaffaaffaa,dup64 0xaaaa00aaaaaa00aa,dup64 0xccccccccffccffcc,dup64 0xcccc00cccccc00cc,dup64 0xffffffff0000cccc,dup64 0xffff000000ff0000,dup64 0x3333333300000000])) (TN (
  TL [dup64 0xee00aa00ee00aa,dup64 0xff00ffff00ff00,dup64 0xff00ffcccccccc,dup64 0xfff0ffc0fff0ffc0,dup64 0xf000f003f003f00,dup64 0xffff3333ffff0000,dup64 0xff00aa00aa00aa,dup64 0xffffaaaaaaaaaaaa]) (
  TL [mk128 0xffffffffcccccccc 0,mk128 0xeeeeeeeeeeeeeeee 0xaaaaaaaaaaaaaaaa,mk128 0xfcfcfcfcfcfcfcfc 0xf0f0f0f0f0f0f0f0,mk128 0xffffffffcccccccc 0xffffffff00000000,mk128 0xf0f0f0f0f0f0f0f0 0,dup64 0xf0f0000000000000,dup64 0xfafafafaaaaaaaaa,mk128 0xf0f0f0f000000000 0]))) (TN (TN (
  TL [dup64 0xeeeeeeee00000000,dup64 0xeeee0000eeee,dup64 0xffd0ffd0ffd0ffd0,dup64 0x2f002f002f002f00,dup64 0xf2f0f2f0f2f0f2f0,dup64 0xaa2aaa2aaa2aaa2a,dup64 0xf000f000f000f0,dup64 0xff40ff40ff40ff40]) (
  TL [dup64 0xaaaaaaaaa8a8a8a8,dup64 0xff00ff00fc00fc00,dup64 0xffff0000fcfc0000,mk128 0xfffffffffcfcfcfc 0,dup64 0xeeeeaaaa00000000,mk128 0xeeeeaaaaeeeeaaaa 0,dup64 0xfc00f000fc00f000,dup64 0xfcfcf0f000000000])) (
  TL [dup64 0xcc44cc44cc44cc44,dup64 0xbabababababababa,dup64 0x8a8a8a8a8a8a8a8a,dup64 0x5500550055005500,dup64 0xaeaeaeaeaeaeaeae,dup64 0xa0f0a0f0a0f0a0f0,dup64 0xddccddccddccddcc,dup64 0x88cc88cc88cc88cc]))) (TN (TN (TN (
  TL [dup64 0xeaeaeaeaeaeaeaea,dup64 0xaa00aa00aa00aa00,dup64 0xee00ee00ee00ee,dup64 0xf3f0f3f0f3f0f3f0,dup64 0xc0c0c0c0c0c0c0c,dup64 0xaaa0aaa0aaa0aaa0,dup64 0xeecceecceecceecc,dup64 0xeeeeeeeeeeeeeeee]) (
  TL [dup64 0xff000000f0000000,mk128 0xff00ff00f000f000 0,dup64 0xffffffff80808080,mk128 0xffffffffffffffff 0x8888888888888888,dup64 0xf8f8f0f0f8f8f0f0,dup64 0xffffffff88880000,dup64 0xf8f8f8f8f0f0f0f0,dup64 0xcccccccc88888888])) (
  TL [dup64 0xaa0aaa0aaa0aaa0a,dup64 0xc000c000c000c0,dup64 0xccfcccfcccfcccfc,dup64 0x22002200220022,dup64 0xcc0ccc0ccc0ccc0c,dup64 0x5050505050505050,dup64 0xa000a000a000a00,dup64 0xafaaafaaafaaafaa])) (TN (TN (
  TL [dup64 0xc0e0c0e0c0e0c0e,dup64 0xae00ae00ae00ae00,dup64 0xae00ae00ae00ae,dup64 0xcccccccc,dup64 0xeeeeeeeecccccccc,dup64 0xffffaaaaffffaaaa,dup64 0xfff0fff0ff00ff00,dup64 0xfffff0f0fffff0f0]) (
  TL [mk128 0x8888888888888888 0,mk128 0xcccccccccccccccc 0,dup64 0xffffffffeeeeeeee,dup64 0xa0a00000a0a00000,dup64 0xa0a0a0a000000000,dup64 0xffffffffa0a0a0a0,mk128 0xa0a0a0a0a0a0a0a0 0,dup64 0xfafa0000fafa0000])) (
  TL [dup64 0xcccccccc00000000,dup64 0xf0f0f0f00000000,dup64 0xff00ff0000000000,dup64 0xafafaaaaafafaaaa,dup64 0xa0a0a0a0aaaaaaaa,dup64 0xcfcfcccccfcfcccc,dup64 0xaa00aa00ff00ff00,dup64 0xddddccccddddcccc]))))) (TN (TN (TN (TN (TN (
  TL [dup64 0xfff0aa00fff0aa00,dup64 0xfff0ff00fff0ff00,dup64 0xffff00ff00000000,dup64 0xffffaaaa00000000,dup64 0xffff333300000000,dup64 0xccccc0c0ccccc0c0,dup64 0xfffff0f000000000,dup64 0xfffffffff0f00000]) (
  TL [dup64 0xcccc0000cccc0000,dup64 0xaaaa8888aaaa8888,dup64 0xf0f0f000f0f0f00,dup64 0xaaaaaa00aaaaaa00,dup64 0xf0f0c0c0f0f0c0c,dup64 0xcccccc00cccccc00,dup64 0xff00cc00ff00cc,dup64 0xaaaaaaaaeeeeeeee])) (TN (
  TL [dup64 0xaf00aa00af00aa00,dup64 0xaf00aa00af00aa,dup64 0x33cc33cc33cc33cc,dup64 0xccff0000ccff0000,dup64 0xffffffff00cc00cc,dup64 0xffff00ccffff00cc,dup64 0xccffccff00000000,dup64 0xccc0c0c0ccc0c0c0]) (
  TL [dup64 0xfffffffffcfcfcfc,dup64 0xcccc000000000000,dup64 0xffffffffcccc0000,dup64 0xeeeeeeeeaaaaaaaa,dup64 0xfcfcfcfcf0f0f0f0,mk128 0xcccccccc00000000 0,dup64 0xf0f0f0f0c0c0c0c0,dup64 0xffff0000cccc0000]))) (TN (TN (
  TL [dup64 0xcececececececece,dup64 0xff10ff10ff10ff10,dup64 0xccc4ccc4ccc4ccc4,dup64 0xaaa8aaa8aaa8aaa8,dup64 0xf0e0f0e0f0e0f0e,dup64 0xaaeeaaeeaaeeaaee,dup64 0xf1f0f1f0f1f0f1f0,dup64 0xaaa2aaa2aaa2aaa2]) (
  TL [dup64 0xff00ff00fa00fa00,dup64 0xffff0000fafa0000,mk128 0xfffffffffafafafa 0,dup64 0xffffffffcccccccc,dup64 0xffffffffc0c00000,mk128 0xffffffffffffffff 0xc0c0c0c0c0c0c0c0,mk128 0xffffffffc0c0c0c0 0xffffffff00000000,dup64 0xf0f00000f0f00000])) (
  TL [dup64 0xcc00cc00cc00cc00,dup64 0xff000000ff000000,dup64 0xa8a8a8a8a8a8a8a8,dup64 0xf0a0f0a0f0a0f0a,dup64 0xfcfcfcfcfcfcfcfc,dup64 0xcc88cc88cc88cc88,dup64 0xfc00fc00fc00fc,dup64 0xcceecceecceeccee]))) (TN (TN (TN (
  TL [dup64 0xffffffff88888888,dup64 0xfff0fff0fff0fff0,dup64 0xfff00000fff0000,dup64 0xfff0fff00000000,dup64 0xff00ff00ff00ff0,dup64 0xfaf0faf0faf0faf0,dup64 0xa0a0a0a0a0a0a0a,dup64 0xe0e0e0e0e0e0e0e0]) (
  TL [dup64 0xfcfcfcfc88888888,dup64 0xfcfcfcfccccccccc,mk128 0xffffffffaaaaaaaa 0,dup64 0xfc000000fc000000,mk128 0xfc00fc00fc00fc00 0,dup64 0xff00ff00f000f000,dup64 0xffff0000f0f00000,mk128 0xfffffffff0f0f0f0 0])) (
  TL [dup64 0xffffff00ffffff00,dup64 0xfefefefefefefefe,dup64 0xa000a000a000a,dup64 0xffeeffeeffeeffee,dup64 0xc000c000c000c,dup64 0xa000a000a000a0,dup64 0xaafaaafaaafaaafa,dup64 0x50005000500050])) (TN (TN (
  TL [dup64 0xffaa0000ffaa0000,dup64 0xff330000ff330000,dup64 0xff000000ffff0000,dup64 0xfcfc0000fcfc0000,dup64 0xfcfcfcfc00000000,dup64 0xfcfcfcfc,dup64 0xfcfc0000fcfc,dup64 0xaa20aa20aa20aa20]) (
  TL [mk128 0xffffaaaaaaaaaaaa 0,dup64 0xff00f000f000f000,mk128 0xfffff0f0f0f0f0f0 0,mk128 0xcccccccc88888888 0x8888888888888888,mk128 0xff00ff00f000f000 0xf000f000f000f000,mk128 0xffff0000f0f00000 0xf0f00000f0f00000,dup64 0x8888000088880000,dup64 0x8888888800000000])) (
  TL [dup64 0xcccccccceeeeeeee,dup64 0xcccc4444cccc4444,dup64 0xaaaaaaaafafafafa,dup64 0xaaaa0a0aaaaa0a0a,dup64 0xccccccccfcfcfcfc,dup64 0xcccc0c0ccccc0c0c,dup64 0xaaaaaaaa,dup64 0x5555555500000000])))) (TN (TN (TN (TN (
  TL [dup64 0xffff00ff00ff0000,dup64 0xccccc0c0c0c0c0c0,dup64 0xffffffffffff0000,dup64 0xfff0fff0fff0ff00,dup64 0xffff000000000000,dup64 0xf000f000f000f00,dup64 0xfffffffff000f000,dup64 0x2a2a2a2a2a2a2a2a]) (
  TL [dup64 0xff00ff00000000,dup64 0xaaffaaaaaaffaaaa,dup64 0xaa00aa00aaaaaaaa,dup64 0xccffccccccffcccc,dup64 0xcc00cc00cccccccc,dup64 0xbbbbaaaabbbbaaaa,dup64 0x88888888aaaaaaaa,dup64 0xcccc0000ffff0000])) (TN (
  TL [dup64 0xcccccccccccc,dup64 0xaaaaaaaaaaaa0000,dup64 0xff00ff00ff0000,dup64 0xf000f000f00ff00,dup64 0xf000f000f000f000,dup64 0x8080808080808080,dup64 0xf8f8f8f8f8f8f8f8,dup64 0x808080808080808]) (
  TL [dup64 0xaaaaaaaaa0a0a0a0,dup64 0xccccccccc0c0c0c0,mk128 0xfafafafafafafafa 0xaaaaaaaaaaaaaaaa,mk128 0xfcfcfcfcfcfcfcfc 0xcccccccccccccccc,mk128 0xfffffffff0f0f0f0 0xffffffff00000000,dup64 0xfffff0f0f0f0f0f0,mk128 0xffffffffaaaaaaaa 0xaaaaaaaaaaaaaaaa,mk128 0xffffffffcccccccc 0xcccccccccccccccc]))) (TN (TN (
  TL [dup64 0xbf00bf00bf00bf00,dup64 0xfbf0fbf0fbf0fbf0,dup64 0x2a222a222a222a22,dup64 0x5a5a5a5a5a5a5a5a,dup64 0xffffffff50505050,dup64 0xafaf0000afaf0000,dup64 0xc4c4c4c4c4c4c4c4,dup64 0xffff0a0affff0a0a]) (
  TL [mk128 0xfcfcf0f0fcfcf0f0 0,mk128 0xeeeeeeeeaaaaaaaa 0,dup64 0xfc00fc00f000f000,dup64 0xfcfc0000f0f00000,mk128 0xfcfcfcfcf0f0f0f0 0,mk128 0xfcfcfcfcf0f0f0f0 0xf0f0f0f0f0f0f0f0,dup64 0xaaaaaaaa88888888,mk128 0xffffffff00000000 0])) (
  TL [dup64 0xeeeecccceeeecccc,dup64 0xf000f00ff00ff00,dup64 0xfafaaaaafafaaaaa,dup64 0xa0a0a0aaaaaaaaa,dup64 0xfcfcccccfcfccccc,dup64 0xc0c0c0ccccccccc,dup64 0xf0f0000ffff0000,dup64 0xaaaaaaaa00000000]))) (TN (TN (TN (
  TL [dup64 0xffffffffaa00aa00,dup64 0xe0e0e0e0e0e0e0e,dup64 0xc0c0c0c0c0c0c0c0,dup64 0xccc0ccc0ccc0ccc0,dup64 0xfff00000fff00000,dup64 0xff50ff50ff50ff50,dup64 0xaa00aa00aa00aa,dup64 0xffc0ffc0ffc0ffc0]) (
  TL [mk128 0xf8f8f8f8f8f8f8f8 0xf0f0f0f0f0f0f0f0,mk128 0xffffffff88888888 0xffffffff00000000,dup64 0xfc00fc00fc00fc00,mk128 0xfcfcfcfcfcfcfcfc 0,dup64 0xfe00fe00fe00fe00,dup64 0xfefe0000fefe0000,dup64 0xfefefefe00000000,mk128 0xfefefefefefefefe 0])) (
  TL [dup64 0x404040404040404,dup64 0xa0aaa0aaa0aaa0aa,dup64 0xc000c000c000c00,dup64 0xcfcccfcccfcccfcc,dup64 0x44004400440044,dup64 0xbb00bb00bb00bb00,dup64 0x4444444444444444,dup64 0xa0a0a0a0a0a0a0a0])) (TN (TN (
  TL [dup64 0xffffaaaaffff0000,dup64 0xffffffffaaaaaaaa,dup64 0xfffffffff0f0f0f0,dup64 0xfffff0f0ffff0000,dup64 0xf0f0f0ff0f0f0f0,dup64 0xaaaa0000aaaa0000,dup64 0xff00aa00ff00aa00,dup64 0xaaaaaaaacccccccc]) (
  TL [dup64 0xfafafafa00000000,dup64 0xfffffffffafafafa,mk128 0xfafafafafafafafa 0,dup64 0xfafaf0f0fafaf0f0,dup64 0xaaaa000000000000,dup64 0xfafafafaf0f0f0f0,mk128 0xaaaaaaaa00000000 0,mk128 0xffffffffffffffff 0xaaaaaaaa00000000])) (
  TL [dup64 0x88888888cccccccc,dup64 0xf0f00000f0f0000,dup64 0xffffccccffffcccc,dup64 0xeeaaeeaaeeaaeeaa,dup64 0x22aa22aa22aa22aa,dup64 0xaa88aa88aa88aa88,dup64 0xf0c0f0c0f0c0f0c,dup64 0xbbaabbaabbaabbaa])))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s26_T : Nat := dup64 0xeac8eac0eac8eac0
def s26_R : List Nat := [0, 1, 2, 3, 4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 0, SliceN true s26_R s26_T (s26_zAt i) := by omega
noncomputable def s26_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s26_cutAt (i : Nat) : CutV := mkCutF true s26_zAt (s26_cAt i)
noncomputable def s26_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s26_permAt (_ : Nat) : List Nat := []
noncomputable def s26_t : FTabs := ⟨0, s26_cutAt, [(6,64),(9,512),(19,524288),(7,128)], 0, s26_kwAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st3 (_ : Nat) : List Nat := []
theorem s26_I3 : LevelNF true s26_T 3 0 s26_st3 := by intro j hj; omega
noncomputable def s26_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s26_st4 (i : Nat) : List Nat := getW swAt (s26_stT4.get (0,0) i)
noncomputable def s26_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s26_h4 (i : Nat) : List Nat := s26_hT4.get [] i
noncomputable def s26_chk4 (j : Nat) : Bool := stOKF true s26_T s26_t 3 0 s26_st3 (s26_st4 j) (s26_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C4 : sp s26_chk4 1 0 := span_ok (by decide +kernel)
theorem s26_I4 : LevelNF true s26_T 4 1 s26_st4 := levelStepF s26_B s26_W s26_I3 s26_C4
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchF s26_B s26_I4 (by omega) (by decide +kernel)

def s39_T : Nat := dup64 0xeee0eae0eee0eae0
def s39_R : List Nat := [0, 1, 2, 3, 4]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s39_Y : ∀ i < 0, SliceN true s39_R s39_T (s39_zAt i) := by omega
noncomputable def s39_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s39_cutAt (i : Nat) : CutV := mkCutF true s39_zAt (s39_cAt i)
noncomputable def s39_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s39_permAt (_ : Nat) : List Nat := []
noncomputable def s39_t : FTabs := ⟨0, s39_cutAt, [(5,32),(6,64),(9,512),(21,2097152),(22,4194304),(25,33554432)], 0, s39_kwAt, 0, s39_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s39_W : FTabsP true s39_R s39_T s39_t :=
  ⟨cutsGoodF s39_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s39_T (s39_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s39_T (s39_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s39_st3 (_ : Nat) : List Nat := []
theorem s39_I3 : LevelNF true s39_T 3 0 s39_st3 := by intro j hj; omega
noncomputable def s39_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s39_st4 (i : Nat) : List Nat := getW swAt (s39_stT4.get (0,0) i)
noncomputable def s39_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s39_h4 (i : Nat) : List Nat := s39_hT4.get [] i
noncomputable def s39_chk4 (j : Nat) : Bool := stOKF true s39_T s39_t 3 0 s39_st3 (s39_st4 j) (s39_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s39_C4 : sp s39_chk4 1 0 := span_ok (by decide +kernel)
theorem s39_I4 : LevelNF true s39_T 4 1 s39_st4 := levelStepF s39_B s39_W s39_I3 s39_C4
theorem s39_L : LowN true s39_R s39_T 5 := lowSearchF s39_B s39_I4 (by omega) (by decide +kernel)

def s28_T : Nat := dup64 0xeac8eac8eac8eac8
def s28_R : List Nat := [0, 1, 2, 3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 0, SliceN true s28_R s28_T (s28_zAt i) := by omega
noncomputable def s28_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
noncomputable def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s28_permAt (_ : Nat) : List Nat := []
noncomputable def s28_t : FTabs := ⟨0, s28_cutAt, [(3,8),(6,64),(9,512)], 0, s28_kwAt, 0, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s28_st2 (_ : Nat) : List Nat := []
theorem s28_I2 : LevelNF true s28_T 2 0 s28_st2 := by intro j hj; omega
noncomputable def s28_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s28_st3 (i : Nat) : List Nat := getW swAt (s28_stT3.get (0,0) i)
noncomputable def s28_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s28_h3 (i : Nat) : List Nat := s28_hT3.get [] i
noncomputable def s28_chk3 (j : Nat) : Bool := stOKF true s28_T s28_t 2 0 s28_st2 (s28_st3 j) (s28_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C3 : sp s28_chk3 1 0 := span_ok (by decide +kernel)
theorem s28_I3 : LevelNF true s28_T 3 1 s28_st3 := levelStepF s28_B s28_W s28_I2 s28_C3
theorem s28_L : LowN true s28_R s28_T 4 := lowSearchF s28_B s28_I3 (by omega) (by decide +kernel)

def s38_T : Nat := dup64 0xeee0eae0eae0eac0
def s38_R : List Nat := [0, 1, 2, 3, 4, 5]
def s38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,5,37)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_S0 : SliceN true s38_R s38_T (dup64 0xffff0000ffff,5,[0, 2, 1, 3, 5]) := mkSlice (w:=0) s38_B s26_B s26_L (by decide +kernel)
theorem s38_S1 : SliceN true s38_R s38_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s38_B s39_B s39_L (by decide +kernel)
theorem s38_S2 : SliceN true s38_R s38_T (dup64 0xffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s38_B s39_B s39_L (by decide +kernel)
theorem s38_S3 : SliceN true s38_R s38_T (dup64 0xffffffff,5,[0, 2, 1, 3, 4]) := mkSlice (w:=0) s38_B s26_B s26_L (by decide +kernel)
theorem s38_S4 : SliceN true s38_R s38_T (dup64 0xffff00000000,4,[0, 2, 1, 3]) := mkSlice (w:=32) s38_B s28_B s28_L (by decide +kernel)
theorem s38_S5 : SliceN true s38_R s38_T (dup64 0xffff0000,4,[0, 2, 1, 3]) := mkSlice (w:=16) s38_B s28_B s28_L (by decide +kernel)
def s38_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff,5,[0,2,1,3,5])
  | 1 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | 2 => (dup64 0xffffffff00000000,5,[0,1,2,3,4])
  | 3 => (dup64 0xffffffff,5,[0,2,1,3,4])
  | 4 => (dup64 0xffff00000000,4,[0,2,1,3])
  | 5 => (dup64 0xffff0000,4,[0,2,1,3])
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
  | 1 => [4]
  | 2 => [1,2,0,1]
  | 3 => [1,2,4,0,1]
  | _ => []
noncomputable def s38_t : FTabs := ⟨6, s38_cutAt, [(6,64),(9,512),(21,2097152),(37,0x2000000000),(58,0x400000000000000),(7,128),(11,2048),(14,16384),(13,8192),(25,33554432),(22,4194304),(38,0x4000000000),(41,0x20000000000),(27,0x8000000),(53,0x20000000000000),(46,0x400000000000),(30,0x40000000),(43,0x80000000000),(54,0x40000000000000),(57,0x200000000000000),(45,0x200000000000),(29,0x20000000),(39,0x8000000000),(23,8388608)], 0, s38_kwAt, 4, s38_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s38_W : FTabsP true s38_R s38_T s38_t :=
  ⟨cutsGoodF s38_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s38_T (s38_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s38_T (s38_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s38_st3 (_ : Nat) : List Nat := []
theorem s38_I3 : LevelNF true s38_T 3 0 s38_st3 := by intro j hj; omega
noncomputable def s38_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0x7005004006002,0),(0x7005003008001,0),(0x7009003002001,0),(0xb00a003002001,0),(0xc00a003002001,0),(0xd00a003002001,0),(0x700a00300e001,0),(0xf00a003002001,0)]) (
  TL [(0x18004003002001,0),(0x19004003002001,0),(0x1b00400301a001,0),(0x1d01c003002001,0)])) (
  TL [(0x1000400300e001,0),(0x11004003002001,0),(0x12004003002001,0),(0x1300400300e001,0),(0x14004003002001,0),(0x15004003002001,0),(0x1600400300e001,0),(0x1700400300e001,0)])
noncomputable def s38_st4 (i : Nat) : List Nat := getW swAt (s38_stT4.get (0,0) i)
noncomputable def s38_hT4 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[]])) (
  TL [[],[],[],[],[],[],[],[]])
noncomputable def s38_h4 (i : Nat) : List Nat := s38_hT4.get [] i
noncomputable def s38_chk4 (j : Nat) : Bool := stOKF true s38_T s38_t 3 0 s38_st3 (s38_st4 j) (s38_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C4 : sp s38_chk4 20 0 := span_ok (by decide +kernel)
theorem s38_I4 : LevelNF true s38_T 4 20 s38_st4 := levelStepF s38_B s38_W s38_I3 s38_C4
noncomputable def s38_stT5 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x500300200101e,31),(0x5004003002020,7),(0x5021003002001,7),(0x5004003001022,7),(0x5003002023001,7),(0x5003002001024,7),(0x5004025002001,7),(0x5004003002026,7)]) (
  TL [(0x4003002001074,124),(0x400300200107d,5),(0x7f00300200107e,7),(0x400300200107e,12),(0x4003002080001,5),(0x400300200107e,13),(0x4003002001081,5),(0x400300e00107e,7)])) (
  TL [(0x5004003002050,7),(0x3051048002001,4),(0x3002001052045,4),(0x5053003002001,7),(0x5003002001054,7),(0x5004055002001,7),(0x5004003002056,7),(0x5004031002057,7)])) (TN (TN (
  TL [(0x5040003002001,7),(0x5004003038027,7),(0x502a003002001,65),(0x5003043001042,7),(0x502a003002001,68),(0x500400200103a,7),(0x500400303c036,7),(0x5030002001033,7)]) (
  TL [(0x4003002001092,5),(0x4003002001093,5),(0x5094003002001,7),(0x5003002001095,7),(0x4003002001085,13),(0x4003002001085,11),(0x4003002001074,150),(0x4003002001074,132)])) (
  TL [(0x5003002024020,7),(0x5003002001024,99),(0x3002001064024,7),(0x5002065001024,7),(0x500402e002001,57),(0x4003031002064,7),(0x5004003002020,99),(0x4003002064020,7)]))) (TN (TN (TN (
  TL [(0x500403000202f,7),(0x502a002001024,7),(0x502a004031002,7),(0x5004030002032,7),(0x5003002032033,7),(0x5004034002001,7),(0x5004002036035,7),(0x502a003037001,7)]) (
  TL [(0x84004003002001,122),(0x7f003002001085,7),(0x4003002001085,12),(0x5087003002001,7),(0x5003002001088,7),(0x5003002089001,7),(0x500300200108a,7),(0x500300200108b,7)])) (
  TL [(0x500400200105c,7),(0x503e003002001,93),(0x3e00300205e001,7),(0x503e003002032,7),(0x5003002023001,93),(0x300205e023001,7),(0x500400305f020,7),(0x60004003002001,97)])) (TN (
  TL [(0x404800200103a,7),(0x400200103a045,5),(0x500404900103a,7),(0x504a003002001,7),(0x500400304b001,7),(0x5003002001033,7),(0x3d00400303c001,7),(0x3043002001045,5)]) (
  TL [(0x6900300200103f,7),(0x6d06c003002001,4),(0x300200106f06e,4),(0x5004003002070,7),(0x5004002001071,7),(0x6a00300200103f,7),(0x6b00300200103f,7),(0x5003002072001,7)])))) (TN (TN (TN (TN (
  TL [(0x5004003002027,7),(0x28004003002001,41),(0x502a003002001,31),(0x300200102c02b,4),(0x500300200102d,7),(0x500400200102d,7),(0x500402e002001,7),(0x502a002023001,7)]) (
  TL [(0x400300200107e,15),(0x4003002082001,5),(0x400300200107e,11),(0x4003002083001,7),(0x84004003002001,123),(0x400300e001085,7),(0x4003002001085,15),(0x4003086002001,5)])) (
  TL [(0x5058003002001,7),(0x5003002059001,7),(0x500405a002001,7),(0x500400300205b,7),(0x500303700101e,7),(0x500300200101e,57),(0x500300200101e,65),(0x500300200101e,68)])) (TN (TN (
  TL [(0x3d004003002036,7),(0x4030002001045,5),(0x500402e002036,7),(0x5004003046001,7),(0x5003002001047,7),(0x5004003002036,7),(0x504300200103a,7),(0x500200103a033,7)]) (
  TL [(0x500400301a001,7),(0x5003002001097,7),(0x98004003002001,27),(0x4003002001099,27),(0x400300200109a,29),(0x400300200109b,29),(0x501c003002001,7),(0x500300200109c,7)])) (
  TL [(0x66004003002001,57),(0x3002001067064,4),(0x5004003001068,7),(0x69003002001032,7),(0x5004002001068,7),(0x500300204e032,7),(0x6a003002001032,7),(0x6b003002001032,7)]))) (TN (TN (TN (
  TL [(0x5004003038020,7),(0x502a003002001,57),(0x500403b00103a,7),(0x500303c001032,7),(0x3d003002001032,7),(0x503e003002001,7),(0x500303c00103f,7),(0x3d00300200103f,7)]) (
  TL [(0x5004034002001,65),(0x403408c002001,7),(0x5004003002027,141),(0x6a004003002027,7),(0x8e004003002001,141),(0x308f08c002001,4),(0x5004003090001,7),(0x5003002001091,7)])) (
  TL [(0x300206205e001,4),(0x500403100202f,7),(0x500402e037001,7),(0x5040003002020,7),(0x5040003002001,99),(0x40003002001064,7),(0x5003037001042,7),(0x5003031002024,7)])) (TN (
  TL [(0x504000303c001,7),(0x500400300204c,7),(0x500400200104d,7),(0x500400303c001,7),(0x3048002001033,7),(0x3002001033045,5),(0x500300204e033,7),(0x500404f002001,7)]) (
  TL [(0x5003002001073,7),(0x4003075001074,5),(0x7600a003002001,7),(0x77003002001074,5),(0x7800a003002001,7),(0x79004003002001,122),(0x4003002001074,121),(0x79004003002001,123)]))))
noncomputable def s38_st5 (i : Nat) : List Nat := getW swAt (s38_stT5.get (0,0) i)
noncomputable def s38_hT5 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[0,10355716],[],[0,0x275681009d1a01],[0,0x275a81009d3a01],[],[0,0x276681009cba01],[],[0,0x276a81009c9a01]])) (
  TL [[],[],[],[],[],[],[],[]])) (TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[],[0,10375684],[0,10381828],[0,10386436],[0,10374148]])) (
  TL [[],[],[],[],[],[],[],[]]))) (TN (TN (TN (
  TL [[],[],[0,10242310],[0,10242561],[],[],[],[0,10250502]]) (
  TL [[0,0x277a43809e410d],[0,10369540],[0,10351108],[],[],[],[],[]])) (
  TL [[],[],[],[],[],[],[],[]])) (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[],[],[],[],[]])))) (TN (TN (TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[0,0x277481009cda01],[],[0,0x277a81009cfa01],[],[0,0x276243809e1108],[0,10357252],[0,10326532],[]])) (
  TL [[],[],[],[],[],[],[],[]])) (TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[0,10390030],[],[0,0x275a43809e990c],[0,10386436],[0,0x275a81009eba01],[0,10381828],[0,10397966],[]])) (
  TL [[],[],[],[],[],[],[],[]]))) (TN (TN (TN (
  TL [[],[0,10260749],[],[0,10250753],[0,10258947],[],[],[]]) (
  TL [[],[],[],[],[],[],[],[]])) (
  TL [[],[],[],[],[],[],[],[]])) (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[0,10273796],[0,0x273243809c890c],[0,10286084],[0,0x274a43809d0907],[0,0x275a43809d610d],[0,10331140],[0,0x277243809db108]]))))
noncomputable def s38_h5 (i : Nat) : List Nat := s38_hT5.get [] i
noncomputable def s38_chk5 (j : Nat) : Bool := stOKF true s38_T s38_t 4 20 s38_st4 (s38_st5 j) (s38_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5_0 : sp s38_chk5 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5_1 : sp s38_chk5 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5_2 : sp s38_chk5 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5_3 : sp s38_chk5 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5_4 : sp s38_chk5 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C5_5 : sp s38_chk5 16 160 := span_ok (by decide +kernel)
private theorem s38_C5 : sp s38_chk5 176 0 := (range_split s38_C5_0 (range_split s38_C5_1 (range_split s38_C5_2 (range_split s38_C5_3 (range_split s38_C5_4 s38_C5_5)))))
theorem s38_I5 : LevelNF true s38_T 5 176 s38_st5 := levelStepF s38_B s38_W s38_I4 s38_C5
noncomputable def s38_stT6 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (TN (
  TL [(0x409d002001057,28677),(0x4003002001057,28677),(0x309d00200101e,28677),(0x400300200101e,28677),(0x400300200109e,28677),(0x409f003002001,28677),(0x40030020010a0,28677),(0x40030020010a1,28677)]) (
  TL [(0x5004003002001,22),(0x4003002120001,7),(0x5004003002001,28824),(0x4003002001121,28677),(0x5004003002001,28962),(0x4003002001099,28677),(0x1d004003002001,27),(0x400300200109a,28677)])) (
  TL [(0xc8004003002032,28677),(0x30020c9001032,28677),(0x3002001032042,28677),(0xca003002001032,28677),(0x3002001032085,28677),(0x40030020010cb,28677),(0x40030020010cc,28677),(0x40cd002001035,28677)])) (TN (
  TL [(0x300200101e057,28677),(0x400200101e057,28677),(0x40030020010b7,28677),(0x40030020b8001,28677),(0x40030020010b9,28677),(0x40030020010ba,28677),(0x40030020010bb,28677),(0x40030bc002001,28677)]) (
  TL [(0x30020f10010ef,20484),(0x30020010f20ef,20484),(0xf30030020010ef,20484),(0x40030020f4001,28677),(0x40030020010f5,28677),(0x40030f6002001,28677),(0x40030020010f7,28677),(0x40030f8002001,28677)]))) (TN (TN (
  TL [(0x5004003002036,7),(0x40aa003002001,28677),(0x403800200103a,28677),(0x400300200103a,28677),(0x500400200103a,7),(0x40030020010ab,28677),(0x2a00400303c001,28677),(0x400300203c001,28677)]) (
  TL [(0x500a003002001,7),(0x40030020010da,28677),(0x50030020010da,7),(0x40db003002001,28677),(0x40030020010dc,28677),(0x40dd003002001,28677),(0x40030020010de,28677),(0x5004003002001,19)])) (TN (
  TL [(0x5003002023001,7),(0x40a7003002001,28677),(0x40030c5002001,28677),(0x40030020010c6,28677),(0x400300200102f,397317),(0x5004003002001,97),(0xc700300200102f,28676),(0x400300205e001,7)]) (
  TL [(0x400308c002001,7),(0x3002001102042,28677),(0x4003103002001,28677),(0x4003002001104,28677),(0x4105003002001,28677),(0x4003002001106,28677),(0x107004003002001,28677),(0x4003002001108,28677)])))) (TN (TN (TN (
  TL [(0x40030380010a6,28677),(0x40030380020a6,28677),(0x2a003002001057,28677),(0x2a00400200101e,28677),(0x2a0040a7002001,28677),(0x400303800202f,28677),(0x4003038002032,28677),(0x2a004002001035,28677)]) (
  TL [(0x40030d0002001,28677),(0x40030020d1001,28677),(0x40030020d2001,28677),(0x40030020010d3,28677),(0x40cd003002001,28677),(0x30020010d403f,28677),(0x40030020d403f,28677),(0x30020c900103f,28677)])) (TN (
  TL [(0x40030020c002f,28677),(0x400300200102f,28677),(0x40030c1002001,28677),(0x40030020010c2,28677),(0x40a70020010c0,28677),(0x40030020320c0,28677),(0x40020010c0035,28677),(0x40a700200102f,28677)]) (
  TL [(0x40030020010fe,28677),(0x40030020010ff,28677),(0xa8003002001042,28677),(0x400300204e042,28677),(0x400300204e001,28677),(0x5004034002001,7),(0x4003002027042,28677),(0x4003002001027,28677)]))) (TN (TN (
  TL [(0x3038002001045,20484),(0x4003002001045,5),(0x40030020010ae,28677),(0x40030020af001,28677),(0x40030020010b0,28677),(0x40030020010b1,28677),(0x40030020010b2,28677),(0x40030b3002001,28677)]) (
  TL [(0x40030020010e4,28677),(0x40030020010e5,28677),(0x4003002001085,28790),(0x400300200e001,28677),(0x500400300e001,7),(0x40030020010e6,28677),(0x50030020010e6,7),(0xe7004003002001,7)])) (TN (
  TL [(0x300203b001024,28677),(0x4003002001024,28677),(0x5003002001024,7),(0x402e002001032,28677),(0x4003031002001,28677),(0x500402e002001,7),(0x400300203b020,28677),(0x4003002001020,28677)]) (
  TL [(0x4003002110001,28677),(0x4003002001111,28677),(0x4003002112001,28677),(0x4003002001113,28677),(0x4003114002001,28677),(0x4003002115001,28677),(0x5004003002001,278),(0x117004003002001,7)]))))) (TN (TN (TN (TN (TN (
  TL [(0x40030020010a2,28677),(0x40a3003002001,28677),(0x40030020010a4,28677),(0x40030020010a5,28677),(0x40030020010a6,167941),(0x5004003002001,41),(0x309d00200102b,28676),(0x400300200102b,7)]) (
  TL [(0x4003002001123,28677),(0x4003002124001,28677),(0x400300200109b,28677)])) (
  TL [(0xc800300200103f,28677),(0x40030020ce001,28677),(0x40030020010cf,28677),(0xcd06c003002001,28676),(0x406c003002001,7),(0xcd00300200106e,20484),(0x400300200106e,5),(0x4003002001032,28677)])) (TN (
  TL [(0x40030020010bd,28677),(0x40030020be001,28677),(0x300200103201e,28677),(0x300200101e03f,28677),(0xa800300200101e,28677),(0x40030010bf042,28677),(0x500300200101e,28841),(0x40030010bf074,28677)]) (
  TL [(0x40030020010f9,28677),(0x40030020010fa,28923),(0x40030020010fa,28841),(0x40030fc002001,28677),(0x40030020010fd,28677),(0x40030c9001042,28677),(0x4003002001042,28677),(0xa80030020c9001,28677)]))) (TN (TN (
  TL [(0x500400303c001,7),(0xac004003002001,28677),(0x3038002001033,28677),(0x4003002001033,28677),(0x5003002001033,7),(0x40030020010ad,28677),(0x3038048002001,28676),(0x4003048002001,7)]) (
  TL [(0x40030020010df,7),(0x400300200107e,28790),(0x30020010e0074,20484),(0x400300200107e,28792),(0x30e1002001074,20484),(0x4003002001085,28792),(0x40030020e2001,28677),(0x40030020010e3,28677)])) (TN (
  TL [(0x40020010b602f,28677),(0x400203b00102f,28677),(0x400200103502f,28677),(0x400300203203f,28677),(0x400300200103f,28677),(0x4003037001032,28677),(0x4003037002001,28677),(0x5040003002001,7)]) (
  TL [(0x4003002109001,28923),(0x4003002109001,28841),(0x400300200110a,28677),(0x400300200110b,28677),(0x400300200110c,28677),(0x400300200110d,28677),(0x400300210e001,28677),(0x400300200110f,28677)])))) (TN (TN (TN (
  TL [(0x2a003002001032,28677),(0x2a00300200103f,28677),(0x2a0a8003002001,28677),(0x4003038001042,28677),(0x502a003002001,28841),(0x4003038001074,28677),(0x2a004003002036,28677),(0x4003002001036,28677)]) (
  TL [(0x300200104203f,28677),(0xca00300200103f,28677),(0x300200108503f,28677),(0x40030020d5001,28677),(0x40030020010d6,28677),(0x40030d7002001,28677),(0x40030020010d8,28677),(0x40030d9002001,28677)])) (TN (
  TL [(0x40030020c3001,28677),(0x40030020010c4,28677),(0x40030020010c0,28677),(0x400304900102f,28677),(0x4003049002001,28677),(0x503e003002001,7),(0x400305f00102f,28677),(0x4003002023001,28677)]) (
  TL [(0x5004003002027,7),(0x40030020c9001,28677),(0x4003002100001,28677),(0x4003002001101,28677),(0xa8004003002001,28677),(0x4003002001042,577541),(0x5004003002001,141),(0x4003002001042,28778)]))) (TN (TN (
  TL [(0x40030020010b4,28677),(0x40030020b5001,28677),(0x40030020010a6,28677),(0x4003038002001,28677),(0x40a7002001057,28677),(0x40020010b6057,28677),(0x400203b001057,28677),(0x4002001035057,28677)]) (
  TL [(0x40030020010e8,5),(0x40030e9002001,28677),(0x40030020ea001,28677),(0x40030020eb001,28677),(0x40030020010ec,28677),(0x40030ed002001,28677),(0x40030020ee001,28677),(0x30020010f00ef,20484)])) (TN (
  TL [(0x5004003002020,7),(0x400303b001035,28677),(0x4003002001035,28677),(0x4003002001032,233477),(0x5004003002001,57),(0x300203b001064,28676),(0x4003002001064,7),(0xc8003002001032,28677)]) (
  TL [(0x3002001118074,20484),(0x3002001119074,20484),(0x400300211a001,28677),(0x400300200111b,28677),(0x400311c002001,28677),(0x400300211d001,28677),(0x400300211e001,28677),(0x400300200111f,28677)])))))
noncomputable def s38_st6 (i : Nat) : List Nat := getW swAt (s38_stT6.get (0,0) i)
noncomputable def s38_hT6 : BTree (List Nat) := TN (TN (TN (TN (TN (TN (
  TL [[1],[],[1,0x271284409c5210],[],[0x4003001002,0x272280c09c6c00,10271747],[],[0x4003001002,10279937],[]]) (
  TL [[12289,0x2c4ca1c0ae5183,0x2c48a300add18a],[0,0x2ac6f240aa38c9],[8193,0x2c5b0400b15910,11635219],[],[],[8193,11643412],[8193,0x2c722100b18983,0x2c7ee200b1aa87,0x2c7622c0b1998a,0x2c7ae340b1ba8c],[4098,0x2c8f0040b21a01,11651348]])) (
  TL [[0,11131907],[0,10729985],[0,0x2a830100a9ea01,0x2a0281c0aa1405],[2],[2,11154437],[],[],[1]])) (TN (
  TL [[0,10340864],[0,10349056],[0x4003001002,0x295f0040a55a01,10357250],[0x3004002001,10275080],[],[],[],[]]) (
  TL [[0,11383297],[0,11340288],[0,11418115],[50348033,0x2bc2c200aee908],[],[],[67112962],[]]))) (TN (TN (
  TL [[0,0x2796e040a18981,0x27c2a1409eb885],[0x3004002001,0x286e43c0a0ec0b,10603279],[0,0x288243c0a1fc02,0x28924400a22b0f,0x28944440a27310,10644241],[0,0x27e242c09ffa01],[0,0x27e2e040a28981],[0x4003001002,0x28ae8040a1ec00,10669057],[0,0x288700c0a10903,0x28c24480a2fc08,0x28c444c0a34312,10697491],[0,0x282f0300a04a08]]) (
  TL [[20481,0x2aeca1c0ab8983,0x2ae0a300abc98a],[],[],[],[4],[1],[],[12289,0x2b04a1c0abf183,0x2b18a300ac318a]])) (TN (
  TL [[0,0x29c6e1809e2986],[],[],[],[16389,0x29b70040a67a01,10955268],[],[20482,0x29bf0040a69a01,10968069],[]]) (
  TL [[0,0x2abef180aa18c6],[0,11479552],[50348033,0x2c0ac300b0190c],[],[0x3004001002],[],[],[67112962]])))) (TN (TN (TN (
  TL [[0,0x276881009ddc01,10328581],[0,10353665],[1],[1],[0,10357004],[0,0x279242c09e3c00],[0,0x27a680809e7c00,0x27b2c3009ea90b],[0,0x27c242009eec03]]) (
  TL [[0x3004002001,0x2ab2c2c0aab90b,10677004],[],[],[0x4003001002,10484225],[0x3004002001],[0,11115008],[0,11131392],[]])) (TN (
  TL [[1],[0x4003001002,0x273700409ffa01],[0x3004002001,10615051],[],[0,10898434],[0,10611200],[],[1]]) (
  TL [[0x4003001002,10508801],[],[1],[0,0x2bd881009d4c00,0x2bd68140af7c04,11502597],[0,0x28bac200a9e903],[0,0x2906f140a9f8c5],[0,0x2be481009efa00,0x2be28140afac04,11514885],[0,0x281a81809cfc01]]))) (TN (TN (
  TL [[20484,0x289ac3c0a1690f,0x28fac400a32910,10783505],[],[],[],[0x4003001002,10480131],[0x4003001002,0x29370040a4ba01,10255362],[0x4003001002,0x29430000a4fa00,10504707],[0x3004002001,10311947]]) (
  TL [[],[2],[0,0x2b948140ae4404,0x2ba24500ae6912],[2,11435021],[24578,0x2b9ee1c0ad2883,0x2b7ae300ac988a],[],[],[4099,0x2b88e200acb084,0x2ba4e340ad608b]])) (TN (
  TL [[0,0x2a0a8180a04a01,0x2a1c8340a84b06,0x2a1a8380a88c0d,11047950],[0,0x279a83c09d5c02],[0,0x2a2ae0809e6982],[0,0x2a0f0040a78a01,0x2a3481009c7c02,0x2a328140a8fc04,11076613],[0,0x287e42c0a76b02],[0,0x294eb0009e99c0,0x29def040a188c1],[0,0x29ea82009e1a00,0x2a448240a84c08,0x2a428280a92c09,11088906],[0,0x27d281809cdc01]]) (
  TL [[3],[1],[3],[],[],[2],[0,0x298ee000a0d980],[4099,0x2c38e200ad9084,0x2c3ce340ad008b]]))))) (TN (TN (TN (TN (TN (
  TL [[0x4003001002,0x274280809cfc01,10304514],[],[0x4003001002,10308608],[],[16389,0x275a81009c5c01],[0,0x2716e0009d9980],[20482,10333201],[]]) (
  TL [[],[],[4098,11659540]])) (
  TL [[1,0x2a9444c0aa4912],[],[],[20482,0x2a9a44c0aa5c08],[0,0x2a96f140a9b8c5],[20484,11176723],[],[0x4003001002,0x273f0040a05a01,0x271f00809e0a02]])) (TN (
  TL [[0x4003001002,10418688],[0x4003001002,0x296281c09cfc06,10861575],[0,0x297281c09cca00,0x297a8280a5f209],[],[],[0,0x298881009cfa00,10885637],[],[4,10895876]]) (
  TL [[67112962],[0,11371524],[0,11330564],[0x3004002001,10729740],[],[1],[0x4003001002,0x275300009efa00],[0,11480072]]))) (TN (TN (
  TL [[0,0x2802a0809fa882,0x282ee180a34986],[0x3004002001,0x28e30300a3790c,10677263],[0,0x284a43c0a3bc02,0x28f24400a22b0f,0x28f44440a3f310,10742545],[0,0x27b242009efa00],[0,0x27b2e000a40980],[0x4003001002,0x29130000a43a00,10726401],[20482,0x2892c3c0a1590f,0x28f2c400a31910,10774801],[1,0x280ef1809fd8c6]]) (
  TL [[],[0,0x2b210100abda01,0x2b224480abf205,11315476],[0,0x2b3d0140acca00,0x2b028280ab6a07],[0,0x2b490100ab9a01,0x2b4a4340ac3205,11356436],[0,0x2b690140ad7a02,0x2b128440abaa10],[0,0x2b748140adbc04,0x2b824500ade90d],[2],[]])) (TN (
  TL [[0,10897920],[0,0x29da8180a6ba02],[0,10545664],[1],[],[0,0x29e280809cfc01,0x29f88100a7bc02,0x29f68140a7fc04,11011077],[0,0x28ee4300a80b08],[0,0x2976e0009f3980,0x2a06f180a348c6]]) (
  TL [[0,11559945],[0,11568137],[0x4003002001],[],[67121154,0x2c310040b09a01],[],[],[67121154]])))) (TN (TN (TN (
  TL [[0,0x27d700809f2a01,0x27da81409f7204,0x27ea43009f9c08,0x27f444c09fc912],[0,0x280243009fec03,0x280c44c0a02912],[0,10504463],[0,0x28288100a06c00,0x282a4300a09a05],[1],[4,10543620],[0,0x28424200a0fc03,0x28524480a13c08,0x285444c0a18312,10582803],[0,0x279701c09e0a02]]) (
  TL [[0,0x2abb0240a2ea00,11203594],[],[2,11211786],[0x3004002001,0x2aca4200a0eb07,11225864],[],[],[0x4003001002,10418688],[1,11236105]])) (TN (
  TL [[0x4003001002,10361344],[],[],[0,0x29a081009cdc01,0x299e8140a69c04,10920965],[0,0x283ac2c0a6b907],[0,0x28a6f080a6a8c2],[0,0x29b881009ffa01,0x29b68140a6fc04,10945541],[0,0x278a83c09c7c07]]) (
  TL [[0,0x2a2ee000a06980],[],[],[],[],[16389,0x2be30000af5a00,11520516],[0,0x2986e000a09980],[20482,0x2beb0000af7a00,11533317]]))) (TN (TN (
  TL [[],[],[0x4003001002],[0x3004002001,0x283ac2c0a1f90b,0x28bac300a3b90c],[],[0,10254848],[0,0x294a81809d5a01],[]]) (
  TL [[],[50339841],[],[],[67121154,0x2bb90040aeba01],[50339841],[],[0,11303424]])) (TN (
  TL [[0,0x29c2e0009f4980],[1],[],[16389,0x2a1f0040a7da01,0x2a470080a8ca02,11094532],[3,0x297ae2409f6989],[20482,0x2a4ac180a8ea06,0x2a230340a7ea0d,11103246],[],[0,0x2a6a4480a99c03,11120915]]) (
  TL [[0,0x2c410140b05a00,11602442],[0,0x2c350140b06a00,11610634],[2],[4],[1],[],[],[4]])))))
noncomputable def s38_h6 (i : Nat) : List Nat := s38_hT6.get [] i
noncomputable def s38_chk6 (j : Nat) : Bool := stOKF true s38_T s38_t 5 176 s38_st5 (s38_st6 j) (s38_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_0 : sp s38_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_1 : sp s38_chk6 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_2 : sp s38_chk6 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_3 : sp s38_chk6 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_4 : sp s38_chk6 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_5 : sp s38_chk6 32 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_6 : sp s38_chk6 32 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_7 : sp s38_chk6 32 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C6_8 : sp s38_chk6 11 256 := span_ok (by decide +kernel)
private theorem s38_C6 : sp s38_chk6 267 0 := (range_split s38_C6_0 (range_split s38_C6_1 (range_split s38_C6_2 (range_split s38_C6_3 (range_split s38_C6_4 (range_split s38_C6_5 (range_split s38_C6_6 (range_split s38_C6_7 s38_C6_8))))))))
theorem s38_I6 : LevelNF true s38_T 6 267 s38_st6 := levelStepF s38_B s38_W s38_I5 s38_C6
noncomputable def s38_stT7 : BTree (Nat × Nat) := TN (TN (
  TL [(0x40030020010a6,28677),(0x4003038002001,28677),(0x4003002001057,28677),(0x400300200101e,28677),(0x40030020010c0,28677),(0x40a7003002001,28677),(0x400300200102f,28677),(0x4003002001032,28677)]) (
  TL [(0xa8004003002001,28677),(0x4003002001042,28677),(0x4003002109001,28677),(0x5004003002001,28923),(0x4003002001074,28677),(0x4003002001085,28677),(0x1d004003002001,28677),(0x5004003002001,110599)])) (TN (
  TL [(0x40cd003002001,28677),(0x400300200103f,28677),(0x4003002001035,28677),(0x400300200107e,28677),(0x5004003002001,28790),(0x40030020010ef,28677),(0x40030020010fa,28677),(0x40030020c9001,28677)]) (
  TL [(0x4003002001125,28677)]))
noncomputable def s38_st7 (i : Nat) : List Nat := getW swAt (s38_stT7.get (0,0) i)
noncomputable def s38_hT7 : BTree (List Nat) := TN (TN (
  TL [[0x3004002001,0x271ef0009c5b80,0x272ef0409c9b81,0x273a70809cc8c2,0x274ef0809d0ac2,0x275e70c09d48c3,0x276ef0c09d8ac3,0x277c81009dd184,0x278f01009e1b84,0x277a81409dc985,0x279101409e2385,0x279a71809e4986,0x2726e1809c5ac6],[0x3004002001,0x279a30009e4880,0x27aef0009e9a80,0x27aef0409cbb81,0x27bab0809ed9c2,0x27cef0c09f08c3,0x27a6f1809c7b86,0x27def1c09f58c7,0x27eab2009f99c8,0x27fcb2409fd9c9,0x27fab2809fe1ca,0x280e32c0a0188b,0x281a72c0a0590b,0x282ab2c0a08a8b,0x283ef2c0a0cb0b,0x284e3300a1188c,0x285a7300a1590c,0x286ab300a18a8c,0x287ef300a1cb0c,0x288a4340a2088d,0x289cc340a2528d,0x288c4380a2108e,0x289ac380a24a8e],[0x3004002001,0x28aa7000a288c0,0x28baf000a2cac0,0x28ca7040a308c1,0x28daf040a35ac1,0x28e6f0809c4b82,0x28ee70c09e8983,0x28fae1c0a3c987,0x290aa2c0a4088b,0x27a263c09c48cf,0x291af3c0a44b8f],[0x3004002001,0x292a7000a488c0,0x293af000a4dac0,0x294a7040a508c1,0x295ef040a55ac1,0x28ee70809ea982,0x28e6f0c09c8b83,0x296aa200a58888,0x297ee300a5c98c,0x27aa73c09c888f,0x291ab3c0a44a8f,0x2990b480a609d2,0x298eb4c0a611d3],[0x3004002001,0x299af000a64b80,0x29a270409cc8c1,0x29aaf040a29ac1,0x299ef080a65b82,0x29a670c09cd8c3,0x29aef0c0a28ac3,0x29b671c0a6c987,0x2996e1c0a64ac7,0x29c6f200a6e8c8,0x29c2a2c0a6f88b],[0x3004002001,0x28f6b0009ed9c0,0x29b63040a6c881,0x29cef040a72a81,0x29cef080a67b82,0x281a61c0a74887,0x29dee1c0a4ca87,0x29caf2c0a66b8b,0x28f2b3009ec9cc,0x281e73c0a758cf,0x2936f3c0a76acf],[0x3004002001,0x29e2f000a64b80,0x29ea60409d08c1,0x29fe8040a7c9c1,0x2a02e040a2dac1,0x2a170040a83bc1,0x2a1a7080a72982,0x2a2670c0a488c3,0x2a2ef0c0a0eac3,0x2a3c8100a8d184,0x2a4f0100a90b84,0x2a3a8140a8c985,0x2a510140a91385,0x28feb1809ee9c6,0x29ca61c0a648c7,0x2a56f1c0a94b87,0x2a62a2c0a9688b],[0x3004002001,0x2a72f000a9ab80,0x2a7a60409d48c1,0x2a8e8040aa09c1,0x2a96e040a31ac1,0x2aa70040aa7bc1,0x2aaa60809cd8c2,0x2aba8080aad9c2,0x2ac6e080a48ac2,0x2ad70080ab3bc2,0x2ae6f0c0ab7b83,0x2af48100abb184,0x2b070100abfb84,0x2af28140aba985,0x2b090140ac0385,0x2906b1809f09c6,0x2a5ef1c0a6e8c7,0x2b127200ac2988,0x2adee200a9aac8,0x2b22a300ac688c,0x2962e3c09f498f,0x2b32f480aca8d2,0x2b34f4c0acb0d3]]) (
  TL [[0x3004002001,0x2976e0009f9980,0x285a60c0b64883,0x2d9ee0c0a34a83,0x2d8e31c0b62887,0x2da6f1c0b68a87,0x2da6f200b61b88,0x2972e2c09f898b,0x285e6300b6588c,0x2d9ae300a35a8c,0x2da2f3c0b60b8f],[0x3004002001,0x2daa60009d88c0,0x2dbe8000b6c9c0,0x2dc2e000a54ac0,0x2dd30000b72bc0,0x2ddaf040b5eb81,0x2de67080a308c2,0x2deef080a1eac2,0x2df270c0b68983,0x2e048100b7f184,0x2e170100b82b84,0x2e028140b7e985,0x2e190140b83385,0x297ae1809fa986,0x2bd2a200ac8888,0x2da26300b5e8cc,0x2e1ef300b86b8c],[0x5004003002001,0x2e30a000b88980,0x2e3271c0b45284,0x2e467200b903c7,0x2b2e32c0b943c8,0x2e526340af7bcb,0x2e5a6480b4a290],[0x3004006001002,0x2986e0009fd980,0x2e622100b59b83,0x2e522200b9bb84,0x2e762340b56b8c,0x2e5e23c0b9eb8d,0x2e8ae400ba1890],[0x5002001004003,0x2e9cf000ba49c0,0x2eb0f080ba99c2,0x2ec0f0c0bad9c3,0x2ecf0100bb1204,0x298ae1809fe986,0x2ed2e380b1888a,0x2edae4c0b1c891],[0x5004003002001,0x2eecf000bb89c0,0x2efcf040bbc9c1,0x2f10f080bc19c2,0x2f210140bc4a05,0x2be2a200acc888,0x2edca340b28989,0x2ed8a480b1e990],[0x1002005004006001,3,0x2f2aa0c0bc8983,0x2f3aa200bcc988,0x2f2ea300bc998c,0x2f3ea3c0bcd98f,12388884],[0x1006005003002,0x2f56e140bd2885,0x2f66e280bd688a,0x2f52e380bd388e,0x2f62e440bd7891,12388626]])) (TN (
  TL [[0x3004002001,0x281a6080ace882,0x2b46e080a2da82,0x2b0e3180ac5886,0x2b56f180ad2a86,0x2b56f1c0a9db87,0x2b4af2c0ab8b8b,0x285e73c0ad78cf,0x2956f3c0ad8acf,0x2b724400ada890,0x2b84c400adf290,0x2b744440adb091,0x2b82c440adea91],[0x3004002001,0x2b8af000a9ab80,0x2b9270409d88c1,0x2b9af040a34ac1,0x2ba67080a288c2,0x2baef080a0eac2,0x2bb670c0ad4983,0x2b526200a9a8c8,0x2bc2f200aeeb88,0x2bd2a300af288c,0x296ae3c09f698f,0x2be2f480af68d2,0x2be4f4c0af70d3],[0x3004002001,0x2bea70009d08c0,0x2bf6f000a4cac0,0x2b8ef040ab6b81,0x2bb27080ad2982,0x2bfe70c0a508c3,0x2c06f0c0a1eac3,0x2a62a1c0a70887,0x2b4a62c0ab68cb,0x2bbef2c0af1b8b,0x290ab3c09f29cf],[0x5004003002001,0x2c168040b029c1,0x2c290040b083c1,0x2c38f080b0b9c2,0x2c48f0c0b0f9c3,0x2c590140b12a05,0x2c64a340b16989,0x2c78a480b1a990],[0x3004006001002,0x2c7ee200b16883,0x2c8ee240b20889,0x2c962340b1b88c,0x2ca2e3c0b26b8d,0x2cb64400b2b890,0x2cc30400b2eb90,0x2cd2c500b33114],[0x5002001004003,0x2ce4f040b369c1,0x2cf8f080b3b9c2,0x2d08f0c0b3f9c3,0x2d122380b42b8a,0x2d2224c0b46b91],[0x5004003002001,0x2d34f000b4a9c0,0x2d48f040b4e9c1,0x2d58f0c0b539c3,0x2d5a6340b47289,0x2d626480b44290],[0x3004002001,0x2d6a60009d4880,0x2946e000b5ca80,0x2bcaa0c0ac6883,0x2d82f180b5eb86,0x2d6e71c09d58c7,0x2d76f1c0a50ac7,0x2d86f200b5fb88,0x2bcef2c0ac78cb,0x2d8e7300b6298c,0x2d7ee300b5eacc]]) (
  TL [[0x2003001006]]))
noncomputable def s38_h7 (i : Nat) : List Nat := s38_hT7.get [] i
noncomputable def s38_chk7 (j : Nat) : Bool := stOKF true s38_T s38_t 6 267 s38_st6 (s38_st7 j) (s38_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C7 : sp s38_chk7 25 0 := span_ok (by decide +kernel)
theorem s38_I7 : LevelNF true s38_T 7 25 s38_st7 := levelStepF s38_B s38_W s38_I6 s38_C7
noncomputable def s38_stT8 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s38_st8 (i : Nat) : List Nat := getW swAt (s38_stT8.get (0,0) i)
noncomputable def s38_hT8 : BTree (List Nat) := 
  TL [[0,0x271a50009c4840,0x272ed0009c9a40,0x273a50409cc841,0x2746d0409d0a41,0x275650809d2842,0x2766d0809d6a42,0x277250c09da843,0x2786d0c09df243,0x277451009db044,0x2788d1009dea44,0x275251409d3845,0x275ed1409d8a45,0x279251809e2846,0x279ed1809e6a46,0x27aa51c09e8847,0x27bed1c09ed247,0x27ac52009e9048,0x27c0d2009eca48,0x271e52409c5849,0x272ad2409c8a49,0x277652809db84a,0x2782d2809e024a,0x277852c09dc04b,0x2784d2c09dfa4b,0x27ae53009e984c,0x27bad3009ee24c,0x27b053409ea04d,0x27bcd3409eda4d,0x27ca53809f084e,0x27d4d3809f4a4e]]
noncomputable def s38_h8 (i : Nat) : List Nat := s38_hT8.get [] i
noncomputable def s38_chk8 (j : Nat) : Bool := stOKF true s38_T s38_t 7 25 s38_st7 (s38_st8 j) (s38_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s38_C8 : sp s38_chk8 1 0 := span_ok (by decide +kernel)
theorem s38_I8 : LevelNF true s38_T 8 1 s38_st8 := levelStepF s38_B s38_W s38_I7 s38_C8
theorem s38_L : LowN true s38_R s38_T 9 := lowSearchF s38_B s38_I8 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xfca8a8a8f888a888 0xf8a8a8a8f8888888
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,5,37),(6,13,77)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0xff00ff00ff00ff00,9,[0, 4, 2, 1, 5, 6]) := mkSlice (w:=8) s0_B s38_B s38_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,9,[0,4,2,1,5,6])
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
noncomputable def s0_t : FTabs := ⟨1, s0_cutAt, [(28,0x10000000),(3,8),(37,0x2000000000),(77,mk128 8192 0),(122,mk128 0x400000000000000 0),(7,128),(11,2048),(19,524288),(29,0x20000000),(30,0x40000000),(35,0x800000000),(67,mk128 8 0),(60,0x1000000000000000),(45,0x200000000000),(53,0x20000000000000),(92,mk128 0x10000000 0),(101,mk128 0x2000000000 0)], 0, s0_kwAt, 0, s0_permAt⟩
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
  TL [(0x5004003002001,1204231)]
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

def s25_T : Nat := dup64 0xa888a080a888a000
def s25_R : List Nat := [0, 1, 2, 3, 4, 5]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,7,39)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 0, SliceN true s25_R s25_T (s25_zAt i) := by omega
noncomputable def s25_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
noncomputable def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt (_ : Nat) : List Nat := []
noncomputable def s25_t : FTabs := ⟨0, s25_cutAt, [(13,8192),(19,524288),(39,0x8000000000),(15,32768)], 0, s25_kwAt, 0, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s25_st4 (_ : Nat) : List Nat := []
theorem s25_I4 : LevelNF true s25_T 4 0 s25_st4 := by intro j hj; omega
noncomputable def s25_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s25_st5 (i : Nat) : List Nat := getW swAt (s25_stT5.get (0,0) i)
noncomputable def s25_hT5 : BTree (List Nat) := 
  TL [[]]
noncomputable def s25_h5 (i : Nat) : List Nat := s25_hT5.get [] i
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 0 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5 : sp s25_chk5 1 0 := span_ok (by decide +kernel)
theorem s25_I5 : LevelNF true s25_T 5 1 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
theorem s25_L : LowN true s25_R s25_T 6 := lowSearchF s25_B s25_I5 (by omega) (by decide +kernel)

def s77_T : Nat := dup64 0xa888a080a888a000
def s77_R : List Nat := [0, 1, 2, 3, 4, 5]
def s77_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,7,39)]
theorem s77_B : baseOK s77_T s77_R s77_E = true := by decide +kernel
theorem s77_L : LowN false s77_R s77_T 6 := lower_down s25_L

def s90_T : Nat := dup64 0xeee0eae0eae0eac0
def s90_R : List Nat := [0, 1, 2, 3, 4, 5]
def s90_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,5,37)]
theorem s90_B : baseOK s90_T s90_R s90_E = true := by decide +kernel
theorem s90_L : LowN false s90_R s90_T 9 := lower_down s38_L

def s43_T : Nat := dup64 0xeee0eac0eee0eac0
def s43_R : List Nat := [0, 1, 2, 3, 4]
def s43_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
def s43_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s43_Y : ∀ i < 0, SliceN true s43_R s43_T (s43_zAt i) := by omega
noncomputable def s43_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s43_cutAt (i : Nat) : CutV := mkCutF true s43_zAt (s43_cAt i)
noncomputable def s43_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s43_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | 2 => [1,2,0,1]
  | 3 => [0,1,2,0,1,0]
  | _ => []
noncomputable def s43_t : FTabs := ⟨0, s43_cutAt, [(6,64),(9,512),(21,2097152),(7,128),(26,67108864),(14,16384),(11,2048),(13,8192),(25,33554432),(22,4194304)], 0, s43_kwAt, 4, s43_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_W : FTabsP true s43_R s43_T s43_t :=
  ⟨cutsGoodF s43_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s43_T (s43_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s43_T (s43_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s43_st3 (_ : Nat) : List Nat := []
theorem s43_I3 : LevelNF true s43_T 3 0 s43_st3 := by intro j hj; omega
noncomputable def s43_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0x28004003002001,0),(0x400300200102b,0),(0x5004003002036,0),(0x5003002001033,0),(0x4003048002001,0),(0x4003002001052,0),(0x503e003002001,0),(0x5004003002027,0)]) (
  TL [(0x500a003002001,0),(0x5004002001127,0),(0x500400300210c,0),(0x50030020010e6,0)])) (
  TL [(0x8e004003002001,0),(0x400300205e001,0),(0x5040003002001,0),(0x5004003002020,0),(0x66004003002001,0),(0x4003002001064,0),(0x406c003002001,0),(0x400300200106f,0)])
noncomputable def s43_st4 (i : Nat) : List Nat := getW swAt (s43_stT4.get (0,0) i)
noncomputable def s43_hT4 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[]])) (
  TL [[],[],[],[],[],[],[],[]])
noncomputable def s43_h4 (i : Nat) : List Nat := s43_hT4.get [] i
noncomputable def s43_chk4 (j : Nat) : Bool := stOKF true s43_T s43_t 3 0 s43_st3 (s43_st4 j) (s43_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C4 : sp s43_chk4 20 0 := span_ok (by decide +kernel)
theorem s43_I4 : LevelNF true s43_T 4 20 s43_st4 := levelStepF s43_B s43_W s43_I3 s43_C4
noncomputable def s43_stT5 : BTree (Nat × Nat) := TN (
  TL [(0x40030020010a6,5),(0x4003038002001,5),(0x4003002001057,5),(0x40030020010c0,5),(0x40a7003002001,5),(0x4003002001042,5),(0x4003002001032,5),(0x40cd003002001,5)]) (
  TL [(0x400300200103f,5),(0x400300200107e,5),(0x5004003002001,118),(0x4003002001128,5),(0x4003002001085,5)])
noncomputable def s43_st5 (i : Nat) : List Nat := getW swAt (s43_stT5.get (0,0) i)
noncomputable def s43_hT5 : BTree (List Nat) := TN (
  TL [[0,0x271f01009c4a04],[0,0x272cc2409c9909,0x272ac2809ca10a,0x273ac2c09cc90b],[],[],[],[0,0x274b00009d2200,0x276101009d4a04],[0,0x276d00409d9a01,0x276f00809d9202,0x277d01009dca04],[0,0x278ac3409e090d]]) (
  TL [[],[0,0x27a100409e5a01],[0,0x27ab03409ea10d],[],[]])
noncomputable def s43_h5 (i : Nat) : List Nat := s43_hT5.get [] i
noncomputable def s43_chk5 (j : Nat) : Bool := stOKF true s43_T s43_t 4 20 s43_st4 (s43_st5 j) (s43_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C5 : sp s43_chk5 13 0 := span_ok (by decide +kernel)
theorem s43_I5 : LevelNF true s43_T 5 13 s43_st5 := levelStepF s43_B s43_W s43_I4 s43_C5
noncomputable def s43_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s43_st6 (i : Nat) : List Nat := getW swAt (s43_stT6.get (0,0) i)
noncomputable def s43_hT6 : BTree (List Nat) := 
  TL [[0,0x271a50009c4840,0x2728d0009c9a40,0x273250409ca841,0x2740d0409cf241,0x274c50809d0842,0x2758d0809d4a42,0x276250c09d6843,0x2778d0c09daa43,0x274a51009d1044,0x2756d1009d5244,0x273451409cb045,0x273ed1409cea45,0x276451809d7046,0x2776d1809db246,0x271e51c09c5847,0x2724d1c09c8a47,0x276652009d7848,0x2774d2009dba48,0x276852409d8049,0x2772d2409dc249]]
noncomputable def s43_h6 (i : Nat) : List Nat := s43_hT6.get [] i
noncomputable def s43_chk6 (j : Nat) : Bool := stOKF true s43_T s43_t 5 13 s43_st5 (s43_st6 j) (s43_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C6 : sp s43_chk6 1 0 := span_ok (by decide +kernel)
theorem s43_I6 : LevelNF true s43_T 6 1 s43_st6 := levelStepF s43_B s43_W s43_I5 s43_C6
theorem s43_L : LowN true s43_R s43_T 7 := lowSearchF s43_B s43_I6 (by omega) (by decide +kernel)

def s42_T : Nat := dup64 0xeee0eac0eae0eac0
def s42_R : List Nat := [0, 1, 2, 3, 4, 5]
def s42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,26,58)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
theorem s42_S0 : SliceN true s42_R s42_T (dup64 0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s42_B s43_B s43_L (by decide +kernel)
def s42_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff00000000,7,[0,1,2,3,4])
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
noncomputable def s42_t : FTabs := ⟨1, s42_cutAt, [(6,64),(9,512),(21,2097152),(58,0x400000000000000),(7,128),(38,0x4000000000),(41,0x20000000000),(11,2048),(13,8192),(14,16384),(53,0x20000000000000),(22,4194304),(25,33554432)], 0, s42_kwAt, 0, s42_permAt⟩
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
  TL [(0x5004003002001,7)]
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

def s94_T : Nat := dup64 0xeee0eac0eae0eac0
def s94_R : List Nat := [0, 1, 2, 3, 4, 5]
def s94_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,26,58)]
theorem s94_B : baseOK s94_T s94_R s94_E = true := by decide +kernel
theorem s94_L : LowN false s94_R s94_T 8 := lower_down s42_L

def s47_T : Nat := dup64 0xeaeaea00eaaaea00
def s47_R : List Nat := [0, 1, 2, 3, 4, 5]
def s47_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17),(5,22,54)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_S0 : SliceN true s47_R s47_T (dup64 0xcccccccccccccccc,5,[0, 2, 3, 4, 5]) := mkSlice (w:=2) s47_B s39_B s39_L (by decide +kernel)
def s47_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,5,[0,2,3,4,5])
  | _ => (0,0,[])
theorem s47_Y : ∀ i < 1, SliceN true s47_R s47_T (s47_zAt i) := by
  intro i hi; interval_cases i
  · exact s47_S0
noncomputable def s47_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s47_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s47_cT.get (0,[]) i
noncomputable def s47_cutAt (i : Nat) : CutV := mkCutF true s47_zAt (s47_cAt i)
noncomputable def s47_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s47_permAt (_ : Nat) : List Nat := []
noncomputable def s47_t : FTabs := ⟨1, s47_cutAt, [(9,512),(14,16384),(17,131072),(11,2048),(13,8192),(41,0x20000000000),(46,0x400000000000),(49,0x2000000000000)], 0, s47_kwAt, 0, s47_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_W : FTabsP true s47_R s47_T s47_t :=
  ⟨cutsGoodF s47_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s47_T (s47_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s47_T (s47_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s47_st4 (_ : Nat) : List Nat := []
theorem s47_I4 : LevelNF true s47_T 4 0 s47_st4 := by intro j hj; omega
noncomputable def s47_stT5 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s47_st5 (i : Nat) : List Nat := getW swAt (s47_stT5.get (0,0) i)
noncomputable def s47_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s47_h5 (i : Nat) : List Nat := s47_hT5.get [] i
noncomputable def s47_chk5 (j : Nat) : Bool := stOKF true s47_T s47_t 4 0 s47_st4 (s47_st5 j) (s47_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s47_C5 : sp s47_chk5 1 0 := span_ok (by decide +kernel)
theorem s47_I5 : LevelNF true s47_T 5 1 s47_st5 := levelStepF s47_B s47_W s47_I4 s47_C5
theorem s47_L : LowN true s47_R s47_T 6 := lowSearchF s47_B s47_I5 (by omega) (by decide +kernel)

def s99_T : Nat := dup64 0xeaeaea00eaaaea00
def s99_R : List Nat := [0, 1, 2, 3, 4, 5]
def s99_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17),(5,22,54)]
theorem s99_B : baseOK s99_T s99_R s99_E = true := by decide +kernel
theorem s99_L : LowN false s99_R s99_T 6 := lower_down s47_L

def s91_T : Nat := dup64 0xeee0eae0eee0eae0
def s91_R : List Nat := [0, 1, 2, 3, 4]
def s91_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s91_B : baseOK s91_T s91_R s91_E = true := by decide +kernel
theorem s91_L : LowN false s91_R s91_T 5 := lower_down s39_L

def s51_T : Nat := dup64 0xeaeaea00eaaac800
def s51_R : List Nat := [0, 1, 2, 3, 4, 5]
def s51_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,1,17),(5,9,41)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_S0 : SliceN true s51_R s51_T (dup64 0xf0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s51_B s43_B s43_L (by decide +kernel)
def s51_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5])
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
noncomputable def s51_t : FTabs := ⟨1, s51_cutAt, [(11,2048),(14,16384),(17,131072),(41,0x20000000000),(54,0x40000000000000),(30,0x40000000),(21,2097152),(46,0x400000000000),(19,524288),(25,33554432),(45,0x200000000000),(49,0x2000000000000)], 0, s51_kwAt, 0, s51_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s51_W : FTabsP true s51_R s51_T s51_t :=
  ⟨cutsGoodF s51_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s51_T (s51_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s51_T (s51_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s51_st6 (_ : Nat) : List Nat := []
theorem s51_I6 : LevelNF true s51_T 6 0 s51_st6 := by intro j hj; omega
noncomputable def s51_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,7)]
noncomputable def s51_st7 (i : Nat) : List Nat := getW swAt (s51_stT7.get (0,0) i)
noncomputable def s51_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s51_h7 (i : Nat) : List Nat := s51_hT7.get [] i
noncomputable def s51_chk7 (j : Nat) : Bool := stOKF true s51_T s51_t 6 0 s51_st6 (s51_st7 j) (s51_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s51_C7 : sp s51_chk7 1 0 := span_ok (by decide +kernel)
theorem s51_I7 : LevelNF true s51_T 7 1 s51_st7 := levelStepF s51_B s51_W s51_I6 s51_C7
theorem s51_L : LowN true s51_R s51_T 8 := lowSearchF s51_B s51_I7 (by omega) (by decide +kernel)

def s103_T : Nat := dup64 0xeaeaea00eaaac800
def s103_R : List Nat := [0, 1, 2, 3, 4, 5]
def s103_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,1,17),(5,9,41)]
theorem s103_B : baseOK s103_T s103_R s103_E = true := by decide +kernel
theorem s103_L : LowN false s103_R s103_T 8 := lower_down s51_L

def s78_T : Nat := dup64 0xeac8eac0eac8eac0
def s78_R : List Nat := [0, 1, 2, 3, 4]
def s78_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s78_B : baseOK s78_T s78_R s78_E = true := by decide +kernel
theorem s78_L : LowN false s78_R s78_T 5 := lower_down s26_L

def s30_T : Nat := dup64 0xa888a080a888a080
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 0, SliceN true s30_R s30_T (s30_zAt i) := by omega
noncomputable def s30_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s30_permAt (_ : Nat) : List Nat := []
noncomputable def s30_t : FTabs := ⟨0, s30_cutAt, [(7,128),(13,8192),(19,524288)], 0, s30_kwAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st3 (_ : Nat) : List Nat := []
theorem s30_I3 : LevelNF true s30_T 3 0 s30_st3 := by intro j hj; omega
noncomputable def s30_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s30_st4 (i : Nat) : List Nat := getW swAt (s30_stT4.get (0,0) i)
noncomputable def s30_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s30_h4 (i : Nat) : List Nat := s30_hT4.get [] i
noncomputable def s30_chk4 (j : Nat) : Bool := stOKF true s30_T s30_t 3 0 s30_st3 (s30_st4 j) (s30_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C4 : sp s30_chk4 1 0 := span_ok (by decide +kernel)
theorem s30_I4 : LevelNF true s30_T 4 1 s30_st4 := levelStepF s30_B s30_W s30_I3 s30_C4
theorem s30_L : LowN true s30_R s30_T 5 := lowSearchF s30_B s30_I4 (by omega) (by decide +kernel)

def s82_T : Nat := dup64 0xa888a080a888a080
def s82_R : List Nat := [0, 1, 2, 3, 4]
def s82_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s82_B : baseOK s82_T s82_R s82_E = true := by decide +kernel
theorem s82_L : LowN false s82_R s82_T 5 := lower_down s30_L

def s37_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s37_R : List Nat := [0, 1, 2, 3, 4]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_S0 : SliceN true s37_R s37_T (dup64 0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s37_B s28_B s28_L (by decide +kernel)
def s37_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff,4,[0,1,2,4])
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
noncomputable def s37_t : FTabs := ⟨1, s37_cutAt, [(3,8),(6,64),(9,512),(17,131072)], 0, s37_kwAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st3 (_ : Nat) : List Nat := []
theorem s37_I3 : LevelNF true s37_T 3 0 s37_st3 := by intro j hj; omega
noncomputable def s37_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s37_st4 (i : Nat) : List Nat := getW swAt (s37_stT4.get (0,0) i)
noncomputable def s37_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s37_h4 (i : Nat) : List Nat := s37_hT4.get [] i
noncomputable def s37_chk4 (j : Nat) : Bool := stOKF true s37_T s37_t 3 0 s37_st3 (s37_st4 j) (s37_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s37_C4 : sp s37_chk4 1 0 := span_ok (by decide +kernel)
theorem s37_I4 : LevelNF true s37_T 4 1 s37_st4 := levelStepF s37_B s37_W s37_I3 s37_C4
theorem s37_L : LowN true s37_R s37_T 5 := lowSearchF s37_B s37_I4 (by omega) (by decide +kernel)

def s89_T : Nat := dup64 0xeaeaeac8eaeaeac8
def s89_R : List Nat := [0, 1, 2, 3, 4]
def s89_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s89_B : baseOK s89_T s89_R s89_E = true := by decide +kernel
theorem s89_L : LowN false s89_R s89_T 5 := lower_down s37_L

def s95_T : Nat := dup64 0xeee0eac0eee0eac0
def s95_R : List Nat := [0, 1, 2, 3, 4]
def s95_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s95_B : baseOK s95_T s95_R s95_E = true := by decide +kernel
theorem s95_L : LowN false s95_R s95_T 7 := lower_down s43_L

def s48_T : Nat := dup64 0xeaaac888eaaac888
def s48_R : List Nat := [0, 1, 2, 3, 4]
def s48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_S0 : SliceN true s48_R s48_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) s48_B s28_B s28_L (by decide +kernel)
def s48_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])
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
noncomputable def s48_t : FTabs := ⟨1, s48_cutAt, [(3,8),(14,16384),(17,131072),(7,128),(11,2048)], 0, s48_kwAt, 0, s48_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s48_W : FTabsP true s48_R s48_T s48_t :=
  ⟨cutsGoodF s48_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s48_T (s48_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s48_T (s48_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s48_st3 (_ : Nat) : List Nat := []
theorem s48_I3 : LevelNF true s48_T 3 0 s48_st3 := by intro j hj; omega
noncomputable def s48_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s48_st4 (i : Nat) : List Nat := getW swAt (s48_stT4.get (0,0) i)
noncomputable def s48_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s48_h4 (i : Nat) : List Nat := s48_hT4.get [] i
noncomputable def s48_chk4 (j : Nat) : Bool := stOKF true s48_T s48_t 3 0 s48_st3 (s48_st4 j) (s48_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s48_C4 : sp s48_chk4 1 0 := span_ok (by decide +kernel)
theorem s48_I4 : LevelNF true s48_T 4 1 s48_st4 := levelStepF s48_B s48_W s48_I3 s48_C4
theorem s48_L : LowN true s48_R s48_T 5 := lowSearchF s48_B s48_I4 (by omega) (by decide +kernel)

def s100_T : Nat := dup64 0xeaaac888eaaac888
def s100_R : List Nat := [0, 1, 2, 3, 4]
def s100_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s100_B : baseOK s100_T s100_R s100_E = true := by decide +kernel
theorem s100_L : LowN false s100_R s100_T 5 := lower_down s48_L

def s80_T : Nat := dup64 0xeac8eac8eac8eac8
def s80_R : List Nat := [0, 1, 2, 3]
def s80_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s80_B : baseOK s80_T s80_R s80_E = true := by decide +kernel
theorem s80_L : LowN false s80_R s80_T 4 := lower_down s28_L

def s46_T : Nat := dup64 0xeaaac080eaaac080
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_S0 : SliceN true s46_R s46_T (dup64 0xcccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) s46_B s28_B s28_L (by decide +kernel)
def s46_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,4,[0,2,3,4])
  | _ => (0,0,[])
theorem s46_Y : ∀ i < 1, SliceN true s46_R s46_T (s46_zAt i) := by
  intro i hi; interval_cases i
  · exact s46_S0
noncomputable def s46_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s46_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s46_cT.get (0,[]) i
noncomputable def s46_cutAt (i : Nat) : CutV := mkCutF true s46_zAt (s46_cAt i)
noncomputable def s46_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s46_permAt (_ : Nat) : List Nat := []
noncomputable def s46_t : FTabs := ⟨1, s46_cutAt, [(7,128),(14,16384),(17,131072)], 0, s46_kwAt, 0, s46_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s46_W : FTabsP true s46_R s46_T s46_t :=
  ⟨cutsGoodF s46_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s46_T (s46_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s46_T (s46_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s46_st3 (_ : Nat) : List Nat := []
theorem s46_I3 : LevelNF true s46_T 3 0 s46_st3 := by intro j hj; omega
noncomputable def s46_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s46_st4 (i : Nat) : List Nat := getW swAt (s46_stT4.get (0,0) i)
noncomputable def s46_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s46_h4 (i : Nat) : List Nat := s46_hT4.get [] i
noncomputable def s46_chk4 (j : Nat) : Bool := stOKF true s46_T s46_t 3 0 s46_st3 (s46_st4 j) (s46_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s46_C4 : sp s46_chk4 1 0 := span_ok (by decide +kernel)
theorem s46_I4 : LevelNF true s46_T 4 1 s46_st4 := levelStepF s46_B s46_W s46_I3 s46_C4
theorem s46_L : LowN true s46_R s46_T 5 := lowSearchF s46_B s46_I4 (by omega) (by decide +kernel)

def s98_T : Nat := dup64 0xeaaac080eaaac080
def s98_R : List Nat := [0, 1, 2, 3, 4]
def s98_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
theorem s98_B : baseOK s98_T s98_R s98_E = true := by decide +kernel
theorem s98_L : LowN false s98_R s98_T 5 := lower_down s46_L

def s52_T : Nat := mk128 0xfca8a8a8f888a888 0xf8a8a8a8f8888888
def s52_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,5,37),(6,13,77)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_S0 : SliceN false s52_R s52_T (dup64 0x3333333333333333,6,[2, 0, 3, 4, 5, 6]) := mkSlice (w:=0) s52_B s77_B s77_L (by decide +kernel)
theorem s52_S1 : SliceN false s52_R s52_T (dup64 0xff00ff00ff00ff00,9,[0, 4, 2, 1, 5, 6]) := mkSlice (w:=8) s52_B s90_B s90_L (by decide +kernel)
theorem s52_S2 : SliceN false s52_R s52_T (dup64 0xffff0000ffff0000,8,[0, 3, 2, 1, 5, 6]) := mkSlice (w:=16) s52_B s94_B s94_L (by decide +kernel)
theorem s52_S3 : SliceN false s52_R s52_T (dup64 0xffffffff00000000,6,[0, 3, 4, 2, 1, 6]) := mkSlice (w:=32) s52_B s99_B s99_L (by decide +kernel)
theorem s52_S4 : SliceN false s52_R s52_T (dup64 0xff00ff0000000000,5,[0, 4, 2, 1, 6]) := mkSlice (w:=40) s52_B s91_B s91_L (by decide +kernel)
theorem s52_S5 : SliceN false s52_R s52_T (mk128 0xffffffffffffffff 0,8,[0, 3, 4, 2, 1, 5]) := mkSlice (w:=64) s52_B s103_B s103_L (by decide +kernel)
theorem s52_S6 : SliceN false s52_R s52_T (dup64 0x3030303030303030,5,[0, 3, 4, 5, 6]) := mkSlice (w:=4) s52_B s78_B s78_L (by decide +kernel)
theorem s52_S7 : SliceN false s52_R s52_T (mk128 0x3333333333333333 0,5,[2, 0, 3, 4, 5]) := mkSlice (w:=64) s52_B s82_B s82_L (by decide +kernel)
theorem s52_S8 : SliceN false s52_R s52_T (dup64 0xf0f0f0f0,5,[0, 3, 4, 1, 6]) := mkSlice (w:=4) s52_B s78_B s78_L (by decide +kernel)
theorem s52_S9 : SliceN false s52_R s52_T (mk128 0xf0f0f0f0f0f0f0f0 0,5,[0, 3, 4, 1, 5]) := mkSlice (w:=68) s52_B s89_B s89_L (by decide +kernel)
theorem s52_S10 : SliceN false s52_R s52_T (mk128 0xffff0000ffff0000 0,7,[0, 3, 2, 1, 5]) := mkSlice (w:=80) s52_B s95_B s95_L (by decide +kernel)
theorem s52_S11 : SliceN false s52_R s52_T (dup64 0xffff000000000000,5,[0, 3, 2, 1, 6]) := mkSlice (w:=48) s52_B s91_B s91_L (by decide +kernel)
theorem s52_S12 : SliceN false s52_R s52_T (dup64 0xff00ff00,5,[0, 2, 4, 1, 6]) := mkSlice (w:=8) s52_B s78_B s78_L (by decide +kernel)
theorem s52_S13 : SliceN false s52_R s52_T (0xffffffff00000000,5,[0, 2, 3, 4, 1]) := mkSlice (w:=32) s52_B s100_B s100_L (by decide +kernel)
theorem s52_S14 : SliceN false s52_R s52_T (0xff00ff00ff00ff00,5,[0, 2, 4, 1, 5]) := mkSlice (w:=8) s52_B s78_B s78_L (by decide +kernel)
theorem s52_S15 : SliceN false s52_R s52_T (mk128 0x3030303030303030 0,4,[0, 3, 4, 5]) := mkSlice (w:=68) s52_B s80_B s80_L (by decide +kernel)
theorem s52_S16 : SliceN false s52_R s52_T (mk128 0xffffffff 0,5,[0, 2, 3, 4, 1]) := mkSlice (w:=64) s52_B s98_B s98_L (by decide +kernel)
theorem s52_S17 : SliceN false s52_R s52_T (mk128 0xf0f0f0f0 0,4,[0, 3, 4, 1]) := mkSlice (w:=68) s52_B s80_B s80_L (by decide +kernel)
theorem s52_S18 : SliceN false s52_R s52_T (0xffff0000ffff0000,5,[0, 2, 3, 1, 5]) := mkSlice (w:=16) s52_B s78_B s78_L (by decide +kernel)
theorem s52_S19 : SliceN false s52_R s52_T (0xffff000000000000,4,[0, 2, 3, 1]) := mkSlice (w:=48) s52_B s80_B s80_L (by decide +kernel)
theorem s52_S20 : SliceN false s52_R s52_T (0xff00ff0000000000,4,[0, 2, 4, 1]) := mkSlice (w:=40) s52_B s80_B s80_L (by decide +kernel)
def s52_zAt : Nat → SliceD
  | 0 => (dup64 0x3333333333333333,6,[2,0,3,4,5,6])
  | 1 => (dup64 0xff00ff00ff00ff00,9,[0,4,2,1,5,6])
  | 2 => (dup64 0xffff0000ffff0000,8,[0,3,2,1,5,6])
  | 3 => (dup64 0xffffffff00000000,6,[0,3,4,2,1,6])
  | 4 => (dup64 0xff00ff0000000000,5,[0,4,2,1,6])
  | 5 => (mk128 0xffffffffffffffff 0,8,[0,3,4,2,1,5])
  | 6 => (dup64 0x3030303030303030,5,[0,3,4,5,6])
  | 7 => (mk128 0x3333333333333333 0,5,[2,0,3,4,5])
  | 8 => (dup64 0xf0f0f0f0,5,[0,3,4,1,6])
  | 9 => (mk128 0xf0f0f0f0f0f0f0f0 0,5,[0,3,4,1,5])
  | 10 => (mk128 0xffff0000ffff0000 0,7,[0,3,2,1,5])
  | 11 => (dup64 0xffff000000000000,5,[0,3,2,1,6])
  | 12 => (dup64 0xff00ff00,5,[0,2,4,1,6])
  | 13 => (0xffffffff00000000,5,[0,2,3,4,1])
  | 14 => (0xff00ff00ff00ff00,5,[0,2,4,1,5])
  | 15 => (mk128 0x3030303030303030 0,4,[0,3,4,5])
  | 16 => (mk128 0xffffffff 0,5,[0,2,3,4,1])
  | 17 => (mk128 0xf0f0f0f0 0,4,[0,3,4,1])
  | 18 => (0xffff0000ffff0000,5,[0,2,3,1,5])
  | 19 => (0xffff000000000000,4,[0,2,3,1])
  | 20 => (0xff00ff0000000000,4,[0,2,4,1])
  | _ => (0,0,[])
theorem s52_Y : ∀ i < 21, SliceN false s52_R s52_T (s52_zAt i) := by
  intro i hi; interval_cases i
  · exact s52_S0
  · exact s52_S1
  · exact s52_S2
  · exact s52_S3
  · exact s52_S4
  · exact s52_S5
  · exact s52_S6
  · exact s52_S7
  · exact s52_S8
  · exact s52_S9
  · exact s52_S10
  · exact s52_S11
  · exact s52_S12
  · exact s52_S13
  · exact s52_S14
  · exact s52_S15
  · exact s52_S16
  · exact s52_S17
  · exact s52_S18
  · exact s52_S19
  · exact s52_S20
noncomputable def s52_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(0,0,2),(0,6,3)]),(6,[])]) (
  TL [(1,[(1,2,3),(0,1,6)]),(1,[(1,2,3),(0,4,6)]),(1,[(1,2,3),(0,5,6)]),(2,[(1,2,3),(0,6,1)]),(10,[(1,2,3),(0,5,1)]),(1,[(1,3,2),(0,6,1),(0,6,4)]),(1,[(1,3,2),(0,6,1),(0,6,5)]),(1,[(1,3,2),(0,6,4),(0,6,5)])])) (TN (
  TL [(5,[(1,0,4)]),(18,[]),(19,[]),(10,[(1,0,3)]),(1,[(0,0,2)]),(1,[(0,0,1),(0,6,2)]),(10,[(0,0,2)]),(1,[(1,2,4),(0,6,0)])]) (
  TL [(1,[(0,4,5),(1,2,6),(0,1,7)])]))) (TN (TN (
  TL [(13,[]),(1,[(1,2,3),(0,0,3),(1,7,4)]),(1,[(0,0,3),(1,6,4),(1,3,2),(0,8,7)]),(14,[]),(1,[(0,0,3),(1,6,5)]),(1,[(0,0,3),(0,0,2)]),(1,[(0,0,3),(1,2,3)]),(1,[(0,0,3),(1,2,3),(0,7,1)])]) (
  TL [(1,[(1,2,4),(0,6,1)]),(1,[(0,1,4),(0,1,2)]),(1,[(0,2,4)]),(2,[(0,2,4)]),(2,[(0,2,4),(1,6,3)]),(1,[(1,2,4),(0,2,4),(1,7,3)]),(1,[(0,2,4),(1,3,6),(1,2,4),(0,1,8)]),(1,[(0,2,4),(1,3,6),(1,2,4),(0,8,5)])])) (
  TL [(1,[(1,0,4)]),(5,[(1,0,5)]),(1,[(0,2,4),(1,0,4),(0,7,3)]),(1,[(1,0,4),(0,2,4),(1,7,3)]),(1,[(1,0,4),(0,2,4),(1,3,7),(0,6,5)]),(1,[(0,2,4),(1,0,4)]),(1,[(0,2,4),(1,0,4),(0,7,5)]),(1,[(1,0,4),(0,6,1)])]))) (TN (TN (TN (
  TL [(9,[]),(1,[(0,0,3),(1,6,2),(0,0,7)]),(10,[(0,0,3),(1,5,2)]),(1,[(0,0,3)]),(1,[(0,0,3),(0,6,1),(1,7,2)]),(1,[(0,0,1),(0,6,3)]),(2,[(0,0,3)]),(1,[(0,0,3),(1,6,1)])]) (
  TL [(1,[(0,3,4),(1,6,2)]),(1,[(0,3,4),(1,6,2),(0,7,1)]),(1,[(0,3,4),(1,3,4)]),(10,[(0,3,4)]),(1,[(1,3,4)]),(5,[(1,4,5)]),(1,[(1,3,4),(0,1,4)]),(1,[(1,3,4),(0,6,1)])])) (
  TL [(1,[(0,2,4),(1,6,0)]),(1,[(0,0,1),(1,6,3)]),(1,[(0,0,1),(1,6,2)]),(1,[(0,0,1)]),(1,[(0,0,4),(1,6,2)]),(1,[(0,0,4)]),(2,[(0,0,4)]),(1,[(0,0,4),(1,6,1)])])) (TN (TN (
  TL [(1,[(0,2,3),(1,6,0)]),(1,[(0,0,2),(1,6,3)]),(1,[(1,0,3),(0,6,2)]),(1,[(1,0,2),(1,6,3)]),(1,[(1,0,3),(1,6,2),(0,7,1)]),(2,[(1,0,3)]),(1,[(1,0,3),(0,6,1)]),(1,[(1,0,3),(0,4,6)])]) (
  TL [(1,[(0,2,5),(1,6,0)]),(1,[(0,2,5)]),(1,[(0,2,5),(1,6,3)]),(1,[(0,1,4)]),(1,[(0,1,4),(1,0,6),(0,3,7)]),(1,[(0,1,4),(1,6,0)]),(1,[(0,1,4),(1,6,3)]),(1,[(0,1,4),(1,6,2)])])) (
  TL [(1,[(0,2,3),(1,4,6)]),(1,[(1,3,4),(0,6,2)]),(1,[(0,2,3),(1,5,6)]),(10,[(0,2,3)]),(2,[(1,2,3),(0,6,0)]),(1,[(1,3,2),(0,0,6),(0,6,1)]),(1,[(1,3,2),(0,0,6),(0,6,4)]),(1,[(1,3,2),(0,0,6),(0,6,5)])])))) (TN (TN (TN (TN (
  TL [(1,[(0,0,3),(1,6,2)]),(2,[(0,0,3),(1,6,2)]),(1,[(0,0,3),(1,6,2),(1,6,1)]),(1,[(0,0,3),(1,6,2),(1,6,4)]),(7,[]),(1,[(0,0,3),(1,6,2),(1,6,5)]),(1,[(1,2,3),(0,6,0)]),(8,[])]) (
  TL [(2,[(1,2,3),(0,6,4)]),(10,[(1,2,3),(0,5,4)]),(1,[(0,1,3),(1,6,0)]),(1,[(0,1,3)]),(1,[(0,1,3),(1,6,2)]),(1,[(0,1,3),(0,1,2)]),(1,[(0,3,4)]),(2,[(0,3,4)])])) (
  TL [(1,[(1,0,4),(0,6,2)]),(1,[(0,0,2),(0,1,2)]),(1,[(1,0,2)]),(2,[(1,0,2)]),(1,[(1,2,3),(1,0,2)]),(1,[(1,0,2),(0,6,3)]),(1,[(1,0,2),(0,6,1)]),(10,[(1,0,2)])])) (TN (TN (
  TL [(1,[(0,0,3),(1,2,3),(0,7,4)]),(15,[]),(1,[(0,0,3),(1,2,3),(0,7,5)]),(1,[(0,0,3),(0,1,3)]),(1,[(0,0,3),(0,3,4)]),(1,[(0,0,3),(0,3,5)]),(10,[(0,0,3)]),(1,[(1,0,3)])]) (
  TL [(10,[(0,2,4),(1,5,3)]),(1,[(0,2,4),(1,2,4)]),(1,[(0,2,4),(1,2,4),(0,7,1)]),(1,[(0,2,4),(1,2,4),(0,7,5)]),(10,[(0,2,4)]),(1,[(1,2,4)]),(1,[(1,2,4),(0,6,3)]),(1,[(1,2,4),(0,6,5)])])) (
  TL [(1,[(1,0,4),(0,6,5)]),(1,[(0,0,5),(1,6,3)]),(1,[(0,0,5),(1,6,2)]),(1,[(0,0,5)]),(1,[(0,2,3)]),(2,[(0,2,3)]),(1,[(0,1,2),(0,6,3)]),(1,[(0,3,2),(1,6,4),(1,6,5)])]))) (TN (TN (TN (
  TL [(11,[]),(1,[(0,0,3),(1,6,1),(1,6,4)]),(10,[]),(12,[]),(1,[(0,0,3),(1,6,4)]),(1,[(0,0,3),(1,6,4),(1,6,5)]),(1,[(1,3,4),(0,6,0)]),(1,[(1,0,4),(0,6,3)])]) (
  TL [(20,[]),(1,[(0,3,5),(1,6,0)]),(1,[(0,3,5)]),(1,[(0,3,5),(1,6,2)]),(1,[(0,3,5),(1,6,2),(0,7,1)]),(1,[(0,1,2),(1,6,0)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,6,3)])])) (
  TL [(1,[(0,0,4),(1,6,5)]),(1,[(1,0,4),(0,0,4)]),(1,[(0,0,4),(1,0,4),(0,7,3)]),(1,[(0,0,4),(1,0,4),(0,7,5)]),(1,[(0,0,4),(1,2,4)]),(1,[(0,0,4),(1,2,4),(0,7,1)]),(1,[(0,0,4),(1,2,4),(0,7,5)]),(10,[(0,0,4)])])) (TN (TN (
  TL [(1,[(1,0,3),(0,6,4),(0,6,5)]),(1,[(0,3,4),(1,6,0)]),(1,[(0,0,4),(1,6,3)]),(2,[(1,0,3),(0,6,4)]),(16,[]),(17,[]),(10,[(1,0,3),(0,5,4)]),(1,[(1,0,3),(0,5,6)])]) (
  TL [(1,[(0,4,5)]),(1,[(0,4,5),(1,0,6),(0,3,7)]),(1,[(0,4,5),(1,6,0)]),(10,[(1,0,4)]),(1,[(0,4,5),(1,6,3)]),(10,[(1,3,4)]),(1,[(0,4,5),(1,6,2)]),(10,[(1,2,4)])])) (
  TL [(1,[(0,1,2),(1,2,3),(0,7,0)]),(10,[(1,2,3),(0,5,0)]),(1,[(1,2,3)]),(2,[(1,2,3)]),(1,[(1,2,3),(1,3,4)]),(1,[(0,2,4),(1,6,3)]),(1,[(1,2,3),(0,1,2)]),(10,[(1,2,3)])]))))
noncomputable def s52_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s52_cT.get (0,[]) i
noncomputable def s52_cutAt (i : Nat) : CutV := mkCutF false s52_zAt (s52_cAt i)
noncomputable def s52_kwT : BTree KwD := TN (
  TL [(77,52,76,37,69,28),(122,5,120,3,90,37),(37,90,33,28,5,122),(77,52,108,37,69,28),(77,54,76,3,69,28),(122,13,106,28,90,37),(77,58,73,28,13,122),(37,90,36,3,5,122)]) (
  TL [(37,90,38,3,5,122),(37,58,38,3,33,28),(77,22,78,3,69,28),(122,13,120,3,106,28),(122,13,90,37,58,77),(122,13,106,28,58,77),(122,13,120,3,58,77),(77,114,110,3,69,122)])
noncomputable def s52_kwAt (i : Nat) : KwD := s52_kwT.get (0,0,0,0,0,0) i
def s52_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s52_t : FTabs := ⟨193, s52_cutAt, [(28,0x10000000),(3,8),(37,0x2000000000),(122,mk128 0x400000000000000 0),(77,mk128 8192 0)], 16, s52_kwAt, 1, s52_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_W : FTabsP false s52_R s52_T s52_t :=
  ⟨cutsGoodF s52_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s52_T (s52_kwAt j)) 16 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s52_T (s52_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s52_st5 (_ : Nat) : List Nat := []
theorem s52_I5 : LevelNF false s52_T 5 0 s52_st5 := by intro j hj; omega
noncomputable def s52_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004129003001,294),(0x500412a003001,299),(0x12d12c003002001,7),(0x512e12a003001,294),(0x12f00412a003001,294),(0x500412a003001,304),(0x132131003002001,7)]
noncomputable def s52_st6 (i : Nat) : List Nat := getW swAt (s52_stT6.get (0,0) i)
noncomputable def s52_hT6 : BTree (List Nat) := 
  TL [[35],[101],[0,0xfa671803e9880,4102599],[166,0xfb823403ee08c],[167],[168],[5,0xfb822c03ee084]]
noncomputable def s52_h6 (i : Nat) : List Nat := s52_hT6.get [] i
noncomputable def s52_chk6 (j : Nat) : Bool := stOKF false s52_T s52_t 5 0 s52_st5 (s52_st6 j) (s52_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C6 : sp s52_chk6 7 0 := span_ok (by decide +kernel)
theorem s52_I6 : LevelNF false s52_T 6 7 s52_st6 := levelStepF s52_B s52_W s52_I5 s52_C6
noncomputable def s52_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x5004003002001,1204531),(0x2800409f002001,1204231),(0x500409f002001,1204265),(0x500409f002001,1261575),(0x500409f0020cb,1204231),(0x5004135002001,1204231),(0x5004003002001,1204534),(0x28004003002001,1204265)]) (
  TL [(0x5004003002001,1392647),(0x4003155002001,1204229),(0x4003156002001,28677),(0x5157003002001,1204231),(0x4158003002001,1204229),(0x4159003002001,28677),(0x400315a002001,28677),(0x515b003002001,1204231)])) (TN (
  TL [(0x5004003002001,1355783),(0x40031380010e0,1204229),(0x40030020010e0,1224709),(0x12e0030020010e0,1204229),(0x40030020010e0,1204527),(0x40030020010e0,1245189),(0x5004003138001,1204556),(0x5004003002001,1360171)]) (
  TL [(0x12e132003002001,28677),(0x12f004003002001,1245191),(0x5004003168001,1204231),(0x5004003002001,29033),(0x516a003002001,1204231),(0x5004003002001,29035),(0x500400316c001,1204231),(0x516d003002001,1204231)]))) (TN (TN (
  TL [(0x406d0030010a6,1204229),(0x413c0030010a6,28677),(0x513d003002001,1204231),(0x413e003002001,1204231),(0x413f003002001,1204229),(0x4140003002001,28677),(0x3141051002001,20484),(0x5004003002001,1318919)]) (
  TL [(0x4003161002001,1204229),(0x5162003002001,1204231),(0x4163003002001,1204231),(0x4164003002001,1204229),(0x5004165003001,1204231),(0x500412a003001,1466375),(0x500412a003001,1204347),(0x1d00412a003001,1204229)])) (
  TL [(0x406c0030020cb,1204231),(0x406d0030020cb,1204229),(0x413c0030020cb,28677),(0x50041500020cb,1204231),(0x6c13b003002001,1204231),(0x6d13b003002001,1204229),(0x13c13b003002001,28677),(0x13b12c003002001,1204231)]))) (TN (TN (TN (
  TL [(0x5004137002001,1204231),(0x5004003002001,1261609),(0x50040cd003001,1204265),(0x5004003138001,1204265),(0x5004139002001,1204231),(0x5004003002001,1204538),(0x513b0030010a6,1204231),(0x406c0030010a6,1204231)]) (
  TL [(0x415c003002001,1204231),(0x415d003002001,28677),(0x500415e002001,1204231),(0x412a0030f1001,1204229),(0x400300200115f,0x126160005),(0x512e003002001,1204556),(0x12f004003002001,1204556),(0x5004003002001,1245516)])) (TN (
  TL [(0x5004003138001,1224711),(0x40030e1138001,1204229),(0x500412a003001,1204346),(0x40030e1002001,1224709),(0x5004003002001,1204557),(0x5004003002001,1368163),(0x5004003002001,1204559),(0x513b0030020cb,1204231)]) (
  TL [(0x16e004003002001,1204231)]))) (TN (TN (
  TL [(0x4003143002001,1204229),(0x4003144002001,28677),(0x5004003145001,1204231),(0x5004003002001,1335303),(0x5004003002001,1204551),(0x5004003148001,1204231),(0x5149003002001,1204231),(0x14a004003002001,1204231)]) (
  TL [(0x500412a003001,1204576),(0x5004167003001,1204231),(0x12e0030e1002001,1204229),(0x40030e1002001,1204527),(0x40030e1002001,1245189),(0x12f12e003002001,1204231),(0x512e003002001,1245191),(0x12e131003002001,1204231)])) (
  TL [(0x13b12d003002001,28677),(0x6d06c003002001,1204228),(0x13c06c003002001,28676),(0x13c06d003002001,20484),(0x412a06d003001,1204229),(0x5004003002151,1204231),(0x5152003002001,1204231),(0x153004003002001,1204231)])))
noncomputable def s52_st7 (i : Nat) : List Nat := getW swAt (s52_stT7.get (0,0) i)
noncomputable def s52_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[5],[16809995],[0xc008001],[16809998],[18,4098252],[21],[5],[0x801a001]]) (
  TL [[5],[114704],[147489,4112528],[8,0xfa624403e988f],[0x1000801c],[0x24021008],[147489,0xfae24403eb885],[65544,0xfb424403ed08f]])) (TN (
  TL [[0x8004010005],[91,0xfaa30803ea9c1,0xfaa61403ea984],[92,0xfae30803eb9c1,0xfae61403eb984],[16,0xfb824803ea9c1,4120723],[385040,4106689],[389136,4106689],[20488,4110468],[5,0xfa871803eb885,4104334]]) (
  TL [[0x430b0005,0xfb823803ee085,10254610],[0x8004010005],[0x430b5008001,4106372],[0x21024019,0xfbe23003eb885,4110478],[0x43010008,4116623],[0x21024010008],[0xd0ba008001,0xfb821403ee084],[0x11010008,0xfb823c03ee085,4120721]]))) (TN (TN (
  TL [[167944,0x271280803e89c2],[176136],[0,0xfa624403e988f],[53],[28],[147489],[57],[5]]) (
  TL [[0x1c01003d,4102277],[0x10011008,0xfa623c03e9885,4102289],[0x1001109d008,4102277],[0x1101001c008,4108421],[28],[114704,4104580],[0x2a0080a6,0x271844003e888d,0x271a44803e8812,10252564],[0x801c010,4110723]])) (
  TL [[0x10008076,4098251],[0x10008077,4098253],[0x10008078,4098253],[0x1000807507a079,4100481],[528392,4102289],[0x82010008,0xfac24003e88cd,4108433],[536584,4102288],[129,0xfa620c03e9880,0xfac74803e99c7,0x271644c03e9813]]))) (TN (TN (TN (
  TL [[28],[0x801e001],[139272,0xfa233403e88c8,10242317],[20488,4110468],[135204],[5],[8,0xfa624403e988f],[163848]]) (
  TL [[0x10092008],[0x24021010008],[0x101000d01c001008,33],[114696,0xfae20803eb980],[135181],[20488,4124804],[20488,4110468],[20488,4124804]])) (TN (
  TL [[16389,0xfa823403eb884],[0x2a008063,0xfa271803ea881,10242566],[32868,0xfa833403e888d,0xfa224809c490d,0x271445003ea014],[103,0xfa801803eb881,0xfa863809c5206],[5],[112],[5],[0xf010008,0xfac23c03e88cc,4108433]]) (
  TL [[0x110c1010008,4120709]]))) (TN (TN (
  TL [[65564,4108416],[147489,4102272],[114704,4110724],[16389,0xfa823403ee084],[16809989],[0x8001010005],[0x8004010005],[0x8004010005]]) (
  TL [[0x803d01c010,0xfb821403ee184],[28],[0xaa008010,0xfb824809c6206,4120723],[0x80ab010,10250758],[0x80ac010,10252806],[0x8004010005],[0x8004010005],[0x430a1005,0xfb821003ed083,0x271e44c03ee08d]])) (
  TL [[131,0xfa671c03e9880,0x271644803e9812],[0x10008086],[32903],[0x10008088,4098254],[0x801001c,0xfae20803ea181],[5],[5],[5]])))
noncomputable def s52_h7 (i : Nat) : List Nat := s52_hT7.get [] i
noncomputable def s52_chk7 (j : Nat) : Bool := stOKF false s52_T s52_t 6 7 s52_st6 (s52_st7 j) (s52_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C7_0 : sp s52_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C7_1 : sp s52_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C7_2 : sp s52_chk7 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C7_3 : sp s52_chk7 9 96 := span_ok (by decide +kernel)
private theorem s52_C7 : sp s52_chk7 105 0 := (range_split s52_C7_0 (range_split s52_C7_1 (range_split s52_C7_2 s52_C7_3)))
theorem s52_I7 : LevelNF false s52_T 7 105 s52_st7 := levelStepF s52_B s52_W s52_I6 s52_C7
noncomputable def s52_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x400300200109e,0x126007005),(0x409f0020010a6,0x126007005),(0x409f003002001,0x126007005),(0x500409f002001,1204231),(0x400300200116f,0x126007005),(0x40030020010a6,0x126007028),(0x4003002001170,0x126007005),(0x40030020010a6,0x126029005)]) (
  TL [(0x4003002001199,0x126007005),(0x400300219a001,0x126007005),(0x512e003002001,0x12607b007),(0x512e003002001,1204231),(0x12f004003002001,0x126007005),(0x12f004003002001,0x12607b007),(0x12f004003002001,1204231),(0x5004003002001,0x7b130007)])) (
  TL [(0x4183003002001,0x126007005),(0x5004003002001,0x126184007),(0x3002172001185,0x7005004),(0x4003002001185,0x7160005),(0x4003031002001,0x126007005),(0x4003002186001,0x126007005),(0x4003002187001,0x126007005),(0x400300203b001,0x126063005)])) (TN (
  TL [(0x41500020010c0,0x126007005),(0x40cd0a7002001,0x126007005),(0x40030020c3001,0x126007005),(0x4178003002001,0x126007005),(0x4179003002001,0x126007005),(0x5004003002001,0x12617a007),(0x417b003002001,0x126007005),(0x40030d9002001,0x126007005)]) (
  TL [(0x5004003002001,0x12618b007),(0x3150002109001,0x126007004),(0x400318c002001,0x126007005),(0x418d003002001,0x126007005),(0x400300218e001,0x126007005),(0x40030020f1001,0x12614c005),(0x30e10020f1001,0x126005004),(0x400300200115f,0x126007005)]))) (TN (TN (TN (
  TL [(0x40031720010a6,0x126007005),(0x4003030002001,0x126007005),(0x40aa003002001,0x126007005),(0x4003048002001,0x126007005),(0x3038051002001,0x126005004),(0x4003051002001,0x126007005),(0x4003051002001,1204229),(0x5004003002001,0x126173007)]) (
  TL [(0x5004003002001,0x12600719e),(0x5004003002001,0x12619f007),(0x5004003002001,0x1261a0007),(0x5004003002001,0x1261a1007)])) (
  TL [(0x40cd150002001,0x126007005),(0xcd13b003002001,0x126007005),(0x513b003002001,1204231),(0xcd06c003002001,0x126007004),(0x406c003002001,0x126007005),(0x406c003002001,1204231),(0xcd06d003002001,0x126005004),(0x406d003002001,0x126007005)])) (TN (
  TL [(0x40030020010e0,0x12607a005),(0x30020f10010e0,0x126005004),(0x40030020010e0,0x12607b005),(0x40030020010e0,0x12600501d),(0x40030020010e0,0x126160005),(0x5004003002001,0x12614c07a),(0x4003002138001,0x126007005),(0x5004003138001,0x12607a007)]) (
  TL [(0x5004003002001,0x126194007),(0x3195002172001,0x7005004),(0x40db003002001,0x126007005),(0x40dd003002001,0x126007005),(0x4003196002001,0x126007005),(0x5004003002001,0x126010007),(0x4003150002001,0x12600701d),(0x4197003002001,0x126007005)])))) (TN (TN (TN (TN (
  TL [(0x5004003002001,0x126029007),(0x5004003002001,1204265),(0x4003002001171,0x126007005),(0x40030020010a6,0x134007005),(0x40030020c00a6,0x126007005),(0x40cd0030010a6,0x126007005),(0x40031090010a6,0x126007005),(0x40030f10010a6,0x126007005)]) (
  TL [(0x5004003002001,0x126130007),(0x5004003002001,1245191),(0x419b003002001,0x126007005),(0x419c003002001,0x126007005),(0x5004003002001,0x12619d007),(0x4003195002001,0x7160005),(0x5004003002001,0x126007098),(0x5004003002001,0x126007122)])) (
  TL [(0x5004003002001,0x126063007),(0x5004003002001,1204323),(0x4003002188001,0x126007005),(0x400300203b001,0x14e007005),(0x40030020010cb,0x126007005),(0x40cd0030020cb,0x126007005),(0x50040030020cb,1204231),(0x50040cd003001,0x12614c007)])) (TN (
  TL [(0x417c003002001,0x126007005),(0x400300200117d,0x126007005),(0x5004003002001,0x126013007),(0x4003075002001,0x126007005),(0x417e003002001,0x126007005),(0x40030020010e0,0x126007079),(0x400300200117f,0x126007005),(0x40030020010e0,0x180007005)]) (
  TL [(0x5004003002001,0x12607b14c),(0x400318f002001,0x126007005),(0x1d004003002001,0x12614c005),(0x190004003002001,0x126007005),(0x5004003002001,0x12614c160),(0x5004003002001,0x126191007),(0x4003192002001,0x126007005),(0x4193003002001,0x126007005)]))) (TN (TN (
  TL [(0x3038141002001,0x7005004),(0x4003141002001,0x126007005),(0x4003141002001,28677),(0x40030c1002001,0x126007005),(0x4003002001174,0x126007005),(0x4003002001175,0x126007005),(0x5004003002001,0x126176007),(0x4003002001177,0x126007005)]) (
  TL [(0x406d003002001,1204229),(0x5004003002001,0x126189007),(0xcd13c003002001,0x7005004),(0x413c003002001,0x126007005),(0x413c003002001,28677),(0x4003103002001,0x126007005),(0x4105003002001,0x126007005),(0x400300218a001,0x126007005)])) (TN (
  TL [(0x5004003138001,1204231),(0x40030e1002001,0x12607a005),(0x4003181002001,0x126007005),(0xe7004003002001,0x126007005),(0x5004003002001,0x7a12b007),(0x5004003002001,0x12612b007),(0x5004003002001,1224711),(0x4003182002001,0x126007005)]) (
  TL [(0x412a003002001,0x126007005),(0x412a0030e1001,0x126007005),(0x500412a003001,1204231),(0x4003198002001,0x126007005),(0x40030e1002001,0x166007005),(0x40030e1002001,0x12607b005),(0x40030e1002001,0x12600501d),(0x40030e1002001,0x126160005)]))))
noncomputable def s52_st8 (i : Nat) : List Nat := getW swAt (s52_stT8.get (0,0) i)
noncomputable def s52_hT8 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x1004003002007001,6,10242565],[0xd00a008009001,0xfa271409c5204,0x271881809c5a05],[0x1011010001008009,15,0xfa203c03e9001,4098067],[0x100d00a010009001,0x13011008,0xfa400403e9940,0xfa210c09c68c1,0xfa401403ea144,0xfa203003e8949],[0x1004002008016001,6,0x271e81409c7202],[0x101900b018008001,110605,0x272081409c5202],[0x100300200801c001,6,10258946],[0x101900501d008001,13,0x272081009c5a02,10260998]]) (
  TL [[0x1003007001008048,0x6021004010,0xfa231003e99c1],[0x10030020af008001,0x6071004,0xfaa21403eb980],[0x1019010005008004,17,0x27cc45c03ee005,10434843],[0x1011004010005008,0xae019021,0xfb800403ed140,0xfa210c03ed042,0x27ac62409d6084,0x27c623403e880c,0x27d023c03ed00f,10438801],[0x10040a1003008019,0x1010006043001021,17,0xfa221003e8883,0xfa203c03ea885,4098192],[0x11010008004005,0x27cc45003ee005,10440987],[0x10110040100a1008,83988513,0xfb800403eb940,0x275a21003e8843,0xfa203009eb989,10428557],[0x19004010008005,0x27ce45403ee006,10440984]])) (
  TL [[0x105000100606b008,69648],[0x1019021062005004,0x69001006,0xfa823c03ee084,4104208],[0x2404001b021,0xfa661c03e99c2,0xfac73803e9888],[0x2400406901b021,0xfb862c03ed1c1,0xfb865003ee08c,4120725],[0x1008033030001031,0x6021004010003,4098255],[0x600400206f001,0x276a82c03e9180],[0x600300201c001,4100480],[0xd019005071001,0x276c83003e9180]])) (TN (
  TL [[303175,0xfa231c03ec9c1,0xfbe36403ee88f],[0x901004d008,4098255],[0x100903104e008001,0x6004003002,10299915],[0x101000804c00304f,0x21004001050,0xfa262003e8987],[0x100105101c008010,0x6003002,0xfa262003ea185],[0x1008001010005004,69657,0x274e45009d310b,0x275246c09d4117],[0x1010006008011021,0x24004003002001],[0x1010036030003052,0x6021004,4098061]]) (
  TL [[0x21019001005004,0xfa204003ea885],[0x1b08108e008,0xfba20c03ee980,4098504],[0x100300802000103a,135224,0xfae01c03eb885,0xfa433403eb98b,0xfae04003e88cf,0x279e44403eb811,4110484],[0x1082001010091008,17,0xfa233c03e9082,0xfa234c09e8112,0x27a445409e8913],[0x101000d01c008001,50339873,0x27a682003f0180],[0x93008001,0xfae21403eb980],[0x8201c010008,0x27a883403eb980],[0x100303b00102101f,0x1900601d010,0xfa201003ea802,0xfae01403eb984,0xfbc32003eb986,0xfbc73403eb98b,0xfbc65003eb890,0x27aa36c03eb899]]))) (TN (TN (TN (
  TL [[0x600d02e008001,4102284],[0x1032001031007033,0x6021004010003,0xfa434c03e88cf],[0x11010034008,0xfa234c09cd912,0x273a45009ce113,10285333],[0x1010001003036037,0x6021004,0xfa224c03e880d],[56,0xfa605003eb012,0x273e45403e9815],[0x103b00103a01c010,0x3d03c006003002,0xfaa62c03eb985],[0x103d03c01c038010,258110,0xfae50403e9800,0xfa601003eb002,0xfaa51803e9805,0xfa602403e9847,0xfaa04003e980a],[0x21004019005,0x274046c03e9010]]) (
  TL [[0x10430010100b8008,0x110030a1019,0x27da44c03e9084,10449178],[0x10bc0080010bb062,430086,0xfb821803ee084,0xfb802c03f018a,0xfb823c09f790b,0xfb824403e9090,4120603],[0x10040be0100060bd,33,0xfa461403e8885,4098064],[0x10010110100bf008,0xb00060c0,0xfb821803e9085,0x27e245c09f8114]])) (
  TL [[0x1000807c08007f,0xfac60403e8880,0xfa230803e9082,0xfa272c09de102,0xfa224c03e8892,0xfa225403e8894],[0x1107b010008,0x277040c03eb003,0xfac24c03e88cf,0xfa235803eb095,0x277c45c09de916,10352920],[0x107b011084010008,133,0xfa650009cb880,0xfa600803eb001,0xfa851003e8843,0xfa252403e9805,0xfa603c03e880c,0xfac54009e008f,0x278224403e9811],[0x11010081008,0x277240c03eb003,0x277a45803e88cd,0x278646009e1117],[0x100101000808107c,0x80006021004003,0xfa220803e8880,0xfa221003e9982,4098063],[0x28011081010008,0xfa650009cc080,0xfa210803eb001,0xfa851003e9942,0xfa251c03e9805,0xfa202c03e8949,0xfa204403e8950],[0x11010082008,0x277440c03eb003,0x277c45803e88d0,0x278445c03e88d7,10363160],[0x100807e00101c010,0x11089006003002,0xfa860803e8880,0xfa262c03ea185]])) (TN (
  TL [[65626,0xfae30803eb9c1,0xfae61803eb984,0xfae34003ea890,0xfaa26409d5110,0xfb836c03eb89b,10311963],[0x3801c010,0xfae61c03ea9c2,4110472],[0x3e05d010,0xfaa24003ea9c1,0xfaa06409d6117,0x275c46c09d6919],[50446352,0xfae62803ea9c1],[0x601c03d010,0xfb862c03ea9c1,4120716],[0x101d019001005004,33,0xfa871c03eb885,0xfa824009d790a,10322202],[0x103a020004008001,0x100500601d003002,53273,0xfaa21403eb981,10320400],[0x21019004005,0xfa823c03eb884,0x276246c03ea010]]) (
  TL [[0x21019001005004,0xfa204003ea885],[0x101b083011021008,36,4102528],[0x101000300104c09e,0x6021004,0xfa662003eb187],[0x108100800307c0a0,0x6021004010,0xfa220803e8880,0xfa272c03e9982,4098067],[0x600200101c010,0xfa201c03e9181,10414599],[0x1003001019005004,135329,0xfaa21403ea884,4098191],[0x1b0a10080a2010,0xfbe61003ef882,0xfa203c03e898b],[0x1003008049001051,0x6021004010,0xfa234c03e9988]])))) (TN (TN (TN (TN (
  TL [[0x1021019001005004,131103,0xfa271c03ea884,0xfa204003e880f],[0x100d01902101d001,67129352,0xfac00403e9940,0xfae01003e8843,0x272832409c99c6,0xfa203403e880c],[0x1004003002008001,135204,0x272c81409caa02],[0x101300e025008001,27,0xfa271409c6202,10260997],[0xf026008,0xfac61c03e91c0,4098259],[0x2a027008,0x272681403e89c5,0x272e44803e88cf,0x273044c03e88d3,0x273245003e88d4,10277141],[0x302c008001],[0x2002d008001,4110475]]) (
  TL [[0x1004006008011021,0x100500202400103e,65539],[0x10110040100b0008,83988513,0xfb800403ed140,0x275c21003e8843,0xfa203009ec189,10430605],[0x10080060010110b1,67174480],[0x102a0800110b3008,0x1004010006021024,254083,4102146],[0x103e019005011004,0xb0010006021001,4120581],[0x101903e008021010,0x240040b0011,4120965],[0x10430080010b6019,135171,0x27d642803eb885,0xfa423c03ef88e,0x27d846803eb890],[0x10030430100b7019,0x6021004,0xfa203c03e8884]])) (
  TL [[0x1021019001005004,114,0xfaa21403ea884,4098063],[0x100d019071021001,83918852,0xfa400403e9940,0xfaa11003e8843,0xfa203403e880c],[0x1024004003002001,33,0x276e82c03e9180],[0x13070073001,0xfa272c03e9180,10334731],[0x100703200101000f,0x1006021004003009,479240,0xfa231003e9002,0xfa402003eb1c7,0xfa872c03e88ca,0xfa434c03e900c],[0x1101000f008,0x277044803e88cf,0x277244c03e88d3,0x277645409dd114],[0x101107501000f008,122,0xfa400403eb140,0xfa210c09c6981,0xfa401403ea144,0xfa203003e8949,10346700],[0x7e00807d010,0xfbc21403ea184,0xfa234003e88c9]])) (TN (
  TL [[0x104c001003053008,69648],[0x600200101c010,4098497],[0x1019001003005004,33,0xfa223c03ea884,4098064],[0x103801003001f03b,24609,0xfaa22c03eb985,0xfa203c03ea80d,0xfaa65003ea810,0xfaa36c03ea899],[0x1010001048055008,17,4098067],[0x1b01305801c010,0xfae62c03ea9c1],[0x300200101c010,4098497],[0x101305900d01c010,27,0xfae62c03ea9c1]]) (
  TL [[0x1019001008005004,135281,0x27ac45003ef084,0x27b046c09eb917],[0x101007e001008072,0x6021071,0xfa460403ea881,0xfa271c03ea185,0xfa204003e880f,0xfa226403e8811,4098267],[0x1008001010019097,135235,0xfa223c03eb885,4098192],[0x1003043001098019,0x6021004,0xfa203803e8883,4098191],[0x1008096001010021,67211417,0x27aa21403f0184,4098192],[0x1008001004096021,0x6019003002024,4100485],[0x104400800109a041,262160,0xfa433403e9886,0x27b244003e9810,0xfa625403e9811],[0x101101008009c008,536577,0xfac21803e9082,0x27b644c09ed112,10412308]]))) (TN (TN (
  TL [[64,0xfa605003eb012,0xfae35403e9815,10287381],[0x1001006024041021,0x4010003002008],[0x43042040021,0xfa650403e9800,0xfa601003eb002,0xfa651803eb805,0xfac51c03e9847,0xfae02803e9809,0xfb004003eb14b,4110417],[0x100300803300f032,16,0xfac00403eb080,0xfa233c03ed9cb,0x274244003eb010,0x274444403eb011,4114643],[0x1021004010001046,71,4098497],[0x100300200101c010,6,0x274680403ea9c1,4110731],[0x1049001048005004,135193,0xfa823c03ee084,10297627],[0x1003002001047021,0x24004010,4102593]]) (
  TL [[0x1011089082010008,565276,0xfac50009cc880,0xfa850803eb001,0xfac01403e8844,0x278a71c03e8947,4098061],[0x11004019005,0x278c41403e9005,0x279045c09e3914,10373403],[0x10083008,0x277640c03eb003,0x277e45803e88d0,0x278645c03e88d7,10363160],[0x102a010008021011,0x1004003002006001,36],[0x1083010011008021,147522,0xfa650009cd080,0xfa211003eb001,4098061],[0x1000800103608b,0xfa604003e90cd,0xfa604409e5110,0xfba24c09e5911],[0x108100107c08d008,69648,0x279844803e9082,0x279c45409e6914],[0x100201001c008001,6,4110720]])) (TN (
  TL [[0x100d019021020001,83918852,0xfb800403eb940,0xfaa11003e8843,0x272862409d5084,0xfa203403e880c,10326157],[32870,0xfa801c03eb881,0xfa832c09d9a07,0xfa864409d910b,0xfa806c03e8899,10330395],[0x1003001051007049,0x6021004010,0xfa233c03ea187,4100307],[0x1043001068003019,0x6021004,0xfa203803ea885,0xfa224003e888f],[0x19004005,0xfa803003eb884,0xfa823c09d890c,4104209],[0x1008001006062021,0x1019003005002024,4,0xfa662c03ee084,4104335],[0x5019069021,0xfae50003ea040,0xfa810c03ee001,0x275621003eb804,0xfa801803ee145,0xfa802403ea008,0xfa852809d8189,0xfa803403ea00c,0xfa853809da08d],[0x103000604404106a,0x40004010008,0xfa433403e988c,0xfb426c03e9811]]) (
  TL [[0x108207201000807e,24609,0xfae60003e8880,0xfa861403eb802,0xfa202803e8807,0xfa272c09ea10b,0xfa204c03e880c,0xfa226403e8814,4098267],[0x3d0a501c010,0xfa861403ea180,10416652],[0x10a903e0a501007e,61,0xfae00403ee000,0xfa851003e8843,0xfb801409d9984,0xfa202003e8806,0xfa203009ef989,0xfa253409e288d,0x27c024803e880e,10422484],[0x300200101c010,0xfa201c03e9181,10424839],[0x1300d01c010,0xfa861403ea181,0x27bc81c03e8807],[0x110100aa008,0x27c645c09efa07,0x27c846403e8819,10430747],[0x300801c010,0xfa201c03eb984,10420743],[0x603d00801c010,0xfb821803ee185,0x27c281c03e8807]]))))
noncomputable def s52_h8 (i : Nat) : List Nat := s52_hT8.get [] i
noncomputable def s52_chk8 (j : Nat) : Bool := stOKF false s52_T s52_t 7 105 s52_st7 (s52_st8 j) (s52_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_0 : sp s52_chk8 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_1 : sp s52_chk8 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_2 : sp s52_chk8 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_3 : sp s52_chk8 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8_4 : sp s52_chk8 20 128 := span_ok (by decide +kernel)
private theorem s52_C8 : sp s52_chk8 148 0 := (range_split s52_C8_0 (range_split s52_C8_1 (range_split s52_C8_2 (range_split s52_C8_3 s52_C8_4))))
theorem s52_I8 : LevelNF false s52_T 8 148 s52_st8 := levelStepF s52_B s52_W s52_I7 s52_C8
noncomputable def s52_stT9 : BTree (Nat × Nat) := TN (TN (
  TL [(0x40030020010a6,0x126007005),(0x4003038002001,0x126007005),(0x40030020010c0,0x126007005),(0x40a7003002001,0x126007005),(0x400300200107e,0x126007005),(0x40030020010e0,0x126007005),(0x5004003002001,0x12607a007),(0x4003002001185,0x126007005)]) (
  TL [(0x5004003002001,0x12607b007),(0x4003195002001,0x126007005),(0x1d004003002001,0x126007005),(0x5004003002001,0x126007160)])) (
  TL [(0x400300203b001,0x126007005),(0x40cd003002001,0x126007005),(0x4003002109001,0x126007005),(0x40030020f1001,0x126007005),(0x5004003002001,0x12614c007),(0x4003002172001,0x126007005),(0x4003150002001,0x126007005),(0x40030e1002001,0x126007005)])
noncomputable def s52_st9 (i : Nat) : List Nat := getW swAt (s52_stT9.get (0,0) i)
noncomputable def s52_hT9 : BTree (List Nat) := TN (TN (
  TL [[0x100d008017014001,0x2f02a006003,0x271460809c48c2,0x271880809c59c2,0x271c61009c68c4,0xfa251409c78c5,0x272271409c8185,0x272631809c9205,0xfa651c09ca186,0x272a32003eb008,0xfae02c03e884a,0x272c73403e980c,0x273034009cb8cf,0x273234403e8950,0xfa205003e8813,0xfa206c03e8819],[0x44041006003030,0xfac00803e9840,0xfae01403e9804,0xfa612003e9806,0xfa602803eb148,0xfa603003eb80b,0x273433403eb00d,0xfa603c09cd9cd,0xfae04009ce0cf,0x273c34009ce890,0x274074009cf910,0x274224403e9811,0x274644409d10d1,0xfae15003ec813,0xfa615403ed154,0xfb406c03eb819],[0x47006003045,0x271230403e9041,0x274870403eb141,0x274a31003e9004,0x274c31403ee005,0xfa401809d39c5,0xfac01c09d40c6,0xfa452009ca8c7,0xfb802c03e900a,0xfa413403e900c,0xfba03c03eb14d,0xfac04403ef010,0x275234c03e9013,0xfa405403ee014,0xfb806c03ef819],[0x104c01104b010008,0x50006003034,0xfa410403eb140,0xfa851403e8844,0x275461c03e9006,0x273662009d5888,0xfa203c03e894b,0x275834c03e8813,0x275c75009d68d4,10320085],[50442324,0x271a30403e8801,0xfa200809d81c1,0x276270809d28c2,0x276431403e8805,0xfa211c09d99c5,0xfa402003e9947,0xfa852c03ea84b,0xfa204003e880d,4098068],[0x100303d057056010,0x6003e006,0xfaa50409c78c1,0x274c30809da1c1,0x276431009da9c2,0x276e31809db184,0xfae01c09dc186,0xfaa12803ee008,0x277262c03eb94b,0xfaa03403ee00c,0x277424003ea80f,0xfaa04403ea950,0x277665003ea813,0x277a36c09de099],[0x1005062019061021,24579,0xfae50003ea040,0xfa810c03ee001,0x277221003eb844,0xfa802403ea007,0x277c62803ea00a,0x277e22c03ea00b,0x278242c09e00cb,0xfa803809d018b,0x278423c03ea00f,0x278624003ea010,0x278825c09d7190,0x278c36c09e289b,10369307],[0x2100601b06c,0xfa650409c98c1,0x275030809e41c1,0x279270803e9142,0x279471409db8c5,0xfa402003e9807,0xfa413403ee00b,0xfb404003eb14d,0xfb805009e5891,10379419]]) (
  TL [[0x10040100110ae008,0x6003005021019,0xfb800403ed140,0x277621003e8843,0x281221403ee005,0x27e262809d7185,0x27c462c0a0508b,0x280c23c03e880e,0x28184500a058d4,0x281c35c0a06897,0x282026c0a07917,0x282446c0a088db],[0x102a0b200601b021,0x2401103e,0x275020403e9940,0xfa40080a09981,0x282861c09e9887,0x280834009fd08c,0x282c26c0a0a9d0],[0x1b0030190b4010,0xfae50003e8840,0x276420c03ef801,0x27782140a0b983,0x27d022403e8807,0x27e662c0a0c189,0x283263809fe88e,0x280e24009ff88f],[0x102100601b0b9010,28,0xfb450003e8840,0x276e21003ee001,0x283461003ee144,0x279821809de885,0x27da22803e8807,0x283662803e894a,0x280823c09fa98b,0x28102400a0e18f,10530961]])) (
  TL [[0x100600d06e06d001,0x7402a031008,0xfa450009c4880,0xfa650409e6980,0xfa211003e9002,0xfa851403ea845,0x279c32803e9006,0xfa252c09e78cb,0x27a272c09e818b,0x27a633009e920b,0xfa254009ea18c,0xfa205003e8813,0xfa206c03e8819],[0x107c01107b010008,0x8000600300f,0xfac50009cb080,0x275460403eb001,0x27aa20803eb002,0x27ae40809eb0c2,0xfa211009cd982,0xfac01803ea145,0x27b072c03e894b,0x27b233c03e880f,0x27b644809ed092,0x27b824c03e8813,0x27bc44c09ee8d3,0x27c035009ef894,0x27c475009f0914,0x27c835409f1895,10430741],[0x100801b00308c001,53292,0xfa650009c6880,0x272e20409f3180,0xfba00803e9941,0xfa851403ea845,0x27ce72009e70c8,0xfa252c09f40cb,0xfa254009f49cb,0xfa205009f5093],[0x100d09001008f001,0x9402a00601c008,0xfae50009c7880,0x273020409f5980,0xfbc00803eb941,0x277421403e8844,0xfb411803ea145,0x27d872009e78c8,0x27da33009f40ca,0x27dc64003e8950,0x27de25003e8813],[0x1005096019021095,0x6003004,0xfae50003e8840,0xfa210c03ef001,0x277c61003ea844,0x27e021403eb805,0xfa201c09d0185,0xfa202409ec1c7,0x27dc22803e884a,0xfa203c03e880e,0xfa204009f898f,0x27c464009f9090,0x27e825c09f9896,0x27ec36c09fa8da],[0x102109b00601b001,0x99024008,0xfa650009c9880,0x273220409fb980,0xfac00803e9941,0x279621803ea845,0x27f072009e98c8,0x27f272c09f68cb,0x27f425403e8814],[50442399,0xfb250003e8840,0x274a20403e8841,0x27f660403e9141,0x275220803e9002,0xfa851403ea845,0x279c21c03e8807,0xfa202009fe187,0x27d422809ec988,0xfa204003e880b,0x27fc74009fe8d0,0x27fe36403e8814],[0x100603d0a40a3010,708670,0xfae50003e8840,0xfa850409d3081,0xfb80080a00181,0xfa851403e8844,0xfb801809e1185,0xfa251c09e7887,0x280471c0a00987,0xfa20200a01a07,0x27de22c03e880a,0xfa203003e894b,0x280834409fe8cf,0xfa204c0a02991,0x280e2640a03194,10502363]])
noncomputable def s52_h9 (i : Nat) : List Nat := s52_hT9.get [] i
noncomputable def s52_chk9 (j : Nat) : Bool := stOKF false s52_T s52_t 8 148 s52_st8 (s52_st9 j) (s52_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C9 : sp s52_chk9 20 0 := span_ok (by decide +kernel)
theorem s52_I9 : LevelNF false s52_T 9 20 s52_st9 := levelStepF s52_B s52_W s52_I8 s52_C9
noncomputable def s52_stT10 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,1204231)]
noncomputable def s52_st10 (i : Nat) : List Nat := getW swAt (s52_stT10.get (0,0) i)
noncomputable def s52_hT10 : BTree (List Nat) := 
  TL [[0x1b006003002,0x271450009c4840,0x271850409c5841,0x271c11009c6843,0x272011409c7944,0x272451809c8846,0x272812409c9848,0x272c12809ca949,0x273013409cb84c,0x273413809cc94d,0x273815009cd852]]
noncomputable def s52_h10 (i : Nat) : List Nat := s52_hT10.get [] i
noncomputable def s52_chk10 (j : Nat) : Bool := stOKF false s52_T s52_t 9 20 s52_st9 (s52_st10 j) (s52_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C10 : sp s52_chk10 1 0 := span_ok (by decide +kernel)
theorem s52_I10 : LevelNF false s52_T 10 1 s52_st10 := levelStepF s52_B s52_W s52_I9 s52_C10
theorem s52_L : LowN false s52_R s52_T 11 := lowSearchF s52_B s52_I10 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 10 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 240757136386643831 528987512538363767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 11 := s52_L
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩], 18⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_95014__k12_aux

theorem PEqualNP.Outside.V_meta_95014__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185278843604341576926706640844663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441185278843604341576926706640844663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_95014__k12_aux.upper, PEqualNP.Outside.V_meta_95014__k12_aux.lower⟩
