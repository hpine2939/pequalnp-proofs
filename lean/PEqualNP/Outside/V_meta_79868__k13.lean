import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79868__k13_aux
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
  | 3 => 0xfcfcfcfcfcfcfcfc
  | 4 => 0xffccffccffccffcc
  | 5 => 0xfff0fff0fff0fff0
  | 6 => 0xfe00fe00fe00fe
  | 7 => 0xffaaffaaffaaffaa
  | 8 => 0xfefefefefefefefe
  | 9 => 0xff00ff00ff00ff00
  | 10 => 0xee00ee00ee00ee
  | 11 => 0xeeeeeeeeeeeeeeee
  | 12 => 0x2aaa2aaa2aaa2aaa
  | 13 => 0x8888888888888888
  | 14 => 0xa0a0a0a0a0a0a0a0
  | 15 => 0xc0c0c0c0c0c0c0c0
  | 16 => 0x8080808080808080
  | 17 => 0xaaa0aaa0aaa0aaa
  | 18 => 0xe8e8e8c0e8e8e8c0
  | 19 => 0xffff0000ffff0000
  | 20 => 0x8f8f8f808f8f8f80
  | 21 => 0x4c4c4c4c4c4c4c4c
  | 22 => 0xaaaaaa88aaaaaa88
  | 23 => 0xaaaaaa00aaaaaa00
  | 24 => 0xff88ff88ff88ff88
  | 25 => 0xffff8888ffff8888
  | 26 => 0xeaeaeac0eaeaeac0
  | 27 => 0x5f5f5f005f5f5f00
  | 28 => 0xaa88aa88aa88aa88
  | 29 => 0xe0e0e0c0e0e0e0c0
  | 30 => 0xfcfcfc54fcfcfc54
  | 31 => 0xaaaa0000aaaa
  | 32 => 0xfcfcfc00fcfcfc00
  | 33 => 0xffffc0c0ffffc0c0
  | 34 => 0xaaaaaa80aaaaaa80
  | 35 => 0xfcfcfcc0fcfcfcc0
  | 36 => 0xa8a8a800a8a8a800
  | 37 => 0x5757570057575700
  | 38 => 0xa8a8a8a8a8a8a8a8
  | 39 => 0x3c3c3c003c3c3c00
  | 40 => 0xc3c3c300c3c3c300
  | 41 => 0x20202aa020202aa
  | 42 => 0xfaf8faf8faf8faf8
  | 43 => 0xffffa080ffffa080
  | 44 => 0x5a5a78785a5a7878
  | 45 => 0xaa88a080aa88a080
  | 46 => 0xffffff00ffffff00
  | 47 => 0xaaaaa0a0aaaaa0a0
  | 48 => 0xa222a000a222a
  | 49 => 0xecececccecececcc
  | 50 => 0xfafafaf0fafafaf0
  | 51 => 0x5a5a5af05a5a5af0
  | 52 => 0x8888880088888800
  | 53 => 0x7f7f7f007f7f7f00
  | 54 => 0xf0f0f000f0f0f00
  | 55 => 0xf8f8f8f8f8f8f8f8
  | 56 => 0xfffff0f0fffff0f0
  | 57 => 0xaaa0aaa0aaa0aaa0
  | 58 => 0xffec0000ffec
  | 59 => 0xffffa0a0ffffa0a0
  | 60 => 0xffffccccffffcccc
  | 61 => 0xf080f080f080f08
  | 62 => 0x7070707070707070
  | 63 => 0xffffffccffffffcc
  | _ => 0
noncomputable def swAt_1 : Nat → Nat
  | 0 => 0xffcc0000ffcc
  | 1 => 0xf0c0f0c0f0c0f0c
  | 2 => 0x8f8f8f008f8f8f00
  | 3 => 0xf0f0f080f0f0f08
  | 4 => 0x3f3f3f003f3f3f00
  | 5 => 0xcfcfcf00cfcfcf00
  | 6 => 0xc0c0c0c0c0c0c0c
  | 7 => 0x5f4c5f4c5f4c5f4c
  | 8 => 0xccc0ccc0ccc0ccc0
  | 9 => 0xeeeceeeceeeceeec
  | 10 => 0x44444c4c44444c4c
  | 11 => 0x5f5f5f4c5f5f5f4c
  | 12 => 0xaaaaaaa0aaaaaaa0
  | 13 => 0x4c4c4ccc4c4c4ccc
  | 14 => 0xcccccc00cccccc00
  | 15 => 0xeeeeeecceeeeeecc
  | 16 => 0x444444cc444444cc
  | 17 => 0x8f8f8f888f8f8f88
  | 18 => 0x2f2f2f002f2f2f00
  | 19 => 0xd0d0d0d0d0d0d0d0
  | 20 => 0xa0a0a0a0a0a0a0a
  | 21 => 0x3333330033333300
  | 22 => 0xf0caf8c0f0caf8c
  | 23 => 0x2a2a2a2a2a2a2a2a
  | 24 => 0xff00ffaaff00ffaa
  | 25 => 0xc0c0c0eac0c0c0ea
  | 26 => 0xaa000000aa
  | 27 => 0xc0c0cae0c0c0cae
  | 28 => 0x2a2a2a002a2a2a00
  | 29 => 0xffc0ffc0ffc0ffc0
  | 30 => 0xffffffc0ffffffc0
  | 31 => 0xffc00000ffc0
  | 32 => 0xffa8ffa8ffa8ffa8
  | 33 => 0xa8a80000a8a8
  | 34 => 0x3c3c3c3c3c3c3c3c
  | 35 => 0xff3cff3cff3cff3c
  | 36 => 0x3c3c00003c3c
  | 37 => 0x2828282828282828
  | 38 => 0x8282828282828282
  | 39 => 0x2a2a2aaa2a2a2aaa
  | 40 => 0x808080aa808080aa
  | 41 => 0xf0f0f000f0f0f000
  | 42 => 0x888888aa888888aa
  | 43 => 0xcfcfcfc0cfcfcfc0
  | 44 => 0x545454fc545454fc
  | 45 => 0x8a8a8a008a8a8a00
  | 46 => 0x8a8a8a8a8a8a8a8a
  | 47 => 0x80808aa080808aa
  | 48 => 0xaeaeae0caeaeae0c
  | 49 => 0x5070507050705070
  | 50 => 0xa0a2a2a0a0a2a2a
  | 51 => 0xaaaa8888aaaa8888
  | 52 => 0x88888a8a88888a8a
  | 53 => 0x8880888088808880
  | 54 => 0xeeec0000eeec
  | 55 => 0xa080a080a080a08
  | 56 => 0xaa880000aa88
  | 57 => 0x55445f4c55445f4c
  | 58 => 0xaa0aaa0aaa0aaa0a
  | 59 => 0xffccf0c0ffccf0c0
  | 60 => 0x8888888088888880
  | 61 => 0xfafafaf8fafafaf8
  | 62 => 0xa0a0a080a0a0a08
  | 63 => 0x4444444c4444444c
  | _ => 0
noncomputable def swAt_2 : Nat → Nat
  | 0 => 0x505050f0505050f0
  | 1 => 0xa0a0aaa0a0a0aaa
  | 2 => 0xf8f8f8f0f8f8f8f0
  | 3 => 0xc8c8c8c0c8c8c8c0
  | 4 => 0xe0e0e0c0e0e0e0c
  | 5 => 0xa0a0a000a0a0a00
  | 6 => 0xc0c0ccc0c0c0ccc
  | 7 => 0xc0c0c0f0c0c0c0f0
  | 8 => 0xffff8080ffff8080
  | 9 => 0xecececececececec
  | 10 => 0xffa0ffa0ffa0ffa0
  | 11 => 0xcccc0000cccc
  | 12 => 0xfff8fff8fff8fff8
  | 13 => 0xecec0000ecec
  | 14 => 0xff70ff70ff70ff70
  | 15 => 0xffffff88ffffff88
  | 16 => 0xff880000ff88
  | 17 => 0xfffffff0fffffff0
  | 18 => 0x8888f8f88888f8f8
  | 19 => 0xff00fff0ff00fff0
  | 20 => 0x202020202020202
  | 21 => 0xc4c4c4c4c4c4c4c4
  | 22 => 0xddd0ddd0ddd0ddd0
  | 23 => 0xf0c0f0c0f0c0f0c0
  | 24 => 0xff00ffccff00ffcc
  | 25 => 0xdddddd00dddddd00
  | 26 => 0xcc44cc44cc44cc44
  | 27 => 0xf050f050f050f050
  | 28 => 0xaa80aa80aa80aa80
  | 29 => 0xc0c0c000c0c0c000
  | 30 => 0xaaa8aaa8aaa8aaa8
  | 31 => 0xfffc0000fffc
  | 32 => 0xffffaa88ffffaa88
  | 33 => 0xccccccc0ccccccc0
  | 34 => 0xf0f0f0c0f0f0f0c
  | 35 => 0x8888a8a88888a8a8
  | 36 => 0xc0c0c0ccc0c0c0cc
  | 37 => 0x808080808080808
  | 38 => 0x888800008888
  | 39 => 0xcececececececece
  | 40 => 0xff0aff0aff0aff0a
  | 41 => 0xa0a00000a0a
  | 42 => 0xcccceeeecccceeee
  | 43 => 0xcc00cc00cc00cc
  | 44 => 0xc0c00000c0c0
  | 45 => 0xfffcfffcfffcfffc
  | 46 => 0xfcfc0000fcfc
  | 47 => 0xff0cff0cff0cff0c
  | 48 => 0xc0c00000c0c
  | 49 => 0x3030303030303030
  | 50 => 0xccccfcfcccccfcfc
  | 51 => 0xcc0ccc0ccc0ccc0c
  | 52 => 0xcc000000cc
  | 53 => 0xf000f000f000f0
  | 54 => 0x22aa22aa22aa22aa
  | 55 => 0xc8c8c8c8c8c8c8c8
  | 56 => 0x33ff20a033ff20a0
  | 57 => 0xfafac800fafac800
  | 58 => 0xffccff80ffccff80
  | 59 => 0x33007f0033007f00
  | 60 => 0xfafa0000fafa
  | 61 => 0xfaf80000faf8
  | 62 => 0xa2a2a2a2a2a2a2a2
  | 63 => 0x7770777077707770
  | _ => 0
noncomputable def swAt_3 : Nat → Nat
  | 0 => 0xfafafafafafafafa
  | 1 => 0xaa00aa00aa00aa
  | 2 => 0xffffcc00ffffcc00
  | 3 => 0x3300330033003300
  | 4 => 0xaaaa8800aaaa8800
  | 5 => 0x3333202033332020
  | 6 => 0xf0f0c000f0f0c000
  | 7 => 0xff00a000ff00a0
  | 8 => 0xeca0eca0eca0eca0
  | 9 => 0x32fa32fa32fa32fa
  | 10 => 0xcc00cc00cc00cc00
  | 11 => 0xb3a0b3a0b3a0b3a0
  | 12 => 0xa080a080a080a080
  | 13 => 0xc800c800c800c8
  | 14 => 0x3700370037003700
  | 15 => 0xfac8fac8fac8fac8
  | 16 => 0xaf8caf8caf8caf8c
  | 17 => 0x7350735073507350
  | 18 => 0xcae0cae0cae0cae
  | 19 => 0x222a222a222a222a
  | 20 => 0x88008800880088
  | 21 => 0xe0e0e0e0e0e0e0e0
  | 22 => 0xeeee0000eeee
  | 23 => 0x3232323232323232
  | 24 => 0xfa00fa00fa00fa
  | 25 => 0x5050505050505050
  | 26 => 0x88aa88aa88aa88aa
  | 27 => 0xffff3030ffff3030
  | 28 => 0xfffff000fffff000
  | 29 => 0xa0aaa0aaa0aaa0aa
  | 30 => 0x2222222222222222
  | 31 => 0xaa00aa00aa00aa00
  | 32 => 0xf000f000f000f000
  | 33 => 0x4444444444444444
  | 34 => 0x4040404040404040
  | 35 => 0x8c8c8c8c8c8c8c8c
  | 36 => 0xcccc8888cccc8888
  | 37 => 0xcccc4444cccc4444
  | 38 => 0xeaeaeaeaeaeaeaea
  | 39 => 0xaaaaeeeeaaaaeeee
  | 40 => 0x5555550055555500
  | 41 => 0xfafafafa
  | 42 => 0xffffffff00000000
  | 43 => 0xffffffff0a0a0a0a
  | 44 => 0xaaaaaaaa00000000
  | 45 => 0xffffffffaaaaaaaa
  | 46 => 0xaaaaaaaa
  | 47 => 0x5555555500000000
  | 48 => 0xfffffffff0f0f0f0
  | 49 => 0xf0f0f0f00000000
  | 50 => 0xeeeee0e0eeeee0e0
  | 51 => 0xffffffffff00ff00
  | 52 => 0xffffffffffff0000
  | 53 => 0xffeeffe0ff00ff00
  | 54 => 0xffffffffeeeee0e0
  | 55 => 0xffecffecffeca0a0
  | 56 => 0xfffff0f0ff00f000
  | 57 => 0xffffffccffff0000
  | 58 => 0xfcfcfcfcfcfccccc
  | 59 => 0xfffffff0ff00ff00
  | 60 => 0xeeeeeeeeeecceecc
  | 61 => 0xffccffccffcc0000
  | 62 => 0xfffff0f0fffff000
  | 63 => 0xeeeeeeeeeeee0000
  | _ => 0
noncomputable def swAt_4 : Nat → Nat
  | 0 => 0xeeeeeeeeeeeea0a0
  | 1 => 0xffffffffa0a0a0a0
  | 2 => 0xffffaaaaffff0000
  | 3 => 0xfffff0c0fffff0c0
  | 4 => 0xeeeeeeeeeeeee0e0
  | 5 => 0xeeeeeeeeee00ee00
  | 6 => 0xffffe0e0ffffe0e0
  | 7 => 0xffeef0e0ffeef0e0
  | 8 => 0xffeeffeeffeef0e0
  | 9 => 0xffeef0e0ffee0000
  | 10 => 0xffffeeeeffff0000
  | 11 => 0xeeeeeeee00000000
  | 12 => 0xffeeffeeff00ff00
  | 13 => 0xfffff0f000000000
  | 14 => 0xfffffcfccccccccc
  | 15 => 0xeeeeececcccccccc
  | 16 => 0xeeeee0e000000000
  | 17 => 0xf0f0f0f0f0f00000
  | 18 => 0xeeeeeee0ee00ee00
  | 19 => 0xeeeeeee0eeeeee00
  | 20 => 0xfffff0f0ffff0000
  | 21 => 0xffaaffaaffaa0000
  | 22 => 0xffaaffaaffaaa0a0
  | 23 => 0xfafafafafa00fa00
  | 24 => 0xfafafafafafa0000
  | 25 => 0xfafafafafafafac8
  | 26 => 0xffaaf0a0ffaaf0a0
  | 27 => 0xfca8fca8fca8fca8
  | 28 => 0xffaaffaaffaaf0a0
  | 29 => 0xffaaffaaffaacc88
  | 30 => 0xffaafca8ffaacc88
  | 31 => 0xfffff0a0fffff0a0
  | 32 => 0xfffffffff0a0f0a0
  | 33 => 0xf0a0f0a0f0a0f0a0
  | 34 => 0xffaaffaa00000000
  | 35 => 0xffffffffffaaf0a0
  | 36 => 0xffaaffa0ff00ff00
  | 37 => 0xffaaf0a000000000
  | 38 => 0xffccaa88ffccaa88
  | 39 => 0xfffcfaf8ffccaa88
  | 40 => 0xffeef0e0ffccf0c0
  | 41 => 0xffaaf0a0ff00f000
  | 42 => 0xffeefaeaffccf0c0
  | 43 => 0xfcfcfcfcfcfc0000
  | 44 => 0xfffcfffcfffcff00
  | 45 => 0xfffffffff0c0f0c0
  | 46 => 0xffffffffaa88aa88
  | 47 => 0xfffcfffcfffc0000
  | 48 => 0xeeeeececeeeeecec
  | 49 => 0xffaaffa0ffaaffa0
  | 50 => 0xaaaaaaaaaa00aa00
  | 51 => 0xffccffcc00000000
  | 52 => 0xffffffffffccf0c0
  | 53 => 0xfffff0f0ffccf0c0
  | 54 => 0xeeeeeeeeeeeecccc
  | 55 => 0xaaaaaaaaaaaa0000
  | 56 => 0xffccfac8ffccaa88
  | 57 => 0xf0f0f0f0f000f000
  | 58 => 0xf0f0f0f0f0c0f0c0
  | 59 => 0xfafafafafaf8faf8
  | 60 => 0xaaaaaaaaaaaaaa88
  | 61 => 0xf0f0f0f0f0f0f0c0
  | 62 => 0xffaaf0a0ff88f080
  | 63 => 0xfffff0f0ccccc0c0
  | _ => 0
noncomputable def swAt_5 : Nat → Nat
  | 0 => 0xffffffffaaaaa0a0
  | 1 => 0xffecffecff00ff00
  | 2 => 0xffeeffecff00ff00
  | 3 => 0xeeeee0e0eecce0c0
  | 4 => 0xfffffcfcffccfccc
  | 5 => 0xffaaffaaffaaff00
  | 6 => 0xffffffffffffa0a0
  | 7 => 0xfffffffffffff0f0
  | 8 => 0xfff0fff0ff00ff00
  | 9 => 0xfffcfffcffccffcc
  | 10 => 0xfffcfffcf0f0f0f0
  | 11 => 0xffffffffffccffcc
  | 12 => 0xffffffffffffe0e0
  | 13 => 0xffffffffe0e0e0e0
  | 14 => 0xffeeffee00000000
  | 15 => 0xffeeffeeffeeffee
  | 16 => 0xfcfcfcfccccccccc
  | 17 => 0xffeeffeef0e0f0e0
  | 18 => 0xffeeffeeffee0000
  | 19 => 0xffffeeeef0f0e0e0
  | 20 => 0xfffff0f0eeeee0e0
  | 21 => 0xeeeeeee0eeeeeee0
  | 22 => 0xeeeeeeeeeee0eee0
  | 23 => 0xffeeffe0ffeeffe0
  | 24 => 0xfffffff0ffffff00
  | 25 => 0xeeeee0e0eeee0000
  | 26 => 0xaaaaa0a0aaaa0000
  | 27 => 0xffffeeeeffffe0e0
  | 28 => 0xffeeffeeffe0ffe0
  | 29 => 0xeeeeeeeee0e0e0e0
  | 30 => 0xeeeeeeeeeeeeee00
  | 31 => 0xffffffffffffff00
  | 32 => 0xffffeeeeffffee00
  | 33 => 0xfffffffffff0fff0
  | 34 => 0xfefefefefef0fef0
  | 35 => 0xffeeffeeffeeff00
  | 36 => 0xaaaaaaaaaaaaa0a0
  | 37 => 0xffffffffffffcccc
  | 38 => 0xffecffecffecffec
  | 39 => 0xffffececffffecec
  | 40 => 0xffffececffff0000
  | 41 => 0xececececec00ec00
  | 42 => 0xecececececec0000
  | 43 => 0xffcca080ffcca080
  | 44 => 0xffffa0a0ff00a000
  | 45 => 0xffffffa0ff00ff00
  | 46 => 0xffffaaaa00000000
  | 47 => 0xffccffcca080a080
  | 48 => 0xffecffeca0a0a0a0
  | 49 => 0xffffececa0a0a0a0
  | 50 => 0xffffffa0a0a0a0a0
  | 51 => 0xfffffac8fffffac8
  | 52 => 0xfffffffffac8fac8
  | 53 => 0xfafafac8fafafac8
  | 54 => 0xffffffffffffffcc
  | 55 => 0xfafafafafac8fac8
  | 56 => 0xfafafafafafac8c8
  | 57 => 0xffffffffcccccccc
  | 58 => 0xfffffafaffff0000
  | 59 => 0xfafafafafafafa00
  | 60 => 0xfefefefefeccfecc
  | 61 => 0xfffffafafffffa00
  | 62 => 0xfefefefefefecccc
  | 63 => 0xfffafffafffaff00
  | _ => 0
noncomputable def swAt_6 : Nat → Nat
  | 0 => 0xfffffffffca8fca8
  | 1 => 0xfffffca8fffffca8
  | 2 => 0xffaafca8ffaafca8
  | 3 => 0xfffffcfcffff0000
  | 4 => 0xffaaffaafca8fca8
  | 5 => 0xfffffcfcffffcccc
  | 6 => 0xffaaffaaf0a0f0a0
  | 7 => 0xfffffffffffff0a0
  | 8 => 0xffeefcecffeefcec
  | 9 => 0xffffffaaffff0000
  | 10 => 0xfffff0f0ffaaf0a0
  | 11 => 0xffaaf0a0ffaa0000
  | 12 => 0xffffffffffaaffaa
  | 13 => 0xffffffaaf0f0f0a0
  | 14 => 0xffffffaafffff0a0
  | 15 => 0xffeeffeefcecfcec
  | 16 => 0xfff0fff0fff0ff00
  | 17 => 0xffeeffeeffeecccc
  | 18 => 0xfcfca8a8fcfca8a8
  | 19 => 0xfffcffa8fffcffa8
  | 20 => 0xfffffffffcfca8a8
  | 21 => 0xfffcaaa8fffcaaa8
  | 22 => 0xffffaaaaffffaaaa
  | 23 => 0xf0f0f0f000000000
  | 24 => 0xffffaaaaf0f0a0a0
  | 25 => 0xffffaaaaff00aa00
  | 26 => 0xffffffffffccaa88
  | 27 => 0xffffaaaaffccaa88
  | 28 => 0xffffaaaafcfca8a8
  | 29 => 0xffffeeeefcfcecec
  | 30 => 0xffffffaafff0ffa0
  | 31 => 0xffffaaaafff0aaa0
  | 32 => 0xffffeeeeffcceecc
  | 33 => 0xeeeeeeeecccccccc
  | 34 => 0xfffffcfcfffffcfc
  | 35 => 0xffeeffeeffccffcc
  | 36 => 0xfafafafaf0f0f0f0
  | 37 => 0xffaaffaaff00ff00
  | 38 => 0xfffffafafffff0f0
  | 39 => 0xfac8fac8f0c0f0c0
  | 40 => 0xfca8fca8fc00fc00
  | 41 => 0xffffffaaffffff00
  | 42 => 0xfcecfcecfcccfccc
  | 43 => 0xfffff0a0fffff000
  | 44 => 0xfcfca8a8fcfc0000
  | 45 => 0xffccaa88ffcc0000
  | 46 => 0xfcfcececfcfccccc
  | 47 => 0xfffff0f0aaaaa0a0
  | 48 => 0xfaeafaeaf0c0f0c0
  | 49 => 0xfffcfffcaaa8aaa8
  | 50 => 0xfffffcfcaaaaa8a8
  | 51 => 0xfffcfffcffa8ffa8
  | 52 => 0xfcfcfcfca8a8a8a8
  | 53 => 0xfffffcfcffffa8a8
  | 54 => 0xffccffccaa88aa88
  | 55 => 0xffffffccaaaaaa88
  | 56 => 0xffffffccffffaa88
  | 57 => 0xfffcfffcfaf8faf8
  | 58 => 0xfffffff0aaaaaaa0
  | 59 => 0xfffffcfceeeeecec
  | 60 => 0xfffffff0ffaaffa0
  | 61 => 0xffffffffffa8ffa8
  | 62 => 0xffffa8a8ffffa8a8
  | 63 => 0xfffffcfcff00fc00
  | _ => 0
noncomputable def swAt_7 : Nat → Nat
  | 0 => 0xffffffffaaaaaa00
  | 1 => 0xfcfcfca8fcfcfca8
  | 2 => 0xfcfcfcfcfcfcfc00
  | 3 => 0xfcfcfcfcfca8fca8
  | 4 => 0xfffffcfcfffffc00
  | 5 => 0xfcfcfcfcfc00fc00
  | 6 => 0xfcfcfcfcfcfca8a8
  | 7 => 0xffffffffffffaa88
  | 8 => 0xfaf8faf8aa88aa88
  | 9 => 0xf0e0f0e0f0e0f0e0
  | 10 => 0xfffffffffffff0c0
  | 11 => 0xaaaaaaaaaa88aa88
  | 12 => 0xffffaaa8ffffaaa8
  | 13 => 0xffeeffecffeeffec
  | 14 => 0xfffffffcffccffcc
  | 15 => 0xffccffccffccf0c0
  | 16 => 0xffccf0c0ffcc0000
  | 17 => 0xfffffafaffffaaaa
  | 18 => 0xeeeeeeeeecececec
  | 19 => 0xffaaffaaffa0ffa0
  | 20 => 0xffeeffeeffecffec
  | 21 => 0xffffaaaaffffa0a0
  | 22 => 0xffccffccf0c0f0c0
  | 23 => 0xffffffccf0f0f0c0
  | 24 => 0xffffffccfffff0c0
  | 25 => 0xfafafafafaf0faf0
  | 26 => 0xffffaaaaffffaa00
  | 27 => 0xf0f0f0c0f0f0f0c0
  | 28 => 0xffffaaaaffffaa88
  | 29 => 0xfffff0f0fffff0c0
  | 30 => 0xffeeffeeffeeffcc
  | 31 => 0xffccffccffccaa88
  | 32 => 0xfffcfffcfffcffcc
  | 33 => 0xffaaff88ffaaff88
  | 34 => 0xfafaf8f8aaaa8888
  | 35 => 0xffffeeeeff00ee00
  | 36 => 0xffffeeeeffffeecc
  | 37 => 0xfffffcfcfffffccc
  | 38 => 0xffaaffaaffaaff88
  | 39 => 0xaaaaaaaaaaaa8888
  | 40 => 0xf0f0f0f0f0f0c0c0
  | 41 => 0xffaaffaaff88ff88
  | 42 => 0xffffffffeeeeecec
  | 43 => 0xfffffff0ffccffc0
  | 44 => 0xeeeceeec00000000
  | 45 => 0xfffcfffcfffccccc
  | 46 => 0xffffffffffaaffa0
  | 47 => 0xeeeeecec00000000
  | 48 => 0xfffffafaaaaaaaaa
  | 49 => 0xfafafafaaaaaaaaa
  | 50 => 0xeeeeececeeeecccc
  | 51 => 0xffaaffa0ffaaff00
  | 52 => 0xaaaaa8a8aaaa8888
  | 53 => 0xaaaaaaa0aaaaaa00
  | 54 => 0xfafafaf0aaaaaa00
  | 55 => 0xeeeeeecc00000000
  | 56 => 0xeeeeeeeeeeeeeecc
  | 57 => 0xaaaaaaaaaaaaaa00
  | 58 => 0xf0f0f0f0f0f0f000
  | 59 => 0xfcfcfcfcfcfcfccc
  | 60 => 0xfcfcfcfcfcccfccc
  | 61 => 0xeeeeeeeeeeeceeec
  | 62 => 0xffffaaaaffffaaa0
  | 63 => 0xeeeeeeeeeeeeecec
  | _ => 0
noncomputable def swAt_8 : Nat → Nat
  | 0 => 0xffaaffaaffaaffa0
  | 1 => 0xfefefefe00000000
  | 2 => 0xffffeeeeffffeeee
  | 3 => 0xfefefefef0f0f0f0
  | 4 => 0xffffffffeeeeeeee
  | 5 => 0xaaaaaaaaa0a0a0a0
  | 6 => 0xecececec00000000
  | 7 => 0xffffffffecececec
  | 8 => 0xffffffa0ffffffa0
  | 9 => 0xffffffffffa0ffa0
  | 10 => 0xffffa0a000000000
  | 11 => 0xffffcccc00000000
  | 12 => 0xffffff0000000000
  | 13 => 0xfffffafa00000000
  | 14 => 0xfffafffaff00ff00
  | 15 => 0xfafafafa00000000
  | 16 => 0xfcfcfcfc00000000
  | 17 => 0xfffffffffcfcfcfc
  | 18 => 0xffffffaaffffffaa
  | 19 => 0xfffafffaf0f0f0f0
  | 20 => 0xfff0fff000000000
  | 21 => 0xfffffffff0f0a0a0
  | 22 => 0xf0f0a0a0f0f0a0a0
  | 23 => 0xffffffffffffaaaa
  | 24 => 0xffffffaaff00ff00
  | 25 => 0xffffeeeeffffcccc
  | 26 => 0xfffafffafff0fff0
  | 27 => 0xf0a0f0a0f000f000
  | 28 => 0xf0f0a0a0f0f00000
  | 29 => 0xaaaaa0a000000000
  | 30 => 0xfffff0f0ffffa0a0
  | 31 => 0xffffffffa8a8a8a8
  | 32 => 0xfffcfffcff00ff00
  | 33 => 0xffffffcc00000000
  | 34 => 0xffffffffaaaa8888
  | 35 => 0xaaaaa8a8aaaaa8a8
  | 36 => 0xffffccccff00cc00
  | 37 => 0xffffffccff00ff00
  | 38 => 0xffffaaaaffff8888
  | 39 => 0xaaaaaaaa88888888
  | 40 => 0xaaaaaaaaa8a8a8a8
  | 41 => 0xffffaaa0ffffaaa0
  | 42 => 0xffffffffaaa0aaa0
  | 43 => 0xfffffff0ffff0000
  | 44 => 0xfff0fff0fff00000
  | 45 => 0xffffffaa00000000
  | 46 => 0xfffffff000000000
  | 47 => 0xf0f0f0f0f0a0f0a0
  | 48 => 0xaaaaaaaaaaa0aaa0
  | 49 => 0xfafafafafafaaaaa
  | 50 => 0xfffafffafffafffa
  | 51 => 0xfffffafafffffafa
  | 52 => 0xfffffffffafafafa
  | 53 => 0xf0f0f0f0a0a0a0a0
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

def s17_T : Nat := 0xfee8fee8fee8fee8
def s17_R : List Nat := [0, 1, 2, 3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s17_B s10_B s10_L (by decide +kernel)
theorem s17_S1 : SliceN true s17_R s17_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s17_B s10_B s10_L (by decide +kernel)
theorem s17_S2 : SliceN true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s17_B s10_B s10_L (by decide +kernel)
theorem s17_S3 : SliceN true s17_R s17_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s17_B s10_B s10_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 4, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
  · exact s17_S1
  · exact s17_S2
  · exact s17_S3
def s17_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | _ => (0,[])
def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s17_permAt : Nat → List Nat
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
def s17_t : FTabs := ⟨4, s17_cutAt, [3,5,6,7,9,10,12], 0, s17_kwAt, 12, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 12 0 = true) i (Nat.zero_le i) hi⟩
def s17_st2 (_ : Nat) : List Nat := []
theorem s17_I2 : LevelNF true s17_T 2 0 s17_st2 := by intro j hj; omega
noncomputable def s17_stB3_0 : List (Nat × Nat) := [(0x6005004001,0),(0x3002001007,0)]
noncomputable def s17_st3 (i : Nat) : List Nat := getW swAt (s17_stB3_0.getD i (0,0))
noncomputable def s17_hB3_0 : List (List Nat) := [[12290],[]]
noncomputable def s17_h3 (i : Nat) : List Nat := s17_hB3_0.getD i []
noncomputable def s17_chk3 (j : Nat) : Bool := stOKF true s17_T s17_t 2 0 s17_st2 (s17_st3 j) (s17_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C3 : sp s17_chk3 2 0 := span_ok (by decide +kernel)
theorem s17_I3 : LevelNF true s17_T 3 2 s17_st3 := levelStepF s17_B s17_W s17_I2 s17_C3
noncomputable def s17_stB4_0 : List (Nat × Nat) := [(0x5008003002001,0),(0xa009003002001,0),(0xa00300200100b,0)]
noncomputable def s17_st4 (i : Nat) : List Nat := getW swAt (s17_stB4_0.getD i (0,0))
noncomputable def s17_hB4_0 : List (List Nat) := [[8193,320448],[4,320841],[]]
noncomputable def s17_h4 (i : Nat) : List Nat := s17_hB4_0.getD i []
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 2 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C4 : sp s17_chk4 3 0 := span_ok (by decide +kernel)
theorem s17_I4 : LevelNF true s17_T 4 3 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
noncomputable def s17_stB5_0 : List (Nat × Nat) := [(0xa00300c002001,0)]
noncomputable def s17_st5 (i : Nat) : List Nat := getW swAt (s17_stB5_0.getD i (0,0))
noncomputable def s17_hB5_0 : List (List Nat) := [[0x4003002001,0x13940c004e4c2,0x138e18004e345,0x13a21c004e547,0x13a120004e588]]
noncomputable def s17_h5 (i : Nat) : List Nat := s17_hB5_0.getD i []
noncomputable def s17_chk5 (j : Nat) : Bool := stOKF true s17_T s17_t 4 3 s17_st4 (s17_st5 j) (s17_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C5 : sp s17_chk5 1 0 := span_ok (by decide +kernel)
theorem s17_I5 : LevelNF true s17_T 5 1 s17_st5 := levelStepF s17_B s17_W s17_I4 s17_C5
noncomputable def s17_stB6_0 : List (Nat × Nat) := [(0xa003002001,0)]
noncomputable def s17_st6 (i : Nat) : List Nat := getW swAt (s17_stB6_0.getD i (0,0))
noncomputable def s17_hB6_0 : List (List Nat) := [[0x4003002001,0x138b04004e240,0x13900c004e302,0x139214004e444]]
noncomputable def s17_h6 (i : Nat) : List Nat := s17_hB6_0.getD i []
noncomputable def s17_chk6 (j : Nat) : Bool := stOKF true s17_T s17_t 5 1 s17_st5 (s17_st6 j) (s17_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C6 : sp s17_chk6 1 0 := span_ok (by decide +kernel)
theorem s17_I6 : LevelNF true s17_T 6 1 s17_st6 := levelStepF s17_B s17_W s17_I5 s17_C6
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchF s17_B s17_I6 (by omega) (by decide +kernel)

def s15_T : Nat := 0xeee8eee8eee8eee8
def s15_R : List Nat := [0, 1, 2, 3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_S0 : SliceN true s15_R s15_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s15_B s10_B s10_L (by decide +kernel)
def s15_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | _ => (0,0,[])
theorem s15_Y : ∀ i < 1, SliceN true s15_R s15_T (s15_zAt i) := by
  intro i hi; interval_cases i
  · exact s15_S0
def s15_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s15_cutAt (i : Nat) : CutV := mkCutF true s15_zAt (s15_cAt i)
def s15_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s15_permAt (_ : Nat) : List Nat := []
def s15_t : FTabs := ⟨1, s15_cutAt, [3,5,6,9,10], 0, s15_kwAt, 0, s15_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_W : FTabsP true s15_R s15_T s15_t :=
  ⟨cutsGoodF s15_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s15_T (s15_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s15_T (s15_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s15_st3 (_ : Nat) : List Nat := []
theorem s15_I3 : LevelNF true s15_T 3 0 s15_st3 := by intro j hj; omega
noncomputable def s15_stB4_0 : List (Nat × Nat) := [(0xa003002001,0)]
noncomputable def s15_st4 (i : Nat) : List Nat := getW swAt (s15_stB4_0.getD i (0,0))
noncomputable def s15_hB4_0 : List (List Nat) := [[1]]
noncomputable def s15_h4 (i : Nat) : List Nat := s15_hB4_0.getD i []
noncomputable def s15_chk4 (j : Nat) : Bool := stOKF true s15_T s15_t 3 0 s15_st3 (s15_st4 j) (s15_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C4 : sp s15_chk4 1 0 := span_ok (by decide +kernel)
theorem s15_I4 : LevelNF true s15_T 4 1 s15_st4 := levelStepF s15_B s15_W s15_I3 s15_C4
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchF s15_B s15_I4 (by omega) (by decide +kernel)

def s12_T : Nat := 0xa880a880a880a880
def s12_R : List Nat := [0, 1, 2, 3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s12_B s10_B s10_L (by decide +kernel)
def s12_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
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
def s12_t : FTabs := ⟨1, s12_cutAt, [7,11,13], 0, s12_kwAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st3 (_ : Nat) : List Nat := []
theorem s12_I3 : LevelNF true s12_T 3 0 s12_st3 := by intro j hj; omega
noncomputable def s12_stB4_0 : List (Nat × Nat) := [(0xa003002001,0)]
noncomputable def s12_st4 (i : Nat) : List Nat := getW swAt (s12_stB4_0.getD i (0,0))
noncomputable def s12_hB4_0 : List (List Nat) := [[1]]
noncomputable def s12_h4 (i : Nat) : List Nat := s12_hB4_0.getD i []
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C4 : sp s12_chk4 1 0 := span_ok (by decide +kernel)
theorem s12_I4 : LevelNF true s12_T 4 1 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchF s12_B s12_I4 (by omega) (by decide +kernel)

def s8_T : Nat := 0xeae8eae8eae8eae8
def s8_R : List Nat := [0, 1, 2, 3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_S0 : SliceN true s8_R s8_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s8_B s10_B s10_L (by decide +kernel)
def s8_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s8_Y : ∀ i < 1, SliceN true s8_R s8_T (s8_zAt i) := by
  intro i hi; interval_cases i
  · exact s8_S0
def s8_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s8_cutAt (i : Nat) : CutV := mkCutF true s8_zAt (s8_cAt i)
def s8_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s8_permAt (_ : Nat) : List Nat := []
def s8_t : FTabs := ⟨1, s8_cutAt, [3,5,6,9,14], 0, s8_kwAt, 0, s8_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_W : FTabsP true s8_R s8_T s8_t :=
  ⟨cutsGoodF s8_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s8_T (s8_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s8_T (s8_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s8_st3 (_ : Nat) : List Nat := []
theorem s8_I3 : LevelNF true s8_T 3 0 s8_st3 := by intro j hj; omega
noncomputable def s8_stB4_0 : List (Nat × Nat) := [(0xa003002001,0)]
noncomputable def s8_st4 (i : Nat) : List Nat := getW swAt (s8_stB4_0.getD i (0,0))
noncomputable def s8_hB4_0 : List (List Nat) := [[1]]
noncomputable def s8_h4 (i : Nat) : List Nat := s8_hB4_0.getD i []
noncomputable def s8_chk4 (j : Nat) : Bool := stOKF true s8_T s8_t 3 0 s8_st3 (s8_st4 j) (s8_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s8_C4 : sp s8_chk4 1 0 := span_ok (by decide +kernel)
theorem s8_I4 : LevelNF true s8_T 4 1 s8_st4 := levelStepF s8_B s8_W s8_I3 s8_C4
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchF s8_B s8_I4 (by omega) (by decide +kernel)

def s19_T : Nat := 0xe880e880e880e880
def s19_R : List Nat := [0, 1, 2, 3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s19_B s10_B s10_L (by decide +kernel)
theorem s19_S1 : SliceN true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s19_B s10_B s10_L (by decide +kernel)
theorem s19_S2 : SliceN true s19_R s19_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s19_B s10_B s10_L (by decide +kernel)
theorem s19_S3 : SliceN true s19_R s19_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s19_B s10_B s10_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xff00ff00ff00ff00,4,[0,1,2])
  | 3 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 4, SliceN true s19_R s19_T (s19_zAt i) := by
  intro i hi; interval_cases i
  · exact s19_S0
  · exact s19_S1
  · exact s19_S2
  · exact s19_S3
def s19_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | _ => (0,[])
def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_permAt : Nat → List Nat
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
def s19_t : FTabs := ⟨4, s19_cutAt, [7,11,13,14], 0, s19_kwAt, 11, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s19_st2 (_ : Nat) : List Nat := []
theorem s19_I2 : LevelNF true s19_T 2 0 s19_st2 := by intro j hj; omega
noncomputable def s19_stB3_0 : List (Nat × Nat) := [(0xa00300200d,0),(0xa01000f00e,0)]
noncomputable def s19_st3 (i : Nat) : List Nat := getW swAt (s19_stB3_0.getD i (0,0))
noncomputable def s19_hB3_0 : List (List Nat) := [[],[8193]]
noncomputable def s19_h3 (i : Nat) : List Nat := s19_hB3_0.getD i []
noncomputable def s19_chk3 (j : Nat) : Bool := stOKF true s19_T s19_t 2 0 s19_st2 (s19_st3 j) (s19_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C3 : sp s19_chk3 2 0 := span_ok (by decide +kernel)
theorem s19_I3 : LevelNF true s19_T 3 2 s19_st3 := levelStepF s19_B s19_W s19_I2 s19_C3
noncomputable def s19_stB4_0 : List (Nat × Nat) := [(0xa003002001011,0),(0xa003002001012,0),(0xa00300200f00e,0)]
noncomputable def s19_st4 (i : Nat) : List Nat := getW swAt (s19_stB4_0.getD i (0,0))
noncomputable def s19_hB4_0 : List (List Nat) := [[3,320451],[],[16385,320775]]
noncomputable def s19_h4 (i : Nat) : List Nat := s19_hB4_0.getD i []
noncomputable def s19_chk4 (j : Nat) : Bool := stOKF true s19_T s19_t 3 2 s19_st3 (s19_st4 j) (s19_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C4 : sp s19_chk4 3 0 := span_ok (by decide +kernel)
theorem s19_I4 : LevelNF true s19_T 4 3 s19_st4 := levelStepF s19_B s19_W s19_I3 s19_C4
noncomputable def s19_stB5_0 : List (Nat × Nat) := [(0xa00300200100e,0)]
noncomputable def s19_st5 (i : Nat) : List Nat := getW swAt (s19_stB5_0.getD i (0,0))
noncomputable def s19_hB5_0 : List (List Nat) := [[0x3004002001,0x139d08004e242,0x139e0c004e283,0x13a018004e7c5,0x13a420004e8c7]]
noncomputable def s19_h5 (i : Nat) : List Nat := s19_hB5_0.getD i []
noncomputable def s19_chk5 (j : Nat) : Bool := stOKF true s19_T s19_t 4 3 s19_st4 (s19_st5 j) (s19_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C5 : sp s19_chk5 1 0 := span_ok (by decide +kernel)
theorem s19_I5 : LevelNF true s19_T 5 1 s19_st5 := levelStepF s19_B s19_W s19_I4 s19_C5
noncomputable def s19_stB6_0 : List (Nat × Nat) := [(0xa003002001,0)]
noncomputable def s19_st6 (i : Nat) : List Nat := getW swAt (s19_stB6_0.getD i (0,0))
noncomputable def s19_hB6_0 : List (List Nat) := [[0x3004002001,0x138b04004e240,0x13900c004e302,0x139214004e444]]
noncomputable def s19_h6 (i : Nat) : List Nat := s19_hB6_0.getD i []
noncomputable def s19_chk6 (j : Nat) : Bool := stOKF true s19_T s19_t 5 1 s19_st5 (s19_st6 j) (s19_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C6 : sp s19_chk6 1 0 := span_ok (by decide +kernel)
theorem s19_I6 : LevelNF true s19_T 6 1 s19_st6 := levelStepF s19_B s19_W s19_I5 s19_C6
theorem s19_L : LowN true s19_R s19_T 7 := lowSearchF s19_B s19_I6 (by omega) (by decide +kernel)

def s18_T : Nat := 0xeae8e880eae8e880
def s18_R : List Nat := [0, 1, 2, 3, 4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_S0 : SliceN true s18_R s18_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s18_B s17_B s17_L (by decide +kernel)
theorem s18_S1 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s18_B s15_B s15_L (by decide +kernel)
theorem s18_S2 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_S3 : SliceN true s18_R s18_T (0xf000f000f000f0,4,[0, 1, 4]) := mkSlice (w:=4) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S4 : SliceN true s18_R s18_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S5 : SliceN true s18_R s18_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_S6 : SliceN true s18_R s18_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S7 : SliceN true s18_R s18_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s18_B s8_B s8_L (by decide +kernel)
theorem s18_S8 : SliceN true s18_R s18_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s18_B s8_B s8_L (by decide +kernel)
theorem s18_S9 : SliceN true s18_R s18_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s18_B s19_B s19_L (by decide +kernel)
theorem s18_S10 : SliceN true s18_R s18_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s18_B s19_B s19_L (by decide +kernel)
theorem s18_S11 : SliceN true s18_R s18_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S12 : SliceN true s18_R s18_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s18_B s15_B s15_L (by decide +kernel)
theorem s18_S13 : SliceN true s18_R s18_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S14 : SliceN true s18_R s18_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S15 : SliceN true s18_R s18_T (0xaa00aa00aa00aa,4,[1, 2, 4]) := mkSlice (w:=1) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S16 : SliceN true s18_R s18_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S17 : SliceN true s18_R s18_T (0xff000000ff0000,4,[0, 1, 2]) := mkSlice (w:=16) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S18 : SliceN true s18_R s18_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s18_B s10_B s10_L (by decide +kernel)
def s18_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 2 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 3 => (0xf000f000f000f0,4,[0,1,4])
  | 4 => (0xf0f00000f0f0,4,[0,1,3])
  | 5 => (0x3333333333333333,5,[0,2,3,4])
  | 6 => (0x2222222222222222,4,[2,3,4])
  | 7 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 8 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 9 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | 10 => (0xffff0000ffff,7,[0,1,2,3])
  | 11 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 12 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 13 => (0xcccc0000cccc,4,[0,2,3])
  | 14 => (0xcc00cc00cc00cc,4,[0,2,4])
  | 15 => (0xaa00aa00aa00aa,4,[1,2,4])
  | 16 => (0xff000000ff00,4,[0,1,2])
  | 17 => (0xff000000ff0000,4,[0,1,2])
  | 18 => (0xaaaa0000aaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 19, SliceN true s18_R s18_T (s18_zAt i) := by
  intro i hi; interval_cases i
  · exact s18_S0
  · exact s18_S1
  · exact s18_S2
  · exact s18_S3
  · exact s18_S4
  · exact s18_S5
  · exact s18_S6
  · exact s18_S7
  · exact s18_S8
  · exact s18_S9
  · exact s18_S10
  · exact s18_S11
  · exact s18_S12
  · exact s18_S13
  · exact s18_S14
  · exact s18_S15
  · exact s18_S16
  · exact s18_S17
  · exact s18_S18
def s18_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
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
  | 11 => (9,[(0,0,1),(0,4,2)])
  | 12 => (9,[(0,0,1),(0,4,2),(3,5,3)])
  | 13 => (10,[(0,0,1),(0,4,2)])
  | 14 => (11,[])
  | 15 => (12,[])
  | 16 => (0,[(1,1,2),(2,4,0)])
  | 17 => (13,[])
  | 18 => (0,[(1,0,1)])
  | 19 => (14,[])
  | 20 => (9,[(0,0,1),(3,4,2)])
  | 21 => (9,[(0,0,2),(3,4,1)])
  | 22 => (10,[(0,0,2),(3,4,1)])
  | 23 => (15,[])
  | 24 => (16,[])
  | 25 => (0,[(1,1,2),(1,0,1)])
  | 26 => (9,[(0,0,1)])
  | 27 => (17,[])
  | 28 => (0,[(1,2,3),(2,4,0)])
  | 29 => (0,[(1,0,2)])
  | 30 => (10,[(0,0,1)])
  | 31 => (9,[(0,0,1),(0,1,2)])
  | 32 => (10,[(0,0,1),(0,1,2)])
  | 33 => (0,[(1,1,2)])
  | 34 => (9,[(0,0,2),(0,0,1)])
  | 35 => (0,[(1,0,2),(2,4,1)])
  | 36 => (0,[(1,0,1),(1,4,2)])
  | 37 => (0,[(1,0,3)])
  | 38 => (9,[(0,0,2),(0,4,3),(3,5,1)])
  | 39 => (9,[(0,0,1),(0,4,3)])
  | 40 => (9,[(0,0,2),(3,4,3)])
  | 41 => (0,[(1,2,3),(2,4,1)])
  | 42 => (10,[(0,0,2),(3,4,3)])
  | 43 => (0,[(1,2,3)])
  | 44 => (9,[(0,0,1),(0,0,3),(0,1,3)])
  | 45 => (9,[(0,0,1),(0,0,3)])
  | 46 => (10,[(0,0,3),(0,0,1)])
  | 47 => (9,[(0,0,1),(0,1,3)])
  | 48 => (0,[(1,1,2),(1,4,3)])
  | 49 => (0,[(1,1,3)])
  | 50 => (18,[])
  | 51 => (10,[(0,1,2),(3,4,0)])
  | 52 => (10,[(0,1,2)])
  | 53 => (0,[(1,2,3),(1,0,2)])
  | 54 => (9,[(0,1,2),(3,4,0)])
  | 55 => (9,[(0,1,2)])
  | 56 => (9,[(0,1,2),(3,4,3)])
  | 57 => (9,[(0,1,2),(0,4,3),(2,0,5)])
  | 58 => (9,[(0,1,2),(0,4,3)])
  | 59 => (9,[(0,1,2),(0,1,3),(0,2,3)])
  | 60 => (9,[(0,1,2),(0,1,3)])
  | 61 => (0,[(1,1,3),(2,4,0)])
  | 62 => (0,[(1,0,3),(1,2,3)])
  | 63 => (0,[(1,0,2),(1,4,3)])
  | _ => (0,[])
def s18_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[(1,0,2),(2,4,3)])
  | 1 => (9,[(0,0,3),(3,4,1)])
  | 2 => (9,[(0,0,3),(0,1,3)])
  | 3 => (9,[(0,0,3)])
  | 4 => (9,[(0,2,3),(3,4,0)])
  | 5 => (9,[(0,2,3),(3,4,1)])
  | 6 => (9,[(0,1,3),(0,2,3)])
  | 7 => (9,[(0,1,3)])
  | _ => (0,[])
def s18_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) :=
  match i / 64 with
  | 0 => s18_cAt_0 (i % 64)
  | 1 => s18_cAt_1 (i % 64)
  | _ => (0,[])
def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s18_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [1]
  | 3 => [1,3]
  | _ => []
def s18_t : FTabs := ⟨72, s18_cutAt, [7,11,13,14,19,21,22,25,30], 0, s18_kwAt, 4, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s18_st2 (_ : Nat) : List Nat := []
theorem s18_I2 : LevelNF true s18_T 2 0 s18_st2 := by intro j hj; omega
noncomputable def s18_stB3_0 : List (Nat × Nat) := [(0x1400a013001,0)]
noncomputable def s18_st3 (i : Nat) : List Nat := getW swAt (s18_stB3_0.getD i (0,0))
noncomputable def s18_hB3_0 : List (List Nat) := [[]]
noncomputable def s18_h3 (i : Nat) : List Nat := s18_hB3_0.getD i []
noncomputable def s18_chk3 (j : Nat) : Bool := stOKF true s18_T s18_t 2 0 s18_st2 (s18_st3 j) (s18_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C3 : sp s18_chk3 1 0 := span_ok (by decide +kernel)
theorem s18_I3 : LevelNF true s18_T 3 1 s18_st3 := levelStepF s18_B s18_W s18_I2 s18_C3
noncomputable def s18_stB4_0 : List (Nat × Nat) := [(0x1400a002001015,0),(0x1400a003017016,0),(0x1a019003002018,0),(0x1400a00301b00e,0),(0x1400300201d01c,0),(0x1400a01e01800e,0),(0x1400a01f010001,0),(0xa021010001020,0),(0x2200a021010001,0),(0x1400a004010023,0),(0x1400a024010001,0),(0x1400a010001025,0),(0x1400a010001026,0),(0x1400a010018027,0),(0x1400a010001028,0),(0x1400a029010001,0),(0x1400a00401b001,0),(0x1400a01000102a,0),(0x2c00a02b002001,0),(0x1400a00200102d,0),(0x2f00300200102e,0),(0x2f00300203001d,0),(0x2f003002001031,0),(0x1400a033032001,0),(0x1400a002001034,0),(0x1400a01e001035,0)]
noncomputable def s18_st4 (i : Nat) : List Nat := getW swAt (s18_stB4_0.getD i (0,0))
noncomputable def s18_hB4_0 : List (List Nat) := [[],[],[],[],[],[],[],[4],[4],[],[],[0,320065],[],[],[],[],[0,320068],[],[],[],[4],[73732],[],[0,320068],[],[0,320065]]
noncomputable def s18_h4 (i : Nat) : List Nat := s18_hB4_0.getD i []
noncomputable def s18_chk4 (j : Nat) : Bool := stOKF true s18_T s18_t 3 1 s18_st3 (s18_st4 j) (s18_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C4_0 : sp s18_chk4 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C4_1 : sp s18_chk4 10 16 := span_ok (by decide +kernel)
private theorem s18_C4 : sp s18_chk4 26 0 := (range_split s18_C4_0 s18_C4_1)
theorem s18_I4 : LevelNF true s18_T 4 26 s18_st4 := levelStepF s18_B s18_W s18_I3 s18_C4
noncomputable def s18_stB5_0 : List (Nat × Nat) := [(0xa003002001036,20),(0xa003002018011,20),(0xa002001011037,20),(0x1a00a038002001,57),(0xa03800203a00e,20),(0x300200100f03b,10),(0x3c00a003001016,61),(0xa00200103f03e,20),(0xa00301d00f016,20),(0x3d00a003001016,47),(0x1400a003001016,64),(0xa003001016041,20),(0xa00200103f042,20),(0xa003002001043,20),(0xa003002018016,20),(0xa002001016037,20),(0x1a019003002001,47),(0x1900300203a00e,20),(0xa00300201800e,26),(0xa00200100e044,20),(0xa00201000101c,20),(0xa00301001800e,20),(0xa00300100e045,20),(0xa01000100e037,20),(0xa00304600100e,20),(0xa00200101c047,20),(0xa00201800f047,20),(0x14003002001048,47),(0xa00304903a00e,20),(0xa00201d00f042,20),(0xa00304a03a00e,20),(0xa00303000e04b,20),(0x1400300203a00e,47),(0xa00300200101c,61),(0xa00300200104c,20),(0xa00300204d00e,20),(0x1400a00300104e,47),(0xa00304f01800e,20),(0xa00201800f037,20),(0xa00305001800e,20),(0xa00301800e051,20),(0xa003002001052,20),(0xa003002001053,20),(0xa054002001037,20),(0xa002001045055,20),(0xa010001056055,20),(0xa003002017055,20),(0xa003002001057,20),(0x5900a003002058,20),(0x5900a004010001,20),(0xa00300205a001,20),(0xa00300205805b,20),(0xa00401000105b,20),(0xa01f003002001,20),(0xa00300200105c,20),(0xa003002058020,47),(0xa004010001020,47),(0x21003002001020,10),(0x3046002001020,10),(0xa00300200105d,20),(0xa002001058037,20),(0x2205e003002001,47),(0x2200a004010001,47),(0x1400a004010001,95)]
noncomputable def s18_stB5_1 : List (Nat × Nat) := [(0xa004010001060,20),(0xa003002010023,20),(0x6100a010001027,20),(0xa010001027062,20),(0x1400a010001027,47),(0x6400a010001063,20),(0xa010001063065,20),(0x1400a010001063,47),(0xa004001063066,20),(0xa004001067063,20),(0xa004010001018,20),(0xa004010001045,20),(0x1400a021010001,47),(0x1400a021010001,0),(0xa00301b002001,20),(0x1400a003002068,47),(0xa003002001069,20),(0xa06a04f010001,20),(0xa04f010001037,20),(0xa010001056037,20),(0xa00301000106b,20),(0xa06c002010001,20),(0xa003002001025,20),(0xa003002001026,20),(0xa003002018027,20),(0xa00300200106d,20),(0xa00300200102a,20),(0xa00300200106e,20),(0xa00300201806f,20),(0xa003002001070,20),(0xa003002071001,20),(0xa002001072042,20),(0xa003002074073,20),(0xa003002030075,20),(0xa00300200101d,44),(0xa00304a001076,20),(0x300200103a077,10),(0xa002001072078,20),(0x300200101d079,47),(0xa00300200102e,20),(0xa00300200107a,20),(0xa00300203001d,20),(0x3900300200101d,47),(0xa00300207407b,20),(0x2f07c003002001,0),(0xa003002001031,20),(0xa00300204d07d,20),(0xa07e003002017,20),(0xa00300201707f,20),(0xa00300204d080,20),(0xa002001081037,20),(0xa003002018082,20),(0xa00300201806b,20),(0xa083002001018,20),(0xa00300101804e,20),(0xa003050001035,20),(0xa003084001018,20),(0xa002001018085,20),(0xa002001081086,20),(0xa003001056087,20),(0xa002088001037,20)]
noncomputable def s18_st5 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s18_stB5_0
  | 1 => s18_stB5_1
  | _ => []).getD (i % 64) (0,0))
noncomputable def s18_hB5_0 : List (List Nat) := [[53251],[36872],[36872,320064],[6],[4],[],[3],[],[16],[6],[3,0x138d20004e2c4],[],[],[3],[],[],[49158,320580],[],[28,320579],[],[16],[0,320837],[1],[2],[],[],[],[5],[2],[65538],[15],[],[61444,321220],[6,321160],[8193],[0x5009004008002,320450],[39],[184328],[0x9008002],[0,321353],[],[2],[],[],[],[2],[3],[],[],[],[],[3],[2,321602],[0,321605],[],[61447],[4,321869],[20484,321865],[],[],[],[67133443],[16387,322123],[8199,0x13b12c004eb44]]
noncomputable def s18_hB5_1 : List (List Nat) := [[],[0,322377],[8196],[5],[0x7005004,0x13b910004ed44,323400],[4],[5],[4,0x13c510004f044],[7],[7],[8195,0x13b508004f241,323398],[2,323650],[83894276],[20484,0x13cd04004ed41,0x13a50c004e982,0x13c110004ec44,0x13a918004ea85],[0x3002008001,0x139708004e540,324166],[58],[3],[0x3c008004],[0x9008002],[2],[2],[2],[0x4005002003,322889],[0,323145],[0x9008002,323401],[],[0,324425],[3],[3],[],[2],[],[1],[8193],[3,324674],[0,0x13d310004f601],[],[0,324992],[73733],[0x3006002004,325198],[],[65538,325454],[4,0x13dd1c004f643],[3],[83988484,0x13e208004f642],[0,325710],[0x5009004008002,320450],[0x1012008014010040,9],[],[],[],[1],[0x9008001],[6,326081],[],[0,0x13e708004fac1,326473],[2,0x139f18004fbc2],[],[0,326208],[],[]]
noncomputable def s18_h5 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s18_hB5_0
  | 1 => s18_hB5_1
  | _ => []).getD (i % 64) []
noncomputable def s18_chk5 (j : Nat) : Bool := stOKF true s18_T s18_t 4 26 s18_st4 (s18_st5 j) (s18_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5_0 : sp s18_chk5 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5_1 : sp s18_chk5 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5_2 : sp s18_chk5 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5_3 : sp s18_chk5 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5_4 : sp s18_chk5 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5_5 : sp s18_chk5 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5_6 : sp s18_chk5 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C5_7 : sp s18_chk5 13 112 := span_ok (by decide +kernel)
private theorem s18_C5 : sp s18_chk5 125 0 := (range_split s18_C5_0 (range_split s18_C5_1 (range_split s18_C5_2 (range_split s18_C5_3 (range_split s18_C5_4 (range_split s18_C5_5 (range_split s18_C5_6 s18_C5_7)))))))
theorem s18_I5 : LevelNF true s18_T 5 125 s18_st5 := levelStepF s18_B s18_W s18_I4 s18_C5
noncomputable def s18_stB6_0 : List (Nat × Nat) := [(0x8900a003002001,0),(0xa003002001011,192532),(0xa00308a002001,82059),(0xa03800200100e,81926),(0x308a00100f08c,81930),(0xa00300200100e,82061),(0x300200100f08e,81930),(0x1400a08a010001,0),(0xa00300200100e,82063),(0xa003002001016,82059),(0xa00300100f016,81925),(0x500a003001016,20),(0xa003002001016,81926),(0xa003002001016,192532),(0x1900a003002001,106516),(0xa00200100f047,82059),(0xa00300200100e,233498),(0x300200100e03e,81930),(0xa00300200100e,192538),(0xa00300200100e,589844),(0x300200100e091,81930),(0xa00301000100e,192532),(0xa00200100f047,192532),(0x300200100e042,81930),(0xa003002001076,81926),(0x300200100f048,81930),(0xa003002001048,81925),(0xa003002001048,20),(0xa00300203a00e,81926),(0xa00300203a00e,20),(0xa00304900100e,81926),(0xa00200100f042,81925),(0xa00200100f042,20),(0xa00300200100e,192569),(0xa00300200100e,598036),(0x300200100f041,81930),(0x300200109300e,81930),(0xa00300200100e,82068),(0xa003002001035,192532),(0x300200100f01c,81930),(0xa00300200101c,192532),(0xa00300200101c,20),(0xa00300201800e,192532),(0xa00300201800e,20),(0xa00304f00100e,192532),(0xa00200100f037,192532),(0xa00200100f037,20),(0x300200100e037,81930),(0x1400a010001095,0),(0xa003002096001,192532),(0xa002010001055,192532),(0xa003097002001,81926),(0xa098002001055,81925),(0xa003002001055,192573),(0xa003002001055,262164),(0x3002001055041,81930),(0xa003002001055,82073),(0xa00309a002001,192532),(0x3002001056055,81930),(0xa06a002001055,192532),(0xa00300209b001,233492),(0x309c00200108c,81930),(0xa003002010001,82009),(0xa004003002001,82009)]
noncomputable def s18_stB6_1 : List (Nat × Nat) := [(0xa003002001047,82009),(0x300201000105b,81930),(0x400300200105b,81930),(0x300200104705b,81930),(0xa003002058020,20),(0xa004010001020,20),(0x3002010001020,192522),(0x4003002001020,192522),(0x3002001047020,192522),(0x5003002001020,47),(0xa003002001058,192532),(0x1400a004010001,0),(0x5e00a003002001,139284),(0x5e00a004010001,20),(0xa003002010001,192546),(0xa003002010001,389140),(0x3002010001060,81930),(0xa00300200109d,20),(0xa003002001063,20),(0x1400a002001063,0),(0xa004010001027,20),(0x1400a010001027,0),(0xa004010001063,20),(0x1400a010001063,0),(0x1400a004001063,0),(0x1400a004010001,47),(0x3002010001018,81930),(0xa00300209e001,192532),(0x3002010001045,81930),(0xa003002001045,192532),(0xa003002001045,20),(0xa00304f010001,192532),(0xa002010001037,192532),(0xa002010001037,20),(0xa003002001027,82017),(0x3002001027062,81930),(0xa003002001027,192532),(0xa00300200109f,20),(0x1400a00300209f,0),(0xa0030020010a0,0),(0x4003002001018,81930),(0xa021003002001,192532),(0xa021003002001,20),(0xa00300200106f,192532),(0xa003046002001,192532),(0xa003046002001,20),(0x3002001018047,81930),(0xa06a002001047,192532),(0xa06a002001047,20),(0xa00300200104b,233492),(0x309800200101d,81930),(0x300200101d042,81930),(0x300200103a076,81930),(0x2b00300200101d,81930),(0x300200101d078,81930),(0x300200103004b,81930),(0xa00300200101d,659476),(0x300200101d079,81930),(0xa00300200101d,233492),(0x300200103a08c,81930),(0x1400300200101d,47),(0xa003002001073,249876),(0xa003002001075,233492),(0xa003002001075,20)]
noncomputable def s18_stB6_2 : List (Nat × Nat) := [(0x39005003002001,47),(0x7c00a003002001,20),(0xa00300200107b,249876),(0x3d00a00304f001,0),(0xa003002001017,20),(0x1400a003002017,0),(0x1400a0030a2001,0),(0x1400a0020010a3,0),(0x300200107b08c,81930),(0xa0030020010a4,20),(0xa003002001051,192532),(0x300204f001018,81930),(0x3002001018037,81930),(0x3002001018035,81930),(0x3050002001018,81930),(0x3002001018086,81930),(0x3002001018051,81930),(0xa003002001082,192532),(0xa003002001087,192532),(0x306a00204f001,81930),(0x300204f001037,81930),(0xa00300200106b,192532),(0xa0030020a5001,192532),(0x3002001056037,81930),(0xa00300200106b,20)]
noncomputable def s18_st6 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s18_stB6_0
  | 1 => s18_stB6_1
  | 2 => s18_stB6_2
  | _ => []).getD (i % 64) (0,0))
noncomputable def s18_hB6_0 : List (List Nat) := [[0x9007006003],[0x1005009004003008,0xc006007,0x138d28004e245,0x139144004e4ce],[0x10007008004003,321032],[67121158,0x139924004e583],[24579],[0xe011001010,321492],[0x12009007003],[0x12010007003],[0x1011004015008006,0x10001014],[0x6004008,0x13a734004e88c],[0x16010003,0x13a934004e888],[0x100300700c004006,22,0x13b138004eb8d,322894],[0x18002006,323277],[0x1005009004006008,0x16003007,0x13c128004efc5,0x13ad34004eb8c,0x13c544004ec4e],[0x900e00800c,324176],[12314],[20486,0x13a308004e542,324490],[0x600c002,321864],[0xc00501c006,0x13d128004f243],[0xf01d001010,324945],[0x1900900c006],[0x100f007018006004,32,0x13dd28004f6c5,0x13e544004f84e],[0x4007003002,0x13ed28004fac5,326734],[0x600c003018002,323144],[0x101c011004002003,5],[0x8001002],[50348038],[0x1006004003001002,0x16009005,326990],[0xf001008002,0x13ff34004fe4d],[0x100802300201000f,5,0x13ab08004e642,0x140114004f343,0x1409380050185],[0x10007008002,327241],[0x24010003008,327501],[0x1003001025005002,16400],[0x101400901900c004,15,0x13f810004ebc2,0x140a2400503c5],[0x1009004008006002,0x10001005,0x141314004ecc2,329034],[0x1008010003009012,20,322887],[3],[0x1005006008003004,28],[0x2801d005004,329410],[0x8001002],[0x29003005004],[0x102a029003001002,0x2b004005010006,0x13ed24004f649,0x140d2c005038a],[0x2e001009008,0x142338005074e],[0x100902e018008010,47,0x13c308004e342,0x13d110004f483,0x1429140050945,0x13f324004f749],[0x30010007009008,329546],[0x402a009003008,329806],[0x1004007001031002,5,0x13c518004e446],[0x1004008010006002,20489,0x1391200050b40,325967],[0x5004007002],[0x1005009006004008,8207,0x1437380050cca],[0x700300f002004,0x143d440050e4e],[16],[8200],[0x7005004],[0x300100f008002,331850],[0x1200900f002],[0xf008002],[0x12010004005],[0x301000f002,0x143d3c0050dc2],[0x2008005004],[0x8002014006,332298],[0x5009006012003],[0x1c003008018,0x144d2c0051240],[0x201c018008,332614]]
noncomputable def s18_hB6_1 : List (List Nat) := [[0x1900901c008002],[0x1002006010008003,24,0x1455180051441,333391],[8200,0x14592c0051743],[0x1009018003008002,25,333888],[0x100f006003005007,52,0x14550c0051243,334158],[0x4003007005,0x14590c0051343,334414],[0x1009033007018004,61465,0x14693c0051946],[0x9005004,0x146d4c0051a4b],[0x1018019033004009,15,335050],[0x101c007019004012,0xb00503600a033],[0x1009005004007008,0x34003006,0x1466200051d45,0x1455280051949,0x1479440051ece],[0x5007004002003],[0x9005008004,335696],[0x5003007004,0x148538005208d,336462],[0x400600501c003,0x14812c0051f48],[0x3010039007002,0x14852c0052345],[0x19009004003,336463],[0x100400600c007008,0x9005001002003,1608],[0x1005004007003002,6],[0x1012006005007004,0x14003002],[0x3005004002007],[0x2005004007,0x1496080052442,0x14950c0052483,337481],[0x3005004007],[0x2003005004007,0x14a2080052742,0x14a10c0052783,338249],[0x3007005004002,0x14ad000052a40],[0x3007005004,0x146a080052641,0x14b1100051a43,0x14a5140051644,0x14811c0052086,0x14b5200052148,0x14bd2c0052e4b],[0x18002010006003,0x1475040053041,0x13dd1c004e346,0x14b13c004f7c8],[0x3b039018004005,340288],[0x3010008002,339279],[0x39003005004],[0x1005008001002003,4,0x14c9000051d40,0x143b14004f845,0x143918004f8c6],[0x3d010009008004,0x14d1440053351],[0x9003008004,0x14d5440053451],[0x5004010002,0x14dd0400536c0,0x147914004e445,0x143f18004f946],[33587204,336971],[36869,337231],[0x7009005008004,0x14e5140053845,0x14992c0053a4a],[0x4010005001002],[0x10005004002],[0x10005004002],[0x18003006010002,0x14ed0c0053843,0x14b12c0053a48],[33574916,339526],[0x1003002012005004,24577,0x14f1080053842,0x146d100051b83,339781],[0x1009005004007008,0x1201000f,0x14f9280053d45],[0x12003005004],[0x1014001002003012,67129350,0x14f504004fa40,0x14720c0053fc1,334916],[0x1019009008018002,50356240,0x14f7000054040,0x13f1300053ec1],[0x4002009008],[0x1000500f004003],[0x600f002001,344590],[0x7004003,0x13fb200054287],[50360322,0x1505200054401,327500],[0x100400800f002010,24581,0x1513140054301,345415],[0x1010003002008007,18,0x14031c00545c2,345811],[8195,0x151d200054401],[0x600f002010,0x14052c0054807],[0x7008005009012],[0x9005012,346196],[0x7005009003002,0x152c140054945,0x1531480054b4a],[0x101000f012005006,9,347649],[0x100400a036008012,49159,0x140b180054843,347212],[0xf005007001002,344650],[0x100500900303e002,4102,344906],[0x1004003001002010,0x14009005008]]
noncomputable def s18_hB6_2 : List (List Nat) := [[0xa005019012004,0x15340c0054c42,347724],[0x1001003002012004,5,0x153e0c0054943,347725],[0x800900f004,347466],[0x14009007006],[0x1003009010001008,262146,0x14411800505c6],[0x10009008,0x15450400550c1,0x154f040055241],[0x6005004002],[0x10005004002],[61444],[0x1004002001003005,0x1000f008],[0x1001005009004008,0x42006018,349390],[0x1007012006009008,274456,0x141d1c00555c6],[50429954,0x15512000556c1,329804],[0x1019009018008010,6,0x155d0c00555c1,0x15651c00558c3],[0x9006010008018,0x1425180055941,0x156d3c0055acf],[8195,0x15712000556c1],[0x6018008010,0x14292c0055cc7],[0x1001002009008004,282639,349514],[0x1006002009008004,70,351566],[0x1005003009008004,0x47006012,340812],[0x1005006003012002,0x9008004,0x14d13c0055dcc],[0x100500900401d008,0x12001006,349770],[0x1003005009004008,24633,351950],[0x10003039002,0x1579200055ec2,341327],[0x1002003001008010,0x9005004,341577]]
noncomputable def s18_h6 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s18_hB6_0
  | 1 => s18_hB6_1
  | 2 => s18_hB6_2
  | _ => []).getD (i % 64) []
noncomputable def s18_chk6 (j : Nat) : Bool := stOKF true s18_T s18_t 5 125 s18_st5 (s18_st6 j) (s18_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_0 : sp s18_chk6 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_1 : sp s18_chk6 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_2 : sp s18_chk6 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_3 : sp s18_chk6 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_4 : sp s18_chk6 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_5 : sp s18_chk6 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_6 : sp s18_chk6 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_7 : sp s18_chk6 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_8 : sp s18_chk6 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6_9 : sp s18_chk6 9 144 := span_ok (by decide +kernel)
private theorem s18_C6 : sp s18_chk6 153 0 := (range_split s18_C6_0 (range_split s18_C6_1 (range_split s18_C6_2 (range_split s18_C6_3 (range_split s18_C6_4 (range_split s18_C6_5 (range_split s18_C6_6 (range_split s18_C6_7 (range_split s18_C6_8 s18_C6_9)))))))))
theorem s18_I6 : LevelNF true s18_T 6 153 s18_st6 := levelStepF s18_B s18_W s18_I5 s18_C6
noncomputable def s18_stB7_0 : List (Nat × Nat) := [(0xa00300200f055,20),(0xa003002001011,20),(0x3800300200100e,81930),(0xa00308a002001,20),(0xa0030020010a6,20),(0x300200100f016,81930),(0xa003002001016,20),(0xa00300200100e,81945),(0x1900a003002001,20),(0xa0030020010a7,20),(0xa00301000100e,20),(0x400300200100e,81930),(0x300200100f047,81930),(0xa00200100f047,20),(0xa00300200100e,81925),(0xa00300200100e,81926),(0x300200100f08c,81930),(0xa00300200100e,192532),(0xa0030a8002001,20),(0xa003002001095,20),(0xa003002096001,20),(0xa900a003002001,20),(0xa0030020010aa,20),(0xa002010001055,20),(0xa002001047055,20),(0xa003002001055,81925),(0x300200105508c,81930),(0xa003002001055,192532),(0xa0030ab002001,20),(0xa00300209b001,20),(0x5900a003002001,20),(0xa00300200105b,20),(0x3002010001020,81930),(0x4003002001020,81930),(0x3002001047020,81930),(0xa003002001020,81925),(0x30020010ac020,81930),(0x300200108c020,10),(0xa003002001020,47),(0xa003002001058,20),(0xa003010001047,20),(0xa003002001047,20),(0xa003002010001,82014),(0x5e00a003002001,20),(0xa0030020010ad,20),(0x4003002010001,81930),(0xa004002010001,20),(0x1400a004010001,0),(0xa003002010001,81925),(0xa003002010001,192532),(0x4003002001027,81930),(0xa003002001027,20),(0xa004002001047,20),(0xae00a003002001,20),(0xa0030020010af,20),(0xa004003002001,192532),(0xa00300200106f,20),(0xa003002010001,20),(0xa004003002001,20),(0xb000a003002001,20),(0xa0030020010b1,20),(0x30020010b2047,81930),(0xa0020010b2047,20),(0xa003002001047,81925)]
noncomputable def s18_stB7_1 : List (Nat × Nat) := [(0xa003002001047,192532),(0xa00300200101d,81925),(0xa00300200101d,20),(0xa00300200108c,61),(0xa003002049001,81926),(0xa003002049001,20),(0xa003002001042,81925),(0xa003002001042,20),(0x500a003002001,233492),(0xa00300200108c,81926),(0x3d00a003002001,47),(0x1400a003002001,64),(0xa003002001041,20),(0xa00300200107b,20),(0xa0030b3002001,20),(0xa0030020b4001,20),(0x9900a003002001,20),(0xa0030020010b5,20),(0x30020010b608c,81930),(0xa003002001018,192532),(0xa003002001018,20),(0xa00300204f001,192532),(0xa00300204f001,20),(0xa003002001037,192532),(0xa003002001037,20)]
noncomputable def s18_st7 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s18_stB7_0
  | 1 => s18_stB7_1
  | _ => []).getD (i % 64) (0,0))
noncomputable def s18_hB7_0 : List (List Nat) := [[0x5004001003002],[0x1004008007006003,0xc00b00500900a,0x138910004e283,0xe38004e34e],[0x100500400f007006,0xe00c001,0x139414004e4c4,0x139c40004e550,0x139b44004e591,0x13a448004e752,0x13a34c004e793],[0x1013012007003010,0x400200100f014,0x828004e946,0x92c000014b],[0x7006005004002],[0x1001002010003007,0x17016005004,0x13ac14004eac4,0x13ae28004eb49,0x13b244004ec50],[0x1017016007003006,0x9004008002001,0x13b5280000144,0x13b930004ed8b,0x13bd38004ee8d],[0x101901b00c007006,0xe00f001,0x13af08004e4c2,0x13c72c004f045,0x139d40004f28f,0x13d24c004f350,0x13d950004f554],[0x101401901b006008,0x200300401e007,0x938000014e],[0x1003002009007006,0x1c004008],[0x100200100f007006,135200,0x13dd38004e9c2],[0x101401000f007006,0x5004002003012,0xe4c0000312],[0x1005004007003002,4115],[0x1003002005004007,19,0x13c620004f147,325710],[0x1004012007010006,0xe00f01800800c,0x13e540004eec2],[0x100601b00201400f,0x500800400300c,0x13b308004e542,0x13ca0c004edc2,0x139d10004fa44,0x13f310004fbc4,0x1c14004fdc4,0x13f9240000889,0x140134004ff49,0x140734000040d,0x140e4c00502cd,0x1411500000394,329172],[0x1012003006005007,0x19014026004002,0x141f1000506c0,0x928004e647],[0x101802c01f01201b,0xe00c006008004,0x13bf08004e342,0x510004f483,0x910004f444,0x13d5140050845,0x142b1400509c5,0x1431280050bc5,0x13dd2c0050d4a,0x1434004f8cb,0x10380050e4e,0x1443380050fce,0x140d40005038f,0x14114400003d1,332113],[0x100200500400700f,0x12009008001010],[0x1013007005004002,15,332361],[0x1001005004007006,0x9008003002,332622],[0x100100500f008004,33656835],[0x1010032005004002,6],[0x1005004002003007,15,0x1451380051242],[0x5001004007002],[0x100f00201e007004,0x1201c008006010,0x34000515c4,0x145e4c0051650,0x1461500000154,334164],[0x100200300f007005,0x14019004,334404],[0x100f00202c005004,0x3007018008012,0x146f140051341,0x145e30005144b,0x146138005174d,0x1475440051c4e],[0x1009012014007010,0x200300b001033,0x828000010a],[0x1014001008007006,0x5009004003002,0x147934000064d,335821],[0x101c001033019008,0x200301000600b,0x1485140052045,0x148b140052245,0x438000024d],[0x100601002c009008,12290,0x1491240052349,0x1497240052549],[0x103300f009005007,0x1004002003006,0x148d100052044,0x19340052646,0x149d3c000060d,0x35500052854],[0x1010006009007005,0x13004033002003,0x1491100052144,0xf30005274b,0x19480000612,0x14a55000002d3],[0x1006033009007005,0x19001004002003,0x1495100052244,0xb280000609,338516],[0x100900401c007012,0x1e033008010006,0x18300051f02,0x54000003d0,0x14ad4c0000653,724],[0x100500401201c007,0xf008006014019,0x9280051f83,1552],[0xf00101c009007],[0x100b01c01802c009,0xa014019001004,0x14a5240052849,0x14ab240052a49,0x72c0052b4a,0xf340052bcc],[0x100100f006003007,0x34009005008004,0x1499200052687,0x37380052c4e],[0x1001007004003002,5,339266],[0x1006007005004002,12289],[0x1019004006007003,20536,0x14bd2c0052e4a,0x14c5500053093,340564],[0x1007006008003004,0x9005014001019,340803],[0x1009006007005003,67141633],[0x1005004007002003,6,341064],[0x1005004007003006,0x12002010,341318],[0x2003005004007,0x14dd040053641,0x149e080051241,0x14e1100052743,0x14e9100053944,0x14be180052f45,342857],[0x1012010007004006,0x5002003008],[0x1038012035005004,0x9007018003008,0x14b100004e340,0x145304004f741,0x145108004f7c2,0x14a1100052883,0x148d140053c45,0x14c1240053088,0x14c5280053d4a,0x14fd280053e4a,0x14ed2c005404a,0x638000050d,0x1038005414e,0x150f3800542ce,0x24400541d1,0x150d440054251],[0x1010005004007002,61446,341579],[0x1010002005004007,0x900801300f,0x15160c0054443,0x1515100054484,0x1519380053749],[0x1001005004006002,7,339265],[0x1001010005004002,11,0x15210c0054743,346446],[0x1006012009004005,0x1001c002008003],[0x1007018012005004,0x8002003010006,0x14a60c0054642,0x1529140052944,0x14ed180052445,0x1531440054b51],[0x100201000300700f,0x12009005008004,0x14380054d4e],[0x1005004006007003,0x35009008001002,339273],[0x1007006005004002,12307,339269],[0x1005007006008004,0x2014019001],[0x1001006005004002,7],[0x1005004007003002,6,341056],[0x1010004003002006,0x12007005,341312],[0x1010012006007004,0x5002003038]]
noncomputable def s18_hB7_1 : List (List Nat) := [[0x1012002008005004,0xb00900a035018,0x153b140054dc0,0x13e11c0054fc5,0x14a9240052a88,0x728005504a,0x1434005254a,0x1038000018e,0x15454400000d1,348753],[0x1006004012007008,0xc01e01000a,0x155008004fac2,0x155140004fec7,349520],[0x101201000c008007,0x1b00900200301e,0x155d0800556c2,0x1568080055842,0x156d100055a44,0x157134004ffc6,0x1579380055dcd],[0x1001012007009006,20],[0x100f014005004002,7,0x158000004fa40,0x145b040050041,349380],[0x1002005004007006,0x9003001008],[0x100a007012008004,0x5010024003006,0x14051c0056100,349513],[0x1001010005004002,0x2400300a,0x13e5140056200,328262],[0x100600700f012004,0x9005002003010,0x1574140055c43,0x158d4c0056250],[0x100f00601c014005,0x12008004002003,0x1575240056500,0x103400001c9,0xb500000652,596],[0x100a00400b014009,24639,0x145d0400503c1,0x157a0c0052b82,0x158a240056548],[0x1001040010009008,8195,0x14610400504c1,0x159d100056644,0x15a52c00568cb],[0x1001014008012009,0x400300200500a,0x41180050546,0x102c0051946],[0x100500900f003004,25,0x15a92c005644b],[0x1014001010003005,32772,355137],[0x1001006007003004,20489],[0x1007009012006008,0x200300401c,0x14690400507c1],[0x1001009008007006,12290],[0x100601901c014005,0x200f012004003,0x8100056b01,0x15a91800001c6,0x9280000407],[0x101801901c009008,0x4400401202c,0x15b1040050841,0x15b30800508c2,0x14331c0050c46,0x15bb380056d4e,0x15b9440056dd1],[0x102c009019018008,0x2003010006,0x15c1040056f41,0x15c90400571c1,0x15c3080056fc2,0x15cb080057142,0x1437180050d45,0x1529240053c49,0x1543240055049],[0x101901c012009008,0x5007018014004,0x15cf000050840,0x1477040050e41,0x14f51c0056d45,0x15052c00574c7,0x15d54400551cb,0x48480057651],[0x1012009008007006,0x400b003002001,0x5200000288,0x15962800552c9,0x1430005654b],[0x1018009008005004,0x2a003012,0x15e10400577c0,0x15b9280050f47,0x15d938005424b,358734],[0x1010001005004002,172038,0x1445140057ac0,0x1441180051cc5,344905]]
noncomputable def s18_h7 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s18_hB7_0
  | 1 => s18_hB7_1
  | _ => []).getD (i % 64) []
noncomputable def s18_chk7 (j : Nat) : Bool := stOKF true s18_T s18_t 6 153 s18_st6 (s18_st7 j) (s18_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C7_0 : sp s18_chk7 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C7_1 : sp s18_chk7 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C7_2 : sp s18_chk7 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C7_3 : sp s18_chk7 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C7_4 : sp s18_chk7 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C7_5 : sp s18_chk7 9 80 := span_ok (by decide +kernel)
private theorem s18_C7 : sp s18_chk7 89 0 := (range_split s18_C7_0 (range_split s18_C7_1 (range_split s18_C7_2 (range_split s18_C7_3 (range_split s18_C7_4 s18_C7_5)))))
theorem s18_I7 : LevelNF true s18_T 7 89 s18_st7 := levelStepF s18_B s18_W s18_I6 s18_C7
noncomputable def s18_stB8_0 : List (Nat × Nat) := [(0xa00300200100e,20),(0xa003002001055,20),(0xa003002001020,20),(0xa003002010001,20),(0xa004003002001,20),(0xa003002001047,20),(0x500a003002001,20),(0xa00300200108c,20),(0x1400a003002001,47)]
noncomputable def s18_st8 (i : Nat) : List Nat := getW swAt (s18_stB8_0.getD i (0,0))
noncomputable def s18_hB8_0 : List (List Nat) := [[0x100a01f01b006001,11,0x138d08004e2c0,0x139708004e442,0x139f08004e642,0x13a50c004e8c2,0x13ae0c004ea43,0x13aa10004e984,0x138b14004eb44,0x13b524004ec49,0x13bf24004eec9,0x13c22c004f04a,0x13cc30004f14c,0x13cb34004f18d,324430],[0x100f005004002001,45066,0x139904004e240,0x13d504004f441,0x13dd0c004f641,0x13de10004f883,0x138918004f844,0x13e924004f949,0x13f228004fb4a,0x13f12c004fb8b,326990],[0x103301c00900b001,10,0x13f904004eb41,0x13fe04004f8c1,0x13fb08004ebc2,0x140008004f842,0x14050c0050043,0x140d240050249,0x1413240050449,0x141928005054a,0x141730005074b,0x141f3400506cc,329806],[0x1035038006007003,0xb00a00f001,0x142500004e340,0x13e704004ec41,0x13e508004ecc2,0x1409100050283,0x142d140050a45,0x142f180050ac6,0x14351c0050c47,0x1432200050e87,0x1439200050d88,0x1441240050f49,0x14452400510c9,0x142b240050a49,0x144a2c005124a,0x144c3400512cc,332622],[0x1002005004013010,0xb00a012014001,0x13b704004ed40,0x1455080051442,0x140e0c004f542,0x143d140050344,0x1443140051045,0x1459140051145,0x142f1800516c5,0x142d2400516c6,0x145d300051649,0x145e34005188c,0x146538005184d],[0x1005004006007002,0xb00a001,0x146b00004e640,0x146d040050a41,0x1471080051642,0x147a0c0051d43,0x1479100051d84,0x13bd18004ee46,0x14121c004fa46,0x1429240050448,0x147d240051649,0x1483240052049,0x14862c005214a,336462],[0x101000801201e00a,45057,0x13c704004f040,0x148d0c004fb41,0x13e40c0052443,0x1449140050544,0x1496180052145,0x149f2800526ca,0x147c28005174a,0x14a528005284a,0x14af2c0052a4b,0x14b234005258c,0x14b9380052d4e],[0x101c01200700b006,0x900a001,0x14c000004eb40,0x14c3080050e42,0x14c8080051e42,0x14cd0c0053243,0x13c9180052544,0x141a1c004fc46,0x14952c0050748,0x14d1300052b4c],[0x100102c00800b00a,9,0x13f700004f340,0x13f504004f3c1,0x14210c0050882,0x14d9100053544,0x144d140050144,0x1489140051945,0x14b21800522c5,0x14dd200052c47,0x14b5200053848,0x14e7200053348,0x14b4240053ac8,0x14df2c0052cca,0x14b72c00538cb,0x14e52c00533cb,342603]]
noncomputable def s18_h8 (i : Nat) : List Nat := s18_hB8_0.getD i []
noncomputable def s18_chk8 (j : Nat) : Bool := stOKF true s18_T s18_t 7 89 s18_st7 (s18_st8 j) (s18_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C8 : sp s18_chk8 9 0 := span_ok (by decide +kernel)
theorem s18_I8 : LevelNF true s18_T 8 9 s18_st8 := levelStepF s18_B s18_W s18_I7 s18_C8
noncomputable def s18_stB9_0 : List (Nat × Nat) := [(0x1400a003002001,0)]
noncomputable def s18_st9 (i : Nat) : List Nat := getW swAt (s18_stB9_0.getD i (0,0))
noncomputable def s18_hB9_0 : List (List Nat) := [[0xb00a001,0x138f00004e240,0x138d04004e2c1,0x13910c004e482,0x139910004e544,0x139f10004e744,0x13a614004e845,0x13a518004e886,0x13a81c004e8c7,0x13a720004e908,322121]]
noncomputable def s18_h9 (i : Nat) : List Nat := s18_hB9_0.getD i []
noncomputable def s18_chk9 (j : Nat) : Bool := stOKF true s18_T s18_t 8 9 s18_st8 (s18_st9 j) (s18_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C9 : sp s18_chk9 1 0 := span_ok (by decide +kernel)
theorem s18_I9 : LevelNF true s18_T 9 1 s18_st9 := levelStepF s18_B s18_W s18_I8 s18_C9
theorem s18_L : LowN true s18_R s18_T 10 := lowSearchF s18_B s18_I9 (by omega) (by decide +kernel)

def s13_T : Nat := 0xeac8eac8eac8eac8
def s13_R : List Nat := [0, 1, 2, 3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 0, SliceN true s13_R s13_T (s13_zAt i) := by omega
def s13_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_permAt (_ : Nat) : List Nat := []
def s13_t : FTabs := ⟨0, s13_cutAt, [3,6,9], 0, s13_kwAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st2 (_ : Nat) : List Nat := []
theorem s13_I2 : LevelNF true s13_T 2 0 s13_st2 := by intro j hj; omega
noncomputable def s13_stB3_0 : List (Nat × Nat) := [(0xa003002001,0)]
noncomputable def s13_st3 (i : Nat) : List Nat := getW swAt (s13_stB3_0.getD i (0,0))
noncomputable def s13_hB3_0 : List (List Nat) := [[]]
noncomputable def s13_h3 (i : Nat) : List Nat := s13_hB3_0.getD i []
noncomputable def s13_chk3 (j : Nat) : Bool := stOKF true s13_T s13_t 2 0 s13_st2 (s13_st3 j) (s13_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C3 : sp s13_chk3 1 0 := span_ok (by decide +kernel)
theorem s13_I3 : LevelNF true s13_T 3 1 s13_st3 := levelStepF s13_B s13_W s13_I2 s13_C3
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchF s13_B s13_I3 (by omega) (by decide +kernel)

def s22_T : Nat := 0xeac8e880eac8e880
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s22_B s15_B s15_L (by decide +kernel)
theorem s22_S1 : SliceN true s22_R s22_T (0xaaaaaaaaaaaaaaaa,5,[1, 3, 2, 4]) := mkSlice (w:=1) s22_B s15_B s15_L (by decide +kernel)
theorem s22_S2 : SliceN true s22_R s22_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S3 : SliceN true s22_R s22_T (0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s22_B s8_B s8_L (by decide +kernel)
theorem s22_S4 : SliceN true s22_R s22_T (0xff00ff00ff00ff,5,[1, 0, 2, 4]) := mkSlice (w:=0) s22_B s12_B s12_L (by decide +kernel)
theorem s22_S5 : SliceN true s22_R s22_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S6 : SliceN true s22_R s22_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s22_B s8_B s8_L (by decide +kernel)
theorem s22_S7 : SliceN true s22_R s22_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S8 : SliceN true s22_R s22_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s22_B s19_B s19_L (by decide +kernel)
theorem s22_S9 : SliceN true s22_R s22_T (0xffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s22_B s13_B s13_L (by decide +kernel)
theorem s22_S10 : SliceN true s22_R s22_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S11 : SliceN true s22_R s22_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S12 : SliceN true s22_R s22_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s22_B s10_B s10_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 1 => (0xaaaaaaaaaaaaaaaa,5,[1,3,2,4])
  | 2 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 4 => (0xff00ff00ff00ff,5,[1,0,2,4])
  | 5 => (0xcc00cc00cc00cc,4,[0,2,4])
  | 6 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 7 => (0xaaaa0000aaaa,4,[1,2,3])
  | 8 => (0xffff0000ffff,7,[0,1,2,3])
  | 9 => (0xffff0000ffff0000,4,[0,1,2,3])
  | 10 => (0xcccc0000cccc,4,[0,2,3])
  | 11 => (0xff000000ff00,4,[0,1,2])
  | 12 => (0xf0f00000f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 13, SliceN true s22_R s22_T (s22_zAt i) := by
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
  · exact s22_S10
  · exact s22_S11
  · exact s22_S12
def s22_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (6,[])
  | 7 => (7,[])
  | 8 => (8,[(0,0,1)])
  | 9 => (9,[])
  | 10 => (10,[])
  | 11 => (8,[(0,0,2)])
  | 12 => (11,[])
  | 13 => (12,[])
  | 14 => (8,[(0,0,3)])
  | 15 => (8,[])
  | 16 => (8,[(0,2,3)])
  | _ => (0,[])
def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s22_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
def s22_t : FTabs := ⟨17, s22_cutAt, [7,11,13,14,19,22,23,25,27,29,30], 0, s22_kwAt, 2, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s22_st3 (_ : Nat) : List Nat := []
theorem s22_I3 : LevelNF true s22_T 3 0 s22_st3 := by intro j hj; omega
noncomputable def s22_stB4_0 : List (Nat × Nat) := [(0x1400a0030b80b7,0),(0xa0030020010b9,0),(0x3c00a00300201d,0),(0xa0ba003002001,0),(0x3c0bb003002001,0),(0x3c0030020010bc,0),(0x1400a0030b801d,0),(0xa00300201d0bd,0),(0x2c00a00300201d,0),(0xa00300201d0be,0)]
noncomputable def s22_st4 (i : Nat) : List Nat := getW swAt (s22_stB4_0.getD i (0,0))
noncomputable def s22_hB4_0 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[]]
noncomputable def s22_h4 (i : Nat) : List Nat := s22_hB4_0.getD i []
noncomputable def s22_chk4 (j : Nat) : Bool := stOKF true s22_T s22_t 3 0 s22_st3 (s22_st4 j) (s22_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C4 : sp s22_chk4 10 0 := span_ok (by decide +kernel)
theorem s22_I4 : LevelNF true s22_T 4 10 s22_st4 := levelStepF s22_B s22_W s22_I3 s22_C4
noncomputable def s22_stB5_0 : List (Nat × Nat) := [(0xa0030020bf00e,20),(0xa003002001076,20),(0xa0030020010c0,20),(0xa00300203a00e,20),(0xa0c10030020b7,20),(0xa0030010160ac,20),(0xc30030020010c2,0),(0xa00300200100f,195),(0xa0c1003002001,195),(0xa0030020010ac,60),(0xa0030020010c4,60),(0xa0030020010c5,195),(0xa0030020010c6,60),(0xa0030c7002001,195),(0xa0030020010c8,60),(0xa0030c9002001,20),(0xa0030020010ca,20),(0xa00300201d00f,20),(0x30020cb0010bd,10),(0xa0030020cc001,20),(0xa0c100300201d,20),(0xa0030b80010ac,20),(0xa0030b80010c4,20),(0xa00300201d0cd,20),(0xa02b00300201d,20),(0xa0030b80010ce,20),(0xa0030b80010cf,20),(0xa0d0003002001,20),(0xa0030020010bd,5),(0x30020010ac0bd,10),(0xa0030020d1001,20),(0x30020010c40bd,10),(0xa0030020010d2,20),(0xa0030020010d3,20),(0xa0030020010d4,20)]
noncomputable def s22_st5 (i : Nat) : List Nat := getW swAt (s22_stB5_0.getD i (0,0))
noncomputable def s22_hB5_0 : List (List Nat) := [[16385],[0x800a003004],[],[16385],[5,320070],[3],[24581],[10,320260],[0xa00d005006,0x138f34004e386],[],[12302],[0,0x139408004e482],[12296],[10],[],[32778],[0xa008002001],[0xb006007001,0x138d10004e281],[40968],[],[0xb007006001,0x139734004e546],[2],[],[0xb006007001,0x139910004e281],[0xb007006001,0x139b34004e546],[],[],[0xa008002001],[0x400300200800a,320968],[],[1],[],[],[],[]]
noncomputable def s22_h5 (i : Nat) : List Nat := s22_hB5_0.getD i []
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 10 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_0 : sp s22_chk5 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_1 : sp s22_chk5 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_2 : sp s22_chk5 3 32 := span_ok (by decide +kernel)
private theorem s22_C5 : sp s22_chk5 35 0 := (range_split s22_C5_0 (range_split s22_C5_1 s22_C5_2))
theorem s22_I5 : LevelNF true s22_T 5 35 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
noncomputable def s22_stB6_0 : List (Nat × Nat) := [(0x3800300200100e,81930),(0x300200100e0d5,81930),(0x300200100e0c2,81930),(0xa00300200100e,81926),(0x1400a0d6002001,0),(0x1400300200100b,0),(0xa0030020010d7,0),(0xa0030020010b7,20),(0x3c00a003002001,0),(0x30020cb0010c2,20),(0x30020cb00100f,81930),(0xa00300200100f,81925),(0x300200100f0ac,81930),(0x300200100f0c4,81930),(0xa00300200101d,20),(0x1400a00300201d,0),(0x1400a0030010d8,0),(0xa0c1003002001,81925),(0xc10030020010ac,81930),(0xc10030020010c4,81930),(0x1400a098002001,0),(0x140030020010d9,0),(0xa0030020010bd,0),(0x30020010550ac,81930),(0x30020010da0ac,81930),(0xa0030020010db,20),(0x30020010da0c4,81930),(0xa003002001027,20),(0xa0030020010bf,20),(0x30020010470c2,81930),(0xdc00a003002001,0),(0xdd00a003002001,0),(0xa00300200103a,20),(0xa0030020010de,20)]
noncomputable def s22_st6 (i : Nat) : List Nat := getW swAt (s22_stB6_0.getD i (0,0))
noncomputable def s22_hB6_0 : List (List Nat) := [[0x1002004003],[0x7005006,320130],[0x5007001006,320130],[0x1002005007003004,1,0x138d10004e2c4,0x139034004e3c9],[0x6003002001],[0x6003002001],[0x6003002001],[0x1001004003006005,0xa008002,0x139418004e446],[40963,0x139814004e584,0x139b14004e685,0x13a018004e745,0x13a424004e846,321865],[0x1006002001007005,53251,320843],[0x800b005003,0x139814004e9c1,320974],[0x100b005007003001,0x8004002,0x13aa10004e481,0x13ab24004e685,322452],[0xb001007006003,0x139b28004e4c7],[0x1005007004001003,11,0x139d28004ebc0],[0x1002004003006001,0x700b00a008,0x13b118004eac6,0x13b618004ed06],[0x700b006001,0x13b904004edc1,0x13be04004ef01],[0x6003002001],[0x1005004003001002,0x800b007,0x13b21c004ec44,0x13c144004efd0,323732],[0x1005001006002007,11,0x13c34c004eccc],[0xb007005002001,0x13b530004f183,324051],[0x6001003],[0x8007003002],[0x8003002,0x13c120004eb48,0x13c720004f0c8],[12292],[0x5006002007],[0x1008004003005001,45066],[8193,324160],[0x1005002006003001,0xb00a008],[0x1005001002004003,0xa008007,320069],[0x5003007004,324288],[0x6001003],[83910659],[0x1008001004002003,0xd00700a,0x13ce04004e2c1,320453],[0x1008002006004003,20490]]
noncomputable def s22_h6 (i : Nat) : List Nat := s22_hB6_0.getD i []
noncomputable def s22_chk6 (j : Nat) : Bool := stOKF true s22_T s22_t 5 35 s22_st5 (s22_st6 j) (s22_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_0 : sp s22_chk6 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_1 : sp s22_chk6 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_2 : sp s22_chk6 2 32 := span_ok (by decide +kernel)
private theorem s22_C6 : sp s22_chk6 34 0 := (range_split s22_C6_0 (range_split s22_C6_1 s22_C6_2))
theorem s22_I6 : LevelNF true s22_T 6 34 s22_st6 := levelStepF s22_B s22_W s22_I5 s22_C6
noncomputable def s22_stB7_0 : List (Nat × Nat) := [(0xa00300200100e,20),(0xa00300c002001,20),(0xa0030020010df,20),(0xa00300200100f,20),(0xa0c1003002001,20),(0xa0030020010ac,20),(0xa0030020010c4,20),(0xa0030020010e0,20),(0xa004003002001,20),(0xa0030020010c2,20),(0xa0030020010b2,20),(0xa0030e1002001,20),(0x600a003002001,20),(0xa0030020010b6,20)]
noncomputable def s22_st7 (i : Nat) : List Nat := getW swAt (s22_stB7_0.getD i (0,0))
noncomputable def s22_hB7_0 : List (List Nat) := [[0x1002009001006003,0x7004008,0x138c08004e242,0x138b0c004e283,0x138e24004e347,320460],[0x1005006003002001,36872,0x139424004e449,0x139328004e48a,320843],[0x100900b006003001,0x8002004],[0x100100800200c003,20487,0x139910004e601,0x139d28004e709,0x13a128004e7ca,321738],[0x1004001008003002,0x9007005,0x13a818004e986,0x13a01c004ea46,0x13ad1c004eac7,0x13b230004ebc7,0x13b534004eccc],[0x100b001007005006,67121165,0x13ad18004e846,0x13b918004edc6],[0x100400200b005001,3,0x13a318004eec0,0x13ba18004ebc6,323398],[0x100200f003006005,0x8004001007],[0x100b004006003001,0x8005002,323522],[0x100600d005003007,0x4001008002,0x138d14004f081,0x139b28004f0c9],[0x100b002006003001,9,323908],[0x1004001005006003,17,324043],[0x100600d005004003,0x8001002007,0x13c90c004e3c0,324231],[0x100400100d005003,28678,324353]]
noncomputable def s22_h7 (i : Nat) : List Nat := s22_hB7_0.getD i []
noncomputable def s22_chk7 (j : Nat) : Bool := stOKF true s22_T s22_t 6 34 s22_st6 (s22_st7 j) (s22_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C7 : sp s22_chk7 14 0 := span_ok (by decide +kernel)
theorem s22_I7 : LevelNF true s22_T 7 14 s22_st7 := levelStepF s22_B s22_W s22_I6 s22_C7
noncomputable def s22_stB8_0 : List (Nat × Nat) := [(0x1400a003002001,0)]
noncomputable def s22_st8 (i : Nat) : List Nat := getW swAt (s22_stB8_0.getD i (0,0))
noncomputable def s22_hB8_0 : List (List Nat) := [[65545,0x138b00004e240,0x138e00004e340,0x139104004e3c1,0x139604004e501,0x139a08004e5c2,0x139e08004e6c2,0x139910004e604,0x139d10004e704,0x139214004e405,0x139514004e4c5,0x13a11c004e7c7,0x13a41c004e8c7]]
noncomputable def s22_h8 (i : Nat) : List Nat := s22_hB8_0.getD i []
noncomputable def s22_chk8 (j : Nat) : Bool := stOKF true s22_T s22_t 7 14 s22_st7 (s22_st8 j) (s22_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C8 : sp s22_chk8 1 0 := span_ok (by decide +kernel)
theorem s22_I8 : LevelNF true s22_T 8 1 s22_st8 := levelStepF s22_B s22_W s22_I7 s22_C8
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchF s22_B s22_I8 (by omega) (by decide +kernel)

def s1_T : Nat := 0xeac8e080eac8e080
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xcccccccccccccccc,5,[2, 0, 4, 3]) := mkSlice (w:=2) s1_B s8_B s8_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (0xff00ff00ff00ff00,4,[0, 2, 1, 4]) := mkSlice (w:=8) s1_B s13_B s13_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (0xff00ff00ff00ff,5,[1, 0, 2, 4]) := mkSlice (w:=0) s1_B s12_B s12_L (by decide +kernel)
theorem s1_S3 : SliceN true s1_R s1_T (0xffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s1_B s13_B s13_L (by decide +kernel)
theorem s1_S4 : SliceN true s1_R s1_T (0xffff0000ffff,5,[2, 0, 1, 3]) := mkSlice (w:=0) s1_B s12_B s12_L (by decide +kernel)
theorem s1_S5 : SliceN true s1_R s1_T (0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s1_B s8_B s8_L (by decide +kernel)
theorem s1_S6 : SliceN true s1_R s1_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s1_B s10_B s10_L (by decide +kernel)
theorem s1_S7 : SliceN true s1_R s1_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s1_B s10_B s10_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[2,0,4,3])
  | 1 => (0xff00ff00ff00ff00,4,[0,2,1,4])
  | 2 => (0xff00ff00ff00ff,5,[1,0,2,4])
  | 3 => (0xffff0000ffff0000,4,[0,1,2,3])
  | 4 => (0xffff0000ffff,5,[2,0,1,3])
  | 5 => (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 6 => (0xf0f00000f0f0,4,[0,1,3])
  | 7 => (0xcc00cc00cc00cc,4,[0,2,4])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 8, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
  · exact s1_S3
  · exact s1_S4
  · exact s1_S5
  · exact s1_S6
  · exact s1_S7
def s1_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (6,[])
  | 7 => (7,[])
  | _ => (0,[])
def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1,3]
  | _ => []
def s1_t : FTabs := ⟨8, s1_cutAt, [7,13,14,19,22,23,25,27,29,30], 0, s1_kwAt, 2, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s1_st3 (_ : Nat) : List Nat := []
theorem s1_I3 : LevelNF true s1_T 3 0 s1_st3 := by intro j hj; omega
noncomputable def s1_stB4_0 : List (Nat × Nat) := [(0x140190030010e2,0),(0x3c00a002010001,0)]
noncomputable def s1_st4 (i : Nat) : List Nat := getW swAt (s1_stB4_0.getD i (0,0))
noncomputable def s1_hB4_0 : List (List Nat) := [[],[]]
noncomputable def s1_h4 (i : Nat) : List Nat := s1_hB4_0.getD i []
noncomputable def s1_chk4 (j : Nat) : Bool := stOKF true s1_T s1_t 3 0 s1_st3 (s1_st4 j) (s1_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C4 : sp s1_chk4 2 0 := span_ok (by decide +kernel)
theorem s1_I4 : LevelNF true s1_T 4 2 s1_st4 := levelStepF s1_B s1_W s1_I3 s1_C4
noncomputable def s1_stB5_0 : List (Nat × Nat) := [(0xa00300100e0e2,20),(0xa003002001011,20),(0xa003002001016,20),(0x1900300200100e,20),(0x3c00a003002001,0),(0xa00301000100e,20),(0xa0030020010e3,20),(0xa0030020010e4,20),(0xa0030020e5001,20),(0xa0030020e6001,20),(0xa0030e7002001,20),(0xa003002001058,20),(0xa0030020e8001,20),(0xa00300200107b,20),(0xa003002001018,20),(0xa0030020010e9,20)]
noncomputable def s1_st5 (i : Nat) : List Nat := getW swAt (s1_stB5_0.getD i (0,0))
noncomputable def s1_hB5_0 : List (List Nat) := [[1,320071],[0x5004003002],[],[3,320065],[16391,0x138b10004e281],[6,320259],[],[12290],[12290],[],[0x1005002003001006,4],[],[16785411],[],[],[12290]]
noncomputable def s1_h5 (i : Nat) : List Nat := s1_hB5_0.getD i []
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 2 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5 : sp s1_chk5 16 0 := span_ok (by decide +kernel)
theorem s1_I5 : LevelNF true s1_T 5 16 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
noncomputable def s1_stB6_0 : List (Nat × Nat) := [(0xa00300200100e,20),(0xa0030020010e2,20),(0x800a003002001,20),(0xa003002001020,20),(0xa003002010001,20),(0xa00300200108c,20),(0x1400a003002001,47)]
noncomputable def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stB6_0.getD i (0,0))
noncomputable def s1_hB6_0 : List (List Nat) := [[0x1002003006008001,16389,0x138b08004e241,0x138f0c004e382,0x138914004e483,320713],[0x1002003006008001,16389,0x139508004e241,0x138914004e602],[0x1005006008003002,4,321162],[0x1007006001005004,8195,321217],[0x1003007008006001,67129346,0x139d00004e2c0,0x139500004e7c0,0x139408004e4c1],[0x1007006005001004,8195,0x13a400004e840],[0x1008004005003002,7,0x13a710004e944]]
noncomputable def s1_h6 (i : Nat) : List Nat := s1_hB6_0.getD i []
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 16 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C6 : sp s1_chk6 7 0 := span_ok (by decide +kernel)
theorem s1_I6 : LevelNF true s1_T 6 7 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
noncomputable def s1_stB7_0 : List (Nat × Nat) := [(0x1400a003002001,0)]
noncomputable def s1_st7 (i : Nat) : List Nat := getW swAt (s1_stB7_0.getD i (0,0))
noncomputable def s1_hB7_0 : List (List Nat) := [[0x1008005003006001,7,0x138b00004e240,0x138c04004e281,0x139008004e342,0x138f0c004e383,0x139318004e444,0x139524004e507]]
noncomputable def s1_h7 (i : Nat) : List Nat := s1_hB7_0.getD i []
noncomputable def s1_chk7 (j : Nat) : Bool := stOKF true s1_T s1_t 6 7 s1_st6 (s1_st7 j) (s1_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C7 : sp s1_chk7 1 0 := span_ok (by decide +kernel)
theorem s1_I7 : LevelNF true s1_T 7 1 s1_st7 := levelStepF s1_B s1_W s1_I6 s1_C7
theorem s1_L : LowN true s1_R s1_T 8 := lowSearchF s1_B s1_I7 (by omega) (by decide +kernel)

def s14_T : Nat := 0xfefefee8fefefee8
def s14_R : List Nat := [0, 1, 2, 3, 4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s14_B s17_B s17_L (by decide +kernel)
def s14_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | _ => (0,0,[])
theorem s14_Y : ∀ i < 1, SliceN true s14_R s14_T (s14_zAt i) := by
  intro i hi; interval_cases i
  · exact s14_S0
def s14_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s14_cutAt (i : Nat) : CutV := mkCutF true s14_zAt (s14_cAt i)
def s14_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s14_permAt (_ : Nat) : List Nat := []
def s14_t : FTabs := ⟨1, s14_cutAt, [3,5,6,9,10,12,17,18,20], 0, s14_kwAt, 0, s14_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_W : FTabsP true s14_R s14_T s14_t :=
  ⟨cutsGoodF s14_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s14_T (s14_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s14_T (s14_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s14_st6 (_ : Nat) : List Nat := []
theorem s14_I6 : LevelNF true s14_T 6 0 s14_st6 := by intro j hj; omega
noncomputable def s14_stB7_0 : List (Nat × Nat) := [(0x1400a003002001,0)]
noncomputable def s14_st7 (i : Nat) : List Nat := getW swAt (s14_stB7_0.getD i (0,0))
noncomputable def s14_hB7_0 : List (List Nat) := [[1]]
noncomputable def s14_h7 (i : Nat) : List Nat := s14_hB7_0.getD i []
noncomputable def s14_chk7 (j : Nat) : Bool := stOKF true s14_T s14_t 6 0 s14_st6 (s14_st7 j) (s14_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s14_C7 : sp s14_chk7 1 0 := span_ok (by decide +kernel)
theorem s14_I7 : LevelNF true s14_T 7 1 s14_st7 := levelStepF s14_B s14_W s14_I6 s14_C7
theorem s14_L : LowN true s14_R s14_T 8 := lowSearchF s14_B s14_I7 (by omega) (by decide +kernel)

def s25_T : Nat := 0xeee0e880eee0e880
def s25_R : List Nat := [0, 1, 2, 3, 4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s25_B s19_B s19_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 1, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
def s25_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt (_ : Nat) : List Nat := []
def s25_t : FTabs := ⟨1, s25_cutAt, [7,11,13,14,21,22,25], 0, s25_kwAt, 0, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s25_st6 (_ : Nat) : List Nat := []
theorem s25_I6 : LevelNF true s25_T 6 0 s25_st6 := by intro j hj; omega
noncomputable def s25_stB7_0 : List (Nat × Nat) := [(0x1400a003002001,0)]
noncomputable def s25_st7 (i : Nat) : List Nat := getW swAt (s25_stB7_0.getD i (0,0))
noncomputable def s25_hB7_0 : List (List Nat) := [[1]]
noncomputable def s25_h7 (i : Nat) : List Nat := s25_hB7_0.getD i []
noncomputable def s25_chk7 (j : Nat) : Bool := stOKF true s25_T s25_t 6 0 s25_st6 (s25_st7 j) (s25_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7 : sp s25_chk7 1 0 := span_ok (by decide +kernel)
theorem s25_I7 : LevelNF true s25_T 7 1 s25_st7 := levelStepF s25_B s25_W s25_I6 s25_C7
theorem s25_L : LowN true s25_R s25_T 8 := lowSearchF s25_B s25_I7 (by omega) (by decide +kernel)

def s24_T : Nat := 0xfeeefae8feeefae8
def s24_R : List Nat := [0, 1, 2, 3, 4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s24_B s8_B s8_L (by decide +kernel)
theorem s24_S1 : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 4, 3]) := mkSlice (w:=0) s24_B s8_B s8_L (by decide +kernel)
theorem s24_S2 : SliceN true s24_R s24_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s24_B s15_B s15_L (by decide +kernel)
theorem s24_S3 : SliceN true s24_R s24_T (0xffff0000ffff,5,[0, 2, 1, 3]) := mkSlice (w:=0) s24_B s15_B s15_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,5,[0,2,3,4])
  | 1 => (0xf0f0f0f0f0f0f0f,5,[0,1,4,3])
  | 2 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 3 => (0xffff0000ffff,5,[0,2,1,3])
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
def s24_permAt (_ : Nat) : List Nat := []
def s24_t : FTabs := ⟨4, s24_cutAt, [3,5,6,9,12,17,18,26,28], 0, s24_kwAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st5 (_ : Nat) : List Nat := []
theorem s24_I5 : LevelNF true s24_T 5 0 s24_st5 := by intro j hj; omega
noncomputable def s24_stB6_0 : List (Nat × Nat) := [(0x1400a003002001,0)]
noncomputable def s24_st6 (i : Nat) : List Nat := getW swAt (s24_stB6_0.getD i (0,0))
noncomputable def s24_hB6_0 : List (List Nat) := [[0x4003002001]]
noncomputable def s24_h6 (i : Nat) : List Nat := s24_hB6_0.getD i []
noncomputable def s24_chk6 (j : Nat) : Bool := stOKF true s24_T s24_t 5 0 s24_st5 (s24_st6 j) (s24_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C6 : sp s24_chk6 1 0 := span_ok (by decide +kernel)
theorem s24_I6 : LevelNF true s24_T 6 1 s24_st6 := levelStepF s24_B s24_W s24_I5 s24_C6
theorem s24_L : LowN true s24_R s24_T 7 := lowSearchF s24_B s24_I6 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfeeefae8fea8e080
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19),(5,3,35)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x3333333333333333,10,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,9,[0, 4, 1, 5, 3]) := mkSlice (w:=0) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0x5555555555555555,8,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,8,[2, 4, 5, 1, 3]) := mkSlice (w:=1) s0_B s14_B s14_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0x2222222222222222,7,[2, 3, 4, 5]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xff00ff00ff00ff,10,[0, 1, 5, 2, 4]) := mkSlice (w:=0) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0xaa00aa00aa00aa,7,[1, 2, 4, 5]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xffff0000ffff,10,[2, 0, 5, 1, 3]) := mkSlice (w:=0) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0xf0f00000f0f0,7,[0, 1, 3, 5]) := mkSlice (w:=4) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xffffffff,8,[0, 3, 2, 4, 1]) := mkSlice (w:=0) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s0_B s8_B s8_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0x55005500,4,[1, 2, 4]) := mkSlice (w:=8) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0xff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) s0_B s15_B s15_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,7,[2, 0, 4, 1, 5]) := mkSlice (w:=8) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0x33333333,7,[0, 2, 3, 4]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xf000f000f000f,7,[0, 1, 4, 5]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,10,[0,2,3,4,5])
  | 1 => (0xf0f0f0f0f0f0f0f,9,[0,4,1,5,3])
  | 2 => (0x5555555555555555,8,[1,2,3,4,5])
  | 3 => (0xaaaaaaaaaaaaaaaa,8,[2,4,5,1,3])
  | 4 => (0x2222222222222222,7,[2,3,4,5])
  | 5 => (0xff00ff00ff00ff,10,[0,1,5,2,4])
  | 6 => (0xaa00aa00aa00aa,7,[1,2,4,5])
  | 7 => (0xffff0000ffff,10,[2,0,5,1,3])
  | 8 => (0xf0f00000f0f0,7,[0,1,3,5])
  | 9 => (0xffffffff,8,[0,3,2,4,1])
  | 10 => (0x3333333300000000,5,[0,2,3,4])
  | 11 => (0x55005500,4,[1,2,4])
  | 12 => (0xff00ff00000000,5,[0,1,2,4])
  | 13 => (0xffffffff00000000,7,[0,1,2,3,4])
  | 14 => (0xff00ff00ff00ff00,7,[2,0,4,1,5])
  | 15 => (0x33333333,7,[0,2,3,4])
  | 16 => (0xf000f000f000f,7,[0,1,4,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 17, SliceN true s0_R s0_T (s0_zAt i) := by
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
  | 10 => (0,[(2,0,1)])
  | 11 => (5,[(2,0,3)])
  | 12 => (10,[])
  | 13 => (11,[])
  | 14 => (12,[])
  | 15 => (13,[])
  | 16 => (0,[(2,0,1),(1,5,4)])
  | 17 => (14,[])
  | 18 => (15,[])
  | 19 => (5,[(0,0,2)])
  | 20 => (7,[(0,1,2)])
  | 21 => (7,[(1,1,2)])
  | 22 => (0,[(2,0,4)])
  | 23 => (5,[(2,0,2)])
  | 24 => (7,[(2,1,2)])
  | 25 => (7,[(3,1,2)])
  | 26 => (0,[(1,1,4)])
  | 27 => (16,[])
  | 28 => (5,[(1,2,3)])
  | 29 => (5,[(2,2,3)])
  | _ => (0,[])
def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s0_t : FTabs := ⟨30, s0_cutAt, [7,13,14,19,21,25,26,28,35,37,38,41,44,49,50,54,60], 0, s0_kwAt, 1, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s0_st8 (_ : Nat) : List Nat := []
theorem s0_I8 : LevelNF true s0_T 8 0 s0_st8 := by intro j hj; omega
noncomputable def s0_stB9_0 : List (Nat × Nat) := [(0xa0030020010ea,962580),(0x1400a003002001,966891)]
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stB9_0.getD i (0,0))
noncomputable def s0_hB9_0 : List (List Nat) := [[0x7009005004],[0x101000e00d003009,0x1200601100100f]]
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hB9_0.getD i []
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 0 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : sp s0_chk9 2 0 := span_ok (by decide +kernel)
theorem s0_I9 : LevelNF true s0_T 9 2 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stB10_0 : List (Nat × Nat) := [(0xa0c1003002001,962580),(0xa003002001055,962580),(0xa0030020010ed,962580),(0x1400a003002001,975083),(0xa0030020010ef,962580),(0xa0030020010f0,962580),(0x1400a003002001,987371),(0xa0030020010f2,962580)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stB10_0.getD i (0,0))
noncomputable def s0_hB10_0 : List (List Nat) := [[0x1007005003002004,0xa008006001009,320081],[0x100500b009002003,0xa00700c,320133],[0x101400501300a003,0x4002009015007],[0x100a007005003004,0x9002001010016,0x84c0000191],[0x101000501700a003,0x2009019007018,261],[0x100a007005003004,33591322],[0x101000a01b002009,0x400301c01d013,0x644000004a],[0x101e00a013002009,0x1c003004]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hB10_0.getD i []
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 2 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10 : sp s0_chk10 8 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 8 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
noncomputable def s0_stB11_0 : List (Nat × Nat) := [(0x1400a003002001,235)]
noncomputable def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stB11_0.getD i (0,0))
noncomputable def s0_hB11_0 : List (List Nat) := [[0x8006002001,0x138a04004e241,0x138c10004e2c4,0x138e10004e344,0x13902c004e3cb]]
noncomputable def s0_h11 (i : Nat) : List Nat := s0_hB11_0.getD i []
noncomputable def s0_chk11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 8 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C11 : sp s0_chk11 1 0 := span_ok (by decide +kernel)
theorem s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
theorem s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def s44_T : Nat := 0xeae8e880eae8e880
def s44_R : List Nat := [0, 1, 2, 3, 4]
def s44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_L : LowN false s44_R s44_T 10 := lower_down s18_L

def s27_T : Nat := 0xeac8e080eac8e080
def s27_R : List Nat := [0, 1, 2, 3, 4]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_L : LowN false s27_R s27_T 8 := lower_down s1_L

def s43_T : Nat := 0xfee8fee8fee8fee8
def s43_R : List Nat := [0, 1, 2, 3]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
theorem s43_L : LowN false s43_R s43_T 7 := lower_down s17_L

def s41_T : Nat := 0xeee8eee8eee8eee8
def s41_R : List Nat := [0, 1, 2, 3]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
theorem s41_L : LowN false s41_R s41_T 5 := lower_down s15_L

def s34_T : Nat := 0xeae8eae8eae8eae8
def s34_R : List Nat := [0, 1, 2, 3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_L : LowN false s34_R s34_T 5 := lower_down s8_L

def s48_T : Nat := 0xeac8e880eac8e880
def s48_R : List Nat := [0, 1, 2, 3, 4]
def s48_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_L : LowN false s48_R s48_T 9 := lower_down s22_L

def s36_T : Nat := 0xe8e8e8e8e8e8e8e8
def s36_R : List Nat := [0, 1, 2]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_L : LowN false s36_R s36_T 4 := lower_down s10_L

def s40_T : Nat := 0xfefefee8fefefee8
def s40_R : List Nat := [0, 1, 2, 3, 4]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_L : LowN false s40_R s40_T 8 := lower_down s14_L

def s45_T : Nat := 0xe880e880e880e880
def s45_R : List Nat := [0, 1, 2, 3]
def s45_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_L : LowN false s45_R s45_T 7 := lower_down s19_L

def s23_T : Nat := 0xfeeefee8feeefee8
def s23_R : List Nat := [0, 1, 2, 3, 4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s23_B s17_B s17_L (by decide +kernel)
def s23_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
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
def s23_t : FTabs := ⟨1, s23_cutAt, [3,5,6,9,10,12,17,18,28], 0, s23_kwAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st6 (_ : Nat) : List Nat := []
theorem s23_I6 : LevelNF true s23_T 6 0 s23_st6 := by intro j hj; omega
noncomputable def s23_stB7_0 : List (Nat × Nat) := [(0x1400a003002001,0)]
noncomputable def s23_st7 (i : Nat) : List Nat := getW swAt (s23_stB7_0.getD i (0,0))
noncomputable def s23_hB7_0 : List (List Nat) := [[1]]
noncomputable def s23_h7 (i : Nat) : List Nat := s23_hB7_0.getD i []
noncomputable def s23_chk7 (j : Nat) : Bool := stOKF true s23_T s23_t 6 0 s23_st6 (s23_st7 j) (s23_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C7 : sp s23_chk7 1 0 := span_ok (by decide +kernel)
theorem s23_I7 : LevelNF true s23_T 7 1 s23_st7 := levelStepF s23_B s23_W s23_I6 s23_C7
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchF s23_B s23_I7 (by omega) (by decide +kernel)

def s49_T : Nat := 0xfeeefee8feeefee8
def s49_R : List Nat := [0, 1, 2, 3, 4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_L : LowN false s49_R s49_T 8 := lower_down s23_L

def s38_T : Nat := 0xa880a880a880a880
def s38_R : List Nat := [0, 1, 2, 3]
def s38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 5 := lower_down s12_L

def s50_T : Nat := 0xfeeefae8feeefae8
def s50_R : List Nat := [0, 1, 2, 3, 4]
def s50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_L : LowN false s50_R s50_T 7 := lower_down s24_L

def s39_T : Nat := 0xeac8eac8eac8eac8
def s39_R : List Nat := [0, 1, 2, 3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
theorem s39_L : LowN false s39_R s39_T 4 := lower_down s13_L

def s26_T : Nat := 0xfeeefae8fea8e080
def s26_R : List Nat := [0, 1, 2, 3, 4, 5]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19),(5,3,35)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN false s26_R s26_T (0x3333333333333333,10,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s26_B s44_B s44_L (by decide +kernel)
theorem s26_S1 : SliceN false s26_R s26_T (0x5555555555555555,8,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s26_B s27_B s27_L (by decide +kernel)
theorem s26_S2 : SliceN false s26_R s26_T (0x2222222222222222,7,[2, 3, 4, 5]) := mkSlice (w:=1) s26_B s43_B s43_L (by decide +kernel)
theorem s26_S3 : SliceN false s26_R s26_T (0xaa00aa00aa00aa,7,[1, 2, 4, 5]) := mkSlice (w:=1) s26_B s43_B s43_L (by decide +kernel)
theorem s26_S4 : SliceN false s26_R s26_T (0xa0a0a0a0a0a0a0a,5,[4, 5, 1, 3]) := mkSlice (w:=1) s26_B s41_B s41_L (by decide +kernel)
theorem s26_S5 : SliceN false s26_R s26_T (0xc0c0c0c0c0c0c0c,5,[4, 0, 5, 3]) := mkSlice (w:=2) s26_B s34_B s34_L (by decide +kernel)
theorem s26_S6 : SliceN false s26_R s26_T (0x3333000033330000,5,[0, 2, 3, 5]) := mkSlice (w:=16) s26_B s34_B s34_L (by decide +kernel)
theorem s26_S7 : SliceN false s26_R s26_T (0xf0f0f0f0f0f0f0f,9,[0, 4, 1, 5, 3]) := mkSlice (w:=0) s26_B s48_B s48_L (by decide +kernel)
theorem s26_S8 : SliceN false s26_R s26_T (0xf0f00000f0f0,7,[0, 1, 3, 5]) := mkSlice (w:=4) s26_B s43_B s43_L (by decide +kernel)
theorem s26_S9 : SliceN false s26_R s26_T (0xffff0000,5,[0, 3, 1, 2]) := mkSlice (w:=16) s26_B s41_B s41_L (by decide +kernel)
theorem s26_S10 : SliceN false s26_R s26_T (0x505000005050,4,[1, 3, 5]) := mkSlice (w:=4) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S11 : SliceN false s26_R s26_T (0x55005500,4,[1, 2, 4]) := mkSlice (w:=8) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S12 : SliceN false s26_R s26_T (0xf0f00000f0f0000,5,[0, 1, 3, 5]) := mkSlice (w:=16) s26_B s41_B s41_L (by decide +kernel)
theorem s26_S13 : SliceN false s26_R s26_T (0xff000000ff0000,5,[0, 1, 5, 2]) := mkSlice (w:=16) s26_B s34_B s34_L (by decide +kernel)
theorem s26_S14 : SliceN false s26_R s26_T (0xffff0000ffff,10,[2, 0, 5, 1, 3]) := mkSlice (w:=0) s26_B s44_B s44_L (by decide +kernel)
theorem s26_S15 : SliceN false s26_R s26_T (0x33330000,4,[0, 2, 3]) := mkSlice (w:=16) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S16 : SliceN false s26_R s26_T (0xaaaaaaaaaaaaaaaa,8,[2, 4, 5, 1, 3]) := mkSlice (w:=1) s26_B s40_B s40_L (by decide +kernel)
theorem s26_S17 : SliceN false s26_R s26_T (0x33333333,7,[0, 2, 3, 4]) := mkSlice (w:=0) s26_B s45_B s45_L (by decide +kernel)
theorem s26_S18 : SliceN false s26_R s26_T (0x333300000000,4,[0, 2, 3]) := mkSlice (w:=32) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S19 : SliceN false s26_R s26_T (0xa000a000a000a,4,[1, 4, 5]) := mkSlice (w:=1) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S20 : SliceN false s26_R s26_T (0xf000f000f000f,7,[0, 1, 4, 5]) := mkSlice (w:=0) s26_B s45_B s45_L (by decide +kernel)
theorem s26_S21 : SliceN false s26_R s26_T (0xf0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S22 : SliceN false s26_R s26_T (0xff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) s26_B s41_B s41_L (by decide +kernel)
theorem s26_S23 : SliceN false s26_R s26_T (0xcccc0000cccc,5,[2, 0, 5, 3]) := mkSlice (w:=2) s26_B s34_B s34_L (by decide +kernel)
theorem s26_S24 : SliceN false s26_R s26_T (0xf0f0,4,[0, 1, 3]) := mkSlice (w:=4) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S25 : SliceN false s26_R s26_T (0xf0f0f0f0f0f0f0f0,8,[0, 3, 1, 5, 4]) := mkSlice (w:=4) s26_B s49_B s49_L (by decide +kernel)
theorem s26_S26 : SliceN false s26_R s26_T (0xff00ff00ff00ff,10,[0, 1, 5, 2, 4]) := mkSlice (w:=0) s26_B s44_B s44_L (by decide +kernel)
theorem s26_S27 : SliceN false s26_R s26_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s26_B s45_B s45_L (by decide +kernel)
theorem s26_S28 : SliceN false s26_R s26_T (0x33003300330033,5,[0, 2, 4, 5]) := mkSlice (w:=0) s26_B s38_B s38_L (by decide +kernel)
theorem s26_S29 : SliceN false s26_R s26_T (0xff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s26_B s38_B s38_L (by decide +kernel)
theorem s26_S30 : SliceN false s26_R s26_T (0x22002200220022,4,[2, 4, 5]) := mkSlice (w:=1) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S31 : SliceN false s26_R s26_T (0xaa00aa,4,[1, 2, 4]) := mkSlice (w:=1) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S32 : SliceN false s26_R s26_T (0xc000c000c000c,4,[0, 4, 5]) := mkSlice (w:=2) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S33 : SliceN false s26_R s26_T (0xff00ff00ff00ff00,7,[2, 0, 4, 1, 5]) := mkSlice (w:=8) s26_B s50_B s50_L (by decide +kernel)
theorem s26_S34 : SliceN false s26_R s26_T (0x202020202020202,4,[3, 4, 5]) := mkSlice (w:=1) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S35 : SliceN false s26_R s26_T (0x222200002222,4,[2, 3, 5]) := mkSlice (w:=1) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S36 : SliceN false s26_R s26_T (0xffff0000ffff0000,7,[0, 1, 3, 2, 5]) := mkSlice (w:=16) s26_B s50_B s50_L (by decide +kernel)
theorem s26_S37 : SliceN false s26_R s26_T (0xff000000ff00,5,[2, 0, 5, 1]) := mkSlice (w:=8) s26_B s34_B s34_L (by decide +kernel)
theorem s26_S38 : SliceN false s26_R s26_T (0xf0f0f0f00000000,5,[0, 1, 4, 3]) := mkSlice (w:=32) s26_B s34_B s34_L (by decide +kernel)
theorem s26_S39 : SliceN false s26_R s26_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s26_B s50_B s50_L (by decide +kernel)
theorem s26_S40 : SliceN false s26_R s26_T (0xf0000000f0000,4,[0, 1, 5]) := mkSlice (w:=16) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S41 : SliceN false s26_R s26_T (0x3300330033003300,5,[0, 2, 4, 5]) := mkSlice (w:=8) s26_B s41_B s41_L (by decide +kernel)
theorem s26_S42 : SliceN false s26_R s26_T (0x5555555500000000,4,[1, 2, 3, 4]) := mkSlice (w:=32) s26_B s39_B s39_L (by decide +kernel)
theorem s26_S43 : SliceN false s26_R s26_T (0xf000f00000000,4,[0, 1, 4]) := mkSlice (w:=32) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S44 : SliceN false s26_R s26_T (0x30303030,4,[0, 3, 4]) := mkSlice (w:=4) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S45 : SliceN false s26_R s26_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S46 : SliceN false s26_R s26_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S47 : SliceN false s26_R s26_T (0x333300003333,7,[0, 2, 3, 5]) := mkSlice (w:=0) s26_B s45_B s45_L (by decide +kernel)
theorem s26_S48 : SliceN false s26_R s26_T (0x330000003300,4,[0, 2, 5]) := mkSlice (w:=8) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S49 : SliceN false s26_R s26_T (0x33003300,4,[0, 2, 4]) := mkSlice (w:=8) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S50 : SliceN false s26_R s26_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s26_B s36_B s36_L (by decide +kernel)
theorem s26_S51 : SliceN false s26_R s26_T (0x5555000055550000,4,[1, 3, 2, 5]) := mkSlice (w:=16) s26_B s39_B s39_L (by decide +kernel)
theorem s26_S52 : SliceN false s26_R s26_T (0xf000f000f000f00,4,[0, 4, 1, 5]) := mkSlice (w:=8) s26_B s39_B s39_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,10,[0,2,3,4,5])
  | 1 => (0x5555555555555555,8,[1,2,3,4,5])
  | 2 => (0x2222222222222222,7,[2,3,4,5])
  | 3 => (0xaa00aa00aa00aa,7,[1,2,4,5])
  | 4 => (0xa0a0a0a0a0a0a0a,5,[4,5,1,3])
  | 5 => (0xc0c0c0c0c0c0c0c,5,[4,0,5,3])
  | 6 => (0x3333000033330000,5,[0,2,3,5])
  | 7 => (0xf0f0f0f0f0f0f0f,9,[0,4,1,5,3])
  | 8 => (0xf0f00000f0f0,7,[0,1,3,5])
  | 9 => (0xffff0000,5,[0,3,1,2])
  | 10 => (0x505000005050,4,[1,3,5])
  | 11 => (0x55005500,4,[1,2,4])
  | 12 => (0xf0f00000f0f0000,5,[0,1,3,5])
  | 13 => (0xff000000ff0000,5,[0,1,5,2])
  | 14 => (0xffff0000ffff,10,[2,0,5,1,3])
  | 15 => (0x33330000,4,[0,2,3])
  | 16 => (0xaaaaaaaaaaaaaaaa,8,[2,4,5,1,3])
  | 17 => (0x33333333,7,[0,2,3,4])
  | 18 => (0x333300000000,4,[0,2,3])
  | 19 => (0xa000a000a000a,4,[1,4,5])
  | 20 => (0xf000f000f000f,7,[0,1,4,5])
  | 21 => (0xf0f0000,4,[0,1,3])
  | 22 => (0xff00ff00000000,5,[0,1,2,4])
  | 23 => (0xcccc0000cccc,5,[2,0,5,3])
  | 24 => (0xf0f0,4,[0,1,3])
  | 25 => (0xf0f0f0f0f0f0f0f0,8,[0,3,1,5,4])
  | 26 => (0xff00ff00ff00ff,10,[0,1,5,2,4])
  | 27 => (0xff000000ff,7,[0,1,2,5])
  | 28 => (0x33003300330033,5,[0,2,4,5])
  | 29 => (0xff00ff,5,[0,1,2,4])
  | 30 => (0x22002200220022,4,[2,4,5])
  | 31 => (0xaa00aa,4,[1,2,4])
  | 32 => (0xc000c000c000c,4,[0,4,5])
  | 33 => (0xff00ff00ff00ff00,7,[2,0,4,1,5])
  | 34 => (0x202020202020202,4,[3,4,5])
  | 35 => (0x222200002222,4,[2,3,5])
  | 36 => (0xffff0000ffff0000,7,[0,1,3,2,5])
  | 37 => (0xff000000ff00,5,[2,0,5,1])
  | 38 => (0xf0f0f0f00000000,5,[0,1,4,3])
  | 39 => (0xffffffff00000000,7,[0,1,2,3,4])
  | 40 => (0xf0000000f0000,4,[0,1,5])
  | 41 => (0x3300330033003300,5,[0,2,4,5])
  | 42 => (0x5555555500000000,4,[1,2,3,4])
  | 43 => (0xf000f00000000,4,[0,1,4])
  | 44 => (0x30303030,4,[0,3,4])
  | 45 => (0xcc000000cc,4,[0,2,5])
  | 46 => (0xf0000000f0,4,[0,1,5])
  | 47 => (0x333300003333,7,[0,2,3,5])
  | 48 => (0x330000003300,4,[0,2,5])
  | 49 => (0x33003300,4,[0,2,4])
  | 50 => (0xff00000000,4,[0,1,2])
  | 51 => (0x5555000055550000,4,[1,3,2,5])
  | 52 => (0xf000f000f000f00,4,[0,4,1,5])
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 53, SliceN false s26_R s26_T (s26_zAt i) := by
  intro i hi; interval_cases i
  · exact s26_S0
  · exact s26_S1
  · exact s26_S2
  · exact s26_S3
  · exact s26_S4
  · exact s26_S5
  · exact s26_S6
  · exact s26_S7
  · exact s26_S8
  · exact s26_S9
  · exact s26_S10
  · exact s26_S11
  · exact s26_S12
  · exact s26_S13
  · exact s26_S14
  · exact s26_S15
  · exact s26_S16
  · exact s26_S17
  · exact s26_S18
  · exact s26_S19
  · exact s26_S20
  · exact s26_S21
  · exact s26_S22
  · exact s26_S23
  · exact s26_S24
  · exact s26_S25
  · exact s26_S26
  · exact s26_S27
  · exact s26_S28
  · exact s26_S29
  · exact s26_S30
  · exact s26_S31
  · exact s26_S32
  · exact s26_S33
  · exact s26_S34
  · exact s26_S35
  · exact s26_S36
  · exact s26_S37
  · exact s26_S38
  · exact s26_S39
  · exact s26_S40
  · exact s26_S41
  · exact s26_S42
  · exact s26_S43
  · exact s26_S44
  · exact s26_S45
  · exact s26_S46
  · exact s26_S47
  · exact s26_S48
  · exact s26_S49
  · exact s26_S50
  · exact s26_S51
  · exact s26_S52
def s26_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (6,[])
  | 7 => (3,[(1,1,2)])
  | 8 => (7,[])
  | 9 => (8,[])
  | 10 => (9,[])
  | 11 => (10,[])
  | 12 => (11,[])
  | 13 => (12,[])
  | 14 => (13,[])
  | 15 => (14,[(1,1,3),(0,0,1)])
  | 16 => (15,[])
  | 17 => (16,[(1,0,1),(1,1,2)])
  | 18 => (3,[(1,1,2),(1,2,3)])
  | 19 => (17,[])
  | 20 => (18,[])
  | 21 => (16,[(1,0,1),(1,5,2)])
  | 22 => (7,[(1,0,2)])
  | 23 => (19,[])
  | 24 => (20,[])
  | 25 => (21,[])
  | 26 => (16,[(1,0,2)])
  | 27 => (0,[(1,1,4),(0,5,0)])
  | 28 => (3,[(1,1,3)])
  | 29 => (22,[])
  | 30 => (16,[(1,1,2),(1,0,2)])
  | 31 => (7,[(1,0,2),(1,1,3)])
  | 32 => (23,[])
  | 33 => (3,[(1,2,3)])
  | 34 => (1,[(1,3,4)])
  | 35 => (24,[])
  | 36 => (1,[(1,3,4),(0,5,0)])
  | 37 => (14,[(1,1,3)])
  | 38 => (7,[(0,0,3)])
  | 39 => (25,[(1,0,2)])
  | 40 => (14,[(0,1,2)])
  | 41 => (14,[(0,1,2),(1,1,3)])
  | 42 => (26,[])
  | 43 => (27,[(0,1,2)])
  | 44 => (28,[])
  | 45 => (14,[(1,1,3),(1,3,4)])
  | 46 => (25,[(1,0,2),(1,1,2)])
  | 47 => (29,[])
  | 48 => (2,[(1,0,2)])
  | 49 => (14,[(1,1,3),(1,3,4),(0,5,0),(1,4,2)])
  | 50 => (14,[(1,3,4),(1,1,3),(0,6,0)])
  | 51 => (30,[])
  | 52 => (14,[(1,1,3),(1,3,4),(1,2,4)])
  | 53 => (31,[])
  | 54 => (20,[(0,1,3)])
  | 55 => (2,[(1,0,2),(1,4,3)])
  | 56 => (3,[(1,1,2),(1,4,3)])
  | 57 => (8,[(1,0,1),(1,1,2)])
  | 58 => (32,[])
  | 59 => (27,[])
  | 60 => (14,[(1,1,3),(1,3,4),(0,6,1)])
  | 61 => (26,[(0,1,2)])
  | 62 => (26,[(0,1,2),(0,0,2),(1,6,1)])
  | 63 => (26,[(1,1,2)])
  | _ => (0,[])
def s26_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (26,[(0,0,2),(1,5,1)])
  | 1 => (14,[(1,1,3),(0,5,0)])
  | 2 => (7,[(1,0,2),(1,1,3),(0,5,6)])
  | 3 => (14,[(1,1,3),(1,5,4)])
  | 4 => (25,[(1,0,1),(1,5,2)])
  | 5 => (14,[(1,1,3),(1,5,4),(0,6,0)])
  | 6 => (33,[])
  | 7 => (34,[])
  | 8 => (8,[(1,0,1),(1,4,2)])
  | 9 => (14,[(1,1,3),(1,5,4),(0,6,2)])
  | 10 => (35,[])
  | 11 => (7,[(1,1,3)])
  | 12 => (36,[])
  | 13 => (14,[(1,1,3),(0,5,2)])
  | 14 => (37,[])
  | 15 => (7,[(1,0,2),(0,5,3)])
  | 16 => (14,[(1,1,2),(1,5,3)])
  | 17 => (38,[])
  | 18 => (39,[])
  | 19 => (0,[(1,1,2)])
  | 20 => (8,[(1,0,1)])
  | 21 => (40,[])
  | 22 => (0,[(1,1,3)])
  | 23 => (0,[(1,1,3),(0,5,0)])
  | 24 => (41,[])
  | 25 => (42,[])
  | 26 => (43,[])
  | 27 => (0,[(1,3,4),(1,1,3),(0,6,0)])
  | 28 => (7,[(1,0,2),(0,5,1)])
  | 29 => (44,[])
  | 30 => (0,[(1,1,3),(0,0,5),(1,6,4)])
  | 31 => (14,[(1,1,3),(0,5,0),(1,6,2)])
  | 32 => (0,[(1,2,4),(1,1,3),(0,6,0)])
  | 33 => (14,[(1,2,4),(1,1,3),(0,6,0)])
  | 34 => (0,[(1,1,3),(0,0,5),(1,2,4),(1,3,4)])
  | 35 => (7,[(1,1,3),(1,0,2),(0,6,1)])
  | 36 => (45,[])
  | 37 => (0,[(1,1,3),(1,2,4)])
  | 38 => (14,[(1,1,3),(1,4,2),(0,5,6)])
  | 39 => (14,[(1,1,3),(1,2,4)])
  | 40 => (0,[(1,1,3),(1,2,4),(1,3,4)])
  | 41 => (0,[(1,1,3),(1,3,4)])
  | 42 => (0,[(1,1,3),(1,5,4)])
  | 43 => (0,[(1,1,3),(1,5,4),(0,0,6)])
  | 44 => (14,[(1,1,3),(0,0,2)])
  | 45 => (27,[(0,2,3)])
  | 46 => (0,[(1,1,4)])
  | 47 => (46,[])
  | 48 => (47,[])
  | 49 => (0,[(1,2,3)])
  | 50 => (0,[(1,2,4)])
  | 51 => (0,[(1,2,4),(0,0,5)])
  | 52 => (25,[(1,1,3)])
  | 53 => (0,[(1,2,4),(1,3,4)])
  | 54 => (0,[(1,3,4)])
  | 55 => (2,[(1,2,3)])
  | 56 => (0,[(1,3,4),(0,0,5)])
  | 57 => (0,[(1,3,4),(0,1,5)])
  | 58 => (0,[(0,0,1)])
  | 59 => (1,[(1,0,3)])
  | 60 => (7,[(1,1,2)])
  | 61 => (1,[(1,0,4)])
  | 62 => (17,[(0,0,1)])
  | 63 => (7,[(1,2,3)])
  | _ => (0,[])
def s26_cAt_2 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (2,[(1,0,1)])
  | 1 => (14,[(0,0,1),(1,5,3)])
  | 2 => (2,[(1,0,3)])
  | 3 => (2,[(1,1,3)])
  | 4 => (0,[(0,0,1),(1,2,4)])
  | 5 => (0,[(0,0,1),(1,5,2)])
  | 6 => (48,[])
  | 7 => (49,[])
  | 8 => (14,[(0,0,1),(1,5,4)])
  | 9 => (47,[(0,0,1)])
  | 10 => (0,[(0,0,1),(1,5,3)])
  | 11 => (8,[(1,2,3)])
  | 12 => (26,[(1,2,3),(0,5,0)])
  | 13 => (0,[(0,0,1),(1,5,4)])
  | 14 => (50,[])
  | 15 => (14,[(0,0,1),(1,5,2)])
  | 16 => (7,[(1,0,3)])
  | 17 => (14,[(0,0,1),(1,3,4)])
  | 18 => (27,[(0,0,2)])
  | 19 => (14,[(0,0,1),(1,2,4)])
  | 20 => (14,[(0,0,1)])
  | 21 => (0,[(0,0,1),(1,3,4)])
  | 22 => (25,[(1,1,2)])
  | 23 => (20,[(0,0,1)])
  | 24 => (8,[(1,1,2)])
  | 25 => (2,[(1,1,2),(1,4,3)])
  | 26 => (8,[(1,1,2),(1,4,3)])
  | 27 => (3,[(1,0,2)])
  | 28 => (3,[(1,0,3)])
  | 29 => (2,[(1,1,2)])
  | 30 => (14,[(1,1,4)])
  | 31 => (25,[(1,0,1)])
  | 32 => (8,[(1,0,2)])
  | 33 => (2,[(1,2,3),(1,0,2)])
  | 34 => (14,[(0,1,2),(1,1,4)])
  | 35 => (26,[(1,1,3),(0,0,5)])
  | 36 => (26,[(1,1,3)])
  | 37 => (47,[(0,1,2)])
  | 38 => (0,[(0,1,2)])
  | 39 => (14,[(1,1,4),(1,3,4)])
  | 40 => (25,[(1,0,1),(1,1,2)])
  | 41 => (14,[(1,3,4),(1,1,4),(0,6,0)])
  | 42 => (8,[(1,0,2),(1,1,2)])
  | 43 => (47,[(0,1,3)])
  | 44 => (14,[(1,1,4),(1,2,3)])
  | 45 => (14,[(1,1,4),(0,5,0)])
  | 46 => (2,[(1,0,3),(1,2,3)])
  | 47 => (26,[(1,3,4)])
  | 48 => (7,[(0,0,1)])
  | 49 => (26,[(1,3,4),(0,5,0)])
  | 50 => (25,[(1,0,1),(1,5,3)])
  | 51 => (20,[(0,0,2)])
  | 52 => (14,[(0,0,2),(1,1,4),(0,6,0)])
  | 53 => (26,[(1,3,4),(0,0,5),(0,6,2)])
  | 54 => (26,[(1,3,4),(0,0,5),(0,6,2),(1,6,2)])
  | 55 => (14,[(1,1,4),(0,5,0),(0,6,2),(1,6,2)])
  | 56 => (26,[(1,3,4),(0,0,5),(1,6,2)])
  | 57 => (14,[(1,1,4),(0,5,0),(1,6,2)])
  | 58 => (26,[(1,3,4),(0,0,2)])
  | 59 => (26,[(1,3,4),(1,2,4)])
  | 60 => (26,[(1,3,4),(1,2,4),(0,6,0)])
  | 61 => (25,[(1,1,3),(1,0,1)])
  | 62 => (7,[(0,1,3)])
  | 63 => (14,[(1,1,4),(0,0,2)])
  | _ => (0,[])
def s26_cAt_3 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (26,[(1,2,3),(1,5,4)])
  | 1 => (26,[(1,3,4),(1,5,2),(0,0,6)])
  | 2 => (26,[(1,2,3)])
  | 3 => (14,[(1,1,4),(0,2,5)])
  | 4 => (26,[(0,0,2)])
  | 5 => (26,[(0,0,2),(1,5,4)])
  | 6 => (14,[(1,1,2),(1,5,4)])
  | 7 => (26,[(1,2,4)])
  | 8 => (26,[(1,2,4),(0,0,5)])
  | 9 => (14,[])
  | 10 => (3,[(1,0,1)])
  | 11 => (7,[(1,0,1)])
  | 12 => (14,[(1,3,4)])
  | 13 => (14,[(1,3,4),(1,2,4)])
  | 14 => (14,[(1,3,4),(0,1,5)])
  | 15 => (14,[(1,2,4)])
  | 16 => (14,[(1,2,4),(0,1,5)])
  | 17 => (14,[(0,1,2),(1,5,4)])
  | 18 => (14,[(0,1,2),(1,5,3)])
  | 19 => (25,[(1,0,3)])
  | 20 => (8,[(1,0,3)])
  | 21 => (20,[(0,0,3)])
  | 22 => (47,[(0,0,3)])
  | 23 => (14,[(0,1,2),(1,1,2)])
  | 24 => (26,[(0,0,2),(1,1,3)])
  | 25 => (27,[(0,0,3)])
  | 26 => (14,[(0,1,2),(1,3,4)])
  | 27 => (26,[(0,0,2),(1,3,4),(0,6,0)])
  | 28 => (14,[(0,1,2),(1,2,4)])
  | 29 => (14,[(1,1,2)])
  | 30 => (14,[(1,3,4),(1,1,2)])
  | 31 => (14,[(1,3,4),(1,1,2),(0,6,5)])
  | 32 => (3,[(1,0,2),(1,1,2)])
  | 33 => (7,[(1,0,3),(0,5,1)])
  | 34 => (14,[(1,1,2),(0,5,0)])
  | 35 => (14,[(0,0,2)])
  | 36 => (7,[(1,1,3),(0,5,0)])
  | 37 => (7,[(0,0,2)])
  | 38 => (26,[(1,1,3),(1,3,4)])
  | 39 => (26,[(1,1,3),(1,3,4),(1,2,4)])
  | 40 => (26,[(1,1,3),(1,3,4),(1,4,2),(0,5,7)])
  | 41 => (0,[(1,1,3),(1,3,4),(0,6,1)])
  | 42 => (26,[(1,1,3),(1,5,4)])
  | 43 => (0,[(1,1,3),(1,2,4),(0,5,6)])
  | 44 => (26,[(1,1,3),(0,2,5)])
  | 45 => (7,[(0,2,3)])
  | 46 => (26,[(1,1,2),(1,5,3)])
  | 47 => (0,[(1,2,4),(0,1,5)])
  | 48 => (26,[(1,1,3),(1,2,4)])
  | 49 => (26,[(1,1,3),(1,4,2),(0,5,6)])
  | 50 => (26,[(0,0,1)])
  | 51 => (26,[(0,0,1),(1,5,3)])
  | 52 => (0,[(0,0,2),(1,5,1)])
  | 53 => (8,[(1,1,2),(1,2,3)])
  | 54 => (0,[(0,0,2)])
  | 55 => (26,[(0,0,1),(1,5,4)])
  | 56 => (0,[(0,0,2),(1,5,3)])
  | 57 => (2,[(1,1,2),(1,0,2)])
  | 58 => (0,[(0,0,2),(1,5,4)])
  | 59 => (51,[])
  | 60 => (26,[(1,3,4),(0,0,1)])
  | 61 => (0,[(1,1,3),(0,0,2)])
  | 62 => (0,[(0,0,2),(1,2,4)])
  | 63 => (14,[(1,3,4),(0,1,5),(0,5,2)])
  | _ => (0,[])
def s26_cAt_4 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (26,[(0,0,1),(1,3,4),(1,2,4)])
  | 1 => (17,[(0,0,2)])
  | 2 => (0,[(0,0,2),(1,3,4)])
  | 3 => (26,[(0,0,1),(1,2,4)])
  | 4 => (14,[(1,3,4),(0,5,0)])
  | 5 => (14,[(1,3,4),(0,5,2)])
  | 6 => (0,[(0,1,2),(1,5,3)])
  | 7 => (0,[(1,1,4),(0,5,2)])
  | 8 => (0,[(0,1,2),(1,2,4)])
  | 9 => (0,[(1,1,3),(0,0,5),(0,2,5)])
  | 10 => (0,[(1,1,3),(1,2,4),(0,6,0)])
  | 11 => (0,[(1,1,3),(1,2,4),(0,0,6),(1,3,4)])
  | 12 => (0,[(1,1,3),(1,2,4),(1,3,4),(0,5,6)])
  | 13 => (20,[(0,2,3)])
  | 14 => (14,[(1,3,4),(1,2,4),(0,6,0)])
  | 15 => (0,[(1,1,3),(0,2,5)])
  | 16 => (26,[(1,3,4),(0,1,5)])
  | 17 => (20,[(0,1,2)])
  | 18 => (26,[(0,1,2),(1,3,4)])
  | 19 => (17,[(0,0,3)])
  | 20 => (52,[])
  | 21 => (26,[(1,2,4),(1,3,4),(0,6,2)])
  | 22 => (26,[(1,3,4),(0,5,2)])
  | 23 => (14,[(0,0,2),(1,3,4)])
  | 24 => (26,[(1,2,3),(0,1,5)])
  | 25 => (0,[(1,3,4),(1,2,4),(0,6,0)])
  | 26 => (26,[(1,2,4),(0,5,1)])
  | 27 => (14,[(1,2,4),(1,3,4),(0,6,2)])
  | 28 => (26,[(0,1,2),(1,5,4)])
  | 29 => (14,[(1,2,3),(1,5,4)])
  | 30 => (14,[(1,3,4),(1,5,2),(0,0,6)])
  | 31 => (8,[(1,1,3),(1,1,2)])
  | 32 => (0,[(1,3,4),(0,2,5)])
  | 33 => (26,[(1,1,4)])
  | 34 => (26,[(1,1,4),(0,5,0)])
  | 35 => (7,[(1,1,2),(0,5,0)])
  | 36 => (26,[(1,1,4),(1,3,4)])
  | 37 => (26,[(1,1,4),(1,2,3)])
  | 38 => (47,[(0,0,2)])
  | 39 => (26,[(1,1,4),(0,5,2)])
  | 40 => (26,[(1,1,2),(1,5,4)])
  | 41 => (8,[(1,1,3)])
  | 42 => (26,[(1,1,4),(1,5,2),(0,0,6)])
  | 43 => (14,[(1,2,3)])
  | 44 => (26,[(1,1,2),(0,5,0)])
  | 45 => (14,[(1,2,3),(0,5,1)])
  | 46 => (7,[(1,2,3),(0,5,0)])
  | 47 => (26,[(1,3,4),(1,1,2)])
  | 48 => (26,[(1,1,2),(1,3,4),(0,6,0)])
  | 49 => (26,[(1,3,4),(1,1,2),(0,6,5)])
  | 50 => (0,[(1,1,2),(0,5,0)])
  | 51 => (0,[(1,1,2),(1,5,3)])
  | 52 => (0,[(1,1,2),(1,5,4)])
  | 53 => (0,[(1,1,2),(1,3,4)])
  | 54 => (0,[(1,3,4),(1,1,2),(0,6,5)])
  | 55 => (26,[(1,3,4),(0,0,5),(1,6,1)])
  | 56 => (0,[(1,1,3),(0,0,5),(1,6,2)])
  | 57 => (25,[(1,0,3),(1,1,3)])
  | 58 => (0,[(1,1,3),(1,2,4),(0,0,6),(0,7,5)])
  | 59 => (14,[(1,2,4),(0,0,5)])
  | 60 => (14,[(1,4,2),(0,0,5),(1,3,6)])
  | 61 => (14,[(0,0,2),(1,5,4)])
  | 62 => (14,[(0,0,2),(1,5,3)])
  | 63 => (0,[(1,2,3),(1,1,4)])
  | _ => (0,[])
def s26_cAt_5 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (26,[(0,0,2),(1,2,3)])
  | 1 => (0,[(1,1,4),(1,3,4)])
  | 2 => (0,[(1,2,3),(0,5,0)])
  | 3 => (27,[(0,0,1)])
  | 4 => (0,[(1,2,3),(1,5,4)])
  | 5 => (0,[(1,2,3),(1,5,4),(0,0,6)])
  | 6 => (0,[(1,2,4),(0,0,5),(0,1,5)])
  | 7 => (26,[(0,0,2),(1,2,4)])
  | 8 => (14,[(1,4,2),(1,1,5),(0,0,6)])
  | 9 => (0,[(1,2,4),(1,1,5),(0,0,6)])
  | 10 => (8,[(1,1,3),(1,2,3)])
  | 11 => (26,[(1,4,2),(1,3,5),(0,0,6),(1,7,1)])
  | 12 => (0,[(1,3,4),(1,1,5),(0,0,6),(1,7,2)])
  | _ => (0,[])
def s26_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) :=
  match i / 64 with
  | 0 => s26_cAt_0 (i % 64)
  | 1 => s26_cAt_1 (i % 64)
  | 2 => s26_cAt_2 (i % 64)
  | 3 => s26_cAt_3 (i % 64)
  | 4 => s26_cAt_4 (i % 64)
  | 5 => s26_cAt_5 (i % 64)
  | _ => (0,[])
def s26_cutAt (i : Nat) : CutV := mkCutF false s26_zAt (s26_cAt i)
def s26_kwAt : Nat → KwD
  | 0 => (28,17,24,21,52,19)
  | 1 => (14,24,12,26,42,28)
  | 2 => (21,56,22,35,17,28)
  | 3 => (35,6,34,7,3,38)
  | 4 => (7,33,5,35,3,49)
  | 5 => (35,5,17,7,3,21)
  | 6 => (14,56,12,26,42,28)
  | 7 => (7,34,6,35,3,14)
  | 8 => (7,42,6,35,3,14)
  | 9 => (26,33,18,41,42,49)
  | 10 => (7,12,6,13,5,14)
  | 11 => (21,42,22,35,17,44)
  | 12 => (28,5,20,13,12,21)
  | 13 => (21,56,22,41,17,28)
  | 14 => (41,52,42,21,33,28)
  | 15 => (14,17,11,21,6,49)
  | 16 => (49,22,48,7,17,38)
  | 17 => (19,12,22,13,3,28)
  | 18 => (49,22,52,7,17,38)
  | 19 => (19,52,18,21,17,38)
  | 20 => (14,33,12,35,11,37)
  | 21 => (26,33,24,35,42,49)
  | 22 => (13,42,12,35,11,14)
  | 23 => (49,42,56,35,33,26)
  | 24 => (35,12,34,13,3,44)
  | 25 => (35,12,18,13,3,28)
  | 26 => (21,34,17,38,5,50)
  | 27 => (35,12,42,13,3,44)
  | 28 => (35,12,42,13,3,28)
  | 29 => (25,42,24,35,11,26)
  | 30 => (35,56,34,25,33,26)
  | 31 => (35,56,42,25,33,26)
  | 32 => (35,56,42,41,33,26)
  | 33 => (7,52,6,21,5,38)
  | 34 => (14,33,12,35,6,41)
  | 35 => (21,56,52,25,17,28)
  | 36 => (25,42,24,41,9,26)
  | 37 => (28,33,52,41,12,49)
  | 38 => (21,56,20,49,17,28)
  | 39 => (49,22,24,21,17,14)
  | 40 => (49,22,48,21,17,38)
  | 41 => (37,17,33,21,5,49)
  | 42 => (44,17,56,21,12,49)
  | 43 => (28,17,24,21,22,49)
  | 44 => (50,12,56,14,18,44)
  | 45 => (38,17,56,21,6,49)
  | 46 => (26,33,52,41,10,49)
  | 47 => (38,17,52,19,34,21)
  | 48 => (26,33,56,35,18,41)
  | 49 => (35,12,33,14,11,44)
  | 50 => (35,12,34,13,11,28)
  | 51 => (28,33,36,41,10,49)
  | 52 => (28,33,24,37,52,41)
  | _ => (0,0,0,0,0,0)
def s26_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s26_t : FTabs := ⟨333, s26_cutAt, [7,13,14,19,21,25,26,28,35,37,38,41,44,49,50], 53, s26_kwAt, 1, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP false s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 53 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s26_st5 (_ : Nat) : List Nat := []
theorem s26_I5 : LevelNF false s26_T 5 0 s26_st5 := by intro j hj; omega
noncomputable def s26_stB6_0 : List (Nat × Nat) := [(0xf40050030f3001,245),(0x140f6003002001,247),(0xf60030f3002001,245),(0x140f8003002001,244),(0xf9005003002001,250),(0xf40390050fb001,245),(0xfc07c003002001,245),(0x140fe0030fd001,244),(0xff0fe003002001,244)]
noncomputable def s26_st6 (i : Nat) : List Nat := getW swAt (s26_stB6_0.getD i (0,0))
noncomputable def s26_hB6_0 : List (List Nat) := [[48,128075],[45073],[0x3002400b011,128199],[45069],[0xf011036],[0x15065011,130820],[0xd00b00f011036],[13],[61451]]
noncomputable def s26_h6 (i : Nat) : List Nat := s26_hB6_0.getD i []
noncomputable def s26_chk6 (j : Nat) : Bool := stOKF false s26_T s26_t 5 0 s26_st5 (s26_st6 j) (s26_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C6 : sp s26_chk6 9 0 := span_ok (by decide +kernel)
theorem s26_I6 : LevelNF false s26_T 6 9 s26_st6 := levelStepF s26_B s26_W s26_I5 s26_C6
noncomputable def s26_stB7_0 : List (Nat × Nat) := [(0xa003100002001,962620),(0xa003101002001,962580),(0xa003100002001,1056788),(0xa0030f3002001,962819),(0x500a00300c001,0xf50eb104),(0x1400a09800c09f,235),(0x500309800c001,0xf50f4014),(0x140050030f3001,999659),(0x500a0030f3001,1003755),(0x3900500300c001,1003764),(0x500a00300c001,0xeb0fa039),(0x500a003105001,962580),(0x14005003106001,1003764),(0x1400500300c001,999674),(0xa003100002001,962823),(0x10800a003002001,1003755),(0x10900a003002001,962580),(0x10a00a003002001,235),(0xa0030f3002001,962827),(0xa00310c002001,1011732),(0x310c0f3002001,1003530),(0x10d00a003002001,1003577),(0x1400a003002001,1011982),(0xa0030f3002001,1003790),(0x1400a0030f3001,962831),(0xa0031100f3001,962580),(0xf60030f3002001,962580),(0xa003111002001,1011732),(0x30f3111002001,1003530),(0xa0030f3002001,1003764),(0xa1120f3002001,1003755),(0xa003106002001,1003577),(0x3900a0fb00c001,1003755),(0xa003113002001,0xeb039014),(0xa003114002001,962580),(0xa003114002001,962837),(0x1400500308a001,1003764),(0x11600a003002001,962620),(0x11700a003002001,962580),(0x3c005003002001,1003764),(0x11600a003002001,1056788),(0xfe00300200100f,999444),(0xf800a003002001,962580),(0x140d0003002001,0xf50f40eb),(0x140d0003002001,1003764),(0x5118003002001,0xf50f4014),(0x5119003002001,0xf40eb014),(0x5119003002001,999444),(0xa11a003002001,962580),(0x11b00a003002001,962819),(0x3900a11c002001,1003755),(0x511b003002001,0xf50eb039),(0x511b003002001,0xeb10e014),(0x5008003002001,0xeb0fa039),(0x511d003002001,962580),(0x11e00a003002001,962617),(0x11f00a003002001,962580),(0x11600a003002001,962848),(0x11600a003002001,1183764),(0x11600a122002001,962617),(0x12300a003002001,1196052),(0x1400a003002001,1196302),(0x11b00a003002001,1003790),(0x1411b003002001,962812)]
noncomputable def s26_stB7_1 : List (Nat × Nat) := [(0x12511b003002001,962580),(0x12600a003002001,1196052),(0x39008003002001,1003772),(0x11f00a003002001,962837),(0x12700a003002001,962837),(0x12800a003002001,962580),(0x12900a003002001,962580),(0x512a003002001,962580),(0x12b00a003002001,962580),(0x3900a12c002001,999659),(0x3900a12c002001,1003764),(0x12d00a12c002001,962617),(0x1400a02b002001,1237227),(0x1402b098002001,999659),(0xa1005003002001,1003764),(0x1400a003002001,1241338),(0x104005003002001,1003764),(0x13000a098002001,962580),(0x7c00a003131001,962580),(0x7c132003002001,962580),(0x5132003002001,0xf50eb039),(0x5003002001030,0xeb0f9014),(0x5003002001133,0xf50f4039),(0x39005003002001,999674),(0x5134003002001,1019924),(0xf9005003002001,1003755),(0x39005112002001,1003764),(0xf9005003002001,1003577),(0xf9005003002001,1003764),(0xf9005003002001,245),(0x1400a003002001,1265934),(0x7c00a003002001,1003790),(0x1407c003002001,962812),(0x13400a003002001,1269780),(0x500a003137001,0xf50eb039),(0xa112002001138,0xeb039005),(0x3900500a0fb001,1003755),(0x39005003002001,1003772),(0x13900a003002001,962837),(0x140050030fd001,1003764),(0xfe003002001133,999444),(0xff005003002001,1003764),(0xfe00313a002001,999444),(0x14005003137001,1003764),(0x3112002001138,0xf4014005),(0x140050fb003001,1003764),(0xa13c13b002001,962580),(0xa0fb003001138,0xeb014005),(0xfe00a00300213d,962580),(0xfe00a13e002001,962580),(0xa003002001030,0xeb0f903d),(0x13f00a003002001,962580),(0x1400a003131001,962880),(0x1400a003002001,1315136),(0x14200304a002001,962580),(0x39132003002001,1003764),(0x14132003002001,962809),(0x1400a003002001,1315065),(0x1400a003002001,1315087),(0xa003002001030,1003769),(0x143003131002001,962580),(0xa003144002001,962580),(0xa112002001138,999481),(0xa003002001138,1003769)]
noncomputable def s26_stB7_2 : List (Nat × Nat) := [(0x3900a0fb002001,1003764),(0xf900a003002001,1003845),(0x14600a112002001,962617),(0xa0fb002001138,962617),(0xfb003002001138,0xf401400a)]
noncomputable def s26_st7 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s26_stB7_0
  | 1 => s26_stB7_1
  | 2 => s26_stB7_2
  | _ => []).getD (i % 64) (0,0))
noncomputable def s26_hB7_0 : List (List Nat) := [[0xa00d005002],[0x100a001007002003,0xc00d004],[0x1500d005002],[0x100c006013002007,83931149],[0x2d02c00f006,128084],[53254],[0x2d00d02c,128079],[0x101803002c008004,204849,0x7d140001f449,0x138948001f452],[0x600c013,0x7d338001f4c9,0x138940001f450],[0xd03601300f,0x138920001f448,0x7d138001f449,128082],[0x2d00f006,0x7d154001f4ca],[0x1500f03802f00c],[0x403001500d,128076],[213005,128076],[0x11006005013007],[0x1013012006021005,13,0x7d648001f54e],[0x1038001045002016,0x39004003],[0xd006005],[0x5012006013007],[0xb004003039011],[0x5012006013011],[0x3001a01301100b],[0x5b00a007011],[0xf00a011007,0x7d648001f4c8],[0xc011006],[0x103000201100c006,45069],[0x102401a00d00b011,385072,0x7dc38001f4c8,0x138b50004e28e],[45073,0x138a30001f70c],[0x3002400b011,0x7d634001f4c9,320205],[0x24030063013,0x7dc30004e248,0x7d544001f58d],[0x1005011015064007,24,0x7d320001f545,128338],[0xb065030013,0x7d634001f7cb,128337],[0x102401100e021007,83984485,128325],[0xb00a006030007,128410],[0x100300100200700d,0xb008005],[0xb00a00500d007],[352269],[0x100d00f006005002,10],[0x100101600d002003,0xc00700400a006],[0xb00f00d],[0x100601f00500200d,36],[0xf02403400d,320259],[0x100100200d003006,0xc00700400a,320273],[36],[0x105e00f013024036,16429,129039],[67305508],[0x1a01500402403b],[0x102d05e013024036,16397,129031],[0x100100200d003006,28677],[0xb0120a200200c],[0x10a200e00c0480a1,0x8702409303b,129485],[663624,129689],[0x4804f015008,129690],[0xd00701802d],[0x150070a903800c],[0x1500600f00503b],[0x100103b00300200f,0x700400a005006,0x154c00002d3],[0x1200600f005],[0x10560060af00501e,57357],[0x10060560050a2012,77860],[0x301603801e],[0x52007015],[0x10560a100c00700f,53330,0x7d640001fa87],[0x100d04f08700c030,61451]]
noncomputable def s26_hB7_1 : List (List Nat) := [[0x108701100b00200c,368719],[753847,0x7d21c001f485,0x7d228001f7c8,0x7d23c001f48e,128146],[0x100b01a08704f00f,0xd030024],[0x100a03b00600f005,0x1500b00700d],[0x100a00700c006005,53259],[0x100200a00600300c,0x700d005001],[0x1001003002011006,0xb00d004005],[0x100700303601100c,45060],[0x1001034003002011,0x700600400a005],[0xa00700c015011],[0xa015024011],[0x102100700c048024,86026],[368653],[0xf601900d],[0xb01a00f00d],[0xc0fc01500200d],[0x103002d00b01100f,0x1900d0a6,128064],[0x4f00605600d],[0x5a00d002006,128916],[0x100c00800208704f,90,130004],[0xd0070b4087,130006],[0x1500804f,0x7fc68001f441],[0x3010c05e,128961],[0x101a01404f01100f,0x3000d00b02d,0x138d4c001f440],[0xb01a036011,320336],[0x36015011],[0x102400b05601100f,21,0x7fc14001f440,0x7d844004e386],[0x10d00f011,0x7fc10001f440,128912],[0xd011036030015],[0x105e056036011030,0xf02410d04f,0x7fc10001fdc2,128909],[0x700a00c034011],[0xf00a036011007,320464],[0x100b04f00d036011,15,320467],[0xd04f006011],[0x2411400c006,128084],[0x11500c006,0x7fc60001ff8d],[0x105600e011021007,0x6024018,0x7fe14001f9c1,320397],[0x101a01404f01100f,0xd10d03000b,0x138f3c001f440],[0x100a00700600500d,11],[0x11a01500d,0x139044001f7cc],[0xf03402401500d,320513],[0x100b01103601500f,0xd10d04f,320593],[0x101103402400d015,86,320589],[0x2401500d,128076],[0xd0f6022,0x7fc5c001ffcd],[0x6500f013056015,0x138e20001ffc5],[0x1509b00d006],[0xe115120006,0x7ff60001ff90],[0x100200c00600700d,21],[0x105600500600700d,21],[21],[0x100a00500201100c,0xb004006001003],[0xd002011006],[0xc01500200d011],[0x103b03700b02400d,26],[0xd00b08700f04f],[0x800c08700204f,130003],[0xc00b00d002015],[0xc00200d],[0x103002401a01100f,0xa08c052,0x7fc30001f581],[0x2401a01100b00d],[0x113b00100200c006,0x1500b00d004005,128660],[0x1800b02400f,0x7fc30002010b],[0x3601101a00f024,0x7fc30001f881]]
noncomputable def s26_hB7_2 : List (List Nat) := [[0x19015056065011,0x138e1c0020105],[0x101110d024036030,0xb00f01a],[0x111500c024007005,86022,128582],[0x11018006024007,0x7d518001f643,0x8044c001ff8c],[331,0x80450001ffcf]]
noncomputable def s26_h7 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s26_hB7_0
  | 1 => s26_hB7_1
  | 2 => s26_hB7_2
  | _ => []).getD (i % 64) []
noncomputable def s26_chk7 (j : Nat) : Bool := stOKF false s26_T s26_t 6 9 s26_st6 (s26_st7 j) (s26_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_0 : sp s26_chk7 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_1 : sp s26_chk7 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_2 : sp s26_chk7 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_3 : sp s26_chk7 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_4 : sp s26_chk7 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_5 : sp s26_chk7 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_6 : sp s26_chk7 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_7 : sp s26_chk7 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7_8 : sp s26_chk7 5 128 := span_ok (by decide +kernel)
private theorem s26_C7 : sp s26_chk7 133 0 := (range_split s26_C7_0 (range_split s26_C7_1 (range_split s26_C7_2 (range_split s26_C7_3 (range_split s26_C7_4 (range_split s26_C7_5 (range_split s26_C7_6 (range_split s26_C7_7 s26_C7_8))))))))
theorem s26_I7 : LevelNF false s26_T 7 133 s26_st7 := levelStepF s26_B s26_W s26_I6 s26_C7
noncomputable def s26_stB8_0 : List (Nat × Nat) := [(0xa00300c002001,0xf50eb03c),(0xa00300c002001,0x1470eb014),(0xa00310c002001,1056788),(0xa00300c002001,0xf5102014),(0x310000200100f,0xeb01400a),(0xa00300c002001,0xeb039103),(0x30f30020010ed,0xeb01400a),(0x500a00300c001,0xeb104014),(0x500a00300c001,0x12e0eb014),(0xae00a09800c001,962580),(0x500309800c001,0xf40eb014),(0xa00309800c001,0xf50eb014005),(0x500a00300c09f,962580),(0x500a0030f3001,0xeb039014),(0x500a0030f3001,962580),(0x1400500300c001,0xf40eb039),(0x13400a00300c001,0xeb039014005),(0x500a00300c001,0xf50eb039),(0x500a00300c001,0xeb03910e014),(0x500a00300c001,0x1480eb014),(0x14900500300c001,962580),(0x14a00a00300c001,962580),(0x500a00300c001,0xeb115014),(0x500a00300c001,962837),(0x1400500300c001,0xf40f10eb),(0x14005003106001,999659),(0x513400300c001,999444),(0x1400500300c001,0xf50f40eb),(0x1400500300c001,1003764),(0x500a00300c017,962580),(0x500a00300c001,0xeb01414b),(0x500a00300c001,0xeb0fa014),(0x13400a00300c001,1359892),(0xa00300c002001,0xf50eb107),(0xa00300c002001,0x14d0eb014),(0xa00310c002001,1368084),(0x31000d6002001,0xeb01400a),(0x10800a003002001,0xeb039014),(0x10800a003002001,962580),(0x14f00a003002001,233492),(0x15000a003002001,0xf50eb039),(0x15000a003002001,0x1480eb014),(0x15000a151003001,962580),(0x15000a003002001,0xeb115014),(0x15000a003002001,962837),(0x15200a003002001,962580),(0x15300a003002001,962580),(0x1400a003002001,962900),(0xa00300c002001,0xeb03910b),(0x310c0f3002001,0xeb01400a),(0x300c10c002001,0xf503900a),(0x10d00a003002001,0xeb039014),(0x10d00a003002001,1003540),(0xa00310c002001,1003577),(0x1400a003002001,0xeb039155),(0x1400a003002001,962901),(0xa003156002001,962580),(0xa003157002001,962580),(0xa00300c002001,0xf70eb014),(0x300c0f3002001,0xf50eb00a),(0x15800a003002001,0xeb039014),(0x1400a003002001,0xf70eb039),(0xa0030f3002001,0xf50eb039),(0xa0030f3002001,0xeb10e014)]
noncomputable def s26_stB8_1 : List (Nat × Nat) := [(0xa0030f3002001,0xeb014158),(0x30f3111002001,0xeb01400a),(0xa0030f3002001,0xf70eb014),(0xa0030f3002001,0xf40eb014),(0xa0030f3002001,1003755),(0xa003106002001,0xeb039014),(0xa00300c002001,0xf50f40eb039),(0xa00300c002001,0xf50f4039),(0xa00300c002001,0xeb0390f9014),(0xa11200c002001,0xf50eb039),(0xa00300c002001,0xf503910e),(0x1400a00300c001,0xeb10f039),(0xa00300c002001,0xeb0fc039014),(0x300c105002001,0xeb01400a),(0xa003105002001,962580),(0xa00300c002001,0xeb159014),(0x300c15a002001,0xeb01400a),(0xa00315a002001,962580),(0xa00300c002001,0xeb02f115),(0x300c00200115b,0xeb11500a),(0x300c15a002001,0xeb11500a),(0xa00315a002001,962837),(0xa00300c002001,0xeb159115),(0xa00300c002001,0xeb15c014),(0x15d00a003002001,0xf10eb014),(0xa00315e002001,0xeb01415d),(0xa00315e002001,0xf40eb014),(0xa003106002001,0xf10eb014),(0xa003156002001,0xeb02f014),(0xa00315f002001,0xeb02f014),(0xa00315f002001,0x1600eb014),(0xa00315f002001,962580),(0x1400a003002001,0xf40eb161),(0xa003106002001,0x1620eb014),(0xa003106002001,0xf50f4014),(0xa003106002001,0x1600eb014),(0x163003106002001,0xeb01400a),(0xa003106002001,0xeb161014),(0xa003106002001,0xf50eb014),(0xa003106002001,1003540),(0xa003157002001,0xf40eb014),(0xa003100002001,0xf40eb014),(0xa003100002001,0xf50f4014),(0xa00315f002001,0xf40eb014),(0x16400a003002001,0xf50eb014),(0xa003100002001,0x1600eb014),(0xa003100002001,0xeb014164),(0xa0fb00300c001,0xf50eb014),(0xa00300c002165,0xf50eb014),(0xa003105002001,0xf50eb014),(0xa00315f002001,0xf50eb014),(0x1400500308a001,999659),(0x1400a00308a001,962624),(0x1400a00308a001,1360107),(0x500a00308a001,0xf50eb014),(0x1400a00308a001,0xf40eb03d),(0x1400a00308a001,1466603),(0x16700308a002001,0xf40eb014),(0x16700a003002001,0xf50eb014),(0x1400a003002001,0xf40eb168),(0xa00308a002001,0xeb014142),(0x14200308a002001,962580),(0xa00308a002001,0xeb169014),(0xa00308a002001,0x1600eb014)]
noncomputable def s26_stB8_2 : List (Nat × Nat) := [(0xa00316a002001,962580),(0xa00308a002001,0xf50f4014),(0xa00316b002001,962580),(0x508b003002001,0xf50eb014),(0x1408b003002001,1003764),(0x800a003002001,0xf50eb03c),(0x800a003002001,0x1470eb014),(0x14005003002001,0xf40eb03c),(0x16c00a003002001,962580),(0x1400a003002001,0x14c0eb03c),(0x500a003002001,0xf50eb03c),(0x500a003002001,0x1470eb014),(0x3c00a003002001,0xf40eb03d),(0x3c00a003002001,1003764),(0x1400a003002001,962925),(0x1400a003002001,0xeb16e03c),(0x12300a003002001,1056788),(0x800a003002001,0xf5102014),(0x1400a003002001,1057135),(0x14005003002001,999682),(0x17000a003002001,962580),(0x500a003002001,0xf5102014),(0xa00300200100f,0xeb014116),(0x500300200100f,0xf50f4014),(0x17100a003002001,962580),(0xa00300200100f,0xeb0140fe),(0x1400a003002001,962930),(0x1400a003002001,962931),(0x500a003002001,0xeb174014),(0x500a003002001,0x1750eb014),(0x50d0003002001,0xf40eb014),(0xa0d0003002001,0xeb040014),(0xa0d0003002001,0x14c0eb014),(0xa0d0003002001,0xeb174014),(0xa0d0003002001,0x1750eb014),(0x140d0003002001,999659),(0xa0d0003002001,0xf50eb014),(0x5118003002001,0xf40eb014),(0x50c1003002001,0xf50f40eb014),(0x50c1003002001,0xf50f4014),(0xa176003002001,0xeb014005),(0xa176003002001,0xeb040014),(0xa176003002001,962580),(0xa0c1003002001,0x1770eb014),(0xa178003002001,0xeb014005),(0xa178003002001,0x14c0eb014),(0xa178003002001,962580),(0xa119003002001,0xeb014005),(0xa176003002001,0xeb03d014),(0xa118003002001,0xeb03d014),(0xa179003002001,0xeb03d014),(0xa179003002001,0x1660eb014),(0xa179003002001,962580),(0xa118003002001,0x17a0eb014),(0xa178003002001,0x17a0eb014),(0xa119003002001,0x17a0eb014),(0xa179003002001,0x17a0eb014),(0x1400a003002001,999803),(0xa176003002001,0xeb02f014),(0xa17c003002001,0xeb02f014),(0xa17c003002001,0x1600eb014),(0xa17c003002001,962580),(0xa118003002001,0x14c0eb014),(0xa178003002001,0xf40eb014)]
noncomputable def s26_stB8_3 : List (Nat × Nat) := [(0xa17d003002001,0xf40eb014),(0x1400a003002001,0xf40eb17e),(0xa118003002001,0xf50f4014),(0xa118003002001,0x1600eb014),(0x17d118003002001,0xeb01400a),(0xa17d003002001,962580),(0xa118003002001,0xeb17e014),(0xa118003002001,0xf50eb014),(0xa119003002001,0xf40eb014),(0xa119003002001,0xf50f4014),(0xa119003002001,999444),(0xa17c003002001,0xf40eb014),(0xa119003002001,0x1660eb014),(0xa179003002001,0xf50eb014),(0xa17f003002001,0xf50eb014),(0x18000a003002001,0xf50eb014),(0xa119003002001,0x1600eb014),(0x17f119003002001,0xeb01400a),(0xa17f003002001,962580),(0xa119003002001,0xeb014180),(0xa17c003002001,0xf50eb014),(0x800a003002001,0xeb039103),(0xa0030020010ed,0xeb01411b),(0x1400a11c002001,962617),(0x800a004002001,0xf50eb039),(0xa004003002001,0x1810eb014),(0xa11c003002001,0xeb182014),(0xa11c003002001,0x1810eb014),(0xa11c003002001,0xf50eb014),(0x18300a003002001,962580),(0x800a003002001,0xeb184014),(0x18500a003002001,962580),(0x5008003002001,0xeb104014),(0x5008003002001,0x12e0eb014),(0x511b003002001,0xeb039014),(0x511b003002001,962580),(0x134008003002001,0xeb039014005),(0x5008003002001,0xf50eb039),(0x5008003002001,0xeb03910e014),(0x5008003002001,0x1480eb014),(0x5008151003001,962580),(0x5008003002001,0xeb115014),(0x5008003002001,962837),(0x5008003002001,0xeb01414b),(0x5008003002001,0xeb0fa014),(0x11b00a003002001,0xeb03903d),(0x800a003002001,0x1660eb039),(0x18300a003002001,0xeb03d014),(0x800a003002001,0xeb11503d),(0x800a003002001,0xeb186014),(0x11e00a003002001,0xeb03d014),(0x11e00a003002001,0x1660eb014),(0x11e00a003002001,962580),(0x11b00a003002001,0x17a0eb014),(0x18700a003002001,0x17a0eb014),(0x18500a003002001,0x17a0eb014),(0x11600a003002001,0x17a0eb014),(0x11e00a003002001,0x17a0eb014),(0x800a003002001,0xf50eb120),(0x800a003002001,0x1880eb014),(0x12300a003002001,1183764),(0x800a003002001,0xf5121014),(0x800a122002001,0xf50eb039),(0xa003122002001,0xeb014116)]
noncomputable def s26_stB8_4 : List (Nat × Nat) := [(0x800a003002001,0x1240eb014),(0x11b00a003002001,0xeb014123),(0x18900a003002001,0xeb039014),(0x1400a003002001,0x1240eb039),(0x11b00a003002001,0xf50eb039),(0x11b00a003002001,0xeb10e014),(0x11b00a003002001,0xeb014189),(0x18900a003002001,962580),(0x12600a003002001,0xeb01411b),(0x11b00a003002001,0x1240eb014),(0x800a003002001,0xeb18a039),(0x1400a003002001,0xeb03918b),(0x1400a003002001,962955),(0x800a112002001,0xf50eb039),(0x11600a003002001,0xeb039008),(0x11600a003002001,962617),(0x800a003002001,0xf503910e),(0x800a003002001,0xf50eb115),(0x800a003002001,0xeb10f039014),(0x14008003002001,0xeb0fc039),(0x11d00a003002001,0xeb014008),(0x11d00a003002001,962580),(0x149008003002001,0xf50eb014),(0x18c00a003002001,0xeb014008),(0x18c00a003002001,962580),(0x1400a003002001,0x18d0eb115),(0x800a003002001,0xeb186115),(0x18c00a003002001,0xeb115008),(0x18c00a003002001,962837),(0x11500a003002001,1626347),(0x1400a003002001,962958),(0x800a003002001,0xeb18f014),(0x19000a003002001,0xf10eb014),(0x18700a003002001,0xeb014190),(0x19000a003002001,962580),(0x11600a003002001,0x1660eb014),(0x11e00a003002001,0xf50eb014),(0x191008003002001,0xf50eb014),(0x800a003002165,0xf50eb014),(0x11d00a003002001,0xf50eb014),(0x19200a003002001,0xf50eb014),(0x11600a003002001,0xeb014192),(0x19200a003002001,962580),(0xa193003002001,0xeb014194),(0xa193003002001,0x1950eb014),(0xa193003002001,0xf40eb014),(0x500a003002001,0xeb014196),(0x500a151003001,0xeb197014),(0x149005003002001,0xeb197014),(0x14a00a003002001,0xeb197014),(0x500a003002001,0xeb115197),(0xa003198002001,0xeb014127),(0x500a003002001,0xeb199014),(0x5127003002001,0xf40eb014),(0x14005003002001,0xf40eb19a),(0x500a003002001,0x19b0eb014),(0x12700a003002001,0x14c0eb014),(0x12700a003002001,0x19b0eb014),(0x500a003002001,0xeb19c014),(0x1400a003002001,0x14c0eb19c),(0x1400a003002001,962972),(0x1400a003002001,0x17a0eb199),(0x1400a003002001,0x17a0eb19d),(0x1400a003002001,0x17a0eb19a)]
noncomputable def s26_stB8_5 : List (Nat × Nat) := [(0x1400a003002001,0x17a0eb19c),(0x1400a003002001,0xf40eb199),(0x1400a003002001,0xeb19e199),(0x1400a003002001,962974),(0x1400a003002001,0xeb19f199),(0x1400a003002001,0x14c0eb19a),(0x1400a003002001,0xf40eb19c),(0x1400a003002001,0xf40eb1a0),(0x1400a003002001,0xf40eb1a1),(0x1400a003002001,0xeb1a119a),(0x1400a003002001,962977),(0x1400a0041a2001,962617),(0xae00a0031a2001,962580),(0x1400a0031a2001,962979),(0x500a0031a2001,0xeb039014),(0x1400a0031a2001,962624),(0x3d00a0031a2001,962617),(0x1a400a003002001,0xeb039014),(0x61a61a5002001,962580),(0x1a600a1a5002001,0xeb039014),(0x1a600a003002001,0xeb1a7014),(0x10300a1a5002001,962617),(0xa1a8003002001,962580),(0x1a600a003002001,0xeb039103),(0x1031a6003002001,962607),(0x1a600a004002001,0xeb039014),(0xa1a9003002001,962580),(0x1a600a003002001,0xeb1a3014),(0x1a6004003002001,0xeb02f014),(0xa004003002001,0xeb1aa014),(0x51a6003002001,0xeb039014),(0x1a600a003002001,0xeb03903d),(0xa1ab003002001,0xeb0141a6),(0x1a600a003002001,0xeb1ac014),(0x12a00a003002001,0xeb039014),(0x12a00a003002001,962580),(0x1a600a003002001,0xf50eb039),(0x1a600a003002001,0x1480eb014),(0x10300a003002001,0xee0eb039),(0x10300a004002001,962617),(0xa1ad003002001,962580),(0xa004003002001,0xeb02f103),(0x500a003002001,0xeb039103),(0x1ae00a003002001,962580),(0x10300a003002001,0xf40eb039),(0xa1af003002001,0xeb103014),(0xa0030020010ed,0xf50ee039),(0xa0030020010ed,1769492),(0xa1b1003002001,0xeb014005),(0xa0030020010ed,0xeb01407c),(0x1400a003110001,962617),(0x12500a003002001,0xeb039014),(0x14125003002001,962617),(0xa0030020ed030,1105940),(0xa0030020010ed,0xf50f4039),(0x3900a004002001,0xf50ee0eb),(0x1b200a003002001,962580),(0x1400a003002001,962995),(0xa004003002001,0xeb0141b4),(0xa1b5003002001,0xeb1b6014),(0xa1b5003002001,0xf50eb014),(0x1b700a003002001,0xeb039014),(0x1b700a003002001,0xf10eb014),(0x1400a003002001,963000)]
noncomputable def s26_stB8_6 : List (Nat × Nat) := [(0x500a003002001,0xeb1b9014),(0x1b700a003002001,0xeb0141ba),(0x1b700a003002001,0xeb1b9014),(0x1b700a003002001,0xf50eb014),(0x3d00a003002001,0xeb0391b0),(0x1400a003002001,0xeb1b303d),(0x1400a003002001,0xeb1b803d),(0x1400a003002001,0x17a0eb1b0),(0x1400a003002001,963003),(0x10e00a003002001,0xf50ee039),(0x1b000a003002001,0xf50eb039),(0x1400a003002001,0xeb1bc039),(0x1400a003002001,0xeb1bd039),(0x1400a003002001,0xeb1bc1b0),(0x1400a003002001,963004),(0x61004003002001,0xf40eb014),(0xa004003002001,0x1be0eb014),(0x6100a003002001,0xf50eb014),(0x1400a003002001,0xf40eb1bf),(0xa003002001027,0xf50f4014),(0x3900a004002001,0xf50f40eb),(0x3900a004002001,1003764),(0x3900a12c002001,1003755),(0x3900a12c002001,235),(0x1400a003002001,963008),(0xa004003050001,962580),(0xa004003002001,0x1c10eb014),(0xa1c2003002001,0xeb02f014),(0xa1c3003002001,0xeb02f014),(0xa1c3003002001,0x1600eb014),(0xa1c3003002001,962580),(0xa0040030fd001,0xf40eb014),(0xa0040030fd001,962580),(0xa1c4003002001,0xf40eb014),(0x1400a003002001,0xf40eb1c5),(0xa1c6003002001,0xf50f4014),(0xa1c6003002001,0x1600eb014),(0xa1c6003002001,0xeb1c5014),(0xa1c6003002001,0xf50eb014),(0xa12c003002001,0xf40eb014),(0xa12c003002001,0xf50f4014),(0xa1c3003002001,0xf40eb014),(0xa004003137001,962580),(0xa004003002001,0xeb014146),(0xa1c7003002001,0xf50eb014),(0x12d00a003002001,0xf50eb014),(0xa12c003002001,0x1600eb014),(0xa12c003002001,0xeb01412d),(0xa1c3003002001,0xf50eb014),(0xa02b098002001,962580),(0x502b003002001,0xf40eb014),(0xa02b003002001,0x14c0eb014),(0x500a003002001,0xeb0390a1),(0x14005003002001,0xf40eb0a1),(0x1400a003002001,0x14c0eb0a1),(0x500a003002001,0xf50eb0a1),(0x500a003002001,0x1c80eb014),(0x500a003002001,0xf112f014),(0x13400a003002001,1241108),(0x500a003002001,0xf512f014),(0xa00300200101d,0xeb104014),(0xa00300200101d,0x12e0eb014),(0x309800200101d,0xf40eb014),(0x500300200101d,0xf50f4014)]
noncomputable def s26_stB8_7 : List (Nat × Nat) := [(0xa00300200101d,0xeb0fa014),(0x1400a003002001,0x12f0eb039),(0xa00300200101d,0xf50eb039),(0xa1c9003002001,962580),(0xa00300200101d,0xeb115014),(0xa00300200101d,962837),(0x15000a003002001,0xeb104014),(0x15000a003002001,0x12e0eb014),(0xa003098002001,82255),(0x13400a1ca002001,962580),(0x500a1ca002001,0xf50eb014),(0x500a003002001,0xeb014108),(0x500a003002001,0x3901414f),(0x500a003002001,0xeb014152),(0x15000a003002001,0xeb01414b),(0x15000a003002001,0xeb0fa014),(0x500a003002001,0xeb014153),(0x14005003002001,0xf40eb104),(0x1400a003002001,0x14c0eb104),(0x500a003002001,0xf50eb104),(0x500a003002001,0x1cb0eb014),(0x13400a003002001,1237012),(0xa09800200109f,962580),(0xae00a098002001,0xf50eb014),(0x134003098002001,999444),(0x5003098002001,0xf50f4014),(0x3098002001017,0xeb01400a),(0x14b00a098002001,962580),(0x30980020011cc,0xeb01400a),(0x500a003002001,0xeb1cd014),(0x500a003002001,0xeb014130),(0x500a003131001,0xeb039014),(0x5132003002001,0xeb039014),(0x1ce00a003002001,0xeb039014),(0x5003002001030,0xf40eb039014),(0xa003002001030,0xeb01407c),(0xa003002001030,0xf50eb039005),(0x500a003131001,962580),(0x5003002001133,0xf40eb039014),(0x507c003002001,0xf40eb014),(0x5134003002001,0xf4039014),(0x39005003002001,0xf50f40eb),(0x39005003002001,1003764),(0x14005003002001,0xeb0390f9),(0x14005003002001,0xf40eb0f9),(0x14005003002001,962809),(0x500a003002001,0x1350eb014),(0x7c00a003002001,0x14c0eb014),(0x1400a003002001,0x1350eb039),(0x7c00a003002001,0xf50eb039),(0x7c00a003002001,0xeb10e014),(0x7c00a003002001,0x1350eb014),(0x500a003002001,0xeb0fa039),(0x13400a003002001,0x14c039014),(0x500a003002001,0xeb136014),(0x1400a003002001,0xeb039136),(0x1400a003002001,0x14c0eb136),(0x1400a003002001,962870),(0xa003002001138,0xf50eb039005),(0x500a112002001,0xf50eb039),(0x500a003002001,0xf503910e),(0x14005003002001,0xeb0fc039),(0x1400a003002001,0xeb1cf039),(0x500a003002165,962580)]
noncomputable def s26_stB8_8 : List (Nat × Nat) := [(0x1d000a003002001,962580),(0x1d100a003002001,962580),(0x500a003002001,0xeb1d2115),(0x1d100a003002001,0xeb115005),(0x1d100a003002001,962837),(0x500a0031d3001,0xf10eb014),(0x51d4003002001,0xf10eb014),(0x1d500a003002001,0xf10eb014),(0x500a0031d3001,962580),(0x500a003002001,0xeb1d6014),(0x51d7003002001,0xf40eb014),(0x141d7003002001,999659),(0x500a003002001,0xeb1d8014),(0x1400a003002001,963032),(0x1d700a003002001,0x14c0eb014),(0x500a003002001,0xeb1d9014),(0x140050030fd001,999659),(0x51da003002001,0xf40eb014),(0x14005003002001,0xf40eb1db),(0x5003002001133,0xf50f4014),(0x14005003002001,0xf40eb0ff),(0x500313a002001,0xf50f4014),(0x14005003002001,999674),(0x50fe003002001,0xf40eb014),(0x140fe003002001,999659),(0x5003002001138,0xf50f4014),(0x5003112002001,0xf50f4014),(0x50fe003002001,0xf50f4014),(0x50fe003002001,999444),(0x140fe003002001,1003764),(0x140fe003002001,244),(0x31dc002001017,0xeb01400a),(0xa0030020011cc,82228),(0x500a003002001,0xeb1dd014),(0xfe00a003002001,0x14c0eb014),(0xa13c003002001,0x14c0eb014),(0x1400a003002001,0x14c0eb1dd),(0x313b0020011cc,0xeb01400a),(0x1400a003002001,0x14c0eb1de),(0x500a003137001,0xf50eb014),(0x5146003002001,0xf50eb014),(0x1df00a003002001,0xf50eb014),(0x3112002001138,0xeb01400500a),(0x500a003137001,962580),(0x1e000a003002001,0xf50eb014),(0x500a0fb003001,0xf50eb014),(0x1e100a003002001,0xf50eb014),(0x500a003002165,0xf50eb014),(0x1d000a003002001,0xf50eb014),(0xfe00a003002001,0x1770eb014),(0x500a00300213d,0xf50eb014),(0x500a13e002001,0xf50eb014),(0x1e200a003002001,0xf10eb014),(0xa1e3003002001,962580),(0xa003002001074,962837),(0x1400a003002001,0xeb1e403d),(0x1400a00304a001,962621),(0x13200a003002001,0xeb03903d),(0x3d00a003002001,0x1410eb039),(0xa003002001030,0xf40eb03903d),(0xa003002001133,0xeb03903d),(0x3d00a003002001,0xeb0390f9),(0x3d00a003002001,0xeb0fc039),(0x1400a003002001,0xeb1c003d)]
noncomputable def s26_stB8_9 : List (Nat × Nat) := [(0x1400a0031d3001,962621),(0x1400a0030fd001,0xf40eb03d),(0x1400a003002001,0xf40eb1e5),(0x1400a0030fd001,962621),(0x3d00a003002001,0xf40eb0ff),(0x1400a003002001,0xf40eb1e6),(0x1e700a003002001,0x1660eb014),(0x31e90020011e8,0xeb01400a),(0x1ea00a003002001,0xeb039014),(0x1400a003002001,0x17a0eb155),(0x1400a00304a001,1548523),(0x1400a003131001,0x17a0eb039),(0x1400a003002001,0x17a141039),(0x1400a003002001,0x1eb0eb039),(0xa003002001030,0xeb140014),(0x1400a003131001,1548523),(0x1400a003002001,0x17a0eb0f9),(0x1400a003002001,0x17a0eb136),(0x1400a003002001,0xeb1ec039),(0x1400a003050001,1548523),(0x304a1ed002001,0xeb01400a),(0xa00304a002001,0xf50eb014),(0x1ee00a003002001,0xf50eb014),(0xa003131002001,0xf50eb039),(0xa003131002001,0xeb10e014),(0x13200a122002001,0xeb039014),(0x14132003002001,0xf40eb039),(0x1400a003002001,0x1ef0eb039),(0x13200a003002001,0xf50eb039),(0x1400a003002001,0xf4141039),(0x1400a003002001,1315086),(0xa003002001030,0xf50f4039),(0xa003002001030,0xeb0f9014),(0xa003002001030,0xeb10f014),(0x31311f0002001,0xeb01400a),(0xa003131002001,0xf40eb014),(0x1db00a003002001,0xf40eb039),(0xa003002001133,0xf50f4039),(0xa0030fd002001,0xeb039014),(0xa003002001133,0xf50eb039),(0x1400a003002001,0xf40eb18b),(0x1400a003002001,0x14c0eb0f9),(0x1400a003002001,0xf40eb136),(0x10e00a003002001,0xf50f4039),(0xf900a003002001,0xf50eb039),(0xf900a003002001,1003755),(0xa003002001138,0xf50f4039),(0x3900a112002001,1003764),(0xf900a003002001,0xf50f4039),(0xf900a003002001,1003577),(0xf900a003002001,1003764),(0xf900a003002001,245),(0x11500a003002001,1003764),(0x1400a003002001,0xeb145039),(0x1400a003002001,0xf40eb145),(0x1400a003002001,0xeb1450f9),(0x1400a003002001,962885),(0xa003137002001,0xf50eb039),(0x14600a003002001,0xf50eb039),(0xa112002001138,962617),(0xa003002001138,962837),(0x3900a0fb002001,1003755),(0x3900a003002001,0xf50eb1f1),(0x3900a003002001,0xf50eb0fc)]
noncomputable def s26_stB8_10 : List (Nat × Nat) := [(0x10e00a003002001,0xf51f1039),(0x10e00a003002001,0xf50fc039),(0x3900a003002001,1003772),(0x11500a003002001,0xeb1f1039),(0x11500a003002001,0xeb0fc039),(0xa1f2003002138,962580),(0xa0031f3002001,0xeb115014),(0x1f400a003002001,0xeb115014),(0xa003002001018,962837),(0xa003002001133,0xeb115014),(0x31f300200115b,0xeb11500a),(0xa0031f3002001,962837),(0x1f400a003002001,962837),(0xa0030020011f5,962837),(0xa0030020011f6,962837),(0xa003002001133,962837),(0xa1f7003002001,962580),(0xa0031d3002001,0xf40eb014),(0xa0031d3002001,0xf50eb014),(0x1d400a003002001,0xf50eb014),(0x1400a003002001,0xf40eb1d6),(0xa003050002001,0xf10eb014),(0xa0030fd002001,0xf10eb014),(0xa003137002001,0xf10eb014),(0x14600a003002001,0xf10eb014),(0x30501f8002001,0xeb01400a),(0xa0031f9002001,0x1600eb014),(0x31fb0020011fa,0xeb01400a),(0xa1fc003002001,0x1600eb014),(0xa0030fd002001,0x1620eb014),(0xa0030fd002001,0xf50f4014),(0xa0030fd002001,0x1600eb014),(0xa1da003002001,0x14c0eb014),(0x1400a003002001,0x14c0eb1db),(0x1fd003002001133,0xeb01400a),(0xa003002001133,0xeb0ff014),(0xa0030fd002001,0xf50eb014),(0x1400a003002001,0x18d0eb0ff),(0x1400a003002001,0xf40eb1dd),(0x313a0020011cc,0xeb01400a),(0x1400a003002001,0x14c0eb0ff),(0xa1fd003002001,0xf50f4014),(0xa1fd003002001,0x1600eb014),(0xff00a003002001,1003764),(0x313a0020011fa,0xeb01400a),(0xa0031fe002001,0xf40eb014),(0x1400a003002001,0xf40eb1ff),(0xa003137002001,0xf40eb014),(0xa003137002001,0xf50f4014),(0x3112002001138,0xf401400a),(0xa0fb003002001,0xf50f4014),(0xa0031f9002001,0xf40eb014),(0x313710c002001,0xf501400a),(0xa003137002001,0x1480eb014),(0xa003137002001,0x1600eb014),(0x14600a003002001,0x1660eb014),(0xa003112002001,0xeb014146),(0x14600a003002001,0x1480eb014),(0xfb003002001138,0xeb01400a),(0x1e700a003002001,0xf50eb014),(0x31120020011e8,0xeb01400a),(0xa0fb003002001,0x1600eb014),(0x31120020011fa,0xeb01400a),(0xa003200002001,0xf50eb014)]
noncomputable def s26_stB8_11 : List (Nat × Nat) := [(0x20100a003002001,0xf50eb014),(0xa003200002165,0xf50eb014),(0x20100a003002165,0xf50eb014),(0xa0031f9002001,0xf50eb014)]
noncomputable def s26_st8 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s26_stB8_0
  | 1 => s26_stB8_1
  | 2 => s26_stB8_2
  | 3 => s26_stB8_3
  | 4 => s26_stB8_4
  | 5 => s26_stB8_5
  | 6 => s26_stB8_6
  | 7 => s26_stB8_7
  | 8 => s26_stB8_8
  | 9 => s26_stB8_9
  | 10 => s26_stB8_10
  | 11 => s26_stB8_11
  | _ => []).getD (i % 64) (0,0))
noncomputable def s26_hB8_0 : List (List Nat) := [[0x100e00600d002007,0x1201101000f00a,0x554004e251,1239],[0x100100201500d007,0x1601100f00c00e,0x354004e291,280],[0x101500200600500d,0xb01a00e],[0x101f00200c00d015,0x2001a01e00e006,0x554004e2d1,1051],[0x1024007025002003,0x1302100d00a015,0x2210004e282,0x1118004e245,0x548004e2c6,275],[0x1005011002012007,0xb00f00c006013,0xd6c004e310,1307],[0x100300500200c008,0x4006007028011,0xb54004e305],[0x100f00300d018006,16428,0x138d68001f455,128155],[0x2100401900600d,128154],[0x1900d006,320387],[0x1501901800d,0x138f64001f44f],[0x2d00d02c006,0x7d250004e352,320476],[33607686,320396],[0x600f008,0x7d35c001f455,0x7d36c001f4da],[0x102f02c021006008,51,0x7d328001f4c8,0x7d34c004e411,320596],[0x103401801900d008,0x36015035031,0x139028001f44a,0x7d150001f44c,0x13925c001f457,128090],[0x102f03103700d02d,6,0x7d164001f4cd,320731],[0xd00f00c006013,0x139128001f4ca,0x7d150001f551,0x7d664004e494],[0x2f03600c008006,0x7d15c001f4cd,128416],[0x100f00d03800c02f,0x3402d004015039,320780],[53254],[33607686],[0x400f00c00600d],[0x1900d006],[0x401d01500d],[0x1503000400d,0x139548001f44c],[0x3b03400d,0x139640001f44d],[0x101802201301500d,4,128078],[0x103501302201500d,0x403403603c,0x138f2c004e549,0x7d838004e48c,128145],[0x3d00c00200d006],[0x102100400c00d006,47],[0x102f00f00602100d,4,0x139654004e4cf],[0x3f00d006],[0x1006005013012007,0x1104200f00e,320977],[0x1039002015016007,0x2801100f00e001,0x46000000d5],[0x100601801a005015,0xb01d003],[0x100500700c003022,0x6021012015013,0x2834000090d,0x4340001f68d,0x1144004e5d0,0xe500000113],[0x1021006005007008,0x1500b031,0x7db6c001f6da],[0x1031006021005008,0x4601500b045,0x139850001f6d3],[0x101100600500b008,3],[0x100e006021005012,0xd02400b013,0x7db58001f551,0x7d664004e616],[0x103800300d045016,0xb00a03900400e,321112],[0x100b00900d006005,20],[0x100900300600d005,0xb02400a004],[0x102400900d006005,81931,321170],[0x101800601a00500d,3],[0x102101301202400d,24610],[0x101100600b00500c,0xd01a018015],[0x1006013005012007,0x1100b00f00e,321232],[0x1011003006005008,0xb00402800700c,0x139c44001f711,0x139d6c004e6d4],[0x1006005012013011,26,321364],[0x100a00701100b008,0x401800501a006,0x139e680000c17],[0x102200b01101300d,0x3002401401a,321421],[0x100501301a01100b,82000,321420],[0x6005007011008],[0x1015006011005008,335905],[0x102800d00c007008,86033,128782],[0x102801801500d00c,85],[0x1039002003016015,0x2801101e052001,0xc54004e710,0xd600000118,474],[0x1036010006013012,83955778,0x139d50001f590,0x7d560001f695],[0x103b045005007008,0xb04f018059006,0x7db680000558,859],[0x105a008007015011,0x1e00a005,321497],[0x100605c05d011007,0x1300500f00a00e,0x7db38001f4c9,0x13a064001f797],[0x100500a00700c011,0xf00e00600800d,0x13a12c001f4c9,0x7dd4400002d1,0x284c004e7d1,0x5d64001f717,321562]]
noncomputable def s26_hB8_1 : List (List Nat) := [[0x100600705900d008,0x1101800503b,0x7dc60001f711,0x7dc6c001f71a],[0x100b00800500c011,0x5d02800600700d,0x7d328004e887,0x13a33c001f70f,0x24480000692,0x7dc540000c13,0x5e5c004e915,321883],[0x100701100c01505f,0x1e05202805a008,0x7d324001f706,0x7dc40001f70e,0x604c004e910,0x7dc5c0000155,0x7da64001f718],[0x100c00700400d008,0xb00603b061011,0x7dc38004e409,0x1540001f710,0x3044001f711,0x5540000613,0x7dc640001899,321945],[0x105501305c011007,0x24042006012064,0x139120001f685,0x13a534001f70c,0x7dc38001f68d,0x5d44004e9d1,0x13a648001f712],[0x100a01503b007008,0x18030005065006,0x7df3c001f7cd,0x7dc40001f790,0x67680000117,0x13a868001f7da,859],[0xd03601801300b,0x7dc44001f44a,128979],[0x100f01a069065013,0x1001403600b024,0x7de3c004e489,0x7df40004e98f,0x7d554004ea10,128409],[24581,0x7de48001f44a,0x7d680001f793],[0x100f00e005020007,0x18024011,0x13a920001f546,0x7d538001f549,0x13a73c001f54f,0x7d55c001f551],[0x100f00a00e011007,54,0x7d638001f589,0x13a040001f590,128406],[0x100b00c00d011006,54,321610],[0x700504f006036,0x7dc48001f44a,0x7d680004ea93],[0x100703900302800c,0xd004001002015,1109],[0x101501102800700c,0xd03906c016,0x7da30004e508],[0x100300201800d007,0x500b00e006001,322256],[0x100d006001002005,0x24010003004018,0x366c0000455],[0x1018006007024005,0x900d001011],[0x100a00e00500d007,67559448],[0x102400600700d005,11],[0x100d036018006005,147473],[0x1018006007024005,53265],[0x500e01800d007,322320],[0x1039002003016007,0x5500f00c00e001,0xb440000a10,0x45c0000451],[0x100600501a00a00d,0x1400b00903b],[0x100500c01800d01a,24597],[0x100500c00400d015,0x1101801a],[0x100501800400d015,0x601100c00b00a],[0x100b00d004008007,24],[0x100a00e00400d007,413730],[0xb02400e00d007,128661],[0x106501501300700d,0xa005011,128651],[0x102201100d00400b,0x1500e018007],[0x1800c00a01500d],[0x102201303000d015,0x400f02401a011,0x7df4c004e549],[0x102400e00701500d,98315],[0x100d01500c01801d,0xa03b030004,0x7df50001f7d0,0x7df6c001f717],[0x100f00d015004022,0xe03b06500700b,0x7df4c001f7cd,0x7dc500000614],[0x102200700400d015,0xb00f00a00e00c,0x3050001f7d3,0x135c0000615],[0x1030065013015022,103,0x13a840001f7cb,128593],[0x101d00401500c00d,24],[0x101300d024004015,0xb018007011022],[0x100d022024013015,106511],[0x101800701500400d,0x3602200b024],[0x106500a00702400d,0x2200b00e],[0x100f00e022024007,0x1100b00d],[0x100701302400d022,33],[0x101100c065020021,0xd00500702401a,0x13a93c001f686,1560],[0x100e00201500d007,0x5502401100f00a,0x3960001f691],[0x100a00e00c015007,0x4302201100d00f,0x7da44001f489,3672],[0x100a00e01500d007,0x1302201100f,128597],[0x6501900d,322386],[0x900200d006],[0x900200d006],[0x105602100c00e00d,192518,322388],[0x100303b00c00d01a,0xe006018015],[0x3b00201a00e006],[0x104804f03b01900d,101],[0x105600e02100a00d,0xb00704f045006,2328],[0x100d00600c00400b,0x30007011031],[0x100600303701a00d,0x2401400200c00b,339],[0x101404803b01a00d,0x6500b07f],[0x100600302100d00e,0xf00200702401a,0x55000002d1,0x185c0000314],[0x100600200300e00d,0xc00504800b]]
noncomputable def s26_hB8_2 : List (List Nat) := [[0x103700103600d030,0x7014048002],[0x100b06505201a00d,0x1504f00f014013,0x3040004eb49,0x196c0000911,2139],[0x102501a02100e024,0xd002001048],[0x103400c05600600d,0x1500700e],[0x102205204f01a00d,147476],[0x100a00700200f00d,0xb00500e00c012,322456],[0x100300700f00c00d,0xb00400e002016,322520],[0x101900f00801100d,0x1500b007004,322583],[0x100100d00700600c,86018],[0x100a00200500d006,12],[0x100e00c00600700d,45066,322580],[0x100600100c00700d,0xb00401500300e,2904],[0x103100c00600d00b,0xa018007011],[0x101101300b00d00f,0x3001a052,322567],[0x100600f00d00b00c,0x4030002011],[0x100a00500700b00c,0x800600d002],[0xe00601a00500d],[0x101f01e00200c00d,0x505600e015,322648],[0x600d00500c],[86029],[0x100a01500400600d,0x200700101a],[0x100e01500600c00d,86],[0x100a02400300200d,0x500602200f078,0x13ae14004ebc4,0x458004ec46],[0x104f06501500f00d,67256406,0x13b010004eb41,322712],[0x700a01a00600d],[0x100400200700300d,0x502402100600a,0x13b260004ecc4],[0x100a01a00e00600d,7],[0x100a00601a00e00d,7],[0x100602d003034007,0xb03a00e001011,859],[0x102d01500300600d,1],[0x101500302d00400d,17,129049],[0xb00701500600d],[0x3a01101500d006],[0x100d00e03400302d,0x2f00603a00f007,0x7de5400002d5,0x7e168001f898,129115],[0x101e01500303400d,0x8402f05e02d006,0x3a68001f793,129114],[0x103605e02d00400d,0x30098084,0x13b448001f88f,322898],[0x100d02200e00a007,0xf00c013006003,0x2f44000178f,0xb50001f853,0x2d540000554,0x7e1540000915,0x13b55c004ed17,280],[0x103b01100d030004,21,322969],[0x2401a00401500d,0x13b764004ed15],[0x1011013024036022,0x3400d00f01505e,0x13b548001f812,0x7e054004ed94,0x46c004ee15],[0x100103400300d006,7],[0xb00e00d006],[0x103a00e03400600d,86042,129169],[0x100e00500200d006,630795,323157],[0x100100303400d006,28693],[0x9b01101500d006],[0x105e05203400600d,28827,129168],[0x100e02200600300d,0x101200c01300a,0x5e40001f8c8,0x244c0000112,0x7da4c0000b53,0x155400001d4,0x13b860004edd8,0x5268000069a],[0x100101500300d006,0x3400b04b007],[0x100a00400600d003,0x2401805e00100c,0x74c00002d2,0x15500000c14,0xf54001f694,5275],[0x100100303b04b006,0x1a01500700f],[0x100e00f07803b006,86027],[0x100e04b01a024006,0xd05e07805203b,129231],[0x102400600400300d,0x30007018001015,5274],[0x105e01500300d006,0x34007001],[0x100d00a006003024,0x101200c04b052,0x1e480000391,0x155000001d3,1240],[0x101e00100305e006,0x2403b01500700d],[0x101100b01300d00f,0x403001a014],[0x102100600700400d,0xb07000a034],[0x107002100400700d,0x2200e00a],[0x109a06500e00700d,11],[0x102202401300e00d,0x1a05200609a,128647],[0x101501800601100d,36],[0x103403000403600d,0x5200b015006]]
noncomputable def s26_hB8_3 : List (List Nat) := [[0x106503b00d006030,0xb015024034004,2138],[0x102200d01100400b,0x1a00e007],[0x1024015030013022,0x5206501100d004,0xb4c004ed89],[0x101803406500700d,45077],[0x100400d024006030,0x2101805e,0x7da5c001f954],[0x1003034021030006,40962],[0x100b00f004024022,0x1800e03400700d,0x7da2c001f948],[0x100e00402200a024,0x2100d01300c007,0x1844000148c,722],[0x100d00a004022024,0x3b01101200c052,0x3630004edc9,0xe44000054d,0x135c00002d3],[0x101100d013024022,0xb01500f052065,129033],[0x1052036013024022,573526,0x13b820001f8c7],[0x103603b01102200d,0x2400b00400e],[0x100f00c00700600e,0x1305201500b056],[0x100600a02400700e,0x5201500d00f021],[0x106500700a021024,0xd00f00604b012],[0x5602400a00700d],[0x106500c00d00700e,0x2201500b00f04b],[0x100e01200c006024,0x1302100a,0x7d94c001f8ca,0x7e368001f696],[0x100302403b021006,67416066],[0x101300d00a024022,0x4b01200c00e,0x7da28001f648],[0x102200d00a00700e,0x13015024021],[0x100500f00201200c,0xd00b00e0070a2,323223],[0x100300203100800c,0x1500b0040a0005,323205],[0x108706504803100c,655521,0x13bb4c001f9ce],[0x102100700c0a20a1,0x1108704803c03b,0x7e744004eece,0x24600000557,1626],[0x1001048006003015,0x700a05b01e],[0x100700f03100300c,0x5901800b08700e,0x886c001f5d5,129499],[0x101e01500c003048,0x59018088,0x7d74c001f9cf,0x7e768001f9d9],[0x100e00300c00a007,0x50a103b07800f,0xd48004eecf,0x7e75000002d4,0x48540000554,0x7e7540000915,0x186000021d7,5720],[0x103b08700f03100c,86027,128147],[0x100700300c00f00d,0x500e04800200a,0x245c0000114,728],[0x108304801e03b00c,0xa1065088],[0x101900301800d034,0xa600700802d,0x7d26c001fa1a],[0x2c01503400300d,128154],[0x100704800c008031,692245,0x13bc68001fa57,323419],[0x10a904b04f048031,0xaa01502d,0x7eb44001fa4f,129747],[0x10a901100800d02d,79,0x13be6c001fad8],[0x103b00c0130190a2,0xd015007018,0x13bc4c001f9d1,129881],[0x101904f008007088,169,0x7ed80004ef58],[0x100300d00c0a9038,0x3402d015007,323541],[0x4801901800d],[0x100304800c01800d,0x700801903b],[0x1404801901800d],[0x102c01900300c00d,169],[0x101803400302d00d,28841,323471],[0x100c00600700f031,0x1500b005,129947],[0x100700500603b00f,0xa201500b,323608],[0x103100c00300600f,0xb00703b00a001,0x4b6c0000558],[0x100603b00d00500f,0x1500b0ac048007,217],[0x100300200d00600f,0xc00502400703b,0x485c0000114,0xb60004f057,1368],[0x103b04b00300600f,0x1500700a001],[0x100707803b00600f,0x1500b024],[0x101e07803b04b00f,552970,0x13c034001f98c],[0x100d03100600c003,0x8001011015005,0xb5c00013d5,0x7eb60001fad7,986],[0x100600c00300d01a,0x1100101500501e,0x7580000615],[0x103b00c00300601e,0x700d011001015,8408],[0x100601e00300d024,0x700f011001012],[0x107801e03b003006,0x700d02400100f,0x4b680000557],[0x10070a200501200f,0xd00b00e,323736],[0x103800200301600f,0x1500b00400e007,10264],[0x601801a00500d],[0x100500e01f01501e,0x1a00d0560af,323800],[0x103b0050a2012056,0xd01a013,323864],[0x101202205600300d,0x2400507804b00c,0xf38000018a,0xa03c001f48f,0x1e44004f090,0x13c450004f0d1,0xe640000116]]
noncomputable def s26_hB8_4 : List (List Nat) := [[0x100201500301e016,0xa0004052038,323927],[0x100c005003031008,0xf0a000400b,0x7eb60001fad6,323928],[0x1031005007008006,45115,0x7d26c001f6da],[0x101605a008007015,0xb305b01e005,323993],[0x10a100c0b400700f,0xb00505600e0a2,0x7db24004ef08,0x7ef640000557,324057],[0x100d0a000500a00c,0x703000f00b008,0x7d224004ef48,0x312c001fb8a,0xb538001facb,0x7ef5000013d4,0xa158004f214,0x7df5c001fad7,0x13c660001fbd8,0xb464001fbd9,0x13c768001fbda],[0x100c021006005031,0x4f00808703b,0x7eb68001f498],[0x1002003031021006,0xb03b004],[0x10b600500d00b00c,0x8024011031030,0x7eb24001fac8,0x4f48001f48a,0x13c948001fad2,0xf5c001fad7,0x7eb680002d17,324250],[0x105a0520080150b9,0x50310a000c016,0x7eb20001fac6,0x7eb2c001f489,0x7eb44001facc,0x7eb5c0000792,0xba68004f297],[0x10070050a201200f,0xd00b02400e],[0x1015005031007008,335878,128987],[0x1052031015005008,10,128980],[0x104800700505600f,0x2401500b00e,0x7e71c001f546,0x7d524001f9c8,128344],[0x105603b0050a2012,147475,0x13c43c001f54e,0x7d66c001fc19],[0x10120a20bd00f024,36870],[0x10880070a100c00f,0xd02400b05600e,0x7d624001fb48,0x13cb4c001f593,0x7d65c001f596,0x7d660004f1d7],[0x100e04800700f00d,0x2400b005],[0x100702104f006088,0xc00f005011,129755],[0x10be00c08700d04f,0xf00b01a059036,0x7f060004f213,0x3064004f2d8],[0x100200f03800300c,0x160390040560a0,128154],[0x10a003801600f00c,0x30060c205601e,0x7d220004efc7,0x154c001f493],[0x103b04800c05600d,0x2400b00500e],[0x104800200300d005,0x2400403b],[0x100600f02400500d,9],[0x100300a01500d005,67145735],[0x100603b00500d00f,0xb007048,324375],[0xb404800d005],[0x600f02400500d],[0x100704801500d005,0xa009014],[0x100d01100b00500c,0x1800601a],[0x100700301600c00f,0xa000400e038002,728],[0x104500500a01a006,0x1400b03b009],[0x100603b00500c01a,0xd018088],[0x100302103b01a006,0xa004048002],[0x100d02400600700f,86027],[0x102100a07800700f,0xb00d03b00e04b,1367],[0x103b04800c05600d,57349],[0x100c00a00700f00d,0xb05600e038002,2328],[0x102100a00c00700f,0x1500b05600e038,0x7d260001f488,2200],[0x106500a007021024,0xd00600e04b012,0x226000002d7],[0x101203b08700d024,0x2100f006],[0x100302403b021006,67416066],[0x102104800300a00c,69639,0x7df68001f5d5],[0x102104800300a00c,28696,0x7df60001f5d2],[0x100a00300c00d004,0x2108401900b015,0x544000050d,0x7df540000c15,0x7680001599],[0x100100c00300600d,0x700a02d034018],[0x100600301100500d,45060],[0x100601100300500d,4],[0x100300201100a00d,0xc007006005],[0x100c00600500700d,45066,324438],[0x100b00600d00500c,0xa004011003,0x13cd40004f38f],[0x100c01500600300d,0x1d01800b00a005,0x450000004b,0x7d75c0000b57,473],[0x101902d00300400d,323678],[0x101501103000400d,385049],[0x102d00300c00600d,0x7001015],[0x101100300c00600d,0x701805e],[0x2101e00d00300c],[0x103400300c00600d,0x702f001],[0x5e01100c00600d,130257],[0x1500601100d00c],[0x100c00d011015003,0x1a00100a006005,728],[0x100c015006003011,0x700d01e00100a],[0x101100400c00d003,0x1500b024001006]]
noncomputable def s26_hB8_5 : List (List Nat) := [[0x101501100c003006,0x702400100d],[0x100500c00d004015,0xb00a01a018011],[0x100b00600500a00c,86040,0x7d750001f7d3],[0x103b01501100c006,0x300a004002],[0x101100b00500a00c,86042,0x7d72c001f7ca],[0x101100400600c00d,0xb01805e],[0x103601500400c00d,0x24018011],[0x100a00c01500400d,0x1801d011],[0x101100c00400d015,0xb024018006030],[0x103000601500400c,13],[0x100301501100c006,0xa002034],[0x900601100c],[0x100b00d00200c006,20],[0xc00200b006],[0x100c03100d011006,0x3b030014008003,728],[0x1400d00200b006],[0x3100c00b006],[0x100c00500d011006,0x800a030,324567],[33607692],[0x100a01100200c00b,53296],[0x100700401100c00b,0xa014002],[0x1100200c00b],[0x100400302d00d01a,4098],[0x100701100200c00b,53296],[0x1100200c00d00b],[0x101400600701100c,10],[0x103604802400c030,0x7002001006003],[0x100600700400c00b,0x3001100200a],[0xb03001100c],[0x100500600100700c,0x300b04800f],[0x100c00800b00d011,0x3000704f014004,0x345c004f414],[0x100f00601100c00b,0x1401800a007],[0x100401801a059030,0x200b00c006005,0x1e54000034d,0xe640000859,1626],[0x100400500700c00b,0x6002030018011,0x8400000350],[0x100a01100700c00b,0x30005006],[0x101a01103000b00c,0x2006003036,324615],[0x104f00f01100c00b,0x1800a00e007013,0xd680003591],[0x100400701100c00b,0xa014002],[0x100500200c01100b,0x1200f01300700d],[0x1100c007],[0x104800601100700c,0x2400a00200d001],[0x1100b00f00c007],[0x101100d00c006007,0xb00e0120a2013],[0x102d00400d00700c,0xa002001011],[0x101300c00d01100b,0xf00e018007012,3098],[0x100505600200c007,0x1100b00600d00f],[0x10d500500c01100b,73747],[0xd00b00500c008],[0x100101a03400600d,0x3007015004005],[0x1002006003034011,0xf02f00700c004,0x54c004f444,729],[0x100201100600c00b,48],[0x100a00701100c00b,0x5006002030],[0x3000201100c00b],[0xd00a00c00b],[0x104f08c01a01100b,0xd0300d6018012],[0x101502400700c011,0xa056048],[0x108100601800c00d,28682],[0x100601100b00d00c,10],[0x108700600300d048,0x700a05b001018,1370],[0x100700b00300d00c,200718],[0x101500a00700c00d,0x502400300e00b],[0x100d00a007031008,0x4018005003006,0x7de5c001f796,0xc6000002d8,0x156c00016da],[0x100500c00a01500d,0x401400300600b],[0x100609e01100b00d,0x700a015]]
noncomputable def s26_hB8_6 : List (List Nat) := [[0x100100300600700d,0xb02d00e],[0x105e00c00302d00d,86026,0x7d264001f5d7],[0x102d00f00300700d,45080,0x7de3c001f5ce,128144],[0x100a00b00701500d,0x1805b00300f00c,277],[0x103100601100700b,0xe108700f00a005],[0x100c01500300600b,0x704f00f00a001,857],[0x100d01500300600b,0x700a001],[0x100501500600c00d,0x1100800100b003],[0x101100d00c00b008,6],[0x100c00a00701100b,0x5200f03005b00e],[0x100e00a00701100b,0x5b00f0e200500c,0x525000004d3,858],[0x100700d008011006,0x3b031005],[0x105b005087007008,0xd01800605904f,1371],[0x100800600500c00d,135179],[0x101500201100d006,0xa003004],[0x103b00c00d087059,0x4805a04f0190be,1304],[0x10060b300300d015,0xa01e001],[0x10a100700c00a00d,0x1800e03b034002,0xb5c00013d4,0x24600000557],[0x100a00700400d00b,0xc00f00e002],[0x104f01405200b00d,0xa02408c01500f],[0x100c024007015011,10,324753],[0x101505608c024011,0xa03c087069065,0x13d338001fc84],[0xa056011024007,0x13d340001f9c2],[0x102401104800700a,0xea0090e9,0x13d234004f509],[0x103001100f01500b,0xec00303601a024,393],[0x3b00200c006],[0x100600100200300c,0xd00b01300a005,0x7680000558],[0x100a011003004007,0xb04800d00500c],[0x106500c011004007,0xa04800d00e],[0x100f00e01300d007,69643,128646],[0x101100e048015007,53284],[0x108406503b00c00d,0x30006019],[0x3b00d00200c006],[0x100308400d004015,0x4800b005],[0x103000401500d00b,0xe007011],[0x101101300d030015,61522],[0x100b00f00700d015,0x3700e036013],[0x100e007036030015,0x3b04800b00f024,3536],[0x100e00a007024015,0xb01200c],[0x100400d00a024015,0xb00e00701100c,324751],[0x101300d00f024015,40980,324815],[0x101400700400d015,0x4800b00e011,128646],[0x2400200c006],[0x100100200305900c,0x4800f00a005006,0x7640000355,1370],[0x100c01200300a007,0x2401100d00f005,0x18600000557],[0x100c02400700a00d,86],[0x100e00c01300d007,0x1100b00f],[0x100700d00a048024,0x1500e02100c,324880],[0x101200c00a024007,0x1501100d00e],[0x109902d01800600d,0x2f03a034,0x13d64c004f54e],[0x101501900405e00d,0xf6024011,325006],[0x100209805e00d006,0xa011015],[0x101100c0e1006007,0xb02d00e0fa],[0x101901a00401100d,0xf00b007,325079],[0x100200600c01100d,14],[0x100b00e00c00700d,45,325076],[0x100300c00600d007,0xb00e001],[0x2d05201500c00d],[0xc00602d01500d,0x13d848001f78d],[0x105b05201500c00d,184340],[0x100f00601800702d,0x3a005003002021,0xb180002642,0x34240001486,0x45c0000214,0xd6c0003f1a,5787],[0x100300201500600d,0xe05e00501900c,0x460004f542,5786],[0x105e01902d00400d,26,0x7f864004f583],[0x10140f603c00f00d,16429,0x7f848004f5c4,0x7d260001fdd3]]
noncomputable def s26_hB8_7 : List (List Nat) := [[0x100600300200700d,0xfc02d00b02400f,0xc50004f606,279],[0x100d00a00701500c,0x801e005006002,0x525c0000455],[0x100a00f00600700c,0x980fc05201500b,0xd680004057],[0x700600d00c],[0x100a00d00700600c,0x300b00500f002,0x45c0000214],[0x101900700600d00c,0x4800b01400a],[0x100302c00d006005,0xb021004018009,0x7d26c001f69a],[0x100600301a00d005,0x21015004009,128154],[0x100401a00d006005,0x1800b003],[0x100300401a00600d,57415],[0x100e00300605600d,0x3402100404f],[0x1005031001008006,0x2102c04f004003,0x7db60001f516,0x1568000035a,128923],[0x1005003008011006,0xd03400b004],[0x100300500100d006,0x701504901a004],[0x100400301a00d006,0x4502101400b00a],[0x100302102400600d,0x4f00404500500e,0x1558001f6cf,728],[0x100402f00100600d,0x2102404f,0x7de40001f68e],[0x103400402d00d011,0xf00b007019014,0x13d95c001f440,0x306800013d8,10650],[0x102c00500d011006,0x1e0210fc],[0x10fc01100f006007,0x2d00b05600e,0x7e808004e340,0x13d950001f683],[0x100100d05a011007,0xb00400605600e,0x7d208001f480,0x2d60001f483],[0x501501a00600d],[0x104701903400600d,33,320390],[0x4f00602105600d,325272],[0x3402d00d01a],[0x102201a00d04f056,0x2d01506503c011,0x7f80c004e3c0,0x196c004f64f],[0x109900200500d006,0x709c00e],[0x2d03400600d01a],[0x108400200500600d,1032206],[0x100200600300700d,0xb00a00e001],[0x105600100c00600d,0x2404f00405e02d,0xa5c004f68e,473],[0x103100800d02f006,241676,0x13db5c001f455,128922],[0x100d00c08700804f,0x150310070590a9,0x13dd68004f717],[0x100700d008045006,0xb04f03b005059,128730],[0x706104f015,0x7fc7c001f441,325538],[0x1011002006008007,0xf02c00a097005,0x13db04001fc41,0x13dc0c001fc43,0x7d4100000b44,0x7ef180000845,0x10a400000bc8,0xb680000356,0x7f16c000169a],[0xd0b405c00c,0x13dd0c001f781,0x7fc70001f6c4,130142],[33607686],[0x110b01505e00d011,48,0x13df7c001f7c1],[0x101503401100d02d,0x1400404f],[0x101a01404f00d011,0x3000b02d037,0x13e04c001f440,325723],[0x100b007019015011,13,0x13e25c001f440],[0x101504f056069011,0x1400f02405e,0x7f708004e480,0x13df10001ff03,0x13e338001ff05,0x7de44001f78f,0x13e448001f792,0x13e648004f952],[0x100705e0ec008011,15,0x13de14001f440,0x13e460001f794],[0x100401103000d015,184374,325975],[0x110e030036015011,0x2d0ec00304f05e,0x13e144001fdc2,0x13e24c00043d3,326035],[0x100d00603402d015,0x700405b001003],[0x101501e03400d006,33],[0x100a005007015011,0xec01e00c05a,326105],[0x100c011112006007,0xb00f00a00e012,0x13e864001fc44],[0x100d00600a007011,0x2c05e03403600c,0xf500000bd1,0x13e95000013d4,0xec5c001f517,0x7de6000002d8,0x11264004f9d8,326170],[0x101e01101503402d,0x2100f02f006007],[0x10140fc011006007,0xb02d00f02400e,0x13be08004e4c0,0x13e054001f6c3],[0x101404f00d006011,184350,0x13ea6c001ff46],[0x100304f00d015006,0x2c03b004087001,0x7d45c001fdc3,0x13ea600000458,5850],[0x100a005006007011,241676,130117],[0x1e03401500d006,130246],[0x105e03b015006011,0x5202100300204f,128900],[0xd02400c,0x7e80c004fac1,0x13ec64001f684,130844],[0x100601100f056007,0x2400b00e0fc,0x7e708001f540,0x13ec18001f543,0x13e350004fb47,128600],[0x101400c01100f007,0xb11600a00e,0x7ed08001f580,0x13ee4c001f583,0x13e85c001f797],[0x101400800d04f011,0x3000f00b00701a,0x13e94c001f440,0xec64004fb98],[0x104f00500d011006,0xa03b03001400c,0x76c0003b19],[0x101500e02f00700d,10]]
noncomputable def s26_hB8_8 : List (List Nat) := [[0x101100f01502d007,0x400a001003034],[0x100f02400700d006,36867],[0xb00600500700d,326615],[24589],[0x100f02400700d006,5],[0x102101a00c00d006,47],[0x101a08805900c00d,692303],[0x100900500d00a006,0x4502101a01400b],[33607686],[0x100100200300700d,0xc00400a00e006,728],[0x401101a01500d],[0x1a00d015],[0x100400101500d006,0x700b01a099],[0x101501a00d00b006,12305],[0x1500600d],[0x101100602d034007,0x3a00e00100300d,0xb600000114],[0x7401503b00d,0x13f048001f7cc],[0x108403b05e01100d,0xf6024004015],[0x100701900401100d,61451],[0x111a0f600f01500d,4,0x13df4c004fc01,326744],[0x100403600d015011,0xf00b00702d014,0xec68004fc97],[0x103605604f00d015,0x1910f011022,0x13f360004fc8f],[0x100f01104f01400d,0x5601a03401502d,0x13e030004e580,0x11b400000910],[0x100401102401500d,0x2d05e019],[0x1102401500d],[0x2400f0f601500d,0x7fc4c004fd01,326997],[0x101102200d056015,147476,0x13f518001f600,0x13e34c004fd87,128536],[0x101102205600d015,0xf0240f6,0x7d20c001f480,0x7d844001f78f],[0x104f03400d01502d,81956],[0x24011015],[0x3e02d034024015,0x13f110004ec81,326859],[0x100200700500d006,45209],[0x104701403f00600d,33,130897],[0x100200300600d007,0xb00c00e001],[0x105b01101500600d,86],[0x101500200d05e006,0xa084011,327121],[0x100200600c01100d,14],[0x108400200500600d,1032206,327107],[0x10fc00500d011006,0xec11f01e015],[0x100600f00c02100d,36,0x7d244004facf,326932],[0x111508705900c00d,147463,0x7d244001fa0f],[0x100600e02100700d,0x2200b00a,0x7d244001f68f],[0x102200d00e00c006,1134745,0x13ec70004fe0f,327008],[33607686],[0x1022013011003007,0xa00e00d01200c,0xf500000611,0x4540000554,0x2d6000002d7],[0x1006013018056021,0x2401101500f00e,0x13f818001f9c2,0x13f650004fb4a],[0x100c05600700a00d,24609],[0x100a00e00c00700d,0x2400b015056],[0x101200c01100f007,0xb01505600a00e,0x7d208001f480,0x2d60001f486],[0x1505600600700d,0x13fa44004fe46],[0x100600e00c00700d,45077,327256],[0x101500600e00700d,11,327320],[0x100200b00a00d00c,0x1a005015006011],[0xb00d00600c],[0x100b00d00c007006,10],[0x100600400301500b,0x700101100c00a],[0x102100203b00c006,124],[0x100c00600708700f,0x1500b031018056,5721],[0x100600701101500b,61450],[0x8706100c015,327394],[0x100a00700b00600c,0x5207401508700f],[0x10ec00600701100b,0xa01a03100c,327365],[0x108700600701100b,0xa01a00f03100c,1302],[0x100c00a01500600b,0x700f001011003]]
noncomputable def s26_hB8_9 : List (List Nat) := [[0x101a01500200c006,59],[0x100603b00c00d015,48],[0x100d00600c00400b,0x18007011015],[0x101500203b00c006,53281],[0x10110fc00601500b,0x3001400f007],[0x100600400d01500b,0x300070110fc],[0x100700203b00600f,0x8701500b12b024,7704],[0x1002015007005006,0x4b03b04d00f078,851],[0x100200a00701100c,0x804f01e005006,0xd6c004ff17],[0x100500d003011006,0xb00801e001],[0x202100d006],[0x100b00c00d011006,59,327514],[0x101e01500c00d011,7,327578],[0x100700801100d006,122885],[0x100202400a007011,0x600d00500b008,0x13fd04001f741,0x880c0000ec3,0x13fe18001f746,0x4d640001793],[0x2100201100d006],[0x100300d006015011,0xb05200f001],[0x100100300d011006,11],[0x100500d04f007011,0x13200600c00a03b,15129],[0x102100201100d006,12],[0xc00202100d006,327631],[0x100700c00d00a021,0xf00e002055018,0x154000002d0,0x6540000911,5527],[0x101800702100a024,0xd00601200c056,1367],[0x100e01105c006007,61450,0x7db38001f789,128919],[0x100700a00600c00d,0xb00e002],[0x103108705604f008,0xd01a018059006],[0x100800c00d08704f,0xbe05a00f00b059,0x14005c001fbd7,327770],[0x103900700800d015,122885],[0x10a100c0b400700f,0xb01805600e087,0x7db24004f748,0x140050001fbd4,0xd680000557],[0x101e03900c00d015,0x813a00b,327834],[0x100200a00b00c00d,17,327881],[0x101501a01102400f,0xa00d06308c,0x7f10c001f781,0x7de140050003,0x7fc38001f90b,0x140464001fc59],[0x100f02400a00800b,0x11007075005002,0x1a08001f781,0x14010c001fc43,0x30140000544,0x7f118001f7c5,0x13de380050086,0x7d240004fecf,0x7f1680000357,327962],[0x100200700a00600d,0x802402100500b,327878],[0x100b00201100d006,28684,328015],[0x100b00600700400d,0x3003b01500200c,6489],[0x100701300c01100b,0xd00e018],[0x108c01a01105204f,0x10c01300b02400f,0x7e408001f7c1,0x7e428001f784,0x13df38001fc8d,0x3064001f919,0xc6c000035a],[0x100200800a00c006,0xd03000510b,0x7da680050190],[0x100a00b00705200c,0xd0d610c05b00f,128641],[0x1005011004008015,0xd03000b052,128986],[0x103603400600d015,0x5201e01a011],[0x10ec01100400d015,0x5200600b,130246],[0x100f00a00701100b,0xe01a05200c013,3097],[0x100a00700f01100b,0x5201200c03001a,0xe38001fc44,17297],[0x101100f00b024030,0x1505203601a,325767],[0x101501101a02400f,53302,0x7fc3800200c1,0x14086400501d5],[0x101501a05201100f,102411,0x140714001f540,0x13e31c0050246],[0x102401a01105200f,0xb01508c013,0x7f110001f783,0x7de20001f905,128905],[0x108c01a02401100f,45325,0x7d60c001f580,0x13e41c0050104,128904],[0x105203600f015030,60,325959],[0x110d05203603000f,0xa05611608c,0x13e6180050204,328327],[0x101100b01400d00f,0x1900a03001a024],[0x10070ec005011006,0xa03000c,128132],[0x100600403000d015,0x1103600b],[0x1006011036015030,0x2401a0210ec00b,0x13d6000003d4,328344],[0x103000a015011006,67117110],[0x100e00c006024007,0x1111400f00a,0x7da38004fac9,131287],[0x100e00700c02400f,0xd01500b056,0x7da24001fa08,328401],[0x100f00b00c007024,0x1a00e011005006,0x7d51800502c3,0x140c2c001f548,0x14074c004fb0c],[0x100600b00c00700d,0xe00a005],[0x10210ea056011007,0x1900a048,0x7da04004ea40,0x140c14001f9c2,0x140940004fb47],[0x100500a00701100b,0x1301200f00c00e],[0x100a00700f01100b,0xe05b01200c01a,0x10e44001fc02,0xd600000c16]]
noncomputable def s26_hB8_10 : List (List Nat) := [[0x100c00a00701100b,0xf03000e,0x7d650001f592],[0x100a00f00701100b,0xe01a00c030,0x7d60c001f582,128389],[0x108c01a02401100f,0xb11603004f014,0x13cb08001f580,0x13ee1c001f584],[0x101800701100b005,0xd00a00f],[0x100500701100f00b,0xc00d03000a01a,0x62c001fc02,17294],[0xe00600b00d00c],[0x100200d024006007,0xb00a00f005],[0x100700c00f02400d,0x600201800a005,728],[0x100600b00c00700d,0xe00a005],[0x100b00a00700d00c,0x50060fc004002,1360],[0x100700502400c00d,45062],[0x100f02400700d006,11],[0x100700f01802400d,5],[0x100b00d00c007006,10],[0x100600b00c00700d,0xe00a005],[0x100601800700c00d,0xfc08800b00a005],[0x100600e00b00c00d,2],[0x100200c00401500d,0x603b014],[0x101a00a00c00d015,0x2100f00e002007,0x6540000911,3800],[0x100700c01a00a00d,0xb01800e059002,0x24600000557],[0x100701100400d00b,0xf00e00200a],[0x101800500200c006,0x2c01a00b00a],[0x107400d00200c006,0x1a00b00a018005,3096],[0x101800500200c006,0x3b01a00b00a],[0x100200b00a00d00c,0x1a005059006011],[0x100b00201100d006,0x700c127],[0x114600206500d007,0x602200b02400e],[0x100e00200500700d,0xb02200600c,128653],[0x101306504800d007,0x1100b00f005,128646],[0x101500207400d00c,241674],[0x111a01306500d015,0x2102200f02401a,0x7df4c004fc09],[0x107400206501500d,0x606700b02400e,789],[0x100600205e01100d,0xa0840150d6018],[0x100600200c01100d,14],[0x100200600c030015,0x5e00500d004018,0x1a180000385,16151],[0x100f018015007030,0xd0fc00400200b,0x5080000181,0x8500000902,795],[0x100702100d00c015,0xa00e07411a002,0xb4000003ce,0x7da4c0000911,0x30600000195],[0x100306e00d015005,0x13004009007],[0x100700200400d00b,0xc00e018],[0x108400200500600d,1032206],[0x106e00500d011006,0x1e0150fc],[0x105201303600d015,102415],[0x103604801500e00d,0xb00f005007013,128646],[0x101a03601501100f,0x1900b116052030,326791],[0x102200200e00500d,0xb00600c007,128653],[0x100200c00401500d,0x603b024],[0x100a00700400d00b,0xe011002],[0x100600702400400d,0x3b00b01800200c,1369],[0x101a01302400d015,0x2102206500f,0x8034c004fd09],[0x101808c02200f024,0xd01a013,0x13f53c005034d,328151],[0x101306500f00d015,0x19011052014056,0x13f6240050346,328271],[0x100600703b00400d,0xb02401800200c,1369],[0x106500b02100d011,0x2400602201301a],[0x100f00207800c007,0x3b01100b,0x7d238001f489],[0x107800202400d007,0x602206500b00e],[0x102202400600700f,0x1500b056087002],[0x100700d00c024005,0xf006115013002,0x1e44001f647,0x140b500000293,1370],[0x105900202200700c,0x1500b00a00f,0x7d224001f488],[0x1002006007015024,0x1812a00500c00e,0x1118001f644,0x1224001f687,0x1a44004fe0f,0xf580050314,0xb600000356,328538],[0x100a00700c00f00d,0x12b03b00e059002,0x226000002d7],[0x100200700c005006,0x4d03b00d015078],[0x101306504800d007,0x1100b00f005056,128646],[0x100200e00700500c,0xa02200600d015,0x56280000904,0xb54001f68d,4951],[0x100e00201500d007,0x2202101100f00a,0x3b600000195]]
noncomputable def s26_hB8_11 : List (List Nat) := [[0x100c00a00f00700d,0xb05600e059002,2200],[0x100e00201500d007,0x5502401100f00a,0x14c60001f691],[0x100c00a00700f00d,0xb05600e14d002,2328],[0x100c00201500d007,0x1100f00a00e146,0x22440000851,0x3b600000195]]
noncomputable def s26_h8 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s26_hB8_0
  | 1 => s26_hB8_1
  | 2 => s26_hB8_2
  | 3 => s26_hB8_3
  | 4 => s26_hB8_4
  | 5 => s26_hB8_5
  | 6 => s26_hB8_6
  | 7 => s26_hB8_7
  | 8 => s26_hB8_8
  | 9 => s26_hB8_9
  | 10 => s26_hB8_10
  | 11 => s26_hB8_11
  | _ => []).getD (i % 64) []
noncomputable def s26_chk8 (j : Nat) : Bool := stOKF false s26_T s26_t 7 133 s26_st7 (s26_st8 j) (s26_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_0 : sp s26_chk8 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_1 : sp s26_chk8 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_2 : sp s26_chk8 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_3 : sp s26_chk8 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_4 : sp s26_chk8 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_5 : sp s26_chk8 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_6 : sp s26_chk8 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_7 : sp s26_chk8 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_8 : sp s26_chk8 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_9 : sp s26_chk8 16 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_10 : sp s26_chk8 16 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_11 : sp s26_chk8 16 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_12 : sp s26_chk8 16 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_13 : sp s26_chk8 16 208 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_14 : sp s26_chk8 16 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_15 : sp s26_chk8 16 240 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_16 : sp s26_chk8 16 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_17 : sp s26_chk8 16 272 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_18 : sp s26_chk8 16 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_19 : sp s26_chk8 16 304 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_20 : sp s26_chk8 16 320 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_21 : sp s26_chk8 16 336 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_22 : sp s26_chk8 16 352 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_23 : sp s26_chk8 16 368 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_24 : sp s26_chk8 16 384 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_25 : sp s26_chk8 16 400 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_26 : sp s26_chk8 16 416 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_27 : sp s26_chk8 16 432 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_28 : sp s26_chk8 16 448 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_29 : sp s26_chk8 16 464 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_30 : sp s26_chk8 16 480 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_31 : sp s26_chk8 16 496 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_32 : sp s26_chk8 16 512 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_33 : sp s26_chk8 16 528 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_34 : sp s26_chk8 16 544 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_35 : sp s26_chk8 16 560 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_36 : sp s26_chk8 16 576 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_37 : sp s26_chk8 16 592 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_38 : sp s26_chk8 16 608 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_39 : sp s26_chk8 16 624 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_40 : sp s26_chk8 16 640 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_41 : sp s26_chk8 16 656 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_42 : sp s26_chk8 16 672 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_43 : sp s26_chk8 16 688 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C8_44 : sp s26_chk8 4 704 := span_ok (by decide +kernel)
private theorem s26_C8 : sp s26_chk8 708 0 := (range_split s26_C8_0 (range_split s26_C8_1 (range_split s26_C8_2 (range_split s26_C8_3 (range_split s26_C8_4 (range_split s26_C8_5 (range_split s26_C8_6 (range_split s26_C8_7 (range_split s26_C8_8 (range_split s26_C8_9 (range_split s26_C8_10 (range_split s26_C8_11 (range_split s26_C8_12 (range_split s26_C8_13 (range_split s26_C8_14 (range_split s26_C8_15 (range_split s26_C8_16 (range_split s26_C8_17 (range_split s26_C8_18 (range_split s26_C8_19 (range_split s26_C8_20 (range_split s26_C8_21 (range_split s26_C8_22 (range_split s26_C8_23 (range_split s26_C8_24 (range_split s26_C8_25 (range_split s26_C8_26 (range_split s26_C8_27 (range_split s26_C8_28 (range_split s26_C8_29 (range_split s26_C8_30 (range_split s26_C8_31 (range_split s26_C8_32 (range_split s26_C8_33 (range_split s26_C8_34 (range_split s26_C8_35 (range_split s26_C8_36 (range_split s26_C8_37 (range_split s26_C8_38 (range_split s26_C8_39 (range_split s26_C8_40 (range_split s26_C8_41 (range_split s26_C8_42 (range_split s26_C8_43 s26_C8_44))))))))))))))))))))))))))))))))))))))))))))
theorem s26_I8 : LevelNF false s26_T 8 708 s26_st8 := levelStepF s26_B s26_W s26_I7 s26_C8
noncomputable def s26_stB9_0 : List (Nat × Nat) := [(0xa00300c002001,0xeb03c014),(0xa00300c002001,0x1020eb014),(0x310c00200100f,0xeb01400a),(0x300c00200100f,0xf50eb01400a),(0x1a500300c002001,0xeb01400a),(0xa00300c002001,0xeb103014),(0x300c0020010ed,0xeb03901400a),(0xa00309800c001,0xeb014005),(0x500a00300c001,0xeb0140ae),(0x500a00300c001,0xeb039014),(0xa00319800c001,0xeb014005),(0x500a00300c001,0xf10eb014),(0x1400500300c001,999659),(0x500a00300c001,0xeb040014),(0x13400a00300c001,0xeb014005),(0x500a00300c001,0x14c0eb014),(0x500a00300c001,0xf50eb014),(0xa00300c002001,0xeb107014),(0xa00300c002001,0x14e0eb014),(0x310c0d6002001,0xeb01400a),(0x300c0d6002001,0xf50eb01400a),(0xa202003002001,20),(0x15000a003002001,0xeb039014),(0xa003198002001,0xeb014150),(0x15000a003002001,0xf10eb014),(0x14f00a003002001,20),(0x15000a003002001,0xf50eb014),(0xa003198002001,0xeb203014),(0x1400a003002001,0xf10eb203),(0x20400300c002001,0xeb01400a),(0xa00300c002001,0xeb10b014),(0x300c10c002001,0xeb03901400a),(0x300c10c002001,0xf501400a),(0x10d00a003002001,962580),(0x1400a003002001,962827),(0xa00310c002001,0xeb014006),(0xa00310c002001,0xeb039014),(0xa00310c002001,0xeb02f014),(0xa00310c002001,1003540),(0x1400a003002001,0x2050eb039),(0xa00300c002001,0xeb092014),(0xa00300c002001,0x1620eb014),(0xa00300c002001,0xf50eb014006),(0x300c002001030,0xeb03901400a),(0x300c0f3002001,0xeb03901400a),(0x300c0f3002001,0xeb01400a),(0xa0030f3002001,0xeb039014),(0xa0030f3002001,962580),(0xa00300c002001,0xf40eb039014),(0xa00300c002001,0xf50eb039),(0xa00300c002001,0xeb03910e014),(0xa00300c002001,0x1480eb014),(0xa15100300c001,962580),(0xa00300c002001,0xeb014149),(0xa00300c002001,0xeb115014),(0xa00300c002001,962837),(0x319800c002001,0xeb02f01400a),(0x300c002001206,0xf10eb01400a),(0x300c15e002001,0xf10eb01400a),(0x300c15e002001,0xeb01400a),(0xa00315e002001,0xf10eb014),(0xa00315e002001,962580),(0xa00300c002001,0xf10eb02f014),(0xa00300c002001,0xf40f10eb014)]
noncomputable def s26_stB9_1 : List (Nat × Nat) := [(0xa00300c002001,0xf50f10eb014),(0xa00300c002001,0xeb09202f014),(0xa00300c002001,0x1600eb02f014),(0xa00300c002001,0x1600eb014),(0xa003106002001,0xf40eb014),(0xa003106002001,962580),(0xa00300c002001,0x1620f40eb014),(0xa00300c002001,0xf50f40eb014),(0xa00300c002001,0xf50f4014),(0xa00300c002001,0x1600f40eb014),(0x300c002001138,0xf50eb01400a),(0x300c100002001,0xf50eb01400a),(0x300c100002001,0xeb01400a),(0xa003100002001,0xf50eb014),(0xa003100002001,962580),(0x311200c002001,0xf50eb01400a),(0xa00300c002001,0x1480f50eb014),(0xa00300c002001,0x1600f50eb014),(0x500a00308a001,962580),(0x1400a00308a001,962621),(0x1400a00308a001,1548523),(0xa00308a002001,0xeb014167),(0x16700a003002001,962580),(0xa00308a002001,0xeb168014),(0x1400a003002001,962920),(0x308a207002001,0xeb01400a),(0xa00308a002001,0x2080eb014),(0x1400a003002001,2130155),(0xa00308a002001,0xeb02f014),(0xa00308a002001,0xf40eb014),(0xa00308a002001,0xf50eb014),(0x508b003002001,962580),(0x8b00a003002001,0xeb03d014),(0x8b00a003002001,0x17a0eb014),(0x1408b003002001,962607),(0x1408b003002001,999659),(0x1400a003002001,963081),(0x1400a003002001,2138347),(0x8b00a003002001,0xf50eb014),(0x800a003002001,0xeb03c014),(0x1400a003002001,0xee0eb03c),(0x500a003002001,0xeb03c014),(0x3c00a003002001,962621),(0x1400a003002001,0x17a0eb03c),(0x3c00a003002001,962607),(0x1400a003002001,0xf40eb03c),(0x3c00a003002001,1003755),(0x1400a003002001,0xeb03c20b),(0x1400a003002001,1339627),(0x800a003002001,0x1020eb014),(0x1400a003002001,0x1020eb197),(0x500a003002001,0x1020eb014),(0x1400a003002001,0x1020eb03d),(0x1400a003002001,1548546),(0x1400a003002001,0x1020eb02f),(0x1400a003002001,999682),(0x1400a003002001,1003778),(0xa00300200100f,0xeb014123),(0xa00300200100f,0xf50eb014008),(0xa00300200100f,0xeb16f014),(0x500300200100f,0xf40eb014),(0xa00300200100f,0xeb040014),(0xa00300200100f,0xeb014134),(0xa00300200100f,0x14c0eb014)]
noncomputable def s26_stB9_2 : List (Nat × Nat) := [(0xa00300200100f,0xf50eb014005),(0xa00300200100f,0xf40eb03d014),(0xa00300200100f,0xeb20c014),(0xa00300200100f,0x1660eb014),(0xa00300200100f,0x17a0eb02f014),(0xa00300200100f,0xeb20d014),(0xa00300200100f,0x1600eb014),(0xa00300200100f,0xf50f4014),(0xa00300213800f,0xf50eb014),(0xa0c1003002001,0xeb103014),(0xa0d0003002001,0xeb014005),(0xa0d0003002001,962580),(0x50c1003002001,0xf40eb014),(0xa0c1003002001,0xeb040014005),(0xa0c1003002001,0xeb040014),(0xa0c1003002001,0xeb014134),(0xa0c1003002001,0x14c0eb014005),(0xa0c1003002001,0x14c0eb014),(0xa0c1003002001,0xf50eb014005),(0xa0c1003002001,0xeb04003d014),(0xa0c1003002001,0xf40eb03d014),(0xa0c1003002001,0xeb20c014),(0xa0c1003002001,0x1660eb03d014),(0xa0c1003002001,0x1660eb014),(0xa0c1003002001,0x17a0eb02f014),(0xa0c1003002001,0xf417a0eb014),(0xa0c1003002001,0x14c17a0eb014),(0xa0c1003002001,0xf517a0eb014),(0xa0c1003002001,0x16617a0eb014),(0x1400a003002001,526),(0x20f00a003002001,962580),(0x1400a003002001,962939),(0xa210003002001,0xeb02f014),(0xa210003002001,999444),(0xa0c1003002001,0xeb04002f014),(0xa0c1003002001,0xeb20d014),(0xa0c1003002001,0x1600eb02f014),(0xa0c1003002001,0x1600eb014),(0xa0c1003002001,0x14c0f40eb014),(0xa118003002001,0xf40eb014),(0xa118003002001,962580),(0xa0c1003002001,0xf50f40eb014),(0xa0c1003002001,0xf50f4014),(0xa0c1003002001,0x1600f40eb014),(0xa0c1003002001,0x1660f50eb014),(0xa119003002001,0xf50eb014),(0xa119003002001,962580),(0xa0c1003002001,0x1600f50eb014),(0xa1a5003002001,0xeb014008),(0x800a003002001,0xeb103014),(0xa0030020010ed,0xeb039014008),(0xa0030020010ed,0xf10eb014008),(0xa0030020010ed,0xf50eb014008),(0x800a004002001,0xeb039014),(0x411c003002001,0xeb01400a),(0xa11c003002001,962580),(0x800a003002001,0xeb1a3014),(0xa211003002001,0xeb014008),(0x800a003002001,0x2120eb014),(0xa004003002001,0xf50eb014008),(0x8003098002001,0xeb014005),(0x5008003002001,0xeb039014),(0x8003198002001,0xeb014005),(0x5008003002001,0xf10eb014)]
noncomputable def s26_stB9_3 : List (Nat × Nat) := [(0x134008003002001,0xeb014005),(0x5008003002001,0xf50eb014),(0x800a003002001,0xeb03903d),(0x800a003002001,0xeb1a303d014),(0xa003198002001,0xeb03d014008),(0x800a003002001,0xf10eb03d014),(0x800a003002001,0xeb20c014),(0x800a003002001,0x1660eb03d014),(0x800a003002001,0x1660eb014),(0x800a003002001,0x17a0eb039014),(0x800a003002001,0xf117a0eb014),(0x800a003002001,0x21217a0eb014),(0x800a003002001,0xf517a0eb014),(0x800a003002001,0x16617a0eb014),(0x800a003002001,0xeb120014),(0x800a003002001,0x1210eb014),(0x800a122002001,0xeb039014),(0xa003122002001,0xeb014123),(0xa003122002001,0xf50eb014008),(0xa003002001030,0xeb039014008),(0x11b00a003002001,0xeb039014008),(0x11b00a003002001,0xeb014008),(0x11b00a003002001,0xeb039014),(0x11b00a003002001,962580),(0x12300a003002001,0xeb039014008),(0x12300a003002001,0xeb039014),(0x1400a003002001,0x18d0eb039),(0x800a003002001,0xf50eb039),(0x800a003002001,0xeb03910e014),(0x800a003002001,0xeb10e014),(0x800a003002001,0x1480eb014),(0xa151003002001,0xeb014008),(0x149008003002001,962580),(0x800a003002001,0xeb115014),(0x800a003002001,962837),(0xa003198002001,0xeb213014),(0xa003198002001,0x18d0eb014),(0xa003198002001,0xf50eb014008),(0xa003002001206,0xf10eb014008),(0x1400a003002001,0xf10eb213),(0x12300a003002001,0xf10eb014008),(0x18700a003002001,0xf10eb014008),(0x18700a003002001,0xeb014008),(0x18700a003002001,0xf10eb014),(0x18700a003002001,962580),(0x800a003002001,0xf50f10eb014),(0x12300a003002001,0xeb014214008),(0x800a003002001,0xeb014214),(0x12300a003002001,0xeb18a014008),(0x800a003002001,0xeb18a014),(0x12300a003002001,0xf50eb014008),(0x1400a003002001,962954),(0xa003002001138,0xf50eb014008),(0x800a003002001,0x1660f50eb014),(0xa003112002001,0xf50eb014008),(0x800a003002001,0x1480f50eb014),(0x11600a003002001,0xf50eb014008),(0x11600a003002001,0xeb014008),(0x11600a003002001,0xf50eb014),(0x11600a003002001,962580),(0xa193003002001,962580),(0xa211003002001,0xeb197014),(0xa004003002001,0xf40eb197014),(0x500a003002001,0xeb1970140ae)]
noncomputable def s26_stB9_4 : List (Nat × Nat) := [(0xa003198002001,0xeb197014005),(0x500a003002001,0xf10eb197014),(0x14005003002001,0xf40eb197),(0x12700a003002001,0xeb014005),(0x12700a003002001,962580),(0x13400a003002001,0xeb197014),(0x500a003002001,0x14c0eb197014),(0x1400a003002001,0x14c0eb197),(0x600a003002001,0x17a0eb197014),(0x1400a003002001,0xf117a0eb197),(0x1400a003002001,0x21217a0eb197),(0x1400a003002001,0xf417a0eb197),(0x1400a003002001,0x14c17a0eb197),(0x21500a003002001,0xeb197014),(0x600a003002001,0xeb16f014),(0x1400a003002001,0x2160eb197),(0xa003217002001,0xeb16f014),(0xa151003002001,0xeb197014),(0x14900a003002001,0xeb197014),(0x19700a003002001,962837),(0xa003198002001,0x19716f014),(0xa003198002001,0x2180eb014),(0x1400a003002001,0xf40f10eb197),(0x1400a003002001,0xeb197199),(0x1400a003002001,962969),(0x1400a003002001,0x14c0f40eb197),(0x1400a003002001,0x1620f40eb197),(0x1400a003002001,0xf40eb19a),(0x1400a003002001,962970),(0x1400a003002001,963097),(0xa0040031a2001,962580),(0x500a0031a2001,962580),(0x1400a0031a2001,962621),(0x1a400a003002001,962580),(0x1400a003002001,963098),(0xa0031a2002001,0xeb014006),(0xa0031a2002001,0xeb039014),(0xa0031a2002001,0xeb02f014),(0xa1a5003002001,0xeb0141a6),(0xa1a5003002001,0xeb103014),(0xa1a50020010ed,0xeb014006),(0xa1a50020010ed,0xeb039014),(0xa0030020010ed,0xeb01421b),(0xa0030020010ed,0xeb1a7014),(0xa1a5003002001,0xee0eb014),(0xa1a5003002001,0xeb014005),(0xa1a5003002001,0xf40eb014),(0x1a600a003002001,0xeb103014),(0x1a60030020010ed,0xeb014006),(0xa0030020010ed,0xeb0390141a6),(0x1a60030020010ed,0xeb02f014),(0xa0030020010ed,0xeb1aa014),(0xa004003002001,0xeb0141a6),(0x51a6003002001,962580),(0x1a600a003002001,0xeb03d014),(0x61a6003002001,962580),(0xa00321c002001,0xeb0141a6),(0x1a600a003002001,0xeb039014),(0x1a600a003002001,0xf10eb014),(0x141a6003002001,962607),(0x1400a003002001,962986),(0x1a600a003002001,0xf50eb014),(0xa0030020010ed,0xeb039103),(0xa0030020010ed,0xeb02f103)]
noncomputable def s26_stB9_5 : List (Nat × Nat) := [(0x1400a003002001,0xee0eb103),(0xa004003002001,0xeb103014),(0x500a003002001,0xeb103014),(0x10300a003002001,962621),(0x600a003002001,0xeb103014),(0x10300a003002001,962617),(0xa00321d002001,0xeb103014),(0x1400a003002001,0xf10eb103),(0x10300a003002001,962607),(0x1400a003002001,0xf40eb103),(0xa0030020010ed,0xee0eb039014),(0xa0030020010ed,0xf10ee014),(0xa0030020010ed,0xf50ee014),(0xa0030020010ed,0xee039014),(0xa0040020010ed,0xeb039014),(0xa0030020010ed,0xeb0140ae),(0xa0030020010ed,0xeb1a3014),(0x40030020010ed,0xeb02f01400a),(0x30980020010ed,0xeb01400500a),(0xa0030020010ed,0xeb039014005),(0xa0030020010ed,0xeb040014),(0xa0030020010ed,0xeb03d014006),(0xa0030020010ed,0xeb03903d),(0xa0030020010ed,0xeb092014),(0xa0030020010ed,0x1620eb014),(0xa00300200121e,0xeb039014),(0xa0030020ed030,0xeb039014),(0xa0030020010ed,0xf40eb039014),(0xa0030020010ed,0xf50eb039),(0xa0030020010ed,0x3910e014),(0xa0030020010ed,0x1480eb014),(0xa0030020010ed,0x1600eb014),(0xa0030020010ed,0xf50f4014),(0x1400a004002001,0xee0eb039),(0xae00a003002001,0xee0eb014),(0x1400a003002001,0xee0eb1a3),(0x41b5003002001,0xeb01400a),(0xa1b5003002001,962580),(0xa004003002001,0xee0eb02f014),(0xa004003002001,0xf40ee0eb014),(0xa004003002001,0xf50ee0eb014),(0x500a003002001,0xee0eb039014),(0x500a003002001,0xf10ee0eb014),(0x14005003002001,0xf40ee0eb),(0x1400a003002001,0xee0eb040),(0x1b700a003002001,0xeb014005),(0x1b700a003002001,962580),(0x500a003002001,0xf50ee0eb014),(0x600a003002001,0xee0eb03d014),(0x3d00a003002001,0xee0eb039),(0x1400a003002001,0xee0eb1a303d),(0x1400a003002001,0xee0eb04003d),(0x1400a003002001,0x17a0ee0eb039),(0x1400a003002001,0xee0eb092),(0xa003002001030,0xee0eb039014),(0x1400a003002001,0xf40ee0eb039),(0x3900a003002001,0xf50ee0eb),(0x1400a003002001,0xee0eb03910e),(0x1400a003002001,0xee0eb0391b0),(0x1400a003002001,0xeb0391b0),(0x1400a003002001,0xee0eb1b0),(0x1400a003002001,962992),(0x14900a003002001,0xee0eb014),(0x1400a003002001,0xee0eb115)]
noncomputable def s26_stB9_6 : List (Nat × Nat) := [(0x11500a003002001,975083),(0x1400a003002001,0xee0eb21f),(0x1400a003002138,975083),(0x4003002001027,0xeb01406100a),(0xa004003002001,0xeb014061),(0x4003002001027,0x2200eb01400a),(0xa004003002001,0x2200eb014),(0x211003002001027,0xeb01400a),(0x4003002001027,0xf40eb01400a),(0x6100a003002001,962580),(0x1400a003002001,963007),(0x1400a003002001,2228459),(0xa003002001027,0xeb02f014),(0xa003002001027,0xf40eb014),(0xa003002001027,0xf50eb014),(0x1400a004002001,0xf40eb039),(0x3900a004002001,1003755),(0x1400a003002001,0xf40eb1a3),(0xa004003002001,0xeb014221),(0x22100a003002001,962580),(0x1400a003002001,962948),(0xa211003002001,0xeb02f014),(0x4003002001018,0xeb01400a),(0xa004003002001,0xeb21302f014),(0xa004003002001,0x1600eb02f014),(0xa004003002001,0x1600eb014),(0x4003002001133,0xf40eb01400a),(0x4003002001133,0xeb01400a),(0xa004003002001,0x18d0f40eb014),(0x41c6003002001,0xf40eb01400a),(0x41c6003002001,0xeb01400a),(0xa1c6003002001,0xf40eb014),(0xa1c6003002001,962580),(0xa004003002001,0xf50f40eb014),(0xa004003002001,0xf50f4014),(0xa004003002001,0x1600f40eb014),(0x4003002001138,0xeb01400a),(0xa004003002001,0x2180f50eb014),(0xa12c003002001,0xf50eb014),(0xa12c003002001,962580),(0xa004003002001,0x1600f50eb014),(0x2b00300200101d,0xeb01400500a),(0xa02b003002001,0xeb014005),(0xa00300200101d,0xeb0a1014005),(0x500a003002001,0xeb0a1014),(0x500a003002001,0x12f0eb014),(0x309800200101d,0xeb01400a),(0xa00300200101d,0xeb0140ae),(0xa00300200101d,0xeb039014005),(0xa00300200101d,0xf10eb014005),(0x500300200101d,0xf40eb014),(0xa00300200101d,0xeb040014),(0xa00300200101d,0xeb014134),(0xa00300200101d,0x14c0eb014),(0xa00300200101d,0xf50eb014005),(0x1400a003002001,962721),(0x1400a003002001,1241323),(0xa00300200101d,0xeb039014),(0x319800200101d,0xeb01400a),(0xa00300200101d,0xf10eb014),(0xa00300200101d,0xf50eb014),(0xa003098002001,0xeb014150),(0x500a1ca002001,962580),(0x500a003002001,0xeb039014150)]
noncomputable def s26_stB9_7 : List (Nat × Nat) := [(0x500a003002001,0xf10eb014150),(0x13400a003002001,0xeb014150),(0x500a003002001,82255),(0x500a003002001,0xf50eb014150),(0x500a003002001,0xeb104014),(0x500a003002001,0x12e0eb014),(0xae00a098002001,962580),(0x5003098002001,0xf40eb014),(0xa003098002001,0xeb040014),(0xa003098002001,0xeb014134),(0xa003098002001,0x14c0eb014),(0xa003098002001,0xf50eb014005),(0xa00300200109f,0xeb014005),(0x13400a003002001,0xeb0140ae),(0x500a003002001,0xf50eb0140ae),(0xa003002001030,0xeb039014005),(0xa003002001030,0xeb014005),(0x14005003002001,0xf40eb039),(0x7c00a003002001,0xeb039014005),(0x7c00a003002001,0xeb014005),(0x7c00a003002001,0xeb039014),(0x7c00a003002001,962580),(0x13400a003002001,0xeb039014005),(0x13400a003002001,0xeb039014),(0x500a003002001,0x14c0eb039014),(0x1400a003002001,0x14c0eb039),(0x500a003002001,0xf50eb039),(0x500a003002001,0xeb03910e014),(0x500a003002001,0x1480eb014),(0x500a151003001,962580),(0x149005003002001,962580),(0x14a00a003002001,962580),(0x500a003002001,0xeb115014),(0x500a003002001,962837),(0xa003198002001,0xeb040014),(0xa003002001206,0xf10eb014005),(0xa003002001206,0xeb014005),(0x14005003002001,0xf40f10eb),(0x500a003002001,0xf10eb040014),(0x1400a003002001,0xf10eb040),(0x500a003002001,0x14c0f10eb014),(0x1d700a003002001,0xf10eb014005),(0x1d700a003002001,0xeb014005),(0x1d700a003002001,0xf10eb014),(0x1d700a003002001,962580),(0x500a003002001,0xf50f10eb014),(0x5003002001133,0xf40eb014),(0x500313a002001,0xf40eb014),(0x5134003002001,999444),(0x14005003002001,0xf50f40eb),(0x14005003002001,1003764),(0xa003002001017,0xeb014005),(0x13400a003002001,0xeb040014),(0xa003002001017,0xeb040014),(0xa0031dc002001,0xeb040014),(0x1400a003002001,0xeb040222),(0x1400a003002001,1536235),(0x500a003002001,0xeb01414b),(0x500a003002001,0xeb0fa014),(0x13400a003002001,1359892),(0x1400a003002001,962810),(0xa0030020011cc,0xeb014005),(0x500a003002001,0xf514c0eb014),(0xa0030020011cc,0x14c0eb014)]
noncomputable def s26_stB9_8 : List (Nat × Nat) := [(0xa00313b002001,0x14c0eb014),(0xa003002001138,0xf50eb014005),(0xa003002001138,0xeb014005),(0x500a003002001,0x2180f50eb014),(0xa003112002001,0xf50eb014005),(0x500a003002001,0x1480f50eb014),(0xfe00a003002001,0xf50eb014005),(0xfe00a003002001,0xeb014005),(0xfe00a003002001,0xf50eb014),(0xfe00a003002001,962580),(0x500a003002001,0x1770f50eb014),(0x1e200a003002001,962580),(0x1400a003002001,2240747),(0xa003002001074,0xeb014006),(0x3198002001074,0xeb01400a),(0xa003002001074,0xf10eb014),(0xa003002001074,0xf40eb014),(0x1400a003002001,0xf40eb20303d),(0xa00300200103a,0xeb03d014),(0x600a003002001,0xeb20c014),(0x600a003002001,0x1660eb014),(0xa003002001030,0xeb03903d),(0x3d00a003002001,0xf40eb039),(0x3900a003002001,1466603),(0x3d00a003002001,0xeb03910e),(0xa003002001224,0xeb03d014),(0x1400a003002001,0xf40eb1a303d),(0x14900a003002001,0xeb03d014),(0x3d00a003002001,962837),(0x1400a003002001,962950),(0xa003002001206,0xeb03d014),(0xa003002001017,0xeb03d014),(0xa003002001133,0xf40eb03d014),(0xa003002001133,0xeb03d014),(0xa00313a002001,0xf40eb03d014),(0x1400a003002001,0xf40eb225),(0x1400a003002001,963110),(0xa0030020011e8,0xeb03d014),(0xa0030020011e8,0x1660eb014),(0xa0031e9002001,0x1660eb014),(0x1ea00a003002001,962580),(0x1400a003002001,963111),(0xa003002001228,0xeb014006),(0xa003002001228,0xeb039014),(0xa003002001228,0xeb02f014),(0x1400a003002001,0x20517a0eb039),(0xa00300200103a,0x17a0eb014),(0x1400a003002001,0x17a0eb092),(0xa003002001030,0x17a0eb039014),(0xa003002001030,0x17a0eb014),(0x1400a003002001,0xf417a0eb039),(0x1400a003002001,0x14c17a0eb039),(0x3900a003002001,0xf517a0eb),(0x3900a003002001,0x16617a0eb),(0x1400a003002001,0xeb039140),(0xa003002001206,0x17a0eb014),(0xa003002001229,0x17a0eb014),(0xa003002001018,0x17a0eb014),(0xa003002001133,0x17a0eb014),(0xa0030020011cc,0x17a0eb014),(0xa003002001138,0x17a0eb014),(0xa0030020011e8,0x17a0eb014),(0xa00304a002001,962580),(0x1400a003002001,963114)]
noncomputable def s26_stB9_9 : List (Nat × Nat) := [(0x1400a003002001,2273515),(0xa00300200103a,0xf50eb014),(0x1400a003002001,963116),(0xa003002001138,0xeb014006),(0x22d00a003002001,0xf50eb014),(0x3131002001030,0xeb03901400a),(0xa003131002001,0xeb039014),(0xa003002001030,0xeb039014132),(0x13200a003002001,0xeb039014),(0xa003002001030,0x1410eb039014),(0x1400a003002001,0x1410eb039),(0xa003002001030,0xf40eb039014),(0xa003002001030,0xf50eb039),(0xa003002001030,0xeb10e014),(0xa003131002001,962580),(0x13200a003002001,962580),(0x1400a003002001,1315051),(0xa003002001030,0xf40eb014),(0xa003002001133,0xf40eb039014),(0xa003002001133,0xeb039014),(0x1400a003002001,0x18d0f40eb039),(0x1400a003002001,0x14c0f40eb039),(0x3900a003002001,0xf50f40eb),(0x3900a003002001,1003764),(0x1400a003002001,0xf40eb03910e),(0x1400a003002001,0xf40eb0390f9),(0x1400a003002001,0xeb0390f9),(0x1400a003002001,0xf40eb0f9),(0x1400a003002001,962809),(0xa003002001138,0xf50eb039),(0x3900a112002001,1003755),(0x10e00a003002001,0xf50eb039),(0x10e00a003002001,1003577),(0x11500a003002001,1003755),(0x1400a003002001,0xeb1f103910e),(0x1400a003002001,0xeb1f1039),(0x1400a003002001,0xeb10f039),(0x1400a003002001,0xeb0fc03910e),(0x1400a003002001,0xeb0fc039),(0x10e00a003002001,0xeb039115),(0x1400a003002001,962812),(0x1400a003002165,235),(0xa1f2003002001,0xf50eb014),(0xa151003002001,0xeb02f014),(0x1400a003002001,962905),(0x14900a003002001,0xf50eb014),(0xa00300200115b,0xeb115014),(0x11500a003002001,962607),(0x1400a003002001,0xf40eb115),(0xa00300200115b,962837),(0x11500a003002001,963026),(0x11500a003002001,962950),(0x11500a003002001,962905),(0x11500a003002001,999659),(0x3198002001018,0xeb01400a),(0xa003198002001,0x1600eb014),(0x3198002001133,0xeb01400a),(0xa003198002001,0xf50f4014),(0x3198002001138,0xeb01400a),(0x31d3002001206,0xf10eb01400a),(0xa0031d3002001,0xf10eb014),(0xa003002001206,0xf10eb0141d4),(0x1d400a003002001,0xf10eb014),(0xa0031d3002001,962580)]
noncomputable def s26_stB9_10 : List (Nat × Nat) := [(0x1d400a003002001,962580),(0x1400a003002001,963030),(0xa003002001206,0xeb02f014),(0xa003002001206,0xf40eb014),(0xa003002001206,0xf50eb014),(0xa003002001018,0xf10eb014),(0xa003002001133,0xf10eb014),(0xa003002001138,0xf10eb014),(0xa003050002001,962580),(0x1400a003002001,1839339),(0x1400a003002001,0xeb22e02f),(0xa003002001017,0xeb02f014),(0x1400a003002001,0xeb22202f),(0xa00300200104d,0xeb02f014),(0x1400a003002001,0xeb22f02f),(0xa0030020011fa,0xeb02f014),(0xa0030020011fa,0x1600eb014),(0xa0031fb002001,0x1600eb014),(0x30fd002001133,0xf40eb01400a),(0xa0030fd002001,0xf40eb014),(0x1da003002001133,0xf40eb01400a),(0xa1da003002001,0xf40eb014),(0xa003002001133,0xf40eb1db014),(0x1400a003002001,0xf40eb1db),(0xa003002001133,0x14c0eb014),(0x313a002001133,0xeb01400a),(0xa003002001133,0x1620eb014),(0xa003002001133,0xf50f4014),(0xa003002001133,0x1600eb014),(0xa0030fd002001,962580),(0x1400a003002001,963035),(0xa003002001133,0xf50eb014),(0xa00313a002001,0x18d0eb014),(0x1400a230002001,999659),(0xa0030020011cc,0xf40eb014),(0xa00313a002001,0x14c0eb014),(0xa1fd003002001,0xf40eb014),(0x1400a003002001,0xf40eb0ff),(0xa00313a002001,0xf50f4014),(0xa00313a002001,0x1600eb014),(0xa003002001231,0xf40eb014),(0xa003002001138,0xf40eb014),(0xa003002001138,0xf50f4014),(0xa003112002001,0xf50f4014),(0xa0030020011fa,0xf40eb014),(0x3137002001138,0xf50eb01400a),(0xa003137002001,0xf50eb014),(0xa003002001138,0xf50eb014146),(0x14600a003002001,0xf50eb014),(0xa003002001138,0x2180eb014),(0xa003002001138,0x1660eb014),(0x3112002001138,0xeb01400a),(0xa003002001138,0x1480eb014),(0xa003002001138,0x1600eb014),(0xa003137002001,962580),(0x14600a003002001,962580),(0xa003112002001,0x2180eb014),(0xa0030020011e8,0xf50eb014),(0xa003112002001,0x1660eb014),(0xa232003002001,0xf50eb014),(0xa0fb003002001,0xf50eb014),(0x19100a003002001,0xf50eb014),(0xa003112002001,0x1600eb014),(0xa003002001165,0xf50eb014)]
noncomputable def s26_stB9_11 : List (Nat × Nat) := [(0x1400a003002165,1003755),(0xa0030020011fa,0xf50eb014)]
noncomputable def s26_st9 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s26_stB9_0
  | 1 => s26_stB9_1
  | 2 => s26_stB9_2
  | 3 => s26_stB9_3
  | 4 => s26_stB9_4
  | 5 => s26_stB9_5
  | 6 => s26_stB9_6
  | 7 => s26_stB9_7
  | 8 => s26_stB9_8
  | 9 => s26_stB9_9
  | 10 => s26_stB9_10
  | 11 => s26_stB9_11
  | _ => []).getD (i % 64) (0,0))
noncomputable def s26_hB9_0 : List (List Nat) := [[0x1006005002007008,0xb00900100a00c,0x146c004e25a,320155],[0x100600200501500d,0x900101d01b017,0x1938000060e,0x138b40000068f,0x14540000711,0x138c640000118,0x138a68000041a],[0x100b00400500d003,0xe00a01c00201a,320198],[0x101000700d020022,0x1101302100c002,0x1518004e245,0x138a1c004e306,0x35000008ce,0xe540000194,0x1a600000295,0x138d640000919,0x480000015d],[0x101d00500200c014,0x2702801801a01b,0x105c000070e],[0x101400200702200c,0x6001029013011,0xf38000038d,0x138e4c0000491,0x28500000154,0x36c0000117,1051],[0x100202800500800c,0xb003006007011,0x138f60004e385,0xd8c000011f,1315],[0x101900301800d006,1,0x139144004e410,0x139360004e493,320795],[0x2100c01900d006,0x139238004e544],[0x101902102f006008,0xd02e034,0x13972c004e58b,0x7d45c004e615,0x139a68004e658,0x139c6c004e6db],[0x1900300d006,0x139e3c004e74e,0x13a040004e7d0],[0x103a01d01800600d,0x2103402f01900c,0x7d760004e854,0x139c68001f5d9],[0x103602b03500d004,1,0x13932c004e88a,0x13a134004e60c,0x13a448004e8d0,321874],[0x2e02103c00d006,321925],[0x103e03400300600d,4129,0x139940004e9ce,0x13a85c004e8d5,322138],[0x2104104000d006,322135],[0x100602101302200d,0x3402e03c,0x139a3c004e50e,0x7d944001f5d0,0x139c44001f491,0x13a550004e914,128152],[0x1042006005007008,0xb033009001011,0x13aa6800005d5,0x13ab6c000051b],[0x101d01801b005015,0x900101a017006,0x13ac40000064e,0x14540000711,0x13ab68000041a],[0x100b00400501a003,114697,322321],[0x1012010007020022,0x6003021005013,0x114c004ea92,0x13ab500000553,0x425c0000cd7,0x7da640000698,0x480004eb59],[67149827],[0x1031006021005008,0x4400b00a045009,0x13af5c004eb97,0x13b168004ec18,0xd6c001f6db,322715],[0x100900300d006005,0x1400b00a047,0x13b440004ecc7,322896],[0x101801b00600500d,0x1400a045009048,0x13b6600000698,0x4968001f5d9,0x13b268000085a],[0x4a014004003,322571],[0x101301202202100d,0x504404c00e04b,0x7d740004ec4f,0x7d244001f651,0xa58004ec91,0x145c00002d7,0x13b7600000918],[0x100901800b006005,0x1400304d007],[0x101a00600b00500c,0x9015018011003,0x194c000028f,0x10600000755,0x146400001d8,323098],[0x101a01d01400500c,0x3002028018006,0x1b38000028d,0x105c000070e],[0x1013014011022007,0x104e024012021,0xe34000018b,0x13b94c00003ce,0x550001f654,0x36c0000a14,1051],[0x100c006005011008,0xd003007014028,0x1a54004ee52,0x47c004ee98,323298],[0x1021013014022011,0x4e01a006012024,0x7d960004eed7,344],[0x103004700d014004,0x4f00900a,0x13bd50004ef0d],[0x100f00e00b014007,0x200a003022024,0x11280000049,0x934000134c,0x47400000110],[0x101803b02400d004,0x1a04700301400a],[0x100a01a01100800b,0x4d00300d014,0x13be68004ef0e],[0x101404701100400b,0x1a00a003],[0x102201a01101400b,0x50003024,0x13be40004ef4c],[0x1015006011005008,0xa052009003021,0x13bf680000519,323610],[0x100d02800c007008,0xa00e011006001,0xb44004f050,1307],[0x101901801500d00c,0x100300202801d,0xa34000018c,0x1068004f091],[0x100400700d00c022,0x3402102405500a,0xe3c000018e,0x564400003d0,0x10780000159,0x157c000045f,0x7d9800000620,2592],[0x103100500700c008,0xd00b05800a006,0x7dd88001f747],[0x1011006005007008,0xc028031021,0x7dd88001f754,128867],[0x1021006031005008,0x28033014042,0x13c344001f711,0x13c46c004ee95],[0x101102800800700c,200792,0x7d438004e589,0x7dd44004f14e,0x7de60004f191,0x13c86c004f1da],[0x1033031042058008,0x5301404705d028,0x139720004e3c5,0x13ca38004f24c,0x13cc4c004f2ce,324436],[0x100c01503b007008,0x601406606500d,0x193c004e60a,0x13cc48001f792,0x7df5000002d3,0x1858004f394,0x46c0000159,0x13cf7c0001a1f,0x13d188004f41f,0x28880000da2],[0x106a012013011007,0xa006017055020,0x7da18001f744,0xf38004e689,0x7dd3c004ec4e,0x13c73c004f10f,0x13bb40004f34f,0x5240004ef90,0x2444001f691,0x13cf5c004f495,0x13d364004f417,1306],[0x100800500700c011,0xe00602800d00a,0x13d430004e6ca,0x7db4000003d0,0x13c84c001f753,0x3670004f55b,0x13d38000005de],[0x101501102800700c,0x106b002016020,0x3938004e709,0x13b23800003ce,0x13d744004f591,280],[0x1006021018005014,0x65009002017,0x139e3c004ecc8],[0x100301801400500d,0x47009002017006,0x139e28004e749,0x4f40000064f,0x13d8640000113],[0x1018011014007005,0x201706d055006,0x139f24001f645,0x934000004b,0xf38000028d,0x4d3c004ed0e,0x13d940001f650,0x13da400000910,0x85000000d0,0x13d85c004f6d6],[0x1006017018005014,0x4d01900a009,0x13a020004f704,0x13dd34004ed4c,0x13df48004f78d],[0x100a01100700400d,0x1800b00e065005,0x13db5c0001b93,325144],[0x101b01d00501500c,0x1a00a01c00600d,1568],[0x101b01a00501d00c,0x6015055018014,1806],[0x101c01d01800501b,0x3602801a055006,0x13e040001f690,128667],[0x101c01b01501a00c,163860,325710],[0x100301d01b01c01a,0x400105500200a,0x4730004f88c,0x938000134d,0x13e34c0000a0f],[0x101400400500c00d,0x1501d00b00a007,0x2138000018c,0x1940000038f,0x1a500001c12,0x65880000420,5474],[0x100401d00d014015,0x1701900500c,0x13e34c004e84a,325908]]
noncomputable def s26_hB9_1 : List (List Nat) := [[0x100700500c014015,0xe01202301000a,0x1e40001f5ca,0x7da4c001f5d0,0x7da500000693,0x55580000914,0x187400004dc,2595],[0x102c00e00d007008,98315,325971],[0x102c00e02200d007,0x1806500b,326036],[0x102201501300700d,0x1011065003002,0xe34000018c,0x13e74400003ce,0x7da54004fa11,0x28540000155],[0x100d074030015004,479297,0x13e93c004e889,0x13ea54001f7d3,0x13ec68004fad9],[0x100a067074030004,0x4d009001,0x13ee34004fb4b,0x13e444004f390,0x13f050004fbd4],[0x101400c01d01500d,98329,0x13f150004fa93],[0x101302200d014015,0xf01a010007004,0x13ef4c004e90a,0x13cf58004fc94,0x18640000818],[0x1036014013015022,0x3c00f052076065,0x13eb40004e949,0x13f344004fc10,0x13d04c0001a13,0x46c001f655,1051],[0x101400701502200d,0x1803600b01a,0x13f450004fb13],[0x102400d00c007022,0x20021023010013,0x11180001543,0x1238000054d,0x785000012d4,0xf580000395,0x7da6c00002d8,128669],[0x1024013021007022,0x1101505502004b,0x1264001f695,0x7d974001f69b,128669],[0x103604b013021022,0x4e028005012024,0x7da38001f64e,0x7da60004eb52],[0x1011022015007024,0xa014079,0x13f35c004fd4e,327064],[0x104e078079022024,0x900100200300a,0x13f730004e342,0x143400011cc,326803],[0x107a010012007020,0xf022006048021,0x13f824001f687,0x7d944001f64b,0x7d94c0001b52,0x7d9500000693,0x5500000914,0x7d95800004d6,0x11600000517,0x7d97c004f49b,0x7d9800000620],[0x101402300c015007,0x2401100f00a00e,0x7d228004fe47,0x7da4c001f490,0x13fa50001f694,0x39700000818,0x227400004dd],[0x100e01500d022007,0x1302001100f,0x13fb50004fd93,128600],[0x100200301900600d,0x9004021,0x13fd48004ff11,0x13ff50004ff93],[0x102103b00301a006,0xa00207c07b00e,0x9340001f4c,0x140044004ff50,327764],[0x105202103b003006,0x1400207f07b07e,0x938000200c,0x13fe44000194f,327763],[0x100201902100d006,520195,327832],[0x100304701900600d,0x1400a081002021,327892],[0x103b07c01a021006,0x1900b00f031002,8155],[0x100f03100b007006,0x303b00202104d,0x1a38000028d,0x47400000110,0x14500050111],[0x100302101a00600d,0x7f037014002048,0x14053c000064f,0x140740005018f,0xb500000914],[0x104803b07e021006,0x1907f01501e002],[0x108308001e006015,0x303b00200a053,0x444000194f,0x4d4c00011d1],[0x106502100e01900d,0x700a003002004,0x2c40004ff4b,0x65000011d0,328219],[0x105206503b01900d,0x84004015047006,0x3180000086,0x13fc240002149,0x7f30005000a,0x140238004ff8c,0x7d944005010f,0x30440001211,0x140a640050251,328218],[0x104c02301a00e021,0xa078006056052,0x3180000401,0x140130004ffc9,0x73c00500ce,0x7d9440000550,0x24440001211,0x74400502d1,0x28540001351,0x19600050297,328216],[0x104700401900600d,0x100904f003002,328468],[0x104700e01a00603b,0x908100204f003,0x75800021d5,0x15600000657,859],[0x104705200600d03b,0x9004081003011,0x155c0002213,0x4f680000518],[0x100200401900e00d,0xa00908804f047],[0x100204700401900d,0x1408704f052,328530],[0x100300b00d008007,0x100200e047019,0xa34000044a,1300],[0x101d04701901500d,0xa053001003002],[0x100a04f02200e00d,0x2304705205604c,0x140c200000106,0x593000500c9,0x9440000690,0x7580050354,0x155c00002d7,0x196000014d7],[0x103100c005002008,0x300700a00d00f,0xb60000024e,0x140f6c005039a],[0x100c00b005002008,0x701100300a031,0x525c0000251,0x15640000359],[0x101900800d006007,0x9001003002031,0x141054000028e,0x4d580002296,0x2d5c001f497,0x14115c0000317,0xb6000011d7,0x1413680050498,328987],[0x100b04d00a007006,0x100900203100f,329041],[0x103100b007006011,0x805807e04d03b,0x944000004a,0x1e4c0000291,0x14680050495],[0x100a00b00d008007,0x901100e04d002,274],[0x101901100b00800d,0x8c05201400200f,0x1415240050408,0x141230005010a,0x4d600050597,0x53640000559,0xc68001f49a,0x1417680000c1a,0x476800001da],[0x100f00b00e00a007,0x901104d052023,0x140e08004e240,0x14164000504c7,0x144c0000093],[0x100d00800700c00b,33595409,329235],[0x104c00b01500e007,0x1100202304d00f,0x140f08004e280,0x1280050507,0xa3800000ce,0x44400014d0,4561],[0x108301900500200d,0x308d009048015,0x141a640050657,328666],[0x101500200d00500c,0x1d00308301a00e,0x194c000024f,0x141b640000115,666],[0x100904701500600d,0x53014019,0x141d600050714,0x1414680050799],[0x108303b01a006015,0xf00d00900e00a,0x716800014d9,4954],[0x108001e053006015,0x8f00903b002083,84],[0x108f01901500e00d,0x5300700a009065,0x47680000b1a],[0x101d05301901500d,16386,329479],[0x101e05304c00e015,0xa00902300201a,0x141a08004e300,329607],[0x100b00400500d003,0xe01a00a08d002,329286],[0x100c00200f07800d,0xe03b00302200a,0x141a180050385,0x565c00503c7,0x4740000159,0x141f800000920],[0x100b00400500c003,0xd00a002,329414],[0x100408501904700d,50573439,0x141010004ff01,0x1420640050705],[0x100700204700d006,36941,327489],[0x107f01a00b00600d,0xe00300a004002,329796],[0x105300204700d006,40969,0x141210004ff81]]
noncomputable def s26_hB9_2 : List (List Nat) := [[0x100e00c00600700d,0xa004003021056,0x140c0c004ffc1,0x14131400500c4,0x14141c0050786,0x2480005081c,329888],[0x100603b00d01501a,0x8700f011003004,0x1415100050001,0xb180050105,0x185c000030e,0xe8000002a0,0x8a880000da2],[0x107f00e00b00600d,0x300a01a002,329925],[0x100204d03b00e006,0x905301500701a,0x4600050041],[0x101106500700600d,0x2100a00e00400c,0xb180002203,0x151c00023c6,0x3b8800000d2,8162],[0x100b06501a00e00d,0x400a006002,329989],[0x100700204700e00d,0x900500305304d,328193],[0x100f02201a00d052,0x5601504f014053,0x140d0c0050281,0x1420380050584,283],[0x102402300d00e00c,0x1a05605301500a,5271],[0x107801302200200c,0xf02401a007029,0xb5400000d4,667],[0x100409700602d003,13,0x1426540050954,0x14286400509d8,0x7e16c0050a5a],[0x109800409702d003,0x5301404d00a009,0x142b440050a90,0x99500050b13,330580],[0x103405e01900d004,0x3015084014036,0x142c4800509d2,0x142f640050b95,330777],[0x702103400600d,0x1431600050a16],[0x100700e03400600d,0xa005003002099,0xf480000691,0x214c0000e93,0x1433500050c94,0x14346c000091b],[0x100303401a02400d,0x1100201400a004,0x2d48000014f],[0x3a01503400d006,0x1435640050a56],[0x108405203400600d,0x5e014003002015,0xa440000151,0x1436540000792,0x9b680050dd5,331034],[0x100300e00600d022,0xc01301500a007,0x21240000484,0x2f500001792,0x7e15800003d5,0x7e3640050b56,0x142f700050e19,0x4740050c1c,0x527c000069f,0x24800000d20,331040],[0x100300c04b00d006,0xb07100e03b00f,0x15640050e58,0x1a8c0000d1b],[0x100300400600d084,0x1100c00b01500a,0x5e440000ec9,0x24480000612,0x3c5400003d5,0x7e4640000518,0x567c0050e99,0x528400003a0,0x368800012e2,331042],[0x103600301a02400d,0x501100201400a,0x45c0000c12],[0x100c01503b04b006,0x3400b00e00f003,0x1a840050ed9],[0x103b04b01a024006,0x5e01500707800e,0xa440000151,0x143d540050f15,0x4600001497,331032],[0x100700400300d006,0x9d01500a00e024,0xc1c0001f85,0x1e540000849,0xb600001957,0x52840000459,0x5e880001c22,331042],[0x100400d024052036,0x5e014006003011,0x1e540000613,0x143e640000556,8483],[0x107e01505e00d006,0x3401401101e003,0x24800050fd9],[0x105200a006003024,0xc04b01500e007,0x21240000486,0xb5c0000795,0x1440640000458,0x788c00004dc],[0x107801503b05e006,0x3401100b00701e,0x247c0051059],[0xa004003],[0x100a03000d014004,0x4707504f009],[0x100b00f01400700a,0x1003002024022,0x4d3c000044a,0x47400000110,331921],[0x101101400b00a004,0x4704d003],[0x108c03000d014004,10,331920],[0x100c07000e00700d,0x2c006034021004,0xb6400510d8],[0x100a00301a02400d,0x11002004014036,0x540000178b,2834],[0x100400c00e02200d,0xb02c034070007,332057],[0x102402201300e00d,0x52007003002015,0x143430000268c,0x5440000690,0xf480000291,0x1446540051155],[0x100603401403600d,0x2405201501e018,0x14486400511d8],[0x105200d075030004,132,0x142e240051248,0x144730001f90a,0x144b640051293,332570],[0x1001084075030004,0x4d00a08c009,0x144e1c0051347,0x143e280050e89,0x14505000513d0],[0x100a052004024022,0x1200c00b00e00d,0x142f280000449,0x18500000d8d,0x15580000795,0x30600000517,0x1451640051418,1243],[0x1036052013024022,0x1503c08c056014,0x144b500050c09,0x1453540051495],[0x103403601102200d,0xb01501e01800e,0x1454640051318,2335],[0x102100c00702400e,0x5201500b00f006,0x1456640051558,1245],[0x107801a02202400a,14,0x7e32400515c8,0x145848005154c,0x1459600051497],[0x100207802402200a,290817,0x145b1c0051687,0x1440280050e08,0x14514c005170f,333011],[0x100700c00d02200e,0x1500b00f04b024,0x145d640051658,1244],[0x101b00500200d00c,0x2701401801a083,0xa0400001208,0xa0500000b14,0xa16c0000655],[0x100f00202200d00c,0x704b029003078,0x145e3c000038e,0xa0400000150,0xb600000114],[0x10a000503100800c,0x401a003011002,0x145f7c0051785,0x7e68800002e0,867],[0x108300300500d00c,0xb00401100201b,1696],[0x100302207800c00d,0x202300f0a100b,0x1a580000451,0x564001f997,0x2480000011d],[0x10480a001903100c,0x1100a087065003,0xa168005180e,333914],[0x10a003b04800c003,0xa40650860a1,333973],[0x10a00a4098048003,0x5301404d00a004,0x146340005180d,0xa1500051911,334164],[0x10a000d00f03100c,0x403b006003002,0x14665c00021d5,728],[0x101400303704800d,0xa04701a011019,334292],[0x104808303b01e00c,0x60030020a0014,0x4540001953,0x1468600000355,2842],[0x100700307800c00d,0x2101200f0a100a,0xe440000ece,0x5500051852,0x2c5c0051956,0x48640000798,0xa064001f9d9,0x187400021dc,0x117c000165d,0x2480000055f],[0x100303401901800d,0xa704700402d,0x146a440051a50,129563],[0x103c0a904f019031,0xa803405700800d,0x146c500051ad4,0x146d60001fb17,0x146f6c0051b9a,334875],[0x101901804800300d,81991,0x1472400051c47,335056],[0x104801901d08300d,0x150140a900c0ab,0x3460001f5d8,0x3c68001f5d9,334874]]
noncomputable def s26_hB9_3 : List (List Nat) := [[0x104f00402d03400d,0x47014003,0x146d400051d0e,335191],[0x103c04b02207800d,0x150140190a8023,0x146e3c001fa0e,0x7e744001f5d0,0x147044001f491,0x3460001f498],[0x107d00603b00f031,0xb0710870a1005,0x3640051d97,0x4b680000659,0x7ee6c0051dda],[0x100600700c03100f,0x1500b07103b00a,0x4b880051e1c,8739],[0x100600500d00303b,0x8701101500b00f,0x1479480000b12,0x18700051e93,0x487c000029e,11039],[0x100600300508300c,0xb00f00d0a100a,0x11280001f07,0x185c0000ece,0x156c00013d9,0x1a74000055c,0x1e840000b20,4834],[0x101100301404b00d,0x150470a001a03c],[0x101500603b04b00f,45063,335581],[0x101e07800f03b04b,0x40a0005006007,0xd540051dcf,0xb5c0000556,0x147d600051f18],[0x100500300c00d031,0x701501e03b006,0x8640002010,0x716800013d9,0x147e6c001fbdb,0x117400002dc,0xf8000016df,0x7f0880051de0,0xa0880002222],[0x100300c01108301e,0x2404800600d005,0x15680000618,0x1a74000051c,0x4b800051fdd,1635],[0x100603b00c01101e,0x2400300d083015,0x148074000051c,4832],[0x100700300d07801e,0x2401a04b021012,0x564c00016d1,0xf600000ed4,0xb6c000055a,0x148174000045c,0x3c7c0000b1f],[0x100600707801e03b,0xb00f00300d015,0x148274000045c,4831],[0x10ae019031005008,0x4b00b093009007,0x14836800003da,0xd6c001fc1b,336155],[0x101b08301900500d,0x1a04801501e018,0x14855c000024e,0x1486640002358,0x2c6800023da,336154],[0x10ae019005031008,0xd05604b01a093,0x7f06c00521da],[0x100d00400501a003,0x8d00900b,336209],[0x101207802200d056,0xf03b00504b003,0x1483480000b12,0x14864c0000793,0x14875c0052114,0x1a7c000011d,336416],[0x100700503100c008,0xd00b0b200a0b1,0x7f188001fc07],[0x10ae056005031008,659468,0x7f080001fc1d,0x7f08c001fc22],[0x10a00ae031005008,0x4b09300d,0x148960001fad8,336538],[0x10b20310a000800c,0xb0a10ae05600f,0x7e9240051ac8,0x14762800522c9,0x7ef60001fbcc,0x148d680052318,336795],[0x10a00930b2031008,0x530140b40ae,0x146c1c00517c5,0x14902000523c8,0x14914c0051f8a,337043],[0x100d00c005031008,0xf00401a003011,0x14936c001f99b,0xa070001fc1c,0x7f07c000091e,0x7e688005229f,130083],[0x100a01a01100800b,0x4d00300d0140bb],[0x1007031015005008,0xd00a052009057,0x149468001f7d9,337242],[0x10070bc0a205600f,0x4c0a101901205b,0x7e614001fc44,0x14611c001f986,0x13b1240051b88,0x1487380051dcc,0x544000028e,0x7f0580052591,0x7e65c0052356,0x525c00002d7,0x149760001f998,0x1498600000918,0x149964001fc19,337562],[0x100800d0050a000c,0x3100703600f00b,0x7db280051bc9,0x149b30001fb8b,0xe40000220d,0x1a40001fc10,0x7f05c00013d7,0x30600052717,0x7f06c000285a,0x148e70001fc1c,0x7f074000029c,0x1978001fc1e,0x149980001fc20],[0x10140a006e08800d,0x4703c0bf01a011,0x35c0000296,0xc0680000659],[0x10160380a000f00c,0x70c100205601e,0x13b2240051c08,0x45400000cc,0xb5c001f497,0x149d600000557,337816],[0x101801904800500d,0x1404700600303b,0x13b3280051c49,0x21640051e94,0x886c000045a],[0x100204701900500d,0x88087048009018,337876],[0x104801900f00500d,0x18008009088007,0x13b4240051c88,0x147a2c0051e4a,0x6e580000114,0x4d580003016,0x14a05c001f497,0x14a15c0000917,0xb6000000d7,0x149a680052898,2203],[0x104801801900500d,0x4d009088014,0x13b5200051cc7,0x14a44800528c9,0x14a64c0052952,337556],[0x100900d01100b005,0x1400304d007],[0x101101504800d005,0xa009014,0x14a63c005288f],[0x108805602200b00d,0xe00f03b048011,0x149a4800527d0,0xa780000159,2336],[0x101b08300500d00c,0x1a00a048015],[0x101100d00b00500c,0x908301400301a,0x1854000028f,0x14a7680000559],[0x101a08300c00500d,0xb024004003011,0x1b7c001f5db,0x7d28800012e2],[0x101a08300d00500c,0x1901b0a1018048],[0x104808301b00500d,0xa00a101a018,0x14a85c001f5d7,128475],[0x101908d01b00c01a,655389,338505],[0x108301d01b08d01a,0xa00a100200a003,0x14aa200000048,0x147f280052ac8,0x4d48000010f,595],[0x100500a00d00c01e,0xaf01101200b00f,0x7d728001f5c9,0x483800012cd,0x5b440000390,0x7d7700000619,0x7d774000069c,0x1574000091d,0x198c0000b1f,10275],[0x100308300c00500d,0xb02400401101a,0x1b80001f5dc,0x7d28400012e1],[0x101b08300d00500c,0x300201401801a,0xa38000120a,0x2c640002356,0x19680002819,10331],[0x101102400307800d,0x2200b00400501a,0x7e648001f5d0,128147],[0x107804b02200f00d,0xe007003024012,0x564000524cf,0xa0400000150,0x450001f5d1,0xb600003117],[0x100301102407800d,0xf00400501a0a1,0x7d250001f992,0x227c00002de],[0x100f00e00b014007,0x200a003022024,0x11280000049,0x934000134c,0x47400000110,12689],[0x102207800c00f00d,0xe04b0230a1007,0x7e664001f997,0x248000002df],[0x102100700d07800f,0x5603b02400e04b,0x156c00002db,0x14ad740052b1c],[0x100e00702200d056,0xf03b04804b012,0x7e720001f987,0x7d92c001f9ca,0x2c480052b90,0x1e4c0052692,0x18740052597,0xb7c000029e,0x7e680000055f,0x5800000920],[0x100d00a00c00700f,0x5600e07804b038,0x7d2240052bc7,0x2264001f48a,0x156c00002db,0x2470001f49c,0x14b074001f49d],[0x101200f07802200d,0xa102401e05604b,0x7e650001f992,1241],[0x104b01207802200d,0xc40a0005024013,0x14883c001f98e,0x7d74400525d0],[0x10780c902200f024,30,0x14ac300052c49],[0x10c40780c9022024,0x900100200300a,0x14b22000507c1,0x1481280052cc8,0x1448005260d],[0x104700400c00a003,0xcb053014,0x14b5440052d0f,339347],[0x100300c01100b00a,0x3004d03600d014],[0x100400a00300d015,0xb01901408400c,0x21380000ecc,0x24480000451,0x8c5c0000154,0x48640052d97,0x596c0000d99,0x780000159f,130210],[0x101803402100c00d,0xa02f006,339423]]
noncomputable def s26_hB9_4 : List (List Nat) := [[0x100300c01100500d,0x700400b00a006,0x14b9400052e08,0x14bb480052e91,339743],[0x100c01500a01d00d,0xb021006003005,0x14300000600,0x4640000657,0x1a6c001f5db,0x1a740000d1d,0x998800001e0,339810],[0x103601501100d004,0x3019014084034,0xce5c0052f93,339930],[0x100400d0cf02d003,0x9700c021,0x14be54001f5d1,0x14c1680053018],[0x100900a00400c003,0xcf053014002,0x14c24c0052f0e],[0x100301a00d01100b,0x3402d00a004014,4950],[0x101801400603400d,135189,0x14c388005305b],[0x102103401501100d,0x300200a084006,0x7f344000050a,0x1e4c0000151,0x14c46800001d8,340314],[0x101500d00a006004,0x2107e01e00c003,0x2448000150c,0x7680000154,0x816c0000edb,0x187400002dc,0xe80000045d,6050],[0x100c00a003015011,0xb01e00601a005,340384],[0x107e00600c015011,0xa03401e003,340448],[0x100301500400d011,0x1e01a03b036014,0x848c0053220],[0x107e00600d015011,0x1401e01a003,340576],[0x100300c01100b00a,0x4d00d014018],[0x103b00301400c004,0xb00a00d],[0x101501a00b00500c,0x1900908301d011,0xa680000615,218],[0x100b00400c005003,0x1a00900a],[0x101800300b005011,0x19014006,0x14ba480052e09],[0x101100b01800500d,0x9014002004003,0x14ba240052e48,0x195c00001d6],[0x100a00b04d007005,0x1901100901400f,0x36440052ec7,146],[0x301100c00b005],[0x100701801100b005,77],[0x100c01a00d004015,0xa018019011005,0xb74000050b,340639],[0x101a00b00500c00a,0x8301d011],[0x101d01a01b00c00a,0x9003047004001,0x14cb240052f47,0x14c6280053309,0x14ca440053350],[0x101101401503600d,98363,0x14cf80005339f],[0x101101d00c01500d,0xa018019,341024],[0x10d100d030015004,0xc607500c,0x14bf20001fc87,0x14ce30005344a],[0x100a0300d100c004,0x2009001084,0x14d3240053489,340490],[0x100a03000d014004,0x470090d204f],[0x100200301400600c,0x6503b009,0x14d53c005350d,341392],[0x100200301400600d,16417,0x14d734005354c,341522],[0x103b01100300b006,0xa00207c021014,0x14d634005364c,341520],[0x100a08401400600d,0x47009003002021,341645],[0x100f01400b007006,0x3b00202104d078,0xa34000024d,0x47400000110,212],[0x100a03b00d00600c,0x9003002004011,0x143c005354a,0x5e680000859,2331],[0x100a00b01100600c,0x9003002031008,0x14d7240053508,0x14d62c005364a,0x73c005368e,0x1440000134f,3799],[0x109d00400b00d011,0x1400a065003002,0x4740005360b,0x6500000692],[0x101a00200d01400c,0x4f00a027030004,0x14dc4000536ce,341844],[0x101101400b00200c,0xf00701a00a027,0x294c005378f],[0xb05e00200d00c,341699],[0x1401100200c00b,0x14de100053703],[0x5e00300d00c],[0x100a00301100c00b,16386,341827],[0x100200500c01400d,0x1d00a0270d401a,0x154c0000612,13657],[0x103a09701d01400d,0x2102d01b002083,0x1a6400537d3],[0x107501d01a01400d,0x3001b00200400a,0x154c00009d1,0x24680002319],[0x101400200d00b00c,0x300d601a004011,0x14dd40005380f,0x29580053853,4567],[0x100405e00200d00c,11,341698],[0x100800201100c00b,0xd030004,0x14e0140053702,341830],[0x101100400c00200b,106509,342084],[0x101a01100c00d00b,12290],[0x100d0cb05901400c,0x470d6003004002,0x7d94c0053890,0x304c0001213,0x64c00538d3,0x4f500000293,0x14e55c0053914,342425],[0x100200404701400d,17100803,342477],[0x101a01104f01400b,0x8404700a07c087,0x41400000c3,0x14e4400053a0f,0x715c00001d6,859],[0x100200404700d00c,0x1400905e087059,2324],[0x100401a03001800d,0x60d6014005047,0x4f2c0053a47,0x14ea40000008e,0x19680000399],[0x104f01100800b00c,0x1a01400400200d,0x14e7200053887,0x14e8280053689,0xd23c005390b,0x7db5c00011d4,0x14eb5c0000c17,0x75c0053b17,0x19600000297,0x14ee6c0053b5a],[0x100401a01400d00c,0x4f00a00201d019,342938],[0x101a00401100b00d,0x1400a002047,342342],[0x102200e00b00700d,0x11047001002003,0x9340053986,0x1a38000028d,0x3c5000003cf],[0x101a01101400b00d,0x1e023004022024,0x14ed3c000028e,0x14ee440003591,0x4f5c00013d4,0x3c600000f17],[0x1401100200c00b,0x14e00c0053782],[0x101100c00200d00b,26,342083]]
noncomputable def s26_hB9_5 : List (List Nat) := [[0x100201400d00b00c,0x7029022003011,0x1334000048c,0x53c0053bce,0xe44000350f,0xf540000113],[0x101100a01400700c,0xb04d00f006001,0x14f1500053c0f,0x14e65c0053c96],[0x100602201400700d,0x207800c05600f,0x12c00000c5,0x14f33c000044c,0x45000025d0,0x4d5800035d6,0x2d5c001f497,0x475c0053d17,728],[0x100f00e00b007014,0x1102900207804d,0xa30000158b,82],[0x100700f00a00d00c,0x1904d02403b056,728],[0x100204d00b00700c,0xa00f00e011009,0x145e08004e380,0x14f0180053bc5,0x14f5440053cc7,1300],[0x105600e00b00700c,0x201100601a,343431],[0x101a01101400b00c,0xf00700a029],[0x102200e00b00d007,0xf01a01104d002,0x4480053c86,1300],[0x101100f01400b00d,0xc01a015022004,0x14f5380000086,0x753c000064f,0x29600000c18,0x3c6400001d8,0x3c68000091a],[0x100501100c00800b,0x400300d0020d4,0x14f77c0053bc4],[0x101d00d01400500c,33570819],[0x101401100d00b00c,0xd5013023012022,0x344000054a,0x1a540053dd3,341],[0x100200b00500c008,12337,343579],[0x300a01100c,0x14e20c0053501,343044],[0x100600200a00d00c,0x1400b047,341313],[0x100600200a00c00b,0x1400401104d,0x14e40c0053581],[0x100b00700a01100c,0xda004003059065,0x14f2140053944,342406],[0x100301a00603400d,0x11056047097004,343618],[0x100600c00d008011,0x4f02f00700b097,0x14e70c00535c1,0x14f3140053684,0x34c0000c4a,0x5e5c0000696,0x347c000011c,343711],[0x100204701a00d00b,0x1401104d006,341505],[0x100b03b00a00600c,0x305608704f00d,0x157c000011c,0x1a8c000359f],[0x103100a01100c00b,0x304d00601a,0x14e80c0053641],[0x100d00a00c00800b,0x304d047011002,1307],[0x305e00d00c],[0x100900a01100c00b,196610,0x14fc0c0053ec1,343875],[0xdc01100a00c00b,343963],[0x100d01a00801100b,0x3000400c04f075,0x14ff7c0053d44],[0x100a01a00c01100b,81959,0x7e6240053b43,0x14ff5c0053dcb],[0x104d01100a00c00b,196616,343948],[0x100200a01100c00b,16387,342915],[0x100201a01100d00b,3],[0x101501101400b00d,0x2402200f01a004,0x4f0c0002302,0xd6540053fd3,0x30640000798],[0x10150d403101100c,0x19003021048,344087],[0x100208100300c00d,0x1500a006018,344152],[0x101501103100b00c,0x60030020d401a,0xf540000113,0x1502680000359],[0x10d402400c048003,0x8e00d0d5,0x7df6800540d3],[0x100a0d404800d003,0xcb00204d047004,0x1505500054110],[0x100400b01500c00d,0x2100a00709e003,0x5480000451,0x485c0000394,0xd56400023d7,0x5974000065d,0x65880000521],[0x100c00400d014015,0x48005019003,128984],[0x100d01402400c015,0xe01200300700a,0x5500054011,0xb5c00004d5,0x48640054158,0x1874000159c],[0x100d00b015031008,0x500c006007003,0x45c0000611,0x7ef6c0000d1b,0x150674001f79d,0x218000016df,130338],[0x101400500c01500d,0x34004003006,344540],[0x301401500400d],[0x100609e01100b00d,0x3007099005015,344602],[0x109702d00400d003,224,0x15095c001f790],[0x100900a00400d003,0x201404d0e0,0x150634005428c,0x150b4800541ce,344852],[0x100300701401500d,0xb00401805b01a,0x3474005431c],[0x101500600400d00c,0x7c00a08100300b,0x5e44000150e,0xf640000152,0x186c00013d9,0xe800000edd,0x878800007a1],[0x101a01101500b031,0xe100a00505e006,0x35800003d5,0x71600001497,344922],[0x100a00600701500b,0x7100f03403100c,344994],[0x104b00600d01500b,0xf01a007,345058],[0x100500c00d015011,0x7052008006003,0x3b600000796,0x15107c00002dd,1312],[0x101100c00d00b008,0xa007003,345178],[0x100b00503100c008,0xa01500d007,128863],[0x101901100d008015,0x5200501400400c,0x7df7c00002dd,0x3680001f7e0],[0x101201301105200b,0x9100a01502401a,0x14f710001f743,0x5b200054007,0xf500000151,0x15135c0054496,0x76c0000518],[0x100700d00501100b,0x800e01a00a00c,0x305c001fbd6,0x7df6400003d9,0x151270000245a,13601],[0x1005011015031008,0xd00b00c05201a],[0x10110d400b00800c,0x1a03100d,0x150d24001fd08,0x151428001f74a,0x15154c001fbd3,0x151360001f7d5],[0x1503100500d008],[0x10e30d400300800d,0x470d5001031002,0x1516240053e05,0x15102800545c9,660],[0x100301401800500d,0x19015009],[0x101101400b00500d,0x1809100300a007,0x944000020f,0xf540000552,0x4d600052895]]
noncomputable def s26_hB9_6 : List (List Nat) := [[0x100909101400500d,0x4d0e401901800a,338321],[0x100b011031005008,0x90070030e3015,0xd5600001497,857],[0x102405300201500d,0xd80e501e],[0x103b04800a00300c,0x2400d006,0x7f580001fa07,130402],[0x10590a004803b00c,0x860810020a40a1,0x4f500002612,0x1518600000355,0x1468000221a,345690],[0x100604800a00300c,241677,0x7f580001fa04],[0x100d02404801500c,0x830020d40030d5,0x1300002389,0x1e48000018c,0x5b600000295,0x1519600000658],[0x100b04800c00a00d,12290],[0x101500a01901408c,0xd00600307500c,0x151810001fd44,0x7f51c001f7c7,0x7f2380054647,0x98680002151,0x4874000169c,130397],[0x104f08600d002047,0x30a40010590a0,0x144c0000292,345748],[0x100b04d00700200a,0x400c01100108b,0x151b4400011d0,1300],[0x100a05300200d015,0x30d401e00108e,0x47440000111,4947],[0x104700400c00a00d,0x300b019002],[0x101907f00204700d,0x8c003085075014,0x485400546c4,0xa680054719],[0x100702300d00c00a,0xf04c02405a04d,0xb140054683,0x53140000545,0x3440001e0e,0x151c5c0002591,9752],[0x1066019075015011,0x3100c087024065,0x2130001fc86,0x3c3c000050f,0x151d5c0002317,0xa600054797,472],[0x102401106a00700a,37096,0x1500100051842,0x15203800547ce,0x151e400054750],[0x102401100f00b015,0xa07501a03b00d,0x7d21800021c2,0x31180000306,0x6300001988,0x7600000113,0x1521680000c1a],[0x1075037048024014,0xc03600d0590ed,0x304c001fc84,0x8c6400013d4],[0x103600a03001400d,0x90ed003002047,0x75340000dcd,275],[0x100b00f01400700a,0x100300202404d,0x112800519c2,0x47400000110],[0x101401100d00b00a,290820],[0x100600a00206500c,53252,0x1523180054881],[0x100c00400d011007,0x6504800e005003,0xb640054918],[0x101100e00d065007,0xb02c00f00c022,346457],[0x102401100e015007,0x605905600d08c,0x7da180001940,0x3180000306,0xa44000004c,0x1527540054995],[0x101900c01401500d,0x5907502403b074,0x152804001fc81,0x7e50c001f7c3,0x7f228001fc85,0x7f25c000210e,0x4680003599,0x7f274001f49b,0x7f2840000c1d,128674],[0x100a00600207400c,0xd0040d9019014,0xcb680054a41],[0x100308400400d015,0x8c048019005014,0x152a64001f7d9],[0x1024075019014015,0xf003603004808c,0x7f50c001f7c2,0x3b38001fc87,0x59680000dd4],[0x103b075037048024,0x6503001908c014],[0x10f0075036015030,0x14019004,0x152c640054ad3,346970],[0x10f0037036048030,0x40750ed009001,0x3080000082,0x143c0002304,0x152e400000290,0xa440001350,347092],[0x100d00a024014015,0xe00700c022019,0xf540054751,0x1530640054bd8,8995],[0x105608c014024015,0x7608700f065052,0x7f2140054702,0x4f48005478f,0x1531540054b14,0xa6c000065b],[0x100702208c00d015,0xf01900e011014,0x7f61c001f686,0x152d6000002d7,347289],[0x100600202400a00c,0xd022079078,0x1534100054cc1],[0x100c012023024007,0xb00f00e005003,0x48600000457,0x156c0054d59,0x5674000061c],[0x101107a02400700a,0x4c048056022015,0x151f3c001f9c3,0x15315c0054d92,347608],[0x100207a02404800a,0x40090010f2003,0x15383c005480d,0x15304c00011cf],[0x102200e00d024007,0x1501100b00f00c,0x1539640054dd8],[0x102d00300c00600d,0x210f50f4,0x7f760001f846,130524],[0x102f09702d00600d,0x20cb099081003,0x153a3c0000d05,0x21500000e94,0xa640054ed8,0x153c68000091a],[0x100700c00600300d,0x2d0f90f8021,0x7f75c001f842,130520],[0x100600302100700d,0x3409c00c02d00f,0x20c0002782,0x1130000004b,0x153d3c000038e,0x97400001590,0x153e54001f5d1,0x2e5c00033d6,0x153f6000002d8,0x15416c005501a],[0x10060fb01401500d,50950226,0x154240001f78f,0x15446400550d7,348250],[0x100301802d00600d,0x97019098004002,0xa7100054e83,0xe140000b05,0x52180000686,0xc500000d0a,0x1546540055154,0x7f96c00551da],[0x4701900d00600c],[0x10fd00c00d008006,0x2f0070210fe097,0x7f714001fdc2,0x7de180054f45,0x111c001fdc6,0x3128001f787,0x34c001fdcd,0x4700002616,0xcf78001fddd,0x7f77c0000b5f,0x7f788001fde0,128163],[0x101900c09700600d,0x9800301501402f,0x154218001f5c5,0x7d780000011d,0x21880000b60,128162],[0x100401402b02d00d,0x304f0870ff,0x153e100054ec2,0x7f74c00551d2,348697],[0x104709903c00600d,0xc0980cf021007],[0x102403e00302d00d,0xc00400b002014,0x1005000550c6,0x154964001fdd4],[0x101404000c00600d,622625,0x153f100054f02,130515],[0x103c02100600700d,0xc004003014099,0x1544180055005,0x7f9580055047,0x7d264001fdd7,0x7d280005521c,2912],[0x104d00b00200c007,0xe01103c0010cf,0xa34000024d,0x474000000d0,0x14500003e11],[0x100a05300200d015,0x901e0400010fb,0x344005528c,0x4d4c0000511],[0x10fe00200a00800c,0x30cf04d057019,0x31440055286,0xfd600000117,0xd6c00552da],[0x100a00200600d00c,0x10200301401900b,0x44c0055302,0x154e500055354],[0x101900200a00d00c,0x5a01d053015014,0x46000000d1],[0x100702202300d00c,0x3c05a07804d00a,0xf0c0000382,0xb140000503,0x53140000545,0x1034400033cf,0x7f95400552d3,0x1045c0002615],[0x100300400d006005,0x1a10502c018009,0x15504400553d0,0x7da6c005545a],[0x1047019006004003,0x4602100900d,0x1553500055493],[0x1031003021008006,0x3404f004019005,0x7db74001f51c,0x7d47c0000b9e,0x1180005551f,0x7de880055560,0x7d28c0000363]]
noncomputable def s26_hB9_7 : List (List Nat) := [[0x101900500300d006,0x99015034049004,0x147c001f5dd,0x155680001f5e0,0x7d2880000862],[0x101a02100400600d,0x14106024047003,0x15523c00555ce,0x15585c001f6d0],[0x1047006004014003,0x4a02100d,0x155538005544c],[0x104f05600300600d,0x2e015034021004,0x155344001f690,0x7d250001f792,0x147c001f49d,0x155980001f4a0],[0x101100f007019006,0x10500d03402102d,0x146908004e400,0x154f0c0055143,0x314001fe85,0x1072c000004b,0x450000024e,0x2c580055695,0x155c6800556d8,350043],[0x101a01900600d015,0x100302d014034,0x146a08004e440,0x15500c0055183,0x155e5c000024e,0x21680004218,350042],[0x102104701900600d,52,0x155f0c004e480,350228],[0x103404702d01900d,0x10902b00401a03b,0x15470c004e4c0,0x1540005568f,0xa7600055857,0x15626400016d9],[0x109c01a00e00d006,7,350405],[0x100b02d00600d01a,0x108009011005034,0x15644c0055791,0xa7580000616,350296],[0x101503408400d006,0x2c052021,0x155b3c0055946],[0x102101800605600d,0xf00702201502d,0x7e80c004e500,0x7da10001fe44,0x155d500055712,0x4f700055816,0x15627000016dc,0xe780000b1e,0x527c000069f],[0x104709701900600d,0xa098021002,0x13951c0055985,350163],[0x100a02102400600d,71],[0x105e05602100c00d,0x2400a04f02f006,0x15780055810,0x7d28000001de,350688],[0x100c00a058007008,0x2e006097031011,0x156804001fec1,0x15690c001fec3,0x7fb10001f784,0x21140055a84,0x2f24001fd07,0xe58001fdcb,0xb2700002497,0x7fb7c0055add,0xb800055b1f,0x156d88001fc60,867],[0x100204705800800d,0x9701902e006031,0xb14c0055b81,0xa640002294],[0x100d019066015011,0x1403100405e04f,0x7f708004e600,0x156f180055ac4,0x15704c001f793,0x57540055c54,0x15725c0003397,0x7de680055cd7,0x1575680055d1a,351642],[0x102d021006007097,0x2f05602e01102c,0x7ec08001f500,0x7f710001f783,0x7fb18001f504,0x7de640000215,0x7d480001f79d,0x7de8c001f7a2],[0x102c03402100602d,0x2e001003105097,0x1570540000112,0x1577600000657,351770],[0x102f01100f097007,0xc11105611002c,0x80c001f783,0x7ef180055b05,0x7de600000b4b,0x157a680055e58,351963],[0x111009703402d02c,0x3002105001112,0x4200053e85,0x9300002989,0x144c0004451,0x534c0055f13],[0x104f00800d006011,0x1a02f01400702d,0x146d08004e640,0x7db10001fdc4,0x57540000911,0x157d6c0055c59,0x157e8000025dc],[0x111301401a01100b,0x5700d00803700a,0x3e500000b54,4950],[0x103404f00d015006,0x5b01103b01e066,0x7fd1c001fdc3,0x15786c001f51b,0x21800055f9c,0x157f88001f522],[0x100d03b015006011,0x8404f05e00700a,0x7f318001fc44,0x8180000306,0x14280000847,0x525c0000251,0x158068001f51a,0x158268005605a],[0x105b05601100f007,0x190060bc05e06a,0x146e08004e680,0x154b0c001fdc3,0x13b10c001f783,0x1583180055b44,0x1572500056111,0x7de580055cd4,0x7de600055e96,0x1585640000918,1306],[0x100800a006007011,0x5e00e01400d00c,0x146f08004e6c0,0x2e48001f6c3,0x4f5c0000bd4,0x30600056197,0x15876c00045d8,0x157b70001f79c,0x158580000065e,9699],[0x102f01100f015007,0xc0c105606b097,0x147008004e700,0x13b20c001f483,0x1588180000346,0x454000004c,0x1589600000b58],[0x100301901400600d,0x21004009,0x13b30c0051c42,339460],[0x104701901400600d,16789513,0x14b910004e740],[0x100a01901400600d,0x21009003002047,0x14ba10004e780],[0x101901400d006007,0xa00900100300f,0x147208004e7c0,0x13b40c0055343,0x4500052ec4,0x118580001b96,0x7d25c0001356,0x245c0000b57,0x475c0056297,728],[0x100901901400600d,315402,0x147308004e800,0x13b50c0055383,0x158c4800562c4,353106],[0x100700900d00b006,0x1404704d],[0x101a09900c00600d,0x1c01400a,0x158f0c0056381,353284],[0x100601c00204700d,0xa09901a014,0x1592140056441],[0x1905e01401500d,0x159350004e840,353556],[0x100b01509900d006,0x702101a,353634],[0x101501a00b00d006,0x909900c00a011,0x1596680000519],[0x1401901500600d,353756],[0x101401a00600d015,0x2f03401d09902d,0x7d708001f5c0,0x1954001f5c4,9696],[0x101a03400602d00d,0x19014003097,0x15985c00564d5,0x7d76c00565da],[0x101e10809701501a,0x1401903401b119],[0x100400103402d01a,0x9900300200a009,0x1082800025c6,0x119440000dcb,0x4d480056511,1299],[0x101900a01400d015,0x605b00e00700c,0x7d708001f5c0,0xf60001f5c3,0x7d77000002da,0x7d774000069c,0x6b8c000091d],[0x401507400d,0x159a080056641,0x156f4c00566c4,354073],[0x10f004701901500d,0x10f030048004036,0x159e64005674f],[0x102d03404701400d,1163343,0x156130004e8c0,0x159f400055c4d],[0x100401101401500d,102491,0x142f04004e900,0x15a0540055c8e,354389],[0x10ce04f076014015,43,0x142004004e940,0x1548080050c01,0x15a2140056704,0x157330005588b,0x15a338005678d,0x15a5440056911,0x15a7440056991],[0x100c0cf04700600d,0x2102e00209703c,0x15634c004e987],[0x4701a00600d00b],[0x109900b00700600d,12,354836],[0x101a00b00700d006,0xe04709c,354821],[0x101a00700d00b006,71],[0x104700b00d007006,0xf009015002,331009],[0x102f02d01400600d,0x300c03400a01a,0x147408004e9c0,0x15643800555c3,0x3a640004216,0x97640000859],[0x102d00f01400700d,0x106021006034024,0x147508004ea00,0x15580c0055243,0x12c00000c5,0xe38000044c,0x56400055f4f,0x45000025d0,0x159f5400013d5,728],[0x102103401400600d,71,0x15a914004ea40,352141],[0x102400e00b007014,0x300204d11d00f,0x11280000049,0xa34000024d,0x47400000110],[0x104100c01400600d,0x21047002097,0x15654c0056a85,0x15a968001ff54],[0x105202e01401500d,0x605605b,355037],[0x1500c00600d,0x15ad100056b02,0x15ae54001fcd3]]
noncomputable def s26_hB9_8 : List (List Nat) := [[0x104708401500d006,287,0x15ae18001fcc4,355279],[0x102102300700c00d,0xb00e079078099,0x15b10c0056c01,0x15835c0056c84,0x7d2640056cd9,0x2480005689c],[0x107907800204700d,0xd70e5014097006,0xdb500056d01,793],[0x101301100f022007,0x1802400e00300d,0x155c0001594,0xb6c0000118,0x7d2740000d1c,355677],[0x100701801500d056,0x4802102200e006,0x7e70c001f640,0x7d910001fe44,0x15b6200056cc7,0x15b74400003d0,0x15845c0000512,0xa7800568dc,0x7d98000002df,2336],[0x100d00c01100f007,0x1505600a00e014,0x7d208001f480,0x7d218001f483,0x3c640056e07,0x7d27000002db,0x7d274000091c,355933],[0x102d02100701500d,0x24099034022056,0x7d208001f480,0x7de48001f484,0x7d250001f654,0x4f6000003d5,0x117c0056918,356000],[0x102403402102d00d,0x2e014097003106,0x15a054001f5d1,0x15ab680056955],[0x101100f015007024,0x10603402212111b,0x14480000f09,354708],[0x100100a03402d024,0x3002014106004,0x121280050881,0x11b44000024c,0x15a7440056851],[0x105600600e00700d,45077,0x15bc500056ec7,355996],[0x104f00d071002047,0x14003009001059,356174],[0x105307100200d015,0x400a00901e001,0x34c00011d1,1299],[0x104700200a00d00c,3],[0x100200b00d00c006,0x4d0ac00300a,0x15bf500056f82],[0x100d00201500a00c,0x9c003053,356163],[0x107500204701500d,0xc124003014],[0x107c00600301500b,0x3600f00401a011,356386],[0x100201500c00a03b,0x7c00b04d003001,0xd6c0057041],[0x101401a00a02400d,86033],[0x102401a00f03b006,0xc07800a00e01e,0x4540000251,0x15580000355,0x196000001d6],[0x100b00c05800a007,0x1100f04d031,0x15c20c001fec3,0x15c318001f746,356632],[0x103b00f01101500b,0x5e01900601a066,0x15c41000021c2,0x15c518001f906,0xa440000c46,0x525c0000516,0x7de680001c58,0x768005719a],[0x100b04d00f007006,0x3b06a05e009052,0x1a340051dc2,1299],[0x100f01100700a00b,0x1404d006031,0x15c74c001fb82],[0x100b00c00700a006,0xd04d07c03100f,0x31400021c3,0x8a5c0000546,131096],[0x100a00600701500b,0x7101100c00f,0x15c8880020005],[0x101101400b00603b,0x904f00308700d,0x195c00001d6,4567],[0x100b01400a007006,0x101900904d00f,0x15bf0c0051e42],[0x100f01400b007006,0x202107d00a04d,0x3b2c0051e82,0x440000024d,4560],[0x104d01501a00c00a,0xf00600101c002,0x870c0057241,0x7c2400000c6,0xd6c0000757],[0x104d00b00700c006,0xd08704b07c003,0x710c0000282,0x127500000546,0x9c5c00003d7],[0x101a01100400d015,0x4f00b01400f08c,0x15ca04001f901,0x15cb14001f905,0x7d25c001f916,0xc80001f919,3106],[0x108707407c01500c,0x9c00200300a006,0x15cc040000041,0x7100000503,0x15c54c0001345,0x102540003594,0xd5c0000117,0x536c000035b],[0x101808400d01a015,0x3000b01400f011,0x15cd44001f907,0x6880057392],[0x1075004036030015,13],[0x104703603001400d,0x12800300200a071,0x93400013cc],[0x104d00b00700c006,0xd0d700301500f,0x7c0c0000282,0x4b2400021c3],[0x100b00f015007006,0xc03b12a04d078,0x7e60c001f682,0x15d05400573c3,0xd600004ad8],[0x100e03b00b015006,0x4d01400f078007,0x18600057406],[0x100904700d002014,50372687,357453],[0x100b01400200c007,0x904d00e011001,0x440000028d,0x35000011d0],[0x104703b00200d00c,12298],[0x104d00200a01100c,0xd09d003,357443],[0x100a01100400c00d,0x12f003007002047],[0x1005003031011006,0x1403b00801e,357536],[0x101500301100d03b,0x5a07e053001002,0xa6800574c1],[0x100a00b00700d011,0x100800307e024,0x1a34000018a,1306],[0x100b02400700a011,0x3b00600d00800c,0x15d404001f741,0x7dd18001fbc3,0x7dd1c0057546,0x5e580057587,0x1316c0000399,0x4d80001fc5d,357858],[0x103105a07e01100d,0x205305e003058,0x15d8040000041,0x880c0000783,0x6180000545,0x8a4c0004c52,0xa540002c55,0x8600002296,0x4d68000029a],[0x105200800d015011,0x6601401e006007,0x15d9800020047],[0x1401e00d011006,0x15da800020047],[0x101a05200b007011,0x600a05b014024,0x4d6c0002011],[0x108003b00b011006,81935],[0x102401a00b007011,0x900a05e008132,0x15d714001fc02,358099],[0x105301c01a01500d,0x1400100a01e003,0x11100002203,0x1b300001788,1880],[0x101e05e01500600d,0xa07f00307e053,0x880c0000041,1092],[0x100305a06501100d,0x600100c004002,0x5e080057701,0x53180000545,0xb4540001f88,4954],[0x107403600301500d,0xc01e00405307e,0x6080000041,0x140c0001782,0x88240000444,0x52540020053,13717],[0x100307e01500600d,0x1405e00100c053,0x88240000444,0x102540020053,0x9d600000798],[0x102405301501100d,0xc02207801e003,0x79040000041,0x5e080000182,0x52200002203,0x4d680003955],[0x100301501100600d,0x100c11405301e,0x5e080001f82,0x78200002203,4954],[0x100a021002006019,0x5301404d003081,0x15d3280057049,0x15de50005774e],[0x101900800a002007,0x1400b01100104d]]
noncomputable def s26_hB9_9 : List (List Nat) := [[0x105301900200d015,0x4d00100a003],[0x102202300d00c00a,0x4c00f05604d007,0xb140057781,0x53140000545,0x24440001690,8273],[0x101900f01400700a,0x300202404d00b,0x11280000049,272],[0x103b00200a00d00c,491591],[0x101e05602400f00a,0x3b02213701801a,0x15df24001f640,4882],[0x100600800a05800c,0xd13800b007031,0x7dd1c001fec4,0x7dd50001fed1,0x7dd64001fed6,128866],[0x103102800700c006,0x203b058008011,0x1568240000848,0x934005750c,0x156a38000028d,0x7de600057591,0x15e16c005781a],[0x100700a0b200800c,0xd00b0b1139,0x7ef1c001fec1,0x7fb44001fed0,0x7f158001fed2,0x7f180001fc5d,130146],[0x10870560a000800c,0x20b208904f00f,0x7240055a48,0x15c2280055a89,0x15e238001fbcc,0x15e354000024e,0xb60001fbd8,0x15e5680057918,859],[0x105f00d00700a00c,32953,0x7ef0c001f741,0x7dd4c001f751,0x7f170001f754,0x7dd7c001fc5d],[0x10150110d400b00c,0x205b05201a00d,0x7f008001f740,0x15c324001fd08,0x15d630005754b,0x8540057994,0x15e7640057915,14554],[0x100c02400b075008,0x1901100d00a007,0x7f10c001f781,0x151000578c3,0x15e618001fc46,0x7f11c001f787,0x7e4380057907,0x15c4440055ad0,0x7f1500001852,0xf7c0000399,0x15e87c001fc5f,0x7f18800016a1,359010],[0x104d00b00c00a007,0x5c0520b102400f,0x15e004001f741,0x15e50c001fc43,0x7dd1c001f745,0x7dd2c001fc49,0x11400055b4e,0x15e85c001fc57],[0x100200c00b00a00d,0xb10080e3,0x15e7180057841,0x15ea400053f8c],[0x1031028021002006,0x4700400a03b003,0x15d8280055b88,0x15eb38000134d,0x5338000050e,0x15ec4c0001952,8340],[0x10a000804700200d,0x105908900304f,0x882800021c9,1299],[0x100305300200d015,0xa09001e0010d4,0x47440000111,4883],[0x107500204700800d,0x5301903c094061,0x31440057b01,0xb1540002313,666],[0x100807500c00d015,0x190110d105204f,0x7e408001f7c1,0x15ed10001f904,0x7e414001f785,0x7e43000002c6,0x156f40001fc8f,0x7d248001f911,0x7f35000042d4,0x46c0003599,0x7e4880057b9f,3106],[0x100200a0bb00800c,0xd10b07401904d,0x15c53c0057bc1,0x15f0680020051],[0x101100d004008015,0x3c052019005066,0x367c001f7df,0x15f180001f7e0],[0x101101403600d015,0x5201e019006066,0x8021c001fcc6,0x15f27c001f79f,0x15f380001f7a0],[0x102401100f05200b,0x1900a05b01a015,0x7f10c004f3c0,0x15f0140053fc4,0x1572200054747,0x15f4580001a4a,0x15f65c0057d57,0x76c0000518],[0x108c0bc06905200f,41046,0x15e80c004f400,0x15f7140057b84,0x15731c0054786,0x15f9480057e0e,0x15fb480057e92,0x15fd4c0057f12],[0x100700801a01100b,0xe00c00d03000a,0x4f58001f7c7,0x15f470000065a,7521],[0x100802407500b015,0x3603004f052011,0x7f114001f784,0x7df1c001f907,0x7de28001f789,0x7de38001f78b,0x1a500000651,0x15f97000003dc],[0x102401100f07500b,0x800c03011701a,0x7de10004f440,0x15e914001fd04,0x157420001f7c6,0x7de280057189,0xec2c0057f8a,0x15fa600057d58],[0x113c075036015030,0x1903c004,0x15ff280055d48,0x15fb5c0057c8c],[0x113c06e075036030,0x210e00a0040ec,0x1171c00000c4,0x1240055d87,0x1601240058009,0x934005764a,0x15f64c0000510,360211],[0x100e00b00c007024,0x1100a04d00f,0x16030c0058081,0x7e624001f687,0x16045400560ce,0x1605680057dd7],[0x100f04c00b04d007,0xea01102405200e,0x149608004f480,0x1606180058105,0x1a340056107,0x19440057e10,0xa4c0000253],[0x100f01100a00700b,0x140300bf,0x16070c001fc02,0x1608480054485,359700],[0x101400b00f00a007,0x11604d011024,0x149908004f4c0,0x15851c0058243,0x160b3c005828f],[0x100b00e00a014007,0x901104d02400f,0x1605140052682,0x19440057f50],[0x100c00700d01100b,0x800e00501a00a,0x305c001fd16,0x7df6000003d8,0x160974005831a,13602],[0x103100c00b005008,0x70030d400a011,0x1607600000250,0xd6800038d9],[0x102400b007006011,0x900800a01403b,0x149b08004f500,0x1587500057a84,4951],[0x100700a01a01100b,0x7500e00c00d030,0x7f410001fc02,0x160d68001f7c6,361117],[0x100f02401107500b,0x11703000d01a04f,0x149c08004f540,0xc14001f905,0x7ef180000205,0x15c7240056188,0x15872c000050a,0x160b600058218,1627],[0x100f01100700b00a,0x300bf00d,0x160c0c001fc02,361298],[0x103600a03001400d,0x4f117003002047,0x9340001d4c,0x13e4c0000652,276],[0xc205306c00200a,352774],[0x101200e01400b00d,0x4c00a003022011,0x160e180000906,0x54400001c8,0x135800003d2,1240],[0x106500e00b00d011,0x1400600a004019,4564],[0x100e01900b00700d,0x4700100300200a,0x1128004f600,0xf3c000024d,3860],[0x101100e01400b00d,0x1e04c00a018024,0x230c00527c2,0x9440000883,0x195400013d4,0x3c5c00013d7,3864],[0x100b00702400c00d,0xe00f00900a04d,0x16100c00583c1,0x1144001f647,2267],[0x104d00b00a00d007,0xf01100901400e,0x161110004f6c0,0x19480000112],[0x100f01900b01400d,0x3000a015004011,0x1612180000d83,0x15fd5c0052886,0x4d6000001d8,0x24680000f19,3866],[0x10b104d01402400d,0xb40e401900a009,0x16140400584c1,0x13dc180058543,17678],[0x100f00b04d007005,0x9018011048014,0xa3400562c7,0x1940000068e,3473],[0x100b04d014007006,0xa00903b07d00f,0x16161000528c2,1616],[0x104d01900b00700d,0xa00901101400e,0x161710004f7c0,975],[0x103003601901400d,315620,0x14a6140058605,360274],[0x100a00200b00c00d,0x400e065005006,0x4d500058642,361556],[0x104d00e01100d00b,5],[0x100b00a00500d00c,0x18004002006102,0x1618500058494],[0x101501101400b00d,0xa05200f02401a,0x4f380000881,0x1e600057f4f,0x196c0000c19],[0x100200a00b00c00d,0x2400e114005006,0x1605500058388],[0x100a01501a00d00c,118790,129924],[0x102801a01500600c,0x208301403b01c,0x9340056389,0x1938000028d,0x2168005640e],[0x1500a01a00d00c,129921],[0x101401d01a00d00c,0x8800201908d0a0,0x15902400563c8,0x5930000078b,0x4f680000557],[0x100a02101c006002,0x4700400302803b,0x15c9240056448,0x7f38000134d,0x654800014ce,0x161b500058693]]
noncomputable def s26_hB9_10 : List (List Nat) := [[0x10a001d04700200d,0x8700105900304f,0x8d38000220a,0x194c0000292,362260],[0x100b04d00700200a,0x4700400c011001,0x161d440056487,0x4c5000000d4],[0x104700400c00a00d,0x1c04d065007002],[0x101a05301901500d,0x2701c075002014,0x161d100058681,666],[0x104c00d01a00c00a,0xf007015023002,0x161c0c00586c1,0x1c4400002c5,0x1d6000014d7],[0x101500200d00a00c,0x409e05a01d053,362369],[0x101901400d01500c,0x407414100a002,362433],[0x100200a00d01500c,0x22078053,0x16210c0058801],[0x102103c02c002006,0x302e00a00909e,0x15dc280054887,0x1438005888e,0x3b3c00014ce,362385],[0x105303c00200d015,0xa00901e001003,346310],[0x100301100700b004,0x4701400a01a],[0x100400b00700c00d,0x9e06504700a02c,20756],[0x104701100700d00b,0x1400a01a004],[0x100b00800d00700a,0x9301900406500c],[0x101100d00700b00a,0x19014004],[0x100400b00700c00d,0x4700a0650da],[0x114608c00b00700d,14,0x7da3400588c1,362773],[0x101500b00d00700e,0x6048011005022,0x162418001f680,362823],[0x105200c00403000d,21,0x80514001fd83,0x7e448001fc90,0x7e45c001f955,131425],[0x103b03003601500d,0x75019084002074,0x1599240054a08,0x15cb3c005728a,0x654001f7d3,0x1627640058995,0x162868000085a],[0x1500c03000d,0x7e414001fd81,0x7e45c001f950,0x7e484001f91b],[0x108c07502401d00d,0x205e052004030,0x159a240000508,0x154c0058a4c],[0x100b03000400c00d,0xd1052015,0x7e4080020141,0x7e458001f912,129303],[0x100400f01100b00d,0x201a00c022015,0x159b20001fc87,0x15cb28000050a,0x15ed380058a8c,0x753c000064f,0x306800001d8,3866],[0x10d607400601500d,12,0x162a100058a42,130259],[0x100500403001800d,0xe0750020060d6,0x19180000686,0x147400058acd,0xc50001f910,363284],[0x7400d00c,362881],[0x105205302201500d,0x1403001e0d104f,0x1627040020141,0x8c08001f902,0x7f23400003c3,0x11a40005670e,0x46c0057b93],[0x107400708c01500d,876753,0x7da340058a01],[0x104102103b006002,0x1400300907400a,0x15cc240054a47,0x10238000134d,0x15ef40000100e,0x162d5000587d1],[0x10c600b00200c007,0xe01100100304d,0xa34000024d,0x3c5000011d0],[0x102300701500d00c,0x5300402203c00a,0xe080058b41,0x140c00003c3,0x1482400002c5,0x74440004690,0x15f04c0000792,0xd6540001495,1944],[0x104704800d015005,0x13c06e0090040f0,363407],[0x100d047019015004,0x149053003],[0x107504107401500d,0xc053014002,0x8024c0058bc4,363541],[0x103608401500d006,110,0x16313c0058c06],[0x1036048030019015,0xed03b00400d0f0,0x162b18001f7c2,0x6540057393,0x1632640000515,0x163368000085a],[0x100f01100b015019,0x13c00403603000d,0x162c18001fc44,0x159d200058b86,0x14280057349,0x163130005738a,0x16345c0001497,7064],[0x104f03005201a015,0x5602200f01e036,0x159e240058c87,0x13c640058d0f,1627],[0x102203601500d00e,294917,0x16331c0058d46],[0x101900201507500d,0xa0530d614a047,0x1637100058d81],[0x102403c01505300d,0xe5078002014075,0xc680058e01,2650],[0x105302401500f00d,0x4f08c014052022,0x1639040020141,0x15f74c005688e,0xc9600058e95,2651],[0x101a02405200f015,0xa01904f022056,0x163a18001f640,0x15a3240058ec7,0x15f84c0057f4f],[0x10020c607501500d,0x530d114604703c,0x7f6340058f01,0xc680058d55],[0x100d01502300c024,0xe022011079007,0xf58001f644,131423],[0x1023011024015007,0x10065079078021,0x7da340056c09,0xa34000038d,0x15b23800003ce,0x163d4000034cf,0x16024c0000510,0x163e540000195,0x3b600058e57,364504],[0x102300700c02400d,0xb00e00f,0x7e650001f641],[0x102302200f02400d,0x870c901e007056,0x15b2240056c48,0x164030000164c,0x16033c000028e,0x1642440059051,0xb5c00013d4,1367],[0x102200b00d00700c,0x502301507800e,0x40c0003542,0x121c00000c4,0x4d4c0000450,0xf600003955],[0x102400b00e015007,0x12a04d07807900f,0x16400c001f983,0x1140000008c,0xc540003955,0x226000014d7,856],[0x100a01a00e02400c,0x200600d022005,0x1641100000604,0x7e628001f687,0x563c00590cd,0x1605500056ccf,0x163a680058117],[0x100a01500b00700c,0x22079078011002,0x16420c0058f81,0xc960001f48e],[0x102408c00b00700d,0xe500e078,364481],[0x107802103b002006,0x304700400a009,0x15b4200054cc7,0x11438000050d,0xd34000014ce,0x65480058811,0x79500058e13],[0x104f02204700200d,0x88087001059003,0x9300054d06,0x162138000348d,0xc9500000f13],[0x104d048018007005,0xe01100b015],[0x102300b00d00700c,0xa07904d00f00e,0x15140059103,0x152c0000506,0x78440000450,0x535c0059155,19160],[0x100e03b01500b006,0x4d01400f078007,0x18600059146],[0x101201a01300e022,0x5200704c00a024,0x783000000cc,0xf480000151,1364],[0x102102400e015007,0x4c00a056048011,0x7da08004fe00,0x220800008c2,0x164318001f9c3,0x1a2c0056d89,0x16063c0001e8c,0x15b7480000191,0x14540000195,0x19600058ed7,364952],[0x100f01802400e00d,0x2202300704c00a,0x14ae08001f640,0x15b7240001589,0x5930000078b,0x1a400000ecc,0x4f500000251,0x3c600000557],[0x105601500b00700e,0x4801100f02204d,0x164718001f640,0x6300059187,846],[0x100c02300d00700a,0x4c04d01500b00f,0x16490c0059201,0x14af24004fe47,0x6c440000450,0xc26000014d7]]
noncomputable def s26_hB9_11 : List (List Nat) := [[0x100b00f04d00700a,0x5306c011023015,0x164b080059280,0xc2440056e07],[0x100e00b00d00700c,0xc900f00a023022,0x15140059301,0x152c0000f06,0x146440000450,0x4d4c0001351,0x535c00591d5]]
noncomputable def s26_h9 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s26_hB9_0
  | 1 => s26_hB9_1
  | 2 => s26_hB9_2
  | 3 => s26_hB9_3
  | 4 => s26_hB9_4
  | 5 => s26_hB9_5
  | 6 => s26_hB9_6
  | 7 => s26_hB9_7
  | 8 => s26_hB9_8
  | 9 => s26_hB9_9
  | 10 => s26_hB9_10
  | 11 => s26_hB9_11
  | _ => []).getD (i % 64) []
noncomputable def s26_chk9 (j : Nat) : Bool := stOKF false s26_T s26_t 8 708 s26_st8 (s26_st9 j) (s26_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_0 : sp s26_chk9 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_1 : sp s26_chk9 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_2 : sp s26_chk9 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_3 : sp s26_chk9 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_4 : sp s26_chk9 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_5 : sp s26_chk9 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_6 : sp s26_chk9 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_7 : sp s26_chk9 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_8 : sp s26_chk9 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_9 : sp s26_chk9 16 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_10 : sp s26_chk9 16 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_11 : sp s26_chk9 16 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_12 : sp s26_chk9 16 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_13 : sp s26_chk9 16 208 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_14 : sp s26_chk9 16 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_15 : sp s26_chk9 16 240 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_16 : sp s26_chk9 16 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_17 : sp s26_chk9 16 272 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_18 : sp s26_chk9 16 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_19 : sp s26_chk9 16 304 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_20 : sp s26_chk9 16 320 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_21 : sp s26_chk9 16 336 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_22 : sp s26_chk9 16 352 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_23 : sp s26_chk9 16 368 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_24 : sp s26_chk9 16 384 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_25 : sp s26_chk9 16 400 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_26 : sp s26_chk9 16 416 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_27 : sp s26_chk9 16 432 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_28 : sp s26_chk9 16 448 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_29 : sp s26_chk9 16 464 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_30 : sp s26_chk9 16 480 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_31 : sp s26_chk9 16 496 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_32 : sp s26_chk9 16 512 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_33 : sp s26_chk9 16 528 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_34 : sp s26_chk9 16 544 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_35 : sp s26_chk9 16 560 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_36 : sp s26_chk9 16 576 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_37 : sp s26_chk9 16 592 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_38 : sp s26_chk9 16 608 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_39 : sp s26_chk9 16 624 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_40 : sp s26_chk9 16 640 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_41 : sp s26_chk9 16 656 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_42 : sp s26_chk9 16 672 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_43 : sp s26_chk9 16 688 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C9_44 : sp s26_chk9 2 704 := span_ok (by decide +kernel)
private theorem s26_C9 : sp s26_chk9 706 0 := (range_split s26_C9_0 (range_split s26_C9_1 (range_split s26_C9_2 (range_split s26_C9_3 (range_split s26_C9_4 (range_split s26_C9_5 (range_split s26_C9_6 (range_split s26_C9_7 (range_split s26_C9_8 (range_split s26_C9_9 (range_split s26_C9_10 (range_split s26_C9_11 (range_split s26_C9_12 (range_split s26_C9_13 (range_split s26_C9_14 (range_split s26_C9_15 (range_split s26_C9_16 (range_split s26_C9_17 (range_split s26_C9_18 (range_split s26_C9_19 (range_split s26_C9_20 (range_split s26_C9_21 (range_split s26_C9_22 (range_split s26_C9_23 (range_split s26_C9_24 (range_split s26_C9_25 (range_split s26_C9_26 (range_split s26_C9_27 (range_split s26_C9_28 (range_split s26_C9_29 (range_split s26_C9_30 (range_split s26_C9_31 (range_split s26_C9_32 (range_split s26_C9_33 (range_split s26_C9_34 (range_split s26_C9_35 (range_split s26_C9_36 (range_split s26_C9_37 (range_split s26_C9_38 (range_split s26_C9_39 (range_split s26_C9_40 (range_split s26_C9_41 (range_split s26_C9_42 (range_split s26_C9_43 s26_C9_44))))))))))))))))))))))))))))))))))))))))))))
theorem s26_I9 : LevelNF false s26_T 9 706 s26_st9 := levelStepF s26_B s26_W s26_I8 s26_C9
noncomputable def s26_stB10_0 : List (Nat × Nat) := [(0x300c00200100f,0xeb01400a),(0x300c0020010ed,0xeb01400a),(0x500a00300c001,962580),(0x300c0d6002001,0xeb01400a),(0xa009003002001,962580),(0x15000a003002001,962580),(0x1400a003002001,963075),(0x300c10c002001,0xeb01400a),(0xa00310c002001,962580),(0x1400a003002001,2117867),(0xa00300c002001,0xeb014006),(0xa00300c002001,0xeb039014),(0x319800c002001,0xeb01400a),(0xa00300c002001,0xf10eb014),(0xa00300c002001,0xeb02f014),(0xa00300c002001,0xf40eb014),(0xa00300c002001,0xf50eb014),(0xa00308a002001,962580),(0x8b00a003002001,962580),(0x1400a003002001,962620),(0x1400a003002001,1057003),(0xa00300200100f,0xeb014008),(0xa00300200100f,0xeb197014),(0xa00300200100f,0xee0eb014),(0xa00300200100f,0xeb014005),(0xa00300200100f,0xeb03d014),(0xa00300200100f,0x17a0eb014),(0xa00300200100f,0xeb02f014),(0xa00300200100f,0xf40eb014),(0xa00300200100f,0xf50eb014),(0xc10030020010ed,0xeb01400a),(0xa0c1003002001,0xeb014005),(0xa0c1003002001,0xeb03d014),(0xa0c1003002001,0x17a0eb014),(0x23300a003002001,962580),(0x1400a003002001,963124),(0xc1210003002001,0xeb01400a),(0xa210003002001,962580),(0x1400a003002001,2314475),(0xa0c1003002001,0xeb02f014),(0xa0c1003002001,0xf40eb014),(0xa0c1003002001,0xf50eb014),(0xa0030020010ed,0xeb014008),(0xa004003002001,0xeb014008),(0x5008003002001,962580),(0x800a003002001,0xeb03d014),(0x800a003002001,0x17a0eb014),(0xa003122002001,0xeb014008),(0x800a003002001,0xeb039014),(0xa003198002001,0xeb014008),(0x800a003002001,0xf10eb014),(0x1400a003002001,963091),(0x12300a003002001,0xeb014008),(0x12300a003002001,962580),(0x1400a003002001,1626347),(0x800a003002001,0xf50eb014),(0xa0030020010ed,0xeb197014),(0xa004003002001,0xeb197014),(0x500a003002001,0xeb197014),(0x1400a003002001,0x17a0eb197),(0x600a003002001,0xeb197014),(0xa003217002001,0xeb197014),(0xa003198002001,0xeb197014),(0x1400a003002001,0xf10eb197)]
noncomputable def s26_stB10_1 : List (Nat × Nat) := [(0x1400a003002001,0xf40eb197),(0x1400a003002001,0xeb19716f),(0x1400a003002001,962927),(0x1400a003002001,2195691),(0xa0031a2002001,962580),(0x1a50030020010ed,0xeb01400a),(0xa1a5003002001,962580),(0xa0030020010ed,0xeb0141a6),(0x1a600a003002001,962580),(0xa0030020010ed,0xeb103014),(0x1400a003002001,962819),(0xa0030020010ed,0xee0eb014),(0xa0030020010ed,974868),(0x40030020010ed,0xeb01400a),(0xa0030020010ed,0xeb014005),(0xa0030020010ed,0xeb03d014),(0xa0030020010ed,0xeb014006),(0xa0030020010ed,0xeb039014),(0xa0030020010ed,0xf10eb014),(0xa0030020010ed,0xeb02f014),(0xa0030020010ed,0xf40eb014),(0xa0030020010ed,0xf50eb014),(0xa004003002001,0xee0eb014),(0x500a003002001,0xee0eb014),(0x1400a003002001,0xee0eb03d),(0x1400a003002001,0x17a0ee0eb),(0x600a003002001,0xee0eb014),(0x1400a003002001,0xee0eb039),(0xa003198002001,0xee0eb014),(0x1400a003002001,0xf10ee0eb),(0xa003236002001,0xee0eb014),(0x1400a003002001,0xee0eb02f),(0x1400a003002001,0xf40ee0eb),(0x1400a003002001,0xf50ee0eb),(0x4003002001027,0xeb01400a),(0xa003002001027,962580),(0x1400a004002001,962617),(0xae00a003002001,962580),(0x1400a003002001,962979),(0x4211003002001,0xeb01400a),(0xa211003002001,962580),(0x1400a003002001,2171115),(0xa004003002001,0xeb02f014),(0xa004003002001,0xf40eb014),(0xa004003002001,0xf50eb014),(0xa00300200101d,0xeb014005),(0xa00300200101d,962580),(0x500a003002001,0xeb014150),(0xa003098002001,0xeb014005),(0x500a003002001,0xeb0140ae),(0x500a003002001,0xeb039014),(0xa003198002001,0xeb014005),(0x500a003002001,0xf10eb014),(0x14005003002001,999659),(0x500a003002001,0xeb040014),(0x1400a003002001,962624),(0x13400a003002001,0xeb014005),(0x13400a003002001,962580),(0x500a003002001,0x14c0eb014),(0x1400a003002001,1360107),(0x500a003002001,0xf50eb014),(0xa003002001074,962580),(0x1400a003002001,0xeb20303d),(0x600a003002001,0xeb03d014)]
noncomputable def s26_stB10_2 : List (Nat × Nat) := [(0x3d00a003002001,962617),(0x1400a003002001,0xeb1a303d),(0xa003198002001,0xeb03d014),(0x1400a003002001,0xf10eb03d),(0x1400a003002001,0xeb04003d),(0x1400a003002001,0xf40eb03d),(0x1400a003002001,963084),(0x1400a003002001,0x1660eb03d),(0x1400a003002001,1466603),(0xa003002001228,962580),(0x1400a003002001,0x20517a0eb),(0x600a003002001,0x17a0eb014),(0x1400a003002001,0x17a0eb039),(0x1400a003002001,0xf117a0eb),(0x1400a003002001,0x21217a0eb),(0x1400a003002001,0x17a0eb02f),(0x1400a003002001,0xf417a0eb),(0x1400a003002001,0x14c17a0eb),(0x1400a003002001,0xf517a0eb),(0x1400a003002001,0x16617a0eb),(0xa00300200103a,962580),(0x1400a003002001,962706),(0x21500a003002001,962580),(0x1400a003002001,1450219),(0x600a003002001,0xf50eb014),(0xa003002001030,0xeb039014),(0xa003002001030,962580),(0x1400a003002001,0xf40eb039),(0x3900a003002001,1003755),(0x1400a003002001,0xeb03910e),(0x1400a003002001,962830),(0x1400a003002001,1343723),(0xa1f2003002001,962580),(0xa151003002001,962580),(0x14900a003002001,962580),(0x1400a003002001,962837),(0x11500a003002001,235),(0xa003198002001,0xeb02f014),(0xa003198002001,0xf40eb014),(0xa003198002001,0xf50eb014),(0xa003002001206,0xf10eb014),(0xa003002001206,962580),(0x1400a003002001,0xf10eb02f),(0x1400a003002001,0xf40f10eb),(0x1400a003002001,0xf50f10eb),(0xa003002001018,962580),(0x1400a003002001,0xeb21302f),(0x1400a003002001,0xeb04002f),(0x1400a003002001,0xeb09202f),(0x1400a003002001,963085),(0x1400a003002001,0x1600eb02f),(0x1400a003002001,1442027),(0xa003002001133,0xf40eb014),(0xa003002001133,962580),(0x1400a003002001,0x18d0f40eb),(0x1400a003002001,0x14c0f40eb),(0xa00313a002001,0xf40eb014),(0x1400a003002001,0x1620f40eb),(0x1400a003002001,0xf50f40eb),(0x1400a003002001,1003764),(0x1400a003002001,0x1600f40eb),(0xa003002001138,0xf50eb014),(0xa003002001138,962580),(0x1400a003002001,0x2180f50eb)]
noncomputable def s26_stB10_3 : List (Nat × Nat) := [(0x1400a003002001,0x1660f50eb),(0xa003112002001,0xf50eb014),(0x1400a003002001,0x1480f50eb),(0x1400a003002001,0x1600f50eb)]
noncomputable def s26_st10 (i : Nat) : List Nat := getW swAt ((match i / 64 with
  | 0 => s26_stB10_0
  | 1 => s26_stB10_1
  | 2 => s26_stB10_2
  | 3 => s26_stB10_3
  | _ => []).getD (i % 64) (0,0))
noncomputable def s26_hB10_0 : List (List Nat) := [[0x1017005004003002,0x1000a009,0x138a18004e245,0x138c6c004e2d5],[0x1027014004002003,172073,0x138e14004e343,320471],[0x2b02e004,0x139130004e40c,0x139338004e48d,0x139544004e50e,0x13974c004e592,0x139950004e613],[0x1042017005004003,81936,0x139b44004e690,0x139d6c004e715],[0x102602b00a004003,20,321425],[0x100a009044004003,81958,0x13a038004e7cd,0x13a24c004e84e,321748],[0x1009026010004003,20,0x13a538004e90e],[0x4e014004003,0x13a740004e98e,0x13a85c004e712,322139],[0x100104e004003014,10,0x13aa30004e2c2,0x13ac3c004eacd,0x13ae48004eb50,322516],[0x1051053014004003,40969,322572],[0x1054018017028004,0x1000a019009001,0x13b164004eb11,0x13b268000051a,0x13b36c000155b],[0x1010017028057008,0x1900200a031026,0x138f18004ed05,0x139f38004e489,0x13b640004ed50,0x13b840004edd0,0x13ad44004ea11,0x13b15c004ec11,0x13ba68004ee58,0x146c004eedb,323355],[0x106d003018005014,0x9001002017006,0x139328004ef48,0x193c000028e,0x13a440004e80f,0x13be4c0000113,0x13bf500000414,0x13c164004f014],[0x101706f02801b014,0x1900200a05501d,0x139424004f086,0x13a53c004e84e,0x13c34400014d0,0x13c544004f111,0x13c758004f191,0x13b260004f217,0x1068004f259,323354],[0x1071026010065004,0x2c00a019072001,0x13ae440000f10,0x13ca5000005d4,0x13c154004ec54,0x146c004f1d5,0x13cc6c004f2db],[0x1019036073014004,0x1001706803c,0x13cd44004e549,0x13b94c004f391,0x13cf54004f214,0x13d064004ec95,0x13d268004f459,324378],[0x1026077010014022,0x5303c00a04c002,0x13d318004e302,0x139d34004e649,0x13a940004e8ce,0x13d444004ebd0,0x13d644004f551,0x4d44004f5d1,0x13b34800000d1,0x13c950004ee93,0x1754004f615,0x13bc54004f655,0x13d15c004f417,0x13cc60004f698],[0x101907b009002003,82050,0x13dc24004f6c8,0x13de30004f74a,0x13e034004f7cc,0x13e238004f84d,0x13e438004f8ce,0x13e64c004f952,326100],[0x1086009019002004,137,0x13df20004fa07,0x13ea28004fa49,0x13ec44004fad0,0x13ee4c004fb52,326612],[0x100a01900900204d,0x1400308b,0x13f008004e240,0x13f21c004fc45,0x13e124004fcc8,0x13f53c004fd0a,0x13f644004fb50,0x13f850004fdd3,327252],[0x108e019009002053,12432,0x13fa08004e280,0x13fc1c004fec3,0x13fe24004ff48,0x13ff3c004f90a,0x13ee440050010,0x13f94c0050052],[0x1019005004002003,0xd00a009,0x13fa18004fc05,0x14036c005009a],[0x100500a004003002,0xe00904d,0x14046c004fec6],[0x1052005004003002,0xa00d009091053,326724],[0x100401900d003006,0x901404707b002,0x13e80c004f6c1,0x13f214004f7c4,0x140560004ff06,0x1406640002499,0x14086800501da,328283],[0x101a07d00a003006,0x3c07b04d00e03b,0x13e90c004f701,0x214004fcc4,0x13e1140001c45,0x13fd180000506,0x9500001f0b,0x14065c0000117,0x140b6c0050298,328475],[0x105208003b003006,0x7f00a05301407e,0x13dd040001ec1,0x13ea0c0001003,0x13f4100001c44,0x218004ff85,0x954004f906,0x4600050356,0x140c680050218],[0x100e01900a00400d,0x9304704d003002,0x13eb0c004f941,0x13ed14004fd44,0x140640004ffc6,0x9500050351,0x140f6c005039b],[0x100201400401900d,0x3047053052085,0x13ec0c004f981,0x140014004fd84,0x140538004fb86,0x140844005028f,0x94680050419,328666],[0x102301a04c00a00e,0x5600204d014052,0x3c0c004f9c1,0x13f710004fbc3,0x14011400014c5,0x138c1c004fe46,0x14113000500c9,0x14093800000cc,0x140c440002591,0x14105c0000255,0x140f600000118],[0x102400c004003002,0x1402900a,328837],[0x1034097019004003,0x9900a01402e,0x14144c00504d3,0x1416640050558,0x14186800505d9,0x141a68005065a,329435],[0x107103c04b00a003,0x9c004014,0x14175c0050717,0x141e6c0050758,0x14206c00507db],[0x101400a08005e003,0x409d071040009,0x14225c0050856,0x141a6000508d8,0x1425680050919,329754],[0x1400400a003],[0x102b00100a004003,20,330132],[67149827],[0x2700400a003014,0x14284000509cf,0x142a4c0050a52],[0xa004003],[0x100307107000a004,0x3c02c09e,0x14172c0050acb,0x142954005084c,0x142d6c0050b1b,330651],[0x1014036075019004,0xa03c02b003084,0x141d280050549,0x142f30005088b,0x142a50005068c,0x1431540050c15,0x1433640050c99,0x142e680050d1a],[0x107801402402200a,0x3c003002,0x14242c00506c9,0x1420300050d4c,0x1437540050d95,0x14335c0050c97,0x142e600050e18],[0x102700d004002003,0x140290a3,0x143a140050e42,0x143c540050ed4,331611],[0x10a50480a0019003,0x1400a03c047009,0x143f4c0050f90,0x1441500051013,0x1443540051095,0x14446c000285b],[0x10a8047003,0x144634005114c,0x14483800511ce,0x144a500051253],[0x104b09f08703c003,0x7100a04701907d,0x144c4000512cf,0x144d440051050,0x14600051391,0x14506c00513db,332891],[0x1080014088040003,0x3c0710190ad,0x145340005148f,0x1443440051511,0x1456680051559,332890],[0xae019005004003,0x14584400515d0,0x145a680051654,333531],[0x103c0a0031019008,0x5700200a09f0b0,0x143b180051705,0x1446200050f87,0x144b28004e7c9,0x145230005104b,0x938005164e,0x145d5c00011d4,0x145f5c0051797,0x1461600051817,0x1463600051898,0x14656c005191a,0x14676c005199b],[0x101800301900d005,0x88002009014048,0x1447240051a07,0x144d2c004e80a,0x146938000010e,0x146b400051a90,0x146c640003019,0x146e6c0051b5a],[0x10a10c308301b019,0x4700200a0140a0,0x146f180050f05,0x13a1240051208,0x14532c005138a,0x14705800510cc,0x535c0051c57,0x1473600051c98,0x1475600051d18,0x3c680051d99,334298],[0x100904d03c004003,20,0x1470380051b0e],[0x10190c400d004003,60,0x1478380051dce,0x146140005168f,0x14795c0051c51,0x147b6c0051e97],[0x10c40c5004003014,10,0x1462340050081,335634],[0x10010530c7004003,0x2600a009,0x146d3400518cc],[0x10140c807803c022,0xa04c00204d09f,0x143d1400500c1,0x14441c0051f46,0x13a3240051288,0x147e30005154b,0x145b38005144c,0x146e40005190f,0x147f440051d90,0x1480440000651,0x147b5c00519d1,0x14816000014d7,0x1483600052098,0x3600052118],[0x100b00c004003002,0x1402702900a],[0x101900400900a003,82123,0x1486540052154,336344],[0x10340cd02e004003,0x1401900a0cc,0x148944005220e,0x148b540052291,0x148d5c0052317,0x148f600052398,336920],[0x101400a071011003,0x40400cc08009d,0x149240005244d,0x14945000524d1,0x1490540052555,4952],[0x108105400300a004,102409,0x149660005244c,337371],[0x100c00a005004003,0xe0cc04d,0x14996c0052611],[0x100301100b00a005,0x20090cc014018,0x1489240052687,0x438004e90b,0x4d3c00526ce,0x195c005270f,0x36600051b17,0x149e6c005275b],[0x101401b01a00c00a,0x401900301d002,0x13a5280052288,0x14704c005248b,0x536400527d4,0x14a168005281a]]
noncomputable def s26_hB10_1 : List (List Nat) := [[0x101403c0d0036004,0xcc01900308400a,0x148b2000521c7,0x14a230005250b,0x149f40005240c,0x14a46800528d1,338266],[0x100a00c00b004003,168140,0x149d440052650],[0xa029004003014,0x14972c0050101,338320],[0x105304d051004003,9,337805],[0x100a041002003014,211,0x14a82000529c7,0x14aa300052a49,0x14ac3c0052acd,0x14ae480052b50],[0x100401a00c014002,41,0x14b0140052bc4,0x14b2500052c53,0x14b45c0052cd6],[0x400101400200a,0x14390c004e340,0x14b6200052d45,339411],[0x103000400d014002,0x290d2027,0x14b8140052bc2,0x14b34c0052e52,0x14bb5c0052e94,339737],[0x10d2002047014004,0x2b00a009,0x14be1c0052f46,0x14bf240052a88,0x14c130005300b,0x14c338005308d,0x14c5480053110,340372],[0x101101400b00c002,0x402701a003,0x14b80c0052c02,0x14b45000531d3,0x14bc5c0053216],[0x10c604d002029014,40969,0x141204004e380,0x14c9140050e82,0x14cb1c0053286,0x14ab240053308,0x14ce30005334b,0x14d03800533cd,0x14c540005344f,341137],[0x101400d004002003,0x290270d8,0x14c9100052d42,0x14d45000534d3,341337],[0xd8004003002,341392],[0x100200a00301400c,0x290d9027009,0x14bd1000529c1,0x14d7500053285,0x14d95c0053616,341657],[0x104700400301400d,0x270db002,0x14b6080052a01,0x14aa100052f83,0x14db4c00532c5,0x14dc500053613,341849],[0x102901a00b014003,0x4d00207c00a011,0x14bf0c0052a41,0x14ab140053304,0x14df4c0053792,0x14d95000009d4,0x45c00035d7,341847],[0x100a05e00d00400c,0x47009054003002,0x14b1080052b01,0x14c00c0052e43,0x14b3100000644,0x27340053345,0x14de40005360f,0x14e0640000a59,0x14e168000051a,2331],[0x100200a01100c00b,0x29019009057003,0x14b2080052b41,0x14c20c0052e83,0x14ce1000531c4,0x14b4140053885,0x143b24004e3c7,0x14d33000538cb,0x14d734005358c,0x14df3c005370e,0x1a480053650,0xbb5c00009d3,0x14e4600053817,0x14e66c005395a,0x14e76c000051b],[0x100900a01a01400c,0x29004003002,0x14d01000530c3,0x14d42c0050f09,0x14e7680053858],[0x101a01100d00b004,0x7100300204700a,0x19080052b81,0x14c40c0052ec3,0x29100053204,0x2c140053444,0x14c5140052f05,0x14dd40005368d,0x14e05000009d4,0x14e86c000051b],[0x104703000401400d,0x290270dd003002,0x14d2100052dc2,0x14e1540053913,0x14e8680053a59],[0x102401a01101400b,0x2702900300a023,0x143d240053183,0x14e54c005354b,0x14e95c00539d5,0x14e8600000118],[0x10090140480d4003,0x190cb053051004,0x14eb480053a8f,0x14ed540053b13,0x14ef580053b95,0x14f1640053c17,666],[0x109103400400d003,0x530140510190df,0x14f23c0053ace,0x14f4500053cd0,0x14f6600053d56,0x14f8640053dd8,2970],[0x109c0de014015003,0xa03c00407d091,0x14fa380053e4d,0x14ec3c0053ecf,0x14f54c0053f13,0x716800014d9],[0x101e015053014003,0x7104008f08005b,0x16c0053f4e],[0x10d405b01800d004,0x51009054081003,0x14f9280053ac9,0x145c0053f96,0x196000014d7,666],[0x10510910d4031008,0x1905700200a0de,0x14d3140053fc4,0x14ea1c0053585,0x14fa240053c88,0x14fd2c0053b0a,0x14fe4c004ec0c,0x1463540054014,0x4d600054057,0x14640054099,0x15036800014d9,0x150568005411a,344474],[0x109100301400500d,0x1800900400200a,0x15083c00541ce,0x1960005424f,0x149e680051b58],[0x101b01d053014015,0x200a0090d4052,0x14f3200053504,0x913c00016cd,0x195000023d2,0x36c0001458],[0x100d091005004003,0xe3053014051052,344719],[0x10de05108f00d004,0x1909107100309e,0x14f5280053bc7,0xa600053f8f,0x53640000519,0x3c680000b1a],[0x105300d015014004,0x5103c091036019,0x14f4200053c07,0x2b6c005400e],[0x101e022053015014,0xde05b00200a052,0x150b180053544,0x14f8200053c47,0x4c40005404e,0x8f480002451,0x4540000f14,0x4d5c0001456,0x36c000099b],[0x10a407b00c00300a,0x14019009048,0x150d100054304,0x150f180054386,0x1511680054418],[0x10a407b00300a002,0xe6001009,0x1513100054483,0x1515480054505,0x1517500054593],[0x10e705700a,0x14d7140050f82,0x1518440053a85,345683],[0x100205404701900a,20,0x14eb140053605],[0x10040020eb05700a,20,0x14d9140051042,0x151a440053b05],[0x480030ed01400a,0x151b4c0054403],[0x10030ee0ed00a014,1,0x1486100051083,0x151d40005470f,346002],[0x10ef05306f01400a,16386,331970],[0x10a507101906500a,0x2c004072001003,0x151f140054542,0x14da180054805,0x3c500053bc6,0x146c0054795,0x15226c005485b],[0x108c073019075014,0x3c0030040470a5,0x1516080054442,0x14f01400521c4,0x15241800548c6,0x15183c0054946,0x53500054693,0x1527540054995,0x1529540054a15,0x152a640000295,0x152c680054ad9,346266],[0x10f102407701400a,0x1903c003,0x14440c00545c2,0x152d180053c45,0x15193c0054b86,0x1530540054bd5,0x152b5c0054a97,0x1522600054c58],[0x102d0f700400300d,0x1402e0190f30cf,0x1533080054c82,0x1535140054d05,0x15374c0054d86,0x1539500054e13,0x153b600054e95,0x153d680054f19,0x153f6c0054f9a],[0x10040f70f3003002,0x100a02b0cf,0x1541140055004,0x1543440055090,0x1545500055111],[0x100d006004047003,0xcd02e044021019,0x15473c005518e,0x1549440055210,0x14680055298,0x154c6c00552da],[0x103410502d019006,0x40a702b001003,0x14450c004e400,0x1546100054dc4,0x154d4000536c6,0x154e440000511,0x154f4c00011d3,0x1551640055418,0x155368005549a,349467],[0x101909704700600d,0x1402e00a003021,0x15380c004e440,0x1488140055544,0x15566000553ce,349659],[0x10b002e057097019,0xa04703c0030cd,0x144608004e480,0x15420c0054e43,0x139f0c0055203,0x1559140055605,0x14f2180053706,0x155b5c0055695,0x155d5c0055717,0x155f600055797,0x1561600055818,0x1563680055898,0x146c005591b,350555],[0x100901901400d006,0xa047004001003,0x14470c004e4c0,0x13a01000550c4,0x15661c0052245,0x15683c00559ce,0x156a400055a50,0x156b640004619],[0x10c306f097019014,0xa053003047099,0x144808004e500,0x15440c0054e83,0x13a10c0055243,0x14f3140052284,0x156d180055b06,0x156f580055b94,0x15715c0055c16,0x1573600055c98,0x1575600055d18,0x2e680055d99,350554],[0x10030ce073047014,1,0x140504004e540,0x153b080050541,0x14f41000522c3,0x15502c0055dc5,0x156e34005568c,0x1579400055e0e,0x157b480055e92],[0x10210cd04700600d,0x1402e01903b003,0x141604004e580,0x157c140054f03,0x156f44005544e,352088],[0x107104d02e03c047,0xa009003002072,0x1417040050181,0x14dd140055f84,0x157f340053d45,0x1570380055ace,0x14500056014,352340],[0x100103402d01400d,0x4703e004003106,0x144908004e5c0,0x154a100054f44,0x15523c005608e,0x155f40005558f,0x15835c0055e55,0x1584680055f59],[0x100a00310603e014,1,0x14180400501c1,0x1560340052384,352594],[0x102101404700600d,0x2e11e019003,0x141904004e600,0x148f100054f83,0x1553380056186,0x157140005584f,0x1587640056117],[0x105311e073040014,0xa009003002047,0x141a040050201,0x1588140052403,0x158938005588c,352339],[0x107702e0c803c014,0xa04c0710030cd,0x140904004e640,0x144a0800506c1,0x15450c0054fc3,0x13a30c0055303,0x158a180053e05,0x158c1800562c6,0x155738005550e,0x15764000558cf,0x19440056351,0x1565440056391,0x157b500055e94,0x535c00561d7,0x15906000563d8,0x1592600056458,0x476000564d8,0x1581600001358],[0x1026123003071002,4106,0x1595140056503,0x159744005658f,0x15994c0056611],[0x107100b04d006003,0x1a07d00703b00f,0x3c500000113,0x146c0056695],[0x100405408703b00a,0x14071047001,0x15961400566c3,0x14f9180053786,0x159d6c005671b]]
noncomputable def s26_hB10_2 : List (List Nat) := [[0x107d04d07105700a,16814373,0x159e1000512c2,0x14fa1400537c5,0x15a04c00567d1,354388],[0x107104d00700600a,0x1403c00f00b,0x15a2140051302,0x15a3540053ec6],[0x101100b01400a006,0xac00300904d03b,0x1597140051343,0x11c004e905,0x15a53c005690e,0x7d4c0056990,0x156b5c0000657],[0x101a06f01501400a,0x5303c019001126,0x1598100051382,0x15a718004e944,0x71680055c13],[0x100f00b04d007006,0x7d03b021087071,0x15a8140050701,0xa400053f06,0x3c4c0000691,1307],[0x108703c073014015,0x4d04700a0040d0,0x141d040050281,0x159a100056644,0x15aa180056a46,0x159f3800000c6,0x15a33c000064f,0x15ab44005468f,0x53640001f51,0x15ac680001c5a,352346],[0x100a003128071014,1,0x141e0400502c1,0x159c2c00513c2,355152],[0x100f01504d007006,0xa07d03b07100b,0x14500800507c1,0x3c540056b86,1305],[0x107112907704d014,0xa009003002053,0x1420040050301,0x15af140051442,0x15a030005674b,0x1581440056c0e],[0x100a12d003014002,1236993,0x15b2100056c43,0x15b4400056ccf,355666],[0x103b053006014003,0x71040065015080,355726],[0x105b04005405e03b,0x305301400400a,0x12a100056dc3,0x15b3180052444,0x9440000049,0x15b8580001c56,0x159d680000658],[0x107108005e057011,0x305301413000a,0x15b9100051482,0x14fd140056e84,0x15b6180056d06,0x128004ec06,0x15b84c0000251,0x19540056ed4,0x1562540056f15,0x4d600056f57,0x15a0600056f98,356314],[0x105e01e015053014,0x4008f05b05200a,0x14920c00514c2,0x71600057006],[0x105e015053006014,0x7104006503b01e,0x14930c0051502,356422],[0x100408f040065011,0x100305301400a,0x1421040050341,0x15b5180057084,0x803c0001c8a,0x19440056e0f,0x2c680001358,0x15816800011da],[0x1052015040053014,0x7108000401e,0x14940c0050881,0x15bb3800570c6],[0x1040015053006014,0x7108003b01e,0x14950c00508c1,0x15bc380057106],[0x101501e053014011,0x5b04d00a001052,0x1455080050901,0x15bd380057146,0x40540002011,7643],[0x101e053014006011,0x4008003b015,0x1456080050941,0x15be380057186],[0x100900401900a002,307,0x15c81000571c1,0x159b340057245,0x15ca500056dce],[0x100213404701900a,81921,0x14e014004ec40,0x15b8280053f85],[0x900301900a014,0x15cb480052584],[0x105313504701900a,4098,0x14e110004ec80],[0x105605b0c802400a,0x5413601400403c,0x15ca0c004ecc0,0x159d300057306,0x15cd6000011d5,1624],[0x10570b205800c00a,25,0x15cf040057381,0x15d10c0057403,0x15d2180053886,0x13b41c00574c6,0x14e3300051709,0x1558380053fcc,0x15b944005678f,0x15d5680057518,357787],[0x10b109505800a002,729097,0x15d80c00575c1,0x1559300057645,0x15da4c0056e8e],[0x10d006603c075019,0x530140040470b0,0x15d410004ee40,0x14e4140057684,0x15db180054005,0x15dd180057706,0x15181c00518c6,0x159f240055688,0x15bb2c005468a,0x156230005778c,0x15e05c00577d7,0x15e2680057859,0x15e46800578da,0xa68005795a],[0x104d0bc04c06a00a,9,0x146408004ee80,0x14e5100057543,0x15e6140054044,0x15631c0054646,0x15a0280056f49,0x15df4000579ce,0x15e8480057810,0x15ea4c0057a52],[0x105711701100b00a,0x9019014,0x146508004eec0,0x15eb100053884,0x15d6140057b04,0x1502180053986,0x15a1240055908,0x15ee4c0057b4a,0x15e1540057bd3,0x15e8600057c16,359000],[0x11170bf0e400a014,36867,0x15f1400051982],[0x10020c105306b00a,0x2b004001,0x146708004ef00,0x15f21400539c4,350535],[0xa014009004003,359636],[0x13f003019009014,0x14680c004ef40,0x1566200052684,0x15a6400055a0f,359698],[0x113e003009019014,43,0x146908004ef80,0x15071400526c4,0x15682000559c7,0x15f5480056909,359828],[0x101900a00904d014,0x260030020e4,0x146a08004efc0,0x15f7100052703,0x15691c0054205,0x15a6240056948,0x15f5400057e0f,0x15ea4c0057e51],[0x19009014,0x146b08004f000,0x15fb0c0057e83,0x156a180054244,0x15fd300057f07,0x15ea380057f8d],[0x100e01900d00a00b,0x4d009014004011,0x15ff14004f040,0x15f41c0051b05,0x15f83c0055acb,0x15f54000011d0,360475],[0x103600401901400d,41008,0x146d180058046,0x15fe3c0057e4f,0x1600680058099],[0x100e01101400a00b,0x904c04d056024,0x146e0c0057cc1,0x149e1800580c6,0x15ea3c0057d8e,0x19600058097,360472],[0x101405301a00c00a,0x8d00901901c,0x1605040058101,0x16070c0058183,0x146f24004f087,350990],[0x100902701c00a002,141,0x16090c0058201,0x156d300058284,0x15c03800569cd,0x160c4c00582d2,361300],[0x10c308f01901a00a,0x4071140014070,0x160e10004f1c0,0x160b180051c04,0x53640055c0a,0x3c680000b1a],[0x1075019053015014,0x8f00a02b0090c3,0x149f0c004f200,0x160f180058305,0x3c5c0055b88,4571],[0x101e01505301400a,0x2601903c142024,0x147608004f240,0x1610180058345,351624],[0x114302c00403c002,0x2b02600a,0x1612140058441,0x15c23800547cb,0x160e440057fd1],[0x100e00b047007004,0x1901107100303c,0x1a440054807,361691],[0x104703c00b00700d,0x1901100406500e,0x1614140050ac1,0x1a440000290,0x16156c00003d2],[0x104703c00d00700a,0x1107100b,0x161614004f280,361947],[0x100a00303c02c014,176166,0x142c040050381],[0x104703c00b00700d,0x1a07101100400e,0x142d04004f2c0,0x15211c0058606,0xa440000651,978],[0x105304d14504703c,0xa009003002,0x140f04004f300,0x14e8100050b81,0x1522180058645,0x160034005604a,362126],[0x103005307400400d,0x3c0190d1047014,0x161c0400586c1,0x161e080058742,0x16201000587c4,0x1523340000ac5,0x15a93c0055dce,0x15db4c0058851,0x1623540058895,0x1625680058919],[0x10d10740040c5002,176138,0x1627100058981,0x15aa34005490b,0x15dc4000570ce,0x160f440058051,363028],[0x100300d047015004,0x53019036073014,0x15dd380054947,0x162a440058a50,0x3c6000031d7,13336],[0x107301401504700d,0x11e05301901e004,0x14a20c0050bc1,0x162b180058845,0x162c40005778e,3864],[0x113c0f0036030019,0x5302b004047052,0x1629180058886,0x1578240058b47,0x162c300056aca,0x162f640058b8f,363546],[0x101907504701500d,0xa053014135004,0x14a30c004f3c0,0x16311800588c5,3864],[0x101e052053015014,0x2b00a0d003c0c8,0x143204004f400,0x1628140053a44,0x152a1c0058c86,0x76280055e88,0x15df3800016cd,0x4c40005808f,0x4540000651,0x266c0000997,0x4d6c00011db],[0x10d00c807605303c,155691,0x141004004f440,0x1624100050cc1,0x152b180058cc5,0x15e0300055ec7,0x1634380058bcd],[0x10040d004701500d,0x5301901e014145,0x143404004f480,0x1635180058945,0x1630400054b07,3863],[0x104d053029023024,0x4c0c900a014079,0x1637040058d81,0x16380c0000f03,0x26140058e43,0x141120004f4c7,0x163a300051f49,0x163b44005628e,0x163c540057993,0x16335c0058f55,364440],[0x100a0c9079029002,38,0x16400c0058fc1,0x152d2c00542ca,0x15c53800562cc,0x160344005730f,0x16324c0058411],[0x101500f00e04d007,0x1400301102200b,0x152e1c0058e85,0x56340056308,0x4c440059050,0x534c0000291,0x3c540000114]]
noncomputable def s26_hB10_3 : List (List Nat) := [[0x100f07700e04d007,0x5601401100b015,0x147e080050d41,0x1642180058ec5,0x4c4400590d0,0x534c0000291,0x3c540004a54],[0x105201a04c00a00e,0x4d01405607a024,0x164404004f600,0x163c180051fc3,0x16451c0059046,0x1643300056349,0x1646380000f0e,0x26400057a8f,0x16345c00579d3,0x1647600000658],[0x100b00f04d00700a,0x1406b011024015,0x148008004f640,0x1648180058f45,0x158e200059246,0x534c0001dcc,0x3c540003054,12821],[0x100b01500e04d007,0x141450110c800f,0x143804004f680,0x164a180058f85,0x56340054c47,0x4c4400591d0,0x534c0000291,3860]]
noncomputable def s26_h10 (i : Nat) : List Nat := (match i / 64 with
  | 0 => s26_hB10_0
  | 1 => s26_hB10_1
  | 2 => s26_hB10_2
  | 3 => s26_hB10_3
  | _ => []).getD (i % 64) []
noncomputable def s26_chk10 (j : Nat) : Bool := stOKF false s26_T s26_t 9 706 s26_st9 (s26_st10 j) (s26_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_0 : sp s26_chk10 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_1 : sp s26_chk10 16 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_2 : sp s26_chk10 16 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_3 : sp s26_chk10 16 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_4 : sp s26_chk10 16 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_5 : sp s26_chk10 16 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_6 : sp s26_chk10 16 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_7 : sp s26_chk10 16 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_8 : sp s26_chk10 16 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_9 : sp s26_chk10 16 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_10 : sp s26_chk10 16 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_11 : sp s26_chk10 16 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C10_12 : sp s26_chk10 4 192 := span_ok (by decide +kernel)
private theorem s26_C10 : sp s26_chk10 196 0 := (range_split s26_C10_0 (range_split s26_C10_1 (range_split s26_C10_2 (range_split s26_C10_3 (range_split s26_C10_4 (range_split s26_C10_5 (range_split s26_C10_6 (range_split s26_C10_7 (range_split s26_C10_8 (range_split s26_C10_9 (range_split s26_C10_10 (range_split s26_C10_11 s26_C10_12))))))))))))
theorem s26_I10 : LevelNF false s26_T 10 196 s26_st10 := levelStepF s26_B s26_W s26_I9 s26_C10
noncomputable def s26_stB11_0 : List (Nat × Nat) := [(0xa00300c002001,962580),(0xa00300200100f,962580),(0xa0c1003002001,962580),(0x800a003002001,962580),(0x1400a003002001,962967),(0xa0030020010ed,962580),(0x1400a003002001,975083),(0xa004003002001,962580),(0x500a003002001,962580),(0x1400a003002001,962621),(0x1400a003002001,1548523),(0x600a003002001,962580),(0x1400a003002001,962617),(0xa003198002001,962580),(0x1400a003002001,987371),(0x1400a003002001,962607),(0x1400a003002001,999659),(0x1400a003002001,1003755)]
noncomputable def s26_st11 (i : Nat) : List Nat := getW swAt (s26_stB11_0.getD i (0,0))
noncomputable def s26_hB11_0 : List (List Nat) := [[0x1009026004001003,43,0x138a14004e242,0x138c2c004e2c8,0x138e30004e34b,0x139038004e3cd,0x139238004e44e,0x139440004e4cf,0x139644004e551,0x13984c004e5d2,321108],[0x100107b019002009,149,0x139b0c004e681,0x139d14004e704,0x139e20004e246,0x13a028004e7c9,0x13a234004e84c,0x13a448004e8ce,0x13a650004e953],[0x100100900400a003,155691,0x138d1c004e9c5,0x13a924004ea08,0x13ab3c004ea8a,0x13ad44004eb10,0x13af44004eb91,0x13b14c004ec12,322708],[0x100109f00402b003,9,0x13b314004e781,0x13b51c004ed06,0x13b624004e388,0x13b830004edca,0x13b934004eacc,0x13bb38004ee8e,0x13bd4c004ef12,0x13bf4c004ef93,323604],[0x10010260ca004003,176137,0x13c114004e7c1,0x13c31c004f086,0x13c428004e3c9,0x13c634004f14b,0x13c738004eb0d,0x13bc40004f20e,0x13ca50004f251,0x13cc50004f2d4],[0x1009001029014002,0xc502602b,0x13ce08004f341,0x13d00c004f3c2,0x13d210004f443,0x138a18004f4c4,0x13b320004e9c7,0x13d428004f049,0x13d62c004f54a,0x13d834004f5cc,0x13da40004f64f,0x13dc48004f6d1,0x13de50004f753],[0x10090010de004003,43,0x13d410004e801,0x13df18004f544,0x13e120004f807,0x139228004f889,0x13e430004f8cb,0x13e634004f94d,0x13af38004f9ce,0x13e940004fa0f,0x13ea48004efd1,324371],[0x260a500900100a,0x13ec08004fac2,0x13b40c004e342,0x13d614004f084,0x13ed34004f7c5,0x13ef40004fb8f,0x13f144004fc11,0x13f348004fc91,0x13f550004fd13],[0x90cd02b001,0x13a104004e2c0,0x13b508004ea01,0x13f70c004fd83,0x138e0c004fe03,0x13d714004f0c4,0x13f930004f805,0x13ee30004fe8c,0x13fc38004fecd,0x13fe44004ff4e,0x140048004ffd2,0x14024c0050053,0x14044c00500d3,328020],[0x11220710ca026001,176137,0x13a904004e881,0x140610004ed82,0x138f1000501c4,0x13e114004f605,0x140930005020b,0x13ef34005028d,0x140c3800502ce,0x1400400050350,0x140f500050391,0x1411500050414],[0x100912c040001014,155691,0x13aa04004e8c1,0x13c40c004edc2,0x141214004f884,0x13921400504c5,0x141530005050b,0x141738005058d,0x14183c004fc8e,0x141a440050650,0x141b480050111,0x14114c0050713],[0x105402b00901900a,155649,0x141d0c004e4c0,0x13c510004eac3,0x13e314004f645,0x140824004fb88,0x141e48005050a,0x14204c00507d3,329812],[0xb00ca05700900a,0x13b908004e500,0x1423100050884,0x13da14004eb04,0x13ed18004f905,0x140920004fec7,0x141528004fbc9,0x1424440050790,0x1426500050953,0x14285000509d4],[0xe4019014009,0x142904004e540,0x13c710004ee83,0x142a18004f945,0x140b24004ff08,0x142c340050acc,0x142e480050b4d,0x1430500050bd3],[0x260c306f00900a,0x13bb08004e580,0x13db10004f203,0x143114004f984,0x13af140050c85,0x140c20004ff47,0x13f2280050589,0x1434400050ccf,0x1435480050811,330259],[0x107203c0ca02b026,36865,0x13a404004e5c0,0x143610004ec01,0x13bc100050dc4,0x13e814004f705,0x143824004fcc6,0x1418280050009,0x141e340050e4d,0x1433380050b8e,0x143b500050e94,331540],[0x90d002b073,0x13a504004e600,0x13c90c004ec41,0x13e910004f744,0x143e140050f45,0x13bf140050fc5,0x13fe1c004fd06,0x1419240050388,0x140428005100a,0x142f34005090c,0x1441380050d0d,0x142038005108e,0x14444800510d2,0x143c4c0051153],[0x90ca0c8026077,0x13a604004e640,0x13c008004ec81,0x13ea10004f784,0x1447140051185,0x13cc140051205,0x14051c004fd46,0x14492800506c9,0x14212c005044a,0x143034005094c,0x144a380050d4d,0x14283800512ce,0x14444000510d0,0x143c440051311]]
noncomputable def s26_h11 (i : Nat) : List Nat := s26_hB11_0.getD i []
noncomputable def s26_chk11 (j : Nat) : Bool := stOKF false s26_T s26_t 10 196 s26_st10 (s26_st11 j) (s26_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C11_0 : sp s26_chk11 16 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C11_1 : sp s26_chk11 2 16 := span_ok (by decide +kernel)
private theorem s26_C11 : sp s26_chk11 18 0 := (range_split s26_C11_0 s26_C11_1)
theorem s26_I11 : LevelNF false s26_T 11 18 s26_st11 := levelStepF s26_B s26_W s26_I10 s26_C11
noncomputable def s26_stB12_0 : List (Nat × Nat) := [(0x1400a003002001,235)]
noncomputable def s26_st12 (i : Nat) : List Nat := getW swAt (s26_stB12_0.getD i (0,0))
noncomputable def s26_hB12_0 : List (List Nat) := [[0xca02b001,0x138a04004e240,0x138c08004e2c1,0x138e10004e343,0x139014004e3c4,0x13921c004e446,0x139424004e4c8,0x13962c004e54a,0x139830004e5cb,0x139a38004e64d]]
noncomputable def s26_h12 (i : Nat) : List Nat := s26_hB12_0.getD i []
noncomputable def s26_chk12 (j : Nat) : Bool := stOKF false s26_T s26_t 11 18 s26_st11 (s26_st12 j) (s26_h12 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C12 : sp s26_chk12 1 0 := span_ok (by decide +kernel)
theorem s26_I12 : LevelNF false s26_T 12 1 s26_st12 := levelStepF s26_B s26_W s26_I11 s26_C12
theorem s26_L : LowN false s26_R s26_T 13 := lowSearchF s26_B s26_I12 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 12 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (18369895808702668928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 13 := s26_L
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 14]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79868__k13_aux

theorem PEqualNP.Outside.V_meta_79868__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808702668928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808702668928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79868__k13_aux.upper, PEqualNP.Outside.V_meta_79868__k13_aux.lower⟩
