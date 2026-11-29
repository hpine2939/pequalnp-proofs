import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79104__k11_aux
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
def sw4 : Nat := 0x2aaa2aaa2aaa2aaa
def sw5 : Nat := 0x8888888888888888
def sw6 : Nat := 0xa0a0a0a0a0a0a0a0
def sw7 : Nat := 0xc0c0c0c0c0c0c0c0
def sw8 : Nat := 0x8080808080808080
def sw9 : Nat := 0xaaa0aaa0aaa0aaa
def sw10 : Nat := 0x22aa22aa22aa22aa
def sw11 : Nat := 0xc8c8c8c8c8c8c8c8
def sw12 : Nat := 0xffff0000ffff0000
def sw13 : Nat := 0x33ff20a033ff20a0
def sw14 : Nat := 0xaa88aa88aa88aa88
def sw15 : Nat := 0xffffa0a0ffffa0a0
def sw16 : Nat := 0xfafac800fafac800
def sw17 : Nat := 0xffccff80ffccff80
def sw18 : Nat := 0x33007f0033007f00
def sw19 : Nat := 0xfafa0000fafa
def sw20 : Nat := 0xffffa080ffffa080
def sw21 : Nat := 0xfaf80000faf8
def sw22 : Nat := 0xa2a2a2a2a2a2a2a2
def sw23 : Nat := 0x8880888088808880
def sw24 : Nat := 0x7770777077707770
def sw25 : Nat := 0xaaa0aaa0aaa0aaa0
def sw26 : Nat := 0xfafafafafafafafa
def sw27 : Nat := 0xcc00cc00cc00cc
def sw28 : Nat := 0x4c4c4c4c4c4c4c4c
def sw29 : Nat := 0xaa00aa00aa00aa
def sw30 : Nat := 0xffffcc00ffffcc00
def sw31 : Nat := 0x3300330033003300
def sw32 : Nat := 0xaaaa8800aaaa8800
def sw33 : Nat := 0x3333202033332020
def sw34 : Nat := 0xf0f0c000f0f0c000
def sw35 : Nat := 0xff00a000ff00a0
def sw36 : Nat := 0xeca0eca0eca0eca0
def sw37 : Nat := 0x32fa32fa32fa32fa
def sw38 : Nat := 0xcc00cc00cc00cc00
def sw39 : Nat := 0xb3a0b3a0b3a0b3a0
def sw40 : Nat := 0xa080a080a080a080
def sw41 : Nat := 0xfaf8faf8faf8faf8
def sw42 : Nat := 0xc800c800c800c8
def sw43 : Nat := 0x3700370037003700
def sw44 : Nat := 0xfac8fac8fac8fac8
def sw45 : Nat := 0xffccffccffccffcc
def sw46 : Nat := 0xaf8caf8caf8caf8c
def sw47 : Nat := 0x7350735073507350
def sw48 : Nat := 0xcae0cae0cae0cae
def sw49 : Nat := 0x222a222a222a222a
def sw50 : Nat := 0xf8f8f8f8f8f8f8f8
def sw51 : Nat := 0x88008800880088
def sw52 : Nat := 0xfff0fff0fff0fff0
def sw53 : Nat := 0xe0e0e0e0e0e0e0e0
def sw54 : Nat := 0xee00ee00ee00ee
def sw55 : Nat := 0xeeee0000eeee
def sw56 : Nat := 0x3232323232323232
def sw57 : Nat := 0xf0c0f0c0f0c0f0c0
def sw58 : Nat := 0xfa00fa00fa00fa
def sw59 : Nat := 0xa0a0a0a0a0a0a0a
def sw60 : Nat := 0x5050505050505050
def sw61 : Nat := 0x88aa88aa88aa88aa
def sw62 : Nat := 0xa8a8a8a8a8a8a8a8
def sw63 : Nat := 0xc0c0c0c0c0c0c0c
def sw64 : Nat := 0xffff3030ffff3030
def sw65 : Nat := 0xfffff000fffff000
def sw66 : Nat := 0xa0aaa0aaa0aaa0aa
def sw67 : Nat := 0xeeeeeeeeeeeeeeee
def sw68 : Nat := 0x2222222222222222
def sw69 : Nat := 0xaa00aa00aa00aa00
def sw70 : Nat := 0xfcfcfcfcfcfcfcfc
def sw71 : Nat := 0x3030303030303030
def sw72 : Nat := 0xf000f000f000f000
def sw73 : Nat := 0xf000f000f000f0
def sw74 : Nat := 0xffffffff00000000
def sw75 : Nat := 0xff88ff88ff88ff88
def sw76 : Nat := 0x44cc44cc44cc44cc
def sw77 : Nat := 0xff0cff0cff0cff0c
def sw78 : Nat := 0xc0ccc0ccc0ccc0cc
def sw79 : Nat := 0x4444444444444444
def sw80 : Nat := 0xe0e0e0e0e0e0e0e
def sw81 : Nat := 0xccccc8c8ccccc8c8
def sw82 : Nat := 0xfffffafafffffafa
def sw83 : Nat := 0xffffaaaaffffaaaa
def sw84 : Nat := 0xfffff0f0fffff0f0
def sw85 : Nat := 0xf0f0a0a0f0f0a0a
def sw86 : Nat := 0xfff8fff8fff8fff8
def sw87 : Nat := 0xfffff8f8fffff8f8
def sw88 : Nat := 0xe0e00000e0e
def sw89 : Nat := 0xe000e000e000e
def sw90 : Nat := 0xffff8888ffff8888
def sw91 : Nat := 0x7700770077007700
def sw92 : Nat := 0x700070007000700
def sw93 : Nat := 0xf0f0f8f8f0f0f8f8
def sw94 : Nat := 0xffff0088ffff0088
def sw95 : Nat := 0x6666666666666666
def sw96 : Nat := 0xffff00ccffff00cc
def sw97 : Nat := 0xee00ee00ee00ee00
def sw98 : Nat := 0xe000e000e000e00
def sw99 : Nat := 0xf0e0f0e0f0e0f0e
def sw100 : Nat := 0xffee0000ffee
def sw101 : Nat := 0xff220000ff22
def sw102 : Nat := 0xffff0044ffff0044
def sw103 : Nat := 0xc0c0e0e0c0c0e0e
def sw104 : Nat := 0xccee0000ccee
def sw105 : Nat := 0xffffaa88ffffaa88
def sw106 : Nat := 0x888800008888
def sw107 : Nat := 0xcccc0000cccc
def sw108 : Nat := 0xffeeffeeffeeffee
def sw109 : Nat := 0xff22ff22ff22ff22
def sw110 : Nat := 0x222200002222
def sw111 : Nat := 0xff44ff44ff44ff44
def sw112 : Nat := 0x444400004444
def sw113 : Nat := 0xaaaa0000aaaa
def sw114 : Nat := 0xffffccccffffcccc
def sw115 : Nat := 0xcc88cc88cc88cc88
def sw116 : Nat := 0x3322332233223322
def sw117 : Nat := 0xffaa0000ffaa
def sw118 : Nat := 0xffaaffaaffaaffaa
def sw119 : Nat := 0xcccceeeecccceeee
def sw120 : Nat := 0xcc44cc44cc44cc44
def sw121 : Nat := 0x5544554455445544
def sw122 : Nat := 0xaaaaeeeeaaaaeeee
def sw123 : Nat := 0xaa22aa22aa22aa22
def sw124 : Nat := 0xff00ffccff00ffcc
def sw125 : Nat := 0xf0f0f000f0f0f000
def sw126 : Nat := 0xfffff888fffff888
def sw127 : Nat := 0xfff08880fff08880
def sw128 : Nat := 0xfff0ff80fff0ff80
def sw129 : Nat := 0xff00f800ff00f800
def sw130 : Nat := 0xff008800ff008800
def sw131 : Nat := 0xffffff88ffffff88
def sw132 : Nat := 0xf0f0f080f0f0f080
def sw133 : Nat := 0xf8f8f888f8f8f888
def sw134 : Nat := 0xaaaaaaaa88888888
def sw135 : Nat := 0xecececececececec
def sw136 : Nat := 0xffffa0a0cccc8080
def sw137 : Nat := 0xfaf0faf0c8c0c8c0
def sw138 : Nat := 0xfaaafaaaf888f888
def sw139 : Nat := 0xffffff00ffffff00
def sw140 : Nat := 0xf0f08080f0f08080
def sw141 : Nat := 0xf888f888f888f888
def sw142 : Nat := 0xffffffffcccccccc
def sw143 : Nat := 0xeccceccceccceccc
def sw144 : Nat := 0xffffa000ffffa000
def sw145 : Nat := 0xfaf0faf0faf0faf0
def sw146 : Nat := 0xffffaa00ffffaa00
def sw147 : Nat := 0xffffa8a8ffffa8a8
def sw148 : Nat := 0xfc00fc00fc00fc00
def sw149 : Nat := 0xfffffc00fffffc00
def sw150 : Nat := 0xaaaaa8a8aaaaa8a8
def sw151 : Nat := 0xff00fc00ff00fc00
def sw152 : Nat := 0xfcfcfc00fcfcfc00
def sw153 : Nat := 0xfffff0c0fffff0c0
def sw154 : Nat := 0xffccf0c0ffccf0c0
def sw155 : Nat := 0xff00cc00ff00cc00
def sw156 : Nat := 0xfff0ccc0fff0ccc0
def sw157 : Nat := 0xfafafafaf8f8f8f8
def sw158 : Nat := 0xffaaffaaff88ff88
def sw159 : Nat := 0xffffaaaaffff8888
def sw160 : Nat := 0xfff0fff0ccc0ccc0
def sw161 : Nat := 0xff00f000ff00f000
def sw162 : Nat := 0xfffff0f0ccccc0c0
def sw163 : Nat := 0xfcccfcccfcccfccc
def sw164 : Nat := 0xfffffffff000f000
def sw165 : Nat := 0xaaaaa000aaaaa000
def sw166 : Nat := 0xccccc000ccccc000
def sw167 : Nat := 0xfffffcccfffffccc
def sw168 : Nat := 0xffffaaa0ffffaaa0
def sw169 : Nat := 0xa000a000a000a000
def sw170 : Nat := 0xeecceecceecceecc
def sw171 : Nat := 0xffffc0c0ffffc0c0
def sw172 : Nat := 0xfffffcfcfffffcfc
def sw173 : Nat := 0xfcf0fcf0fcf0fcf0
def sw174 : Nat := 0xaaaa8888aaaa8888
def sw175 : Nat := 0xf0f0c0c0f0f0c0c0
def sw176 : Nat := 0xccc0ccc0ccc0ccc0
def sw177 : Nat := 0xaaaaa0a0aaaaa0a0
def sw178 : Nat := 0xccccc0c0ccccc0c0
def sw179 : Nat := 0xaaaaaa00aaaaaa00

def s14_T : Nat := 0xe8e8e8e8e8e8e8e8
def s14_R : List Nat := [0, 1, 2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s14_Y : ∀ i < 0, SliceN true s14_R s14_T (s14_zAt i) := by omega
def s14_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s14_cutAt (i : Nat) : CutV := mkCutF true s14_zAt (s14_cAt i)
def s14_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s14_permAt (_ : Nat) : List Nat := []
def s14_t : FTabs := ⟨0, s14_cutAt, [3,5,6], 0, s14_kwAt, 0, s14_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_W : FTabsP true s14_R s14_T s14_t :=
  ⟨cutsGoodF s14_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s14_T (s14_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s14_T (s14_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s14_st2 (_ : Nat) : List Nat := []
theorem s14_I2 : LevelNF true s14_T 2 0 s14_st2 := by intro j hj; omega
noncomputable def s14_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2]
  | _ => []
noncomputable def s14_h3 : Nat → List (List Nat)
  | 0 => [[],[],[]]
  | _ => []
noncomputable def s14_chk3 (j : Nat) : Bool := stOKF true s14_T s14_t 2 0 s14_st2 (s14_st3 j) (s14_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s14_C3 : ∀ j, 0 ≤ j → j < 1 → s14_chk3 j = true := span_ok (by decide +kernel : span s14_chk3 1 0 = true)
theorem s14_I3 : LevelNF true s14_T 3 1 s14_st3 := levelStepF s14_B s14_W s14_I2 s14_C3
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchF s14_B s14_I3 (by omega) (by decide +kernel)

def s23_T : Nat := 0xeee8eee8eee8eee8
def s23_R : List Nat := [0, 1, 2, 3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s23_B s14_B s14_L (by decide +kernel)
def s23_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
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
def s23_t : FTabs := ⟨1, s23_cutAt, [3,5,6,9,10], 0, s23_kwAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st3 (_ : Nat) : List Nat := []
theorem s23_I3 : LevelNF true s23_T 3 0 s23_st3 := by intro j hj; omega
noncomputable def s23_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s23_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[0]]
  | _ => []
noncomputable def s23_chk4 (j : Nat) : Bool := stOKF true s23_T s23_t 3 0 s23_st3 (s23_st4 j) (s23_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C4 : ∀ j, 0 ≤ j → j < 1 → s23_chk4 j = true := span_ok (by decide +kernel : span s23_chk4 1 0 = true)
theorem s23_I4 : LevelNF true s23_T 4 1 s23_st4 := levelStepF s23_B s23_W s23_I3 s23_C4
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchF s23_B s23_I4 (by omega) (by decide +kernel)

def s13_T : Nat := 0xeae8eae8eae8eae8
def s13_R : List Nat := [0, 1, 2, 3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s13_B s14_B s14_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 1, SliceN true s13_R s13_T (s13_zAt i) := by
  intro i hi; interval_cases i
  · exact s13_S0
def s13_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_permAt (_ : Nat) : List Nat := []
def s13_t : FTabs := ⟨1, s13_cutAt, [3,5,6,9,14], 0, s13_kwAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st3 (_ : Nat) : List Nat := []
theorem s13_I3 : LevelNF true s13_T 3 0 s13_st3 := by intro j hj; omega
noncomputable def s13_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s13_h4 : Nat → List (List Nat)
  | 0 => [[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s13_chk4 (j : Nat) : Bool := stOKF true s13_T s13_t 3 0 s13_st3 (s13_st4 j) (s13_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C4 : ∀ j, 0 ≤ j → j < 1 → s13_chk4 j = true := span_ok (by decide +kernel : span s13_chk4 1 0 = true)
theorem s13_I4 : LevelNF true s13_T 4 1 s13_st4 := levelStepF s13_B s13_W s13_I3 s13_C4
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchF s13_B s13_I4 (by omega) (by decide +kernel)

def s21_T : Nat := 0xa880a880a880a880
def s21_R : List Nat := [0, 1, 2, 3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s21_B s14_B s14_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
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
def s21_t : FTabs := ⟨1, s21_cutAt, [7,11,13], 0, s21_kwAt, 0, s21_permAt⟩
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
  | 0 => [[0],[0],[0],[],[],[]]
  | _ => []
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 0 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C4 : ∀ j, 0 ≤ j → j < 1 → s21_chk4 j = true := span_ok (by decide +kernel : span s21_chk4 1 0 = true)
theorem s21_I4 : LevelNF true s21_T 4 1 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchF s21_B s21_I4 (by omega) (by decide +kernel)

def s27_T : Nat := 0xe880e880e880e880
def s27_R : List Nat := [0, 1, 2, 3]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s27_B s14_B s14_L (by decide +kernel)
theorem s27_S1 : SliceN true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s27_B s14_B s14_L (by decide +kernel)
theorem s27_S2 : SliceN true s27_R s27_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s27_B s14_B s14_L (by decide +kernel)
theorem s27_S3 : SliceN true s27_R s27_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s27_B s14_B s14_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xff00ff00ff00ff00,4,[0,1,2])
  | 3 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 4, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
  · exact s27_S1
  · exact s27_S2
  · exact s27_S3
def s27_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | _ => (0,[])
def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s27_permAt : Nat → List Nat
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
def s27_t : FTabs := ⟨4, s27_cutAt, [7,11,13,14], 0, s27_kwAt, 11, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s27_st2 (_ : Nat) : List Nat := []
theorem s27_I2 : LevelNF true s27_T 2 0 s27_st2 := by intro j hj; omega
noncomputable def s27_st3 : Nat → List Nat
  | 0 => [sw4,sw1,sw2,sw3]
  | 1 => [sw5,sw6,sw7,sw3]
  | _ => []
noncomputable def s27_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | 1 => [[0],[1],[],[0],[],[]]
  | _ => []
noncomputable def s27_chk3 (j : Nat) : Bool := stOKF true s27_T s27_t 2 0 s27_st2 (s27_st3 j) (s27_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C3 : ∀ j, 0 ≤ j → j < 2 → s27_chk3 j = true := span_ok (by decide +kernel : span s27_chk3 2 0 = true)
theorem s27_I3 : LevelNF true s27_T 3 2 s27_st3 := levelStepF s27_B s27_W s27_I2 s27_C3
noncomputable def s27_st4 : Nat → List Nat
  | 0 => [sw8,sw0,sw1,sw2,sw3]
  | 1 => [sw9,sw0,sw1,sw2,sw3]
  | 2 => [sw5,sw6,sw1,sw2,sw3]
  | _ => []
noncomputable def s27_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[2,10006],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[0],[],[3],[],[0],[],[],[10064],[],[]]
  | _ => []
noncomputable def s27_chk4 (j : Nat) : Bool := stOKF true s27_T s27_t 3 2 s27_st3 (s27_st4 j) (s27_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C4 : ∀ j, 0 ≤ j → j < 3 → s27_chk4 j = true := span_ok (by decide +kernel : span s27_chk4 3 0 = true)
theorem s27_I4 : LevelNF true s27_T 4 3 s27_st4 := levelStepF s27_B s27_W s27_I3 s27_C4
noncomputable def s27_st5 : Nat → List Nat
  | 0 => [sw5,sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s27_h5 : Nat → List (List Nat)
  | 0 => [[0],[1],[10000,3,10073],[10001,2,10074],[0,1],[10128,1],[10129,1],[10132,0],[10133,0],[]]
  | _ => []
noncomputable def s27_chk5 (j : Nat) : Bool := stOKF true s27_T s27_t 4 3 s27_st4 (s27_st5 j) (s27_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C5 : ∀ j, 0 ≤ j → j < 1 → s27_chk5 j = true := span_ok (by decide +kernel : span s27_chk5 1 0 = true)
theorem s27_I5 : LevelNF true s27_T 5 1 s27_st5 := levelStepF s27_B s27_W s27_I4 s27_C5
noncomputable def s27_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s27_h6 : Nat → List (List Nat)
  | 0 => [[10000,0,1],[10002,1,3],[10003,1,2],[10007,0,3],[10008,0,2],[10009,2,3]]
  | _ => []
noncomputable def s27_chk6 (j : Nat) : Bool := stOKF true s27_T s27_t 5 1 s27_st5 (s27_st6 j) (s27_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C6 : ∀ j, 0 ≤ j → j < 1 → s27_chk6 j = true := span_ok (by decide +kernel : span s27_chk6 1 0 = true)
theorem s27_I6 : LevelNF true s27_T 6 1 s27_st6 := levelStepF s27_B s27_W s27_I5 s27_C6
theorem s27_L : LowN true s27_R s27_T 7 := lowSearchF s27_B s27_I6 (by omega) (by decide +kernel)

def s30_T : Nat := 0xeac8eac8eac8eac8
def s30_R : List Nat := [0, 1, 2, 3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 0, SliceN true s30_R s30_T (s30_zAt i) := by omega
def s30_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s30_permAt (_ : Nat) : List Nat := []
def s30_t : FTabs := ⟨0, s30_cutAt, [3,6,9], 0, s30_kwAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st2 (_ : Nat) : List Nat := []
theorem s30_I2 : LevelNF true s30_T 2 0 s30_st2 := by intro j hj; omega
noncomputable def s30_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s30_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s30_chk3 (j : Nat) : Bool := stOKF true s30_T s30_t 2 0 s30_st2 (s30_st3 j) (s30_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C3 : ∀ j, 0 ≤ j → j < 1 → s30_chk3 j = true := span_ok (by decide +kernel : span s30_chk3 1 0 = true)
theorem s30_I3 : LevelNF true s30_T 3 1 s30_st3 := levelStepF s30_B s30_W s30_I2 s30_C3
theorem s30_L : LowN true s30_R s30_T 4 := lowSearchF s30_B s30_I3 (by omega) (by decide +kernel)

def s32_T : Nat := 0xeac8e880eac8e880
def s32_R : List Nat := [0, 1, 2, 3, 4]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_S0 : SliceN true s32_R s32_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s32_B s23_B s23_L (by decide +kernel)
theorem s32_S1 : SliceN true s32_R s32_T (0xaaaaaaaaaaaaaaaa,5,[1, 3, 2, 4]) := mkSlice (w:=1) s32_B s23_B s23_L (by decide +kernel)
theorem s32_S2 : SliceN true s32_R s32_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s32_B s14_B s14_L (by decide +kernel)
theorem s32_S3 : SliceN true s32_R s32_T (0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s32_B s13_B s13_L (by decide +kernel)
theorem s32_S4 : SliceN true s32_R s32_T (0xff00ff00ff00ff,5,[1, 0, 2, 4]) := mkSlice (w:=0) s32_B s21_B s21_L (by decide +kernel)
theorem s32_S5 : SliceN true s32_R s32_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s32_B s14_B s14_L (by decide +kernel)
theorem s32_S6 : SliceN true s32_R s32_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s32_B s13_B s13_L (by decide +kernel)
theorem s32_S7 : SliceN true s32_R s32_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s32_B s14_B s14_L (by decide +kernel)
theorem s32_S8 : SliceN true s32_R s32_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s32_B s27_B s27_L (by decide +kernel)
theorem s32_S9 : SliceN true s32_R s32_T (0xffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s32_B s30_B s30_L (by decide +kernel)
theorem s32_S10 : SliceN true s32_R s32_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s32_B s14_B s14_L (by decide +kernel)
theorem s32_S11 : SliceN true s32_R s32_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s32_B s14_B s14_L (by decide +kernel)
theorem s32_S12 : SliceN true s32_R s32_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s32_B s14_B s14_L (by decide +kernel)
def s32_zAt : Nat → SliceD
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
theorem s32_Y : ∀ i < 13, SliceN true s32_R s32_T (s32_zAt i) := by
  intro i hi; interval_cases i
  · exact s32_S0
  · exact s32_S1
  · exact s32_S2
  · exact s32_S3
  · exact s32_S4
  · exact s32_S5
  · exact s32_S6
  · exact s32_S7
  · exact s32_S8
  · exact s32_S9
  · exact s32_S10
  · exact s32_S11
  · exact s32_S12
def s32_cAt : Nat → Nat × List (Nat × Nat × Nat)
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
def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s32_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
def s32_t : FTabs := ⟨17, s32_cutAt, [7,11,13,14,19,22,23,25,27,29,30], 0, s32_kwAt, 2, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s32_st3 (_ : Nat) : List Nat := []
theorem s32_I3 : LevelNF true s32_T 3 0 s32_st3 := by intro j hj; omega
noncomputable def s32_st4 : Nat → List Nat
  | 0 => [sw10,sw11,sw2,sw3,sw12]
  | 1 => [sw13,sw0,sw1,sw2,sw3]
  | 2 => [sw14,sw1,sw2,sw3,sw15]
  | 3 => [sw0,sw1,sw2,sw16,sw3]
  | 4 => [sw0,sw1,sw2,sw17,sw15]
  | 5 => [sw18,sw0,sw1,sw2,sw15]
  | 6 => [sw14,sw11,sw2,sw3,sw12]
  | 7 => [sw19,sw14,sw1,sw2,sw3]
  | 8 => [sw14,sw1,sw2,sw3,sw20]
  | 9 => [sw21,sw14,sw1,sw2,sw3]
  | _ => []
noncomputable def s32_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[],[],[],[],[]]
  | 7 => [[],[],[],[],[],[],[],[],[],[]]
  | 8 => [[],[],[],[],[],[],[],[],[],[]]
  | 9 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s32_chk4 (j : Nat) : Bool := stOKF true s32_T s32_t 3 0 s32_st3 (s32_st4 j) (s32_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C4 : ∀ j, 0 ≤ j → j < 10 → s32_chk4 j = true := span_ok (by decide +kernel : span s32_chk4 10 0 = true)
theorem s32_I4 : LevelNF true s32_T 4 10 s32_st4 := levelStepF s32_B s32_W s32_I3 s32_C4
noncomputable def s32_st5 : Nat → List Nat
  | 0 => [sw5,sw22,sw1,sw2,sw3,sw12]
  | 1 => [sw23,sw0,sw1,sw2,sw3,sw12]
  | 2 => [sw24,sw0,sw1,sw2,sw3,sw12]
  | 3 => [sw5,sw25,sw1,sw2,sw3,sw12]
  | 4 => [sw10,sw1,sw2,sw26,sw3,sw12]
  | 5 => [sw27,sw28,sw0,sw2,sw3,sw12]
  | 6 => [sw29,sw0,sw1,sw2,sw30]
  | 7 => [sw6,sw0,sw1,sw2,sw3,sw30]
  | 8 => [sw0,sw1,sw2,sw26,sw3,sw30]
  | 9 => [sw27,sw0,sw1,sw2,sw3,sw15]
  | 10 => [sw31,sw0,sw1,sw2,sw3,sw15]
  | 11 => [sw32,sw0,sw1,sw2,sw3,sw30]
  | 12 => [sw33,sw0,sw1,sw2,sw3,sw15]
  | 13 => [sw0,sw1,sw34,sw2,sw3,sw30]
  | 14 => [sw35,sw0,sw1,sw2,sw3,sw15]
  | 15 => [sw0,sw1,sw36,sw2,sw3,sw12]
  | 16 => [sw37,sw0,sw1,sw2,sw3,sw12]
  | 17 => [sw6,sw14,sw1,sw2,sw3,sw12]
  | 18 => [sw19,sw0,sw38,sw1,sw2,sw3]
  | 19 => [sw0,sw39,sw1,sw2,sw3,sw12]
  | 20 => [sw14,sw1,sw2,sw26,sw3,sw12]
  | 21 => [sw27,sw0,sw11,sw2,sw3,sw12]
  | 22 => [sw31,sw0,sw11,sw2,sw3,sw12]
  | 23 => [sw40,sw14,sw1,sw2,sw3,sw12]
  | 24 => [sw14,sw1,sw2,sw41,sw3,sw12]
  | 25 => [sw42,sw0,sw11,sw2,sw3,sw12]
  | 26 => [sw43,sw0,sw11,sw2,sw3,sw12]
  | 27 => [sw0,sw1,sw2,sw44,sw3,sw12]
  | 28 => [sw19,sw0,sw1,sw2,sw3,sw45]
  | 29 => [sw19,sw27,sw0,sw1,sw2,sw3]
  | 30 => [sw0,sw46,sw1,sw2,sw3,sw12]
  | 31 => [sw19,sw31,sw0,sw1,sw2,sw3]
  | 32 => [sw47,sw0,sw1,sw2,sw3,sw12]
  | 33 => [sw48,sw0,sw1,sw2,sw3,sw12]
  | 34 => [sw49,sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s32_h5 : Nat → List (List Nat)
  | 0 => [[0],[],[3],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[3],[2],[9,7],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[0],[],[3],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[10000],[],[],[],[],[],[4],[],[]]
  | 5 => [[2],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 6 => [[4],[5],[],[],[],[],[],[],[],[]]
  | 7 => [[],[],[],[],[9,10065],[],[],[],[],[],[],[],[],[],[]]
  | 8 => [[],[],[],[],[],[],[10129,5],[],[],[],[],[],[4,12],[10192,9],[]]
  | 9 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 10 => [[],[],[13,2],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 11 => [[],[],[10257,10321],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 12 => [[],[],[7,2],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 13 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[9],[]]
  | 14 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 15 => [[],[],[],[],[],[],[],[],[],[],[],[9,7],[],[],[]]
  | 16 => [[],[0],[],[1],[7,9],[],[],[],[],[],[],[],[],[],[]]
  | 17 => [[0],[10001],[],[6,5],[10128,10],[],[],[],[],[],[],[],[],[],[]]
  | 18 => [[],[7,9],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 19 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 20 => [[],[],[],[],[],[],[10384,0],[],[],[],[],[],[5,6],[10,10448],[]]
  | 21 => [[],[1],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 22 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 23 => [[],[0,10001],[],[6,5],[10512,10],[],[],[],[],[],[],[],[],[],[]]
  | 24 => [[],[],[],[],[],[],[10384,0],[],[],[],[],[],[5,6],[10,10576],[]]
  | 25 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 26 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 27 => [[],[],[0],[],[],[],[1],[],[],[0],[],[],[1],[7,9],[]]
  | 28 => [[],[],[],[],[9,7],[],[],[],[10448,1],[],[],[],[],[2,3],[]]
  | 29 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 30 => [[0],[],[],[],[],[],[0],[],[],[],[],[],[],[],[]]
  | 31 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 32 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 33 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 34 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s32_chk5 (j : Nat) : Bool := stOKF true s32_T s32_t 4 10 s32_st4 (s32_st5 j) (s32_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C5_0 : ∀ j, 0 ≤ j → j < 32 → s32_chk5 j = true := span_ok (by decide +kernel : span s32_chk5 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C5_1 : ∀ j, 32 ≤ j → j < 35 → s32_chk5 j = true := span_ok (by decide +kernel : span s32_chk5 3 32 = true)
private theorem s32_C5 : ∀ j, 0 ≤ j → j < 35 → s32_chk5 j = true := (range_split s32_C5_0 s32_C5_1)
theorem s32_I5 : LevelNF true s32_T 5 35 s32_st5 := levelStepF s32_B s32_W s32_I4 s32_C5
noncomputable def s32_st6 : Nat → List Nat
  | 0 => [sw5,sw0,sw1,sw2,sw50,sw3,sw12]
  | 1 => [sw51,sw5,sw0,sw1,sw2,sw3,sw12]
  | 2 => [sw29,sw5,sw0,sw1,sw2,sw3,sw12]
  | 3 => [sw5,sw0,sw1,sw2,sw3,sw52,sw12]
  | 4 => [sw0,sw1,sw53,sw3,sw12]
  | 5 => [sw54,sw0,sw1,sw2,sw12]
  | 6 => [sw55,sw0,sw1,sw2,sw3]
  | 7 => [sw10,sw0,sw1,sw2,sw3,sw12]
  | 8 => [sw0,sw1,sw2,sw3,sw15]
  | 9 => [sw29,sw0,sw38,sw1,sw2,sw12]
  | 10 => [sw6,sw0,sw38,sw1,sw2,sw3,sw12]
  | 11 => [sw6,sw0,sw1,sw2,sw3,sw45,sw12]
  | 12 => [sw27,sw6,sw0,sw1,sw2,sw3,sw12]
  | 13 => [sw31,sw6,sw0,sw1,sw2,sw3,sw12]
  | 14 => [sw14,sw0,sw1,sw2,sw3,sw12]
  | 15 => [sw14,sw1,sw2,sw3,sw12]
  | 16 => [sw56,sw0,sw2,sw3,sw12]
  | 17 => [sw0,sw1,sw2,sw26,sw3,sw45,sw12]
  | 18 => [sw27,sw0,sw1,sw2,sw26,sw3,sw12]
  | 19 => [sw31,sw0,sw1,sw2,sw26,sw3,sw12]
  | 20 => [sw0,sw1,sw57,sw3,sw12]
  | 21 => [sw58,sw0,sw1,sw2,sw12]
  | 22 => [sw19,sw0,sw1,sw2,sw3]
  | 23 => [sw27,sw59,sw0,sw1,sw2,sw3,sw12]
  | 24 => [sw27,sw60,sw0,sw1,sw2,sw3,sw12]
  | 25 => [sw61,sw0,sw1,sw2,sw3,sw12]
  | 26 => [sw31,sw60,sw0,sw1,sw2,sw3,sw12]
  | 27 => [sw62,sw0,sw1,sw2,sw3,sw12]
  | 28 => [sw22,sw0,sw1,sw2,sw3,sw12]
  | 29 => [sw29,sw63,sw0,sw1,sw2,sw3,sw12]
  | 30 => [sw0,sw1,sw2,sw3,sw64]
  | 31 => [sw0,sw1,sw2,sw3,sw65]
  | 32 => [sw25,sw0,sw1,sw2,sw3,sw12]
  | 33 => [sw66,sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s32_h6 : Nat → List (List Nat)
  | 0 => [[],[],[2,3],[2],[],[],[],[],[],[],[],[2],[1,0],[],[],[],[],[],[],[],[]]
  | 1 => [[4],[5],[10001],[],[],[],[],[],[],[6,5],[],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[5],[5],[0,10001],[],[],[],[],[],[],[6,4],[],[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[3,2],[6,4],[10064,3,10128],[],[],[],[],[10192,1],[],[],[],[10193,0],[],[],[],[],[],[],[]]
  | 4 => [[0,1],[1],[1],[1],[0],[0],[0],[2],[2],[5]]
  | 5 => [[1],[0],[2],[5],[0],[1],[1],[0],[0],[2]]
  | 6 => [[1],[0],[2],[5],[0],[1],[1],[0],[0],[2]]
  | 7 => [[4],[5],[2,3],[0,1],[7,9],[5],[10256,10321],[4],[],[],[],[],[],[],[]]
  | 8 => [[2],[2],[2],[2],[2,10385],[10449,10513,10576,10640],[10705,9,10768],[2],[2],[10833,9,10896]]
  | 9 => [[4],[6,4],[0],[],[],[1],[],[],[],[4,5],[2],[4,12,10384],[],[],[]]
  | 10 => [[],[2,10960,4],[],[],[],[10449,10],[],[],[],[],[],[],[],[],[10448,7],[],[],[],[],[],[]]
  | 11 => [[],[0,10257],[],[6,4],[2,0,11025],[10513,10],[],[],[],[11088,1],[],[],[],[],[],[],[2,3],[],[],[],[7,11153]]
  | 12 => [[2,5,6],[],[],[],[],[],[],[0,10320],[],[],[10576,10],[],[],[],[],[],[],[],[],[],[]]
  | 13 => [[0,11216,2],[],[],[3,2],[],[],[],[],[],[6,4],[10640,10],[],[],[],[],[],[],[],[],[],[]]
  | 14 => [[0],[0],[2,3],[1,5],[7,9],[0],[11088,11280,11345,11409],[5],[10],[],[0],[],[],[],[6,5]]
  | 15 => [[0],[11472,11536,11601,11665],[5],[10],[0],[0],[0],[5],[10],[5,6]]
  | 16 => [[0],[0],[0],[0],[1],[1],[1],[2],[2],[5]]
  | 17 => [[],[],[],[],[11280,1],[],[],[11281,0],[],[],[],[],[],[2,3],[],[4,6],[11728,0,1],[10,11792],[],[],[7,11793]]
  | 18 => [[],[],[],[6,1,5],[],[],[],[],[],[],[],[],[11344,0],[],[],[],[],[],[4,6],[10,11856],[]]
  | 19 => [[],[],[],[0,1,11921],[],[],[],[],[],[],[],[],[11408,0],[],[],[],[],[],[4,6],[10,11984],[]]
  | 20 => [[0],[2],[2],[2],[0],[0],[0],[2],[2],[5]]
  | 21 => [[1],[6],[2],[6],[1],[1],[1],[2],[7],[2]]
  | 22 => [[1],[7],[2],[7],[1],[1],[1],[2],[11152,11792,11856,11984],[2]]
  | 23 => [[3,2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 24 => [[1,5,6],[],[],[],[],[],[],[],[],[6,4],[],[],[],[],[],[],[],[],[],[],[]]
  | 25 => [[0],[0],[2,3],[4],[7,9],[0],[],[4],[],[],[0],[],[],[],[10]]
  | 26 => [[0,12048,1],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 27 => [[0],[0],[1,2],[4,5],[7,9],[0],[2],[5],[10],[0,2],[],[],[],[],[]]
  | 28 => [[3],[2],[1,0],[4,6],[7,9],[10000,2],[2],[],[],[2],[],[],[],[],[]]
  | 29 => [[3,12112,6],[],[],[3,2],[],[],[],[],[],[6,4],[],[],[],[],[],[],[],[],[2],[],[]]
  | 30 => [[0],[2],[2],[2],[0],[0],[0],[2],[2],[5]]
  | 31 => [[2],[2],[2],[2],[2,5],[4],[5],[2],[2],[4]]
  | 32 => [[3],[10064,0,12177],[1,2],[1,2],[7,9],[10192,2],[2],[2,6],[12],[],[],[],[2],[],[]]
  | 33 => [[3],[5],[1,2],[2],[7,9],[],[2],[4],[],[2,3],[],[],[2],[],[]]
  | _ => []
noncomputable def s32_chk6 (j : Nat) : Bool := stOKF true s32_T s32_t 5 35 s32_st5 (s32_st6 j) (s32_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C6_0 : ∀ j, 0 ≤ j → j < 32 → s32_chk6 j = true := span_ok (by decide +kernel : span s32_chk6 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C6_1 : ∀ j, 32 ≤ j → j < 34 → s32_chk6 j = true := span_ok (by decide +kernel : span s32_chk6 2 32 = true)
private theorem s32_C6 : ∀ j, 0 ≤ j → j < 34 → s32_chk6 j = true := (range_split s32_C6_0 s32_C6_1)
theorem s32_I6 : LevelNF true s32_T 6 34 s32_st6 := levelStepF s32_B s32_W s32_I5 s32_C6
noncomputable def s32_st7 : Nat → List Nat
  | 0 => [sw5,sw0,sw1,sw2,sw3,sw12]
  | 1 => [sw0,sw1,sw67,sw2,sw3,sw12]
  | 2 => [sw68,sw0,sw1,sw2,sw3,sw12]
  | 3 => [sw6,sw0,sw1,sw2,sw3,sw12]
  | 4 => [sw0,sw1,sw2,sw26,sw3,sw12]
  | 5 => [sw27,sw0,sw1,sw2,sw3,sw12]
  | 6 => [sw31,sw0,sw1,sw2,sw3,sw12]
  | 7 => [sw69,sw0,sw1,sw2,sw3,sw12]
  | 8 => [sw0,sw1,sw2,sw70,sw3,sw12]
  | 9 => [sw29,sw0,sw1,sw2,sw3,sw12]
  | 10 => [sw71,sw0,sw1,sw2,sw3,sw12]
  | 11 => [sw0,sw1,sw72,sw2,sw3,sw12]
  | 12 => [sw0,sw1,sw2,sw3,sw52,sw12]
  | 13 => [sw73,sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s32_h7 : Nat → List (List Nat)
  | 0 => [[0],[1],[2,10000,3,10065],[5,10001,6,10064],[7,8],[0,1],[2],[5,1,10128],[7],[2,0,10129],[5],[7,0,8],[2,10192,5],[2,8],[5,8]]
  | 1 => [[0,1],[0,1],[1],[1],[1],[0],[0],[0],[0],[0,2,10256,10321],[0,4,10257,5,10320],[0,7,8,10384],[2],[2],[5]]
  | 2 => [[0,8],[0],[0,3,2],[0,5],[0,10],[0,1],[2],[5],[7],[0,2],[0],[0],[2,5],[2,10],[5]]
  | 3 => [[2],[2,0,10449],[1],[2,6,4],[2,11,10512],[2],[1,2],[2],[2],[2,10577],[10640,10704,10768,10832],[7,11],[2],[2],[7,11]]
  | 4 => [[1],[1,2],[1],[1],[1],[2],[1,10897,10961,0,11024],[10705,11088,11152,11216],[7],[1,2],[2],[2,3],[1,4,11281,6,11344],[1,7,8,11408],[7]]
  | 5 => [[5,6],[4],[5,2,3],[0],[5,6],[5],[10768,11152,11472,11536],[4,5,6],[10,12],[5],[4,0],[5],[4,5],[10,12],[4,5]]
  | 6 => [[0,1,11600],[0],[0,3,2],[0,4],[0,10],[0],[10832,11216,11537,11664],[4],[10],[0],[0,4],[0],[4],[10],[4,10]]
  | 7 => [[4,6],[4,0,5],[2,4,3],[1],[4,14],[5],[2],[1,4],[7],[2,5],[4,5],[5],[2,4],[2,14],[4,14]]
  | 8 => [[0],[2],[0,11728,1],[5],[10],[0,2],[0],[0],[0],[0,3],[2,3],[2,3],[0,4,5],[0,7,10],[5]]
  | 9 => [[4],[6,0,11793],[2,6,3],[1],[6,12],[10128,1,5],[2],[4,1],[7],[2,5,11856],[4,10576,5,6],[7,5,12],[2,6],[2,12],[4,6,12]]
  | 10 => [[0,1,2],[0],[0,2],[0,5],[0,10,11920,8],[0,2],[2],[2],[2],[0,2],[0],[0],[2],[2],[5]]
  | 11 => [[2],[2],[2],[2],[2],[2,0,5],[2,5],[4],[5],[2],[2,3],[2,16,11984],[2,4],[2],[4]]
  | 12 => [[10192,2,5],[2],[4,2,6],[3,12048,1],[12],[2,3],[4,5],[3,12049,0],[12],[2,4],[3],[2,3],[2],[4,6],[3,7,12]]
  | 13 => [[2],[2,0,12113],[2],[2,3],[2,12],[2],[2],[2],[2],[2],[4,5],[12],[2,4],[2],[4,6]]
  | _ => []
noncomputable def s32_chk7 (j : Nat) : Bool := stOKF true s32_T s32_t 6 34 s32_st6 (s32_st7 j) (s32_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C7 : ∀ j, 0 ≤ j → j < 14 → s32_chk7 j = true := span_ok (by decide +kernel : span s32_chk7 14 0 = true)
theorem s32_I7 : LevelNF true s32_T 7 14 s32_st7 := levelStepF s32_B s32_W s32_I6 s32_C7
noncomputable def s32_st8 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s32_h8 : Nat → List (List Nat)
  | 0 => [[10000,10064,10128,10129],[10192,10256,10321,10385],[10448,10513,10576,10641],[8,15],[10449,10512,10577,10640],[10193,10257,10320,10384],[8,15],[10704,10768,10832,10833],[8,15],[8,15]]
  | _ => []
noncomputable def s32_chk8 (j : Nat) : Bool := stOKF true s32_T s32_t 7 14 s32_st7 (s32_st8 j) (s32_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s32_C8 : ∀ j, 0 ≤ j → j < 1 → s32_chk8 j = true := span_ok (by decide +kernel : span s32_chk8 1 0 = true)
theorem s32_I8 : LevelNF true s32_T 8 1 s32_st8 := levelStepF s32_B s32_W s32_I7 s32_C8
theorem s32_L : LowN true s32_R s32_T 9 := lowSearchF s32_B s32_I8 (by omega) (by decide +kernel)

def s0_T : Nat := 0xeee0e8a0ece0e880
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,5,37)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0xffffffff,9,[1, 2, 0, 3, 4]) := mkSlice (w:=0) s0_B s32_B s32_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0xffffffff,9,[1,2,0,3,4])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 1, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
def s0_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt (_ : Nat) : List Nat := []
def s0_t : FTabs := ⟨1, s0_cutAt, [7,11,13,14,21,22,26,37,43,54,57], 0, s0_kwAt, 0, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s0_st8 (_ : Nat) : List Nat := []
theorem s0_I8 : LevelNF true s0_T 8 0 s0_st8 := by intro j hj; omega
noncomputable def s0_st9 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12,sw74]
  | _ => []
noncomputable def s0_h9 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 0 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : ∀ j, 0 ≤ j → j < 1 → s0_chk9 j = true := span_ok (by decide +kernel : span s0_chk9 1 0 = true)
theorem s0_I9 : LevelNF true s0_T 9 1 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
theorem s0_L : LowN true s0_R s0_T 10 := lowSearchF s0_B s0_I9 (by omega) (by decide +kernel)

def s12_T : Nat := 0xeaa8eaa8eaa8eaa8
def s12_R : List Nat := [0, 1, 2, 3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s12_Y : ∀ i < 0, SliceN true s12_R s12_T (s12_zAt i) := by omega
def s12_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s12_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
def s12_t : FTabs := ⟨0, s12_cutAt, [3,5,7,9,11,13,14], 0, s12_kwAt, 6, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s12_st2 (_ : Nat) : List Nat := []
theorem s12_I2 : LevelNF true s12_T 2 0 s12_st2 := by intro j hj; omega
noncomputable def s12_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw75]
  | 1 => [sw76,sw0,sw2,sw3]
  | 2 => [sw0,sw11,sw2,sw3]
  | 3 => [sw54,sw0,sw1,sw2]
  | 4 => [sw0,sw7,sw70,sw3]
  | 5 => [sw0,sw1,sw2,sw77]
  | 6 => [sw0,sw78,sw2,sw3]
  | _ => []
noncomputable def s12_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s12_chk3 (j : Nat) : Bool := stOKF true s12_T s12_t 2 0 s12_st2 (s12_st3 j) (s12_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C3 : ∀ j, 0 ≤ j → j < 7 → s12_chk3 j = true := span_ok (by decide +kernel : span s12_chk3 7 0 = true)
theorem s12_I3 : LevelNF true s12_T 3 7 s12_st3 := levelStepF s12_B s12_W s12_I2 s12_C3
noncomputable def s12_st4 : Nat → List Nat
  | 0 => [sw5,sw0,sw1,sw2,sw3]
  | 1 => [sw0,sw1,sw67,sw2,sw3]
  | 2 => [sw29,sw0,sw1,sw2,sw3]
  | 3 => [sw79,sw0,sw1,sw2,sw3]
  | 4 => [sw0,sw7,sw1,sw2,sw3]
  | 5 => [sw0,sw1,sw2,sw70,sw3]
  | 6 => [sw27,sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s12_h4 : Nat → List (List Nat)
  | 0 => [[],[],[10001,10068],[10000,10069],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[10130,10193],[10131,10192],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[10256],[],[]]
  | 5 => [[],[],[],[],[10256],[],[],[],[],[]]
  | 6 => [[],[],[10321,10388],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 7 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C4 : ∀ j, 0 ≤ j → j < 7 → s12_chk4 j = true := span_ok (by decide +kernel : span s12_chk4 7 0 = true)
theorem s12_I4 : LevelNF true s12_T 4 7 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
noncomputable def s12_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s12_h5 : Nat → List (List Nat)
  | 0 => [[10000,10064,10132,10192],[10002,10066,10129,10194],[10003,10067,10128,10195],[10256,10320,10385,10388],[10257,10321,10384,10389],[10260,10324,10386,10387]]
  | _ => []
noncomputable def s12_chk5 (j : Nat) : Bool := stOKF true s12_T s12_t 4 7 s12_st4 (s12_st5 j) (s12_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C5 : ∀ j, 0 ≤ j → j < 1 → s12_chk5 j = true := span_ok (by decide +kernel : span s12_chk5 1 0 = true)
theorem s12_I5 : LevelNF true s12_T 5 1 s12_st5 := levelStepF s12_B s12_W s12_I4 s12_C5
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchF s12_B s12_I5 (by omega) (by decide +kernel)

def s16_T : Nat := 0xa8888880a8888880
def s16_R : List Nat := [0, 1, 2, 3, 4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_S0 : SliceN true s16_R s16_T (0xaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) s16_B s12_B s12_L (by decide +kernel)
def s16_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4])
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
def s16_t : FTabs := ⟨1, s16_cutAt, [7,11,19,29], 0, s16_kwAt, 0, s16_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_W : FTabsP true s16_R s16_T s16_t :=
  ⟨cutsGoodF s16_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s16_T (s16_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s16_T (s16_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s16_st5 (_ : Nat) : List Nat := []
theorem s16_I5 : LevelNF true s16_T 5 0 s16_st5 := by intro j hj; omega
noncomputable def s16_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s16_h6 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s16_chk6 (j : Nat) : Bool := stOKF true s16_T s16_t 5 0 s16_st5 (s16_st6 j) (s16_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C6 : ∀ j, 0 ≤ j → j < 1 → s16_chk6 j = true := span_ok (by decide +kernel : span s16_chk6 1 0 = true)
theorem s16_I6 : LevelNF true s16_T 6 1 s16_st6 := levelStepF s16_B s16_W s16_I5 s16_C6
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchF s16_B s16_I6 (by omega) (by decide +kernel)

def s50_T : Nat := 0xa8888880a8888880
def s50_R : List Nat := [0, 1, 2, 3, 4]
def s50_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_L : LowN false s50_R s50_T 7 := lower_down s16_L

def s46_T : Nat := 0xeaa8eaa8eaa8eaa8
def s46_R : List Nat := [0, 1, 2, 3]
def s46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 6 := lower_down s12_L

def s22_T : Nat := 0xeeeaeee8eeeaeee8
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s22_B s13_B s13_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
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
def s22_t : FTabs := ⟨1, s22_cutAt, [3,5,6,9,10,17,22,26], 0, s22_kwAt, 0, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s22_st4 (_ : Nat) : List Nat := []
theorem s22_I4 : LevelNF true s22_T 4 0 s22_st4 := by intro j hj; omega
noncomputable def s22_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s22_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[0],[],[],[0],[0],[0],[0]]
  | _ => []
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 0 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5 : ∀ j, 0 ≤ j → j < 1 → s22_chk5 j = true := span_ok (by decide +kernel : span s22_chk5 1 0 = true)
theorem s22_I5 : LevelNF true s22_T 5 1 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
theorem s22_L : LowN true s22_R s22_T 6 := lowSearchF s22_B s22_I5 (by omega) (by decide +kernel)

def s56_T : Nat := 0xeeeaeee8eeeaeee8
def s56_R : List Nat := [0, 1, 2, 3, 4]
def s56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s56_B : baseOK s56_T s56_R s56_E = true := by decide +kernel
theorem s56_L : LowN false s56_R s56_T 6 := lower_down s22_L

def s24_T : Nat := 0xa888a880a888a880
def s24_R : List Nat := [0, 1, 2, 3, 4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) s24_B s13_B s13_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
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
def s24_t : FTabs := ⟨1, s24_cutAt, [7,11,13,19,29], 0, s24_kwAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st4 (_ : Nat) : List Nat := []
theorem s24_I4 : LevelNF true s24_T 4 0 s24_st4 := by intro j hj; omega
noncomputable def s24_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s24_h5 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s24_chk5 (j : Nat) : Bool := stOKF true s24_T s24_t 4 0 s24_st4 (s24_st5 j) (s24_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C5 : ∀ j, 0 ≤ j → j < 1 → s24_chk5 j = true := span_ok (by decide +kernel : span s24_chk5 1 0 = true)
theorem s24_I5 : LevelNF true s24_T 5 1 s24_st5 := levelStepF s24_B s24_W s24_I4 s24_C5
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchF s24_B s24_I5 (by omega) (by decide +kernel)

def s58_T : Nat := 0xa888a880a888a880
def s58_R : List Nat := [0, 1, 2, 3, 4]
def s58_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s58_B : baseOK s58_T s58_R s58_E = true := by decide +kernel
theorem s58_L : LowN false s58_R s58_T 6 := lower_down s24_L

def s26_T : Nat := 0xe888e880e888e880
def s26_R : List Nat := [0, 1, 2, 3, 4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN true s26_R s26_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s26_B s27_B s27_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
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
def s26_t : FTabs := ⟨1, s26_cutAt, [7,11,13,14,19,29], 0, s26_kwAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st6 (_ : Nat) : List Nat := []
theorem s26_I6 : LevelNF true s26_T 6 0 s26_st6 := by intro j hj; omega
noncomputable def s26_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s26_h7 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s26_chk7 (j : Nat) : Bool := stOKF true s26_T s26_t 6 0 s26_st6 (s26_st7 j) (s26_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C7 : ∀ j, 0 ≤ j → j < 1 → s26_chk7 j = true := span_ok (by decide +kernel : span s26_chk7 1 0 = true)
theorem s26_I7 : LevelNF true s26_T 7 1 s26_st7 := levelStepF s26_B s26_W s26_I6 s26_C7
theorem s26_L : LowN true s26_R s26_T 8 := lowSearchF s26_B s26_I7 (by omega) (by decide +kernel)

def s60_T : Nat := 0xe888e880e888e880
def s60_R : List Nat := [0, 1, 2, 3, 4]
def s60_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s60_B : baseOK s60_T s60_R s60_E = true := by decide +kernel
theorem s60_L : LowN false s60_R s60_T 8 := lower_down s26_L

def s66_T : Nat := 0xeac8e880eac8e880
def s66_R : List Nat := [0, 1, 2, 3, 4]
def s66_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s66_B : baseOK s66_T s66_R s66_E = true := by decide +kernel
theorem s66_L : LowN false s66_R s66_T 9 := lower_down s32_L

def s47_T : Nat := 0xeae8eae8eae8eae8
def s47_R : List Nat := [0, 1, 2, 3]
def s47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_L : LowN false s47_R s47_T 5 := lower_down s13_L

def s20_T : Nat := 0xe8a8e8a8e8a8e8a8
def s20_R : List Nat := [0, 1, 2, 3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s20_B s14_B s14_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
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
def s20_t : FTabs := ⟨1, s20_cutAt, [3,5,11,13,14], 0, s20_kwAt, 0, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s20_st3 (_ : Nat) : List Nat := []
theorem s20_I3 : LevelNF true s20_T 3 0 s20_st3 := by intro j hj; omega
noncomputable def s20_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s20_h4 : Nat → List (List Nat)
  | 0 => [[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s20_chk4 (j : Nat) : Bool := stOKF true s20_T s20_t 3 0 s20_st3 (s20_st4 j) (s20_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C4 : ∀ j, 0 ≤ j → j < 1 → s20_chk4 j = true := span_ok (by decide +kernel : span s20_chk4 1 0 = true)
theorem s20_I4 : LevelNF true s20_T 4 1 s20_st4 := levelStepF s20_B s20_W s20_I3 s20_C4
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchF s20_B s20_I4 (by omega) (by decide +kernel)

def s25_T : Nat := 0xeee8eae8eee8eae8
def s25_R : List Nat := [0, 1, 2, 3, 4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s25_B s20_B s20_L (by decide +kernel)
theorem s25_S1 : SliceN true s25_R s25_T (0xff000000ff,4,[0, 1, 2]) := mkSlice (w:=0) s25_B s14_B s14_L (by decide +kernel)
theorem s25_S2 : SliceN true s25_R s25_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s25_B s23_B s23_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 1 => (0xff000000ff,4,[0,1,2])
  | 2 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 3, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
def s25_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | _ => (0,[])
def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s25_t : FTabs := ⟨3, s25_cutAt, [3,5,6,9,11,14,19,21,22,25,26], 0, s25_kwAt, 1, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s25_st3 (_ : Nat) : List Nat := []
theorem s25_I3 : LevelNF true s25_T 3 0 s25_st3 := by intro j hj; omega
noncomputable def s25_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw50,sw3,sw12]
  | 1 => [sw0,sw1,sw2,sw75,sw12]
  | 2 => [sw80,sw0,sw1,sw3,sw12]
  | 3 => [sw54,sw0,sw1,sw2,sw12]
  | _ => []
noncomputable def s25_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s25_chk4 (j : Nat) : Bool := stOKF true s25_T s25_t 3 0 s25_st3 (s25_st4 j) (s25_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C4 : ∀ j, 0 ≤ j → j < 4 → s25_chk4 j = true := span_ok (by decide +kernel : span s25_chk4 4 0 = true)
theorem s25_I4 : LevelNF true s25_T 4 4 s25_st4 := levelStepF s25_B s25_W s25_I3 s25_C4
noncomputable def s25_st5 : Nat → List Nat
  | 0 => [sw5,sw0,sw1,sw2,sw3,sw12]
  | 1 => [sw0,sw1,sw67,sw2,sw3,sw12]
  | 2 => [sw68,sw0,sw1,sw2,sw3,sw12]
  | 3 => [sw79,sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s25_h5 : Nat → List (List Nat)
  | 0 => [[],[],[10000,0],[10064,1],[2,1],[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[0,10128],[1,10192],[1,2],[],[],[]]
  | 2 => [[],[],[],[],[2,1],[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[1,2],[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 4 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5 : ∀ j, 0 ≤ j → j < 4 → s25_chk5 j = true := span_ok (by decide +kernel : span s25_chk5 4 0 = true)
theorem s25_I5 : LevelNF true s25_T 5 4 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s25_h6 : Nat → List (List Nat)
  | 0 => [[10000,10064,10128,10192],[0],[1],[1,2],[0],[1],[1,2],[0],[0],[1]]
  | _ => []
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF true s25_T s25_t 5 4 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6 : ∀ j, 0 ≤ j → j < 1 → s25_chk6 j = true := span_ok (by decide +kernel : span s25_chk6 1 0 = true)
theorem s25_I6 : LevelNF true s25_T 6 1 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchF s25_B s25_I6 (by omega) (by decide +kernel)

def s59_T : Nat := 0xeee8eae8eee8eae8
def s59_R : List Nat := [0, 1, 2, 3, 4]
def s59_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s59_B : baseOK s59_T s59_R s59_E = true := by decide +kernel
theorem s59_L : LowN false s59_R s59_T 7 := lower_down s25_L

def s55_T : Nat := 0xa880a880a880a880
def s55_R : List Nat := [0, 1, 2, 3]
def s55_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s55_B : baseOK s55_T s55_R s55_E = true := by decide +kernel
theorem s55_L : LowN false s55_R s55_T 5 := lower_down s21_L

def s29_T : Nat := 0xeee0eae0eee0eae0
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 0, SliceN true s29_R s29_T (s29_zAt i) := by omega
def s29_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s29_cutAt (i : Nat) : CutV := mkCutF true s29_zAt (s29_cAt i)
def s29_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s29_permAt (_ : Nat) : List Nat := []
def s29_t : FTabs := ⟨0, s29_cutAt, [5,6,9,21,22,25], 0, s29_kwAt, 0, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s29_st3 (_ : Nat) : List Nat := []
theorem s29_I3 : LevelNF true s29_T 3 0 s29_st3 := by intro j hj; omega
noncomputable def s29_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s29_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s29_chk4 (j : Nat) : Bool := stOKF true s29_T s29_t 3 0 s29_st3 (s29_st4 j) (s29_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C4 : ∀ j, 0 ≤ j → j < 1 → s29_chk4 j = true := span_ok (by decide +kernel : span s29_chk4 1 0 = true)
theorem s29_I4 : LevelNF true s29_T 4 1 s29_st4 := levelStepF s29_B s29_W s29_I3 s29_C4
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchF s29_B s29_I4 (by omega) (by decide +kernel)

def s63_T : Nat := 0xeee0eae0eee0eae0
def s63_R : List Nat := [0, 1, 2, 3, 4]
def s63_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s63_B : baseOK s63_T s63_R s63_E = true := by decide +kernel
theorem s63_L : LowN false s63_R s63_T 5 := lower_down s29_L

def s64_T : Nat := 0xeac8eac8eac8eac8
def s64_R : List Nat := [0, 1, 2, 3]
def s64_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s64_B : baseOK s64_T s64_R s64_E = true := by decide +kernel
theorem s64_L : LowN false s64_R s64_T 4 := lower_down s30_L

def s19_T : Nat := 0xa8808880a8808880
def s19_R : List Nat := [0, 1, 2, 3, 4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) s19_B s20_B s20_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4])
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
def s19_t : FTabs := ⟨1, s19_cutAt, [7,11,23,27,29], 0, s19_kwAt, 0, s19_permAt⟩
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
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s19_h5 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s19_chk5 (j : Nat) : Bool := stOKF true s19_T s19_t 4 0 s19_st4 (s19_st5 j) (s19_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C5 : ∀ j, 0 ≤ j → j < 1 → s19_chk5 j = true := span_ok (by decide +kernel : span s19_chk5 1 0 = true)
theorem s19_I5 : LevelNF true s19_T 5 1 s19_st5 := levelStepF s19_B s19_W s19_I4 s19_C5
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchF s19_B s19_I5 (by omega) (by decide +kernel)

def s53_T : Nat := 0xa8808880a8808880
def s53_R : List Nat := [0, 1, 2, 3, 4]
def s53_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_L : LowN false s53_R s53_T 6 := lower_down s19_L

def s28_T : Nat := 0xe888e888e888e888
def s28_R : List Nat := [0, 1, 2, 3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s28_B s14_B s14_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 1, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
def s28_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s28_permAt (_ : Nat) : List Nat := []
def s28_t : FTabs := ⟨1, s28_cutAt, [3,7,11,13,14], 0, s28_kwAt, 0, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s28_st3 (_ : Nat) : List Nat := []
theorem s28_I3 : LevelNF true s28_T 3 0 s28_st3 := by intro j hj; omega
noncomputable def s28_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3]
  | _ => []
noncomputable def s28_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[0]]
  | _ => []
noncomputable def s28_chk4 (j : Nat) : Bool := stOKF true s28_T s28_t 3 0 s28_st3 (s28_st4 j) (s28_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C4 : ∀ j, 0 ≤ j → j < 1 → s28_chk4 j = true := span_ok (by decide +kernel : span s28_chk4 1 0 = true)
theorem s28_I4 : LevelNF true s28_T 4 1 s28_st4 := levelStepF s28_B s28_W s28_I3 s28_C4
theorem s28_L : LowN true s28_R s28_T 5 := lowSearchF s28_B s28_I4 (by omega) (by decide +kernel)

def s33_T : Nat := 0xeee0e8a0eee0e8a0
def s33_R : List Nat := [0, 1, 2, 3, 4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
theorem s33_S0 : SliceN true s33_R s33_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s33_B s21_B s21_L (by decide +kernel)
theorem s33_S1 : SliceN true s33_R s33_T (0xcccccccccccccccc,5,[2, 3, 0, 4]) := mkSlice (w:=2) s33_B s23_B s23_L (by decide +kernel)
theorem s33_S2 : SliceN true s33_R s33_T (0x4444444444444444,4,[2, 3, 4]) := mkSlice (w:=2) s33_B s14_B s14_L (by decide +kernel)
theorem s33_S3 : SliceN true s33_R s33_T (0xf0f0f0f0f0f0f0f,5,[3, 0, 1, 4]) := mkSlice (w:=0) s33_B s21_B s21_L (by decide +kernel)
theorem s33_S4 : SliceN true s33_R s33_T (0xf000f000f000f00,4,[0, 1, 4]) := mkSlice (w:=8) s33_B s14_B s14_L (by decide +kernel)
theorem s33_S5 : SliceN true s33_R s33_T (0xffff0000ffff,5,[0, 2, 1, 3]) := mkSlice (w:=0) s33_B s28_B s28_L (by decide +kernel)
theorem s33_S6 : SliceN true s33_R s33_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s33_B s14_B s14_L (by decide +kernel)
theorem s33_S7 : SliceN true s33_R s33_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s33_B s14_B s14_L (by decide +kernel)
def s33_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,5,[1,2,3,4])
  | 1 => (0xcccccccccccccccc,5,[2,3,0,4])
  | 2 => (0x4444444444444444,4,[2,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f,5,[3,0,1,4])
  | 4 => (0xf000f000f000f00,4,[0,1,4])
  | 5 => (0xffff0000ffff,5,[0,2,1,3])
  | 6 => (0xcccc0000cccc,4,[0,2,3])
  | 7 => (0xff000000ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 8, SliceN true s33_R s33_T (s33_zAt i) := by
  intro i hi; interval_cases i
  · exact s33_S0
  · exact s33_S1
  · exact s33_S2
  · exact s33_S3
  · exact s33_S4
  · exact s33_S5
  · exact s33_S6
  · exact s33_S7
def s33_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (6,[])
  | 7 => (7,[])
  | _ => (0,[])
def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s33_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1,2,0,1]
  | _ => []
def s33_t : FTabs := ⟨8, s33_cutAt, [5,7,11,13,14,21,22,25,26], 0, s33_kwAt, 2, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s33_st3 (_ : Nat) : List Nat := []
theorem s33_I3 : LevelNF true s33_T 3 0 s33_st3 := by intro j hj; omega
noncomputable def s33_st4 : Nat → List Nat
  | 0 => [sw0,sw81,sw2,sw3,sw12]
  | _ => []
noncomputable def s33_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s33_chk4 (j : Nat) : Bool := stOKF true s33_T s33_t 3 0 s33_st3 (s33_st4 j) (s33_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C4 : ∀ j, 0 ≤ j → j < 1 → s33_chk4 j = true := span_ok (by decide +kernel : span s33_chk4 1 0 = true)
theorem s33_I4 : LevelNF true s33_T 4 1 s33_st4 := levelStepF s33_B s33_W s33_I3 s33_C4
noncomputable def s33_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12,sw82]
  | 1 => [sw19,sw0,sw1,sw2,sw3,sw12]
  | 2 => [sw0,sw1,sw2,sw3,sw83,sw84]
  | 3 => [sw85,sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s33_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[10000,1],[],[],[],[],[10001,4],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[0],[],[],[],[],[],[3],[],[],[],[0]]
  | 3 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s33_chk5 (j : Nat) : Bool := stOKF true s33_T s33_t 4 1 s33_st4 (s33_st5 j) (s33_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C5 : ∀ j, 0 ≤ j → j < 4 → s33_chk5 j = true := span_ok (by decide +kernel : span s33_chk5 4 0 = true)
theorem s33_I5 : LevelNF true s33_T 5 4 s33_st5 := levelStepF s33_B s33_W s33_I4 s33_C5
noncomputable def s33_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw26,sw3,sw12]
  | 1 => [sw63,sw0,sw1,sw2,sw3,sw12]
  | 2 => [sw0,sw1,sw2,sw3,sw12,sw83]
  | 3 => [sw0,sw38,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s33_h6 : Nat → List (List Nat)
  | 0 => [[],[0,3],[0,3],[],[],[],[2],[],[],[0],[],[],[4],[5,10000,10064],[]]
  | 1 => [[0,2],[3],[1],[4],[5,6],[1,2],[2],[],[],[3,1],[],[],[],[],[]]
  | 2 => [[2],[],[],[0,5],[0,5],[],[],[2],[2],[],[10128,5],[3,10000,10192],[5,7],[7],[0]]
  | 3 => [[0,2],[1,2],[],[2],[],[4],[3,4],[1],[5,6],[4],[1,4],[6],[4],[],[6]]
  | _ => []
noncomputable def s33_chk6 (j : Nat) : Bool := stOKF true s33_T s33_t 5 4 s33_st5 (s33_st6 j) (s33_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C6 : ∀ j, 0 ≤ j → j < 4 → s33_chk6 j = true := span_ok (by decide +kernel : span s33_chk6 4 0 = true)
theorem s33_I6 : LevelNF true s33_T 6 4 s33_st6 := levelStepF s33_B s33_W s33_I5 s33_C6
noncomputable def s33_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s33_h7 : Nat → List (List Nat)
  | 0 => [[0,1,2],[0,10000,3],[0,4,10065],[0,10128,5],[3,1,10064],[10192,1,4],[5,1,6],[3,4],[3,10129,5],[5,4,7]]
  | _ => []
noncomputable def s33_chk7 (j : Nat) : Bool := stOKF true s33_T s33_t 6 4 s33_st6 (s33_st7 j) (s33_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C7 : ∀ j, 0 ≤ j → j < 1 → s33_chk7 j = true := span_ok (by decide +kernel : span s33_chk7 1 0 = true)
theorem s33_I7 : LevelNF true s33_T 7 1 s33_st7 := levelStepF s33_B s33_W s33_I6 s33_C7
theorem s33_L : LowN true s33_R s33_T 8 := lowSearchF s33_B s33_I7 (by omega) (by decide +kernel)

def s67_T : Nat := 0xeee0e8a0eee0e8a0
def s67_R : List Nat := [0, 1, 2, 3, 4]
def s67_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22)]
theorem s67_B : baseOK s67_T s67_R s67_E = true := by decide +kernel
theorem s67_L : LowN false s67_R s67_T 8 := lower_down s33_L

def s54_T : Nat := 0xe8a8e8a8e8a8e8a8
def s54_R : List Nat := [0, 1, 2, 3]
def s54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_L : LowN false s54_R s54_T 5 := lower_down s20_L

def s1_T : Nat := 0xeeeaeae8eeeaeae8
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s1_B s12_B s12_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s1_B s13_B s13_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (0xffff0000ffff,5,[0, 1, 2, 3]) := mkSlice (w:=0) s1_B s13_B s13_L (by decide +kernel)
theorem s1_S3 : SliceN true s1_R s1_T (0xff000000ff,4,[0, 1, 2]) := mkSlice (w:=0) s1_B s14_B s14_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | 1 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 2 => (0xffff0000ffff,5,[0,1,2,3])
  | 3 => (0xff000000ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 4, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
  · exact s1_S3
def s1_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (0,[(2,0,1)])
  | 2 => (0,[(3,0,1)])
  | 3 => (0,[(0,0,1)])
  | 4 => (1,[])
  | 5 => (0,[(0,0,1),(1,4,3)])
  | 6 => (2,[])
  | 7 => (0,[(0,0,1),(1,4,2)])
  | 8 => (0,[(0,0,1),(3,4,2)])
  | 9 => (3,[])
  | 10 => (0,[(1,0,1)])
  | 11 => (0,[(1,0,1),(2,4,2)])
  | 12 => (0,[(1,0,1),(0,4,2)])
  | 13 => (0,[(1,0,1),(2,4,3)])
  | 14 => (0,[(1,0,2)])
  | 15 => (0,[(1,0,2),(2,4,3)])
  | 16 => (0,[(2,0,3)])
  | 17 => (0,[(1,1,2)])
  | 18 => (0,[(2,1,3)])
  | 19 => (0,[(2,1,2),(1,4,3)])
  | _ => (0,[])
def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | _ => []
def s1_t : FTabs := ⟨20, s1_cutAt, [3,5,6,9,11,13,14,17,19,21,22,25,26], 0, s1_kwAt, 2, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s1_st2 (_ : Nat) : List Nat := []
theorem s1_I2 : LevelNF true s1_T 2 0 s1_st2 := by intro j hj; omega
noncomputable def s1_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw86,sw87]
  | 1 => [sw88,sw89,sw0,sw1]
  | _ => []
noncomputable def s1_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s1_chk3 (j : Nat) : Bool := stOKF true s1_T s1_t 2 0 s1_st2 (s1_st3 j) (s1_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C3 : ∀ j, 0 ≤ j → j < 2 → s1_chk3 j = true := span_ok (by decide +kernel : span s1_chk3 2 0 = true)
theorem s1_I3 : LevelNF true s1_T 3 2 s1_st3 := levelStepF s1_B s1_W s1_I2 s1_C3
noncomputable def s1_st4 : Nat → List Nat
  | 0 => [sw68,sw1,sw50,sw3,sw12]
  | 1 => [sw79,sw0,sw50,sw3,sw12]
  | 2 => [sw79,sw0,sw2,sw3,sw90]
  | 3 => [sw0,sw1,sw50,sw3,sw90]
  | 4 => [sw91,sw0,sw1,sw50,sw12]
  | 5 => [sw0,sw67,sw50,sw3,sw12]
  | 6 => [sw1,sw67,sw50,sw3,sw12]
  | 7 => [sw0,sw1,sw50,sw3,sw87]
  | 8 => [sw92,sw0,sw1,sw50,sw12]
  | 9 => [sw0,sw1,sw2,sw75,sw90]
  | 10 => [sw91,sw0,sw1,sw2,sw90]
  | 11 => [sw0,sw67,sw2,sw3,sw90]
  | 12 => [sw0,sw1,sw93,sw3,sw12]
  | 13 => [sw0,sw1,sw2,sw3,sw94]
  | 14 => [sw95,sw0,sw2,sw3,sw12]
  | 15 => [sw95,sw1,sw2,sw3,sw12]
  | 16 => [sw0,sw67,sw2,sw3,sw96]
  | 17 => [sw80,sw0,sw1,sw97,sw12]
  | 18 => [sw55,sw80,sw0,sw1,sw3]
  | 19 => [sw98,sw80,sw0,sw1,sw12]
  | 20 => [sw88,sw80,sw0,sw1,sw3]
  | 21 => [sw55,sw0,sw1,sw97,sw2]
  | 22 => [sw99,sw0,sw1,sw3,sw12]
  | 23 => [sw100,sw0,sw1,sw2,sw3]
  | 24 => [sw55,sw54,sw0,sw1,sw2]
  | 25 => [sw101,sw0,sw1,sw2,sw3]
  | 26 => [sw0,sw1,sw2,sw3,sw102]
  | 27 => [sw79,sw0,sw2,sw3,sw96]
  | 28 => [sw103,sw0,sw1,sw3,sw12]
  | 29 => [sw104,sw0,sw1,sw2,sw3]
  | 30 => [sw0,sw1,sw41,sw3,sw12]
  | 31 => [sw0,sw1,sw2,sw3,sw105]
  | _ => []
noncomputable def s1_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[],[],[],[],[]]
  | 7 => [[],[],[],[],[],[],[],[10000],[],[]]
  | 8 => [[],[],[],[],[],[],[],[],[],[]]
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
  | 20 => [[],[],[],[],[],[],[10064],[],[],[]]
  | 21 => [[],[],[],[],[],[],[],[],[],[]]
  | 22 => [[],[],[],[],[],[],[],[],[],[]]
  | 23 => [[],[],[],[],[],[],[],[],[],[]]
  | 24 => [[],[],[],[],[],[],[],[],[],[]]
  | 25 => [[],[],[],[],[],[],[],[],[],[]]
  | 26 => [[],[],[],[],[],[],[],[],[],[]]
  | 27 => [[],[],[],[],[],[],[],[],[],[]]
  | 28 => [[],[],[],[],[],[],[],[],[],[]]
  | 29 => [[],[],[],[],[],[],[],[],[],[]]
  | 30 => [[],[],[],[],[],[],[],[],[],[]]
  | 31 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s1_chk4 (j : Nat) : Bool := stOKF true s1_T s1_t 3 2 s1_st3 (s1_st4 j) (s1_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C4 : ∀ j, 0 ≤ j → j < 32 → s1_chk4 j = true := span_ok (by decide +kernel : span s1_chk4 32 0 = true)
theorem s1_I4 : LevelNF true s1_T 4 32 s1_st4 := levelStepF s1_B s1_W s1_I3 s1_C4
noncomputable def s1_st5 : Nat → List Nat
  | 0 => [sw68,sw5,sw1,sw2,sw3,sw12]
  | 1 => [sw79,sw5,sw0,sw2,sw3,sw12]
  | 2 => [sw5,sw0,sw1,sw50,sw3,sw12]
  | 3 => [sw0,sw1,sw50,sw3,sw12]
  | 4 => [sw5,sw0,sw1,sw2,sw3,sw90]
  | 5 => [sw0,sw1,sw2,sw3,sw75,sw12]
  | 6 => [sw0,sw1,sw2,sw3,sw90]
  | 7 => [sw106,sw0,sw1,sw2,sw3,sw12]
  | 8 => [sw91,sw5,sw0,sw1,sw2,sw12]
  | 9 => [sw5,sw0,sw67,sw2,sw3,sw12]
  | 10 => [sw5,sw1,sw67,sw2,sw3,sw12]
  | 11 => [sw68,sw0,sw67,sw2,sw3,sw12]
  | 12 => [sw79,sw1,sw67,sw2,sw3,sw12]
  | 13 => [sw0,sw67,sw2,sw3,sw45,sw12]
  | 14 => [sw107,sw0,sw67,sw2,sw3,sw12]
  | 15 => [sw80,sw0,sw1,sw67,sw3,sw12]
  | 16 => [sw80,sw0,sw1,sw3,sw12]
  | 17 => [sw0,sw1,sw97,sw67,sw2,sw12]
  | 18 => [sw0,sw1,sw2,sw3,sw108,sw12]
  | 19 => [sw55,sw0,sw1,sw67,sw2,sw3]
  | 20 => [sw55,sw0,sw1,sw2,sw3,sw12]
  | 21 => [sw55,sw0,sw1,sw2,sw3]
  | 22 => [sw0,sw1,sw2,sw3,sw109,sw12]
  | 23 => [sw110,sw0,sw1,sw2,sw3,sw12]
  | 24 => [sw68,sw79,sw0,sw2,sw3,sw12]
  | 25 => [sw68,sw79,sw1,sw2,sw3,sw12]
  | 26 => [sw0,sw1,sw2,sw3,sw111,sw12]
  | 27 => [sw112,sw0,sw1,sw2,sw3,sw12]
  | 28 => [sw79,sw0,sw2,sw3,sw45,sw12]
  | 29 => [sw107,sw79,sw0,sw2,sw3,sw12]
  | 30 => [sw113,sw0,sw1,sw2,sw3,sw83]
  | 31 => [sw0,sw1,sw2,sw3,sw83,sw114]
  | 32 => [sw0,sw115,sw1,sw2,sw3,sw12]
  | 33 => [sw116,sw0,sw1,sw2,sw3,sw12]
  | 34 => [sw117,sw0,sw1,sw2,sw3,sw118]
  | 35 => [sw117,sw0,sw1,sw2,sw3]
  | 36 => [sw0,sw1,sw119,sw2,sw3,sw12]
  | 37 => [sw0,sw120,sw1,sw2,sw3,sw12]
  | 38 => [sw113,sw107,sw0,sw1,sw2,sw3]
  | 39 => [sw14,sw0,sw1,sw2,sw3,sw12]
  | 40 => [sw121,sw0,sw1,sw2,sw3,sw12]
  | 41 => [sw107,sw0,sw1,sw2,sw3,sw114]
  | 42 => [sw0,sw122,sw1,sw2,sw3,sw12]
  | 43 => [sw123,sw0,sw1,sw2,sw3,sw12]
  | 44 => [sw107,sw0,sw1,sw2,sw124,sw12]
  | 45 => [sw0,sw1,sw2,sw3,sw96]
  | _ => []
noncomputable def s1_h5 : Nat → List (List Nat)
  | 0 => [[0],[],[],[],[],[],[10000],[],[],[],[],[],[],[],[]]
  | 1 => [[0],[],[],[],[],[],[10064],[10129],[10128],[],[],[],[],[],[]]
  | 2 => [[10000],[10064],[0],[10193,10256],[10192,10257],[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[10320,10384,10000,10064],[],[],[],[],[],[],[10449,10512],[10448,10513],[]]
  | 4 => [[],[10128],[10192,5],[10576,10640],[6],[],[],[],[],[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 6 => [[10704,10128],[],[],[],[],[],[],[5],[5],[]]
  | 7 => [[],[],[10768,0],[10833,4],[5],[],[],[],[],[],[],[],[],[],[]]
  | 8 => [[7],[],[],[],[],[],[],[10256,8],[10640,9],[],[],[],[],[],[]]
  | 9 => [[],[10896],[10320],[10705],[10704],[],[],[],[],[],[],[],[],[],[]]
  | 10 => [[],[10960],[10384],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 11 => [[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 12 => [[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 13 => [[],[],[],[],[],[],[],[4],[],[],[],[],[],[],[]]
  | 14 => [[],[],[],[11025],[],[],[],[],[],[],[],[6],[],[],[]]
  | 15 => [[],[],[0],[],[],[],[],[],[],[],[],[],[11088,11153],[11089,11152],[]]
  | 16 => [[],[],[11216,11281],[11217,11280],[],[],[],[],[],[]]
  | 17 => [[],[],[],[],[],[],[],[],[],[11],[],[],[12,11088],[9,11344],[]]
  | 18 => [[],[],[],[],[],[],[],[],[],[],[0,11408],[],[11],[],[6,11472]]
  | 19 => [[],[],[6],[],[],[],[],[],[],[],[],[],[13,11152],[11344,11536],[]]
  | 20 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 21 => [[],[],[13],[],[],[],[],[],[],[13]]
  | 22 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[6,11600]]
  | 23 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 24 => [[10896],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 25 => [[10960],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 26 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 27 => [[],[],[],[11665,4],[],[],[],[],[],[],[],[],[],[],[]]
  | 28 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 29 => [[6],[],[],[11729],[],[],[],[],[],[],[],[],[],[],[]]
  | 30 => [[],[],[],[],[0],[],[],[],[],[],[],[],[],[],[9]]
  | 31 => [[],[],[],[],[],[],[],[],[],[],[],[],[9],[],[5]]
  | 32 => [[],[],[],[],[],[],[],[7],[],[],[],[],[],[],[]]
  | 33 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 34 => [[],[],[],[],[6],[],[],[],[],[],[],[],[],[],[]]
  | 35 => [[],[],[15],[],[],[],[],[],[],[15]]
  | 36 => [[],[],[],[],[],[],[],[],[],[0,11792],[4,11857],[13],[],[],[]]
  | 37 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 38 => [[13],[],[],[],[],[],[],[],[9],[],[],[],[],[],[]]
  | 39 => [[],[4],[11920,0],[7],[11984,6],[],[],[],[],[],[],[],[],[],[]]
  | 40 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 41 => [[],[],[],[9],[0],[],[],[],[],[],[],[],[],[],[]]
  | 42 => [[],[],[],[],[],[],[],[],[13],[],[],[],[],[],[]]
  | 43 => [[],[4],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 44 => [[],[],[],[4],[],[],[],[],[],[],[],[],[],[],[]]
  | 45 => [[11024,11728],[],[],[],[],[],[],[19],[19],[]]
  | _ => []
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 32 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5_0 : ∀ j, 0 ≤ j → j < 32 → s1_chk5 j = true := span_ok (by decide +kernel : span s1_chk5 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5_1 : ∀ j, 32 ≤ j → j < 46 → s1_chk5 j = true := span_ok (by decide +kernel : span s1_chk5 14 32 = true)
private theorem s1_C5 : ∀ j, 0 ≤ j → j < 46 → s1_chk5 j = true := (range_split s1_C5_0 s1_C5_1)
theorem s1_I5 : LevelNF true s1_T 5 46 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
noncomputable def s1_st6 : Nat → List Nat
  | 0 => [sw5,sw0,sw1,sw2,sw3,sw12]
  | 1 => [sw0,sw1,sw67,sw2,sw3,sw12]
  | 2 => [sw68,sw0,sw1,sw2,sw3,sw12]
  | 3 => [sw79,sw0,sw1,sw2,sw3,sw12]
  | 4 => [sw0,sw1,sw2,sw3,sw118,sw12]
  | 5 => [sw113,sw0,sw1,sw2,sw3,sw12]
  | 6 => [sw0,sw1,sw2,sw3,sw45,sw12]
  | 7 => [sw107,sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s1_h6 : Nat → List (List Nat)
  | 0 => [[10000,1],[10064,2],[0,10128,3,10192],[4,10257,10320,10385,10449,10512],[6,10256,10321,10384,10448,10513],[10576,10640,10000,10064],[],[],[],[],[],[],[3],[3],[]]
  | 1 => [[10576,10640,10704,10768],[2,10768],[10],[],[],[1,10704],[10],[10832,10897],[10833,10896],[10,10960,11024],[11088,4,11152,11217,11281,11345],[11089,6,11153,11216,11280,11344],[10],[10],[]]
  | 2 => [[10000,3],[10704,10],[0,1],[4,11408,11473],[6,11409,11472],[10000,10704,11536,11600],[1],[],[],[],[],[],[1],[1],[]]
  | 3 => [[10768,10],[10064,3],[0,2],[4,11664,11729],[6,11665,11728],[10064,10768,11536,11600],[],[],[],[2],[11792,11857],[11793,11856],[2],[2],[]]
  | 4 => [[],[],[4,11921],[4],[],[],[11985,4],[12048,11152,11729,12112],[],[14],[0,14],[14],[4,11921],[9],[9,12176,12240]]
  | 5 => [[6],[10448,12304,11472,12369],[0,16],[4,9],[11920,6],[],[],[],[6,11920],[],[],[6,12432],[16],[16],[6,9]]
  | 6 => [[10832,11792],[],[11985,4],[12496,11152,11473,12560],[],[],[4,12625],[4],[],[17],[0,17],[17],[4,12625],[4,9],[6,9]]
  | 7 => [[10448,12688,11728,12753],[6],[0,18],[4,12816,9,12881],[12624,6],[10896,11856],[],[],[6,12432],[],[],[6,12624],[18],[18],[9]]
  | _ => []
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 46 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C6 : ∀ j, 0 ≤ j → j < 8 → s1_chk6 j = true := span_ok (by decide +kernel : span s1_chk6 8 0 = true)
theorem s1_I6 : LevelNF true s1_T 6 8 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
noncomputable def s1_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12]
  | _ => []
noncomputable def s1_h7 : Nat → List (List Nat)
  | 0 => [[10000,10064,10128,10192],[0],[4,10256,10321],[6,10257,10320],[0],[4,10384,10449],[6,10385,10448],[0],[0],[4,9]]
  | _ => []
noncomputable def s1_chk7 (j : Nat) : Bool := stOKF true s1_T s1_t 6 8 s1_st6 (s1_st7 j) (s1_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C7 : ∀ j, 0 ≤ j → j < 1 → s1_chk7 j = true := span_ok (by decide +kernel : span s1_chk7 1 0 = true)
theorem s1_I7 : LevelNF true s1_T 7 1 s1_st7 := levelStepF s1_B s1_W s1_I6 s1_C7
theorem s1_L : LowN true s1_R s1_T 8 := lowSearchF s1_B s1_I7 (by omega) (by decide +kernel)

def s35_T : Nat := 0xeeeaeae8eeeaeae8
def s35_R : List Nat := [0, 1, 2, 3, 4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_L : LowN false s35_R s35_T 8 := lower_down s1_L

def s57_T : Nat := 0xeee8eee8eee8eee8
def s57_R : List Nat := [0, 1, 2, 3]
def s57_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s57_B : baseOK s57_T s57_R s57_E = true := by decide +kernel
theorem s57_L : LowN false s57_R s57_T 5 := lower_down s23_L

def s61_T : Nat := 0xe880e880e880e880
def s61_R : List Nat := [0, 1, 2, 3]
def s61_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s61_B : baseOK s61_T s61_R s61_E = true := by decide +kernel
theorem s61_L : LowN false s61_R s61_T 7 := lower_down s27_L

def s48_T : Nat := 0xe8e8e8e8e8e8e8e8
def s48_R : List Nat := [0, 1, 2]
def s48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_L : LowN false s48_R s48_T 4 := lower_down s14_L

def s34_T : Nat := 0xeee0e8a0ece0e880
def s34_R : List Nat := [0, 1, 2, 3, 4, 5]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,5,37)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_S0 : SliceN false s34_R s34_T (0x3333333333333333,7,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s34_B s50_B s50_L (by decide +kernel)
theorem s34_S1 : SliceN false s34_R s34_T (0x2222222222222222,6,[2, 3, 4, 5]) := mkSlice (w:=1) s34_B s46_B s46_L (by decide +kernel)
theorem s34_S2 : SliceN false s34_R s34_T (0xf0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s34_B s56_B s56_L (by decide +kernel)
theorem s34_S3 : SliceN false s34_R s34_T (0xff00ff00ff00ff,6,[2, 0, 1, 4, 5]) := mkSlice (w:=0) s34_B s58_B s58_L (by decide +kernel)
theorem s34_S4 : SliceN false s34_R s34_T (0xffff0000ffff,8,[0, 2, 1, 3, 5]) := mkSlice (w:=0) s34_B s60_B s60_L (by decide +kernel)
theorem s34_S5 : SliceN false s34_R s34_T (0xffffffff,9,[1, 2, 0, 3, 4]) := mkSlice (w:=0) s34_B s66_B s66_L (by decide +kernel)
theorem s34_S6 : SliceN false s34_R s34_T (0xf000f000f000f0,5,[0, 1, 4, 5]) := mkSlice (w:=4) s34_B s47_B s47_L (by decide +kernel)
theorem s34_S7 : SliceN false s34_R s34_T (0xf0f00000f0f0,5,[0, 1, 3, 5]) := mkSlice (w:=4) s34_B s47_B s47_L (by decide +kernel)
theorem s34_S8 : SliceN false s34_R s34_T (0xff00ff00ff00ff00,7,[1, 0, 2, 4, 5]) := mkSlice (w:=8) s34_B s59_B s59_L (by decide +kernel)
theorem s34_S9 : SliceN false s34_R s34_T (0xaaaa0000aaaa,5,[2, 1, 3, 5]) := mkSlice (w:=1) s34_B s47_B s47_L (by decide +kernel)
theorem s34_S10 : SliceN false s34_R s34_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s34_B s55_B s55_L (by decide +kernel)
theorem s34_S11 : SliceN false s34_R s34_T (0xffff0000ffff0000,5,[1, 0, 2, 3, 5]) := mkSlice (w:=16) s34_B s63_B s63_L (by decide +kernel)
theorem s34_S12 : SliceN false s34_R s34_T (0xffff0000,4,[1, 2, 0, 3]) := mkSlice (w:=16) s34_B s64_B s64_L (by decide +kernel)
theorem s34_S13 : SliceN false s34_R s34_T (0xf0f0f0f0f0f0f0f,6,[3, 1, 0, 4, 5]) := mkSlice (w:=0) s34_B s53_B s53_L (by decide +kernel)
theorem s34_S14 : SliceN false s34_R s34_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s34_B s55_B s55_L (by decide +kernel)
theorem s34_S15 : SliceN false s34_R s34_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s34_B s67_B s67_L (by decide +kernel)
theorem s34_S16 : SliceN false s34_R s34_T (0xf0f0f0f00000000,5,[3, 0, 1, 4]) := mkSlice (w:=32) s34_B s55_B s55_L (by decide +kernel)
theorem s34_S17 : SliceN false s34_R s34_T (0xf000f000f000f00,5,[1, 0, 4, 5]) := mkSlice (w:=8) s34_B s54_B s54_L (by decide +kernel)
theorem s34_S18 : SliceN false s34_R s34_T (0xaaaaaaaaaaaaaaaa,8,[2, 3, 1, 4, 5]) := mkSlice (w:=1) s34_B s35_B s35_L (by decide +kernel)
theorem s34_S19 : SliceN false s34_R s34_T (0xff00ff0000000000,5,[0, 1, 2, 4]) := mkSlice (w:=40) s34_B s57_B s57_L (by decide +kernel)
theorem s34_S20 : SliceN false s34_R s34_T (0xffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s34_B s61_B s61_L (by decide +kernel)
theorem s34_S21 : SliceN false s34_R s34_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) s34_B s48_B s48_L (by decide +kernel)
theorem s34_S22 : SliceN false s34_R s34_T (0xf000f0000000000,4,[0, 1, 4]) := mkSlice (w:=40) s34_B s48_B s48_L (by decide +kernel)
theorem s34_S23 : SliceN false s34_R s34_T (0xcccc,4,[0, 2, 3]) := mkSlice (w:=2) s34_B s48_B s48_L (by decide +kernel)
theorem s34_S24 : SliceN false s34_R s34_T (0xf0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s34_B s57_B s57_L (by decide +kernel)
theorem s34_S25 : SliceN false s34_R s34_T (0xf000f0,4,[0, 1, 4]) := mkSlice (w:=4) s34_B s48_B s48_L (by decide +kernel)
theorem s34_S26 : SliceN false s34_R s34_T (0xff0000000000,4,[0, 1, 2]) := mkSlice (w:=40) s34_B s48_B s48_L (by decide +kernel)
theorem s34_S27 : SliceN false s34_R s34_T (0xcccccccc00000000,5,[2, 3, 0, 4]) := mkSlice (w:=34) s34_B s57_B s57_L (by decide +kernel)
theorem s34_S28 : SliceN false s34_R s34_T (0xf0f0,4,[0, 1, 3]) := mkSlice (w:=4) s34_B s48_B s48_L (by decide +kernel)
def s34_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,7,[0,2,3,4,5])
  | 1 => (0x2222222222222222,6,[2,3,4,5])
  | 2 => (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5])
  | 3 => (0xff00ff00ff00ff,6,[2,0,1,4,5])
  | 4 => (0xffff0000ffff,8,[0,2,1,3,5])
  | 5 => (0xffffffff,9,[1,2,0,3,4])
  | 6 => (0xf000f000f000f0,5,[0,1,4,5])
  | 7 => (0xf0f00000f0f0,5,[0,1,3,5])
  | 8 => (0xff00ff00ff00ff00,7,[1,0,2,4,5])
  | 9 => (0xaaaa0000aaaa,5,[2,1,3,5])
  | 10 => (0x55555555,5,[1,2,3,4])
  | 11 => (0xffff0000ffff0000,5,[1,0,2,3,5])
  | 12 => (0xffff0000,4,[1,2,0,3])
  | 13 => (0xf0f0f0f0f0f0f0f,6,[3,1,0,4,5])
  | 14 => (0x5555555500000000,5,[1,2,3,4])
  | 15 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 16 => (0xf0f0f0f00000000,5,[3,0,1,4])
  | 17 => (0xf000f000f000f00,5,[1,0,4,5])
  | 18 => (0xaaaaaaaaaaaaaaaa,8,[2,3,1,4,5])
  | 19 => (0xff00ff0000000000,5,[0,1,2,4])
  | 20 => (0xffff,7,[0,1,2,3])
  | 21 => (0x44444444,4,[2,3,4])
  | 22 => (0xf000f0000000000,4,[0,1,4])
  | 23 => (0xcccc,4,[0,2,3])
  | 24 => (0xf0f0f0f0,5,[0,1,3,4])
  | 25 => (0xf000f0,4,[0,1,4])
  | 26 => (0xff0000000000,4,[0,1,2])
  | 27 => (0xcccccccc00000000,5,[2,3,0,4])
  | 28 => (0xf0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s34_Y : ∀ i < 29, SliceN false s34_R s34_T (s34_zAt i) := by
  intro i hi; interval_cases i
  · exact s34_S0
  · exact s34_S1
  · exact s34_S2
  · exact s34_S3
  · exact s34_S4
  · exact s34_S5
  · exact s34_S6
  · exact s34_S7
  · exact s34_S8
  · exact s34_S9
  · exact s34_S10
  · exact s34_S11
  · exact s34_S12
  · exact s34_S13
  · exact s34_S14
  · exact s34_S15
  · exact s34_S16
  · exact s34_S17
  · exact s34_S18
  · exact s34_S19
  · exact s34_S20
  · exact s34_S21
  · exact s34_S22
  · exact s34_S23
  · exact s34_S24
  · exact s34_S25
  · exact s34_S26
  · exact s34_S27
  · exact s34_S28
def s34_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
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
  | 10 => (4,[(0,0,2)])
  | 11 => (10,[])
  | 12 => (11,[])
  | 13 => (12,[])
  | 14 => (0,[(1,1,3)])
  | 15 => (13,[])
  | 16 => (14,[])
  | 17 => (0,[(1,2,3)])
  | 18 => (8,[(0,0,1),(1,5,3)])
  | 19 => (1,[(0,0,1)])
  | 20 => (0,[(0,1,2),(1,5,3)])
  | 21 => (1,[(1,0,1)])
  | 22 => (1,[(1,0,1),(0,4,2)])
  | 23 => (1,[(0,0,2)])
  | 24 => (1,[(0,0,2),(1,4,1)])
  | 25 => (0,[(1,1,3),(0,5,2)])
  | 26 => (1,[(0,1,2)])
  | 27 => (0,[(0,2,3),(1,2,3)])
  | 28 => (15,[])
  | 29 => (16,[])
  | 30 => (17,[])
  | 31 => (18,[(0,0,1),(1,5,3)])
  | 32 => (19,[])
  | 33 => (8,[(0,0,1)])
  | 34 => (15,[(1,2,4)])
  | 35 => (18,[(1,0,3)])
  | 36 => (20,[(0,0,1)])
  | 37 => (18,[])
  | 38 => (21,[])
  | 39 => (22,[])
  | 40 => (23,[])
  | 41 => (1,[(1,0,2)])
  | 42 => (20,[(0,0,2)])
  | 43 => (24,[])
  | 44 => (18,[(1,1,3)])
  | 45 => (1,[(1,1,2)])
  | 46 => (25,[])
  | 47 => (4,[(0,0,3)])
  | 48 => (5,[(0,0,1)])
  | 49 => (4,[(0,1,2)])
  | 50 => (5,[(1,0,1),(0,5,2)])
  | 51 => (5,[(1,0,1)])
  | 52 => (4,[(0,2,3)])
  | 53 => (5,[(0,0,3)])
  | 54 => (5,[(1,0,3)])
  | 55 => (5,[(1,0,3),(0,5,1)])
  | 56 => (20,[])
  | 57 => (26,[])
  | 58 => (20,[(0,2,3)])
  | 59 => (27,[])
  | 60 => (28,[])
  | 61 => (20,[(0,1,2)])
  | 62 => (1,[(0,0,1),(1,4,3)])
  | 63 => (1,[(0,0,1),(1,4,2)])
  | _ => (0,[])
def s34_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[(1,1,2),(0,5,4)])
  | 1 => (1,[(1,0,1),(0,4,3)])
  | 2 => (0,[(1,1,3),(0,5,4)])
  | 3 => (18,[(0,0,1)])
  | 4 => (5,[(0,1,3)])
  | 5 => (18,[(0,0,1),(1,2,5)])
  | 6 => (18,[(0,0,1),(1,2,5),(1,5,3)])
  | 7 => (18,[(0,0,1),(1,5,3),(1,5,4)])
  | 8 => (5,[(0,1,3),(1,5,4)])
  | 9 => (18,[(1,0,1),(0,0,1),(1,6,3)])
  | 10 => (18,[(0,0,1),(1,4,5)])
  | 11 => (18,[(0,0,1),(1,0,1)])
  | 12 => (18,[(1,0,1)])
  | 13 => (5,[(1,1,3),(0,5,2)])
  | 14 => (5,[(1,1,3)])
  | 15 => (18,[(1,0,3),(1,1,3)])
  | 16 => (18,[(1,0,3),(0,5,1)])
  | 17 => (18,[(1,1,3),(0,5,0)])
  | _ => (0,[])
def s34_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) :=
  match i / 64 with
  | 0 => s34_cAt_0 (i % 64)
  | 1 => s34_cAt_1 (i % 64)
  | _ => (0,[])
def s34_cutAt (i : Nat) : CutV := mkCutF false s34_zAt (s34_cAt i)
def s34_kwAt : Nat → KwD
  | 0 => (22,25,20,11,18,21)
  | 1 => (13,38,12,37,5,14)
  | 2 => (21,38,20,37,5,22)
  | 3 => (22,25,20,26,18,13)
  | 4 => (11,28,10,13,9,14)
  | 5 => (7,20,6,21,5,22)
  | 6 => (37,25,3,21,5,57)
  | 7 => (11,20,10,21,25,22)
  | 8 => (13,3,41,7,5,11)
  | 9 => (21,41,17,13,5,57)
  | 10 => (13,18,25,22,5,26)
  | 11 => (37,25,33,21,5,57)
  | 12 => (7,44,6,37,5,14)
  | 13 => (13,41,25,37,5,57)
  | _ => (0,0,0,0,0,0)
def s34_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s34_t : FTabs := ⟨82, s34_cutAt, [7,11,13,14,21,22,26,37,57], 14, s34_kwAt, 1, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP false s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 14 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s34_st5 (_ : Nat) : List Nat := []
theorem s34_I5 : LevelNF false s34_T 5 0 s34_st5 := by intro j hj; omega
noncomputable def s34_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw125,sw2,sw3,sw90,sw74]
  | 1 => [sw0,sw1,sw2,sw3,sw126,sw74]
  | 2 => [sw0,sw1,sw2,sw3,sw127,sw74]
  | 3 => [sw0,sw1,sw2,sw128,sw90,sw74]
  | 4 => [sw0,sw1,sw2,sw129,sw90,sw74]
  | 5 => [sw0,sw1,sw2,sw130,sw131,sw74]
  | 6 => [sw0,sw1,sw132,sw2,sw3,sw90,sw74]
  | 7 => [sw0,sw1,sw2,sw133,sw3,sw12,sw74]
  | 8 => [sw134,sw135,sw2,sw3,sw12]
  | 9 => [sw0,sw1,sw2,sw3,sw12,sw136]
  | 10 => [sw0,sw1,sw2,sw137,sw3,sw12]
  | 11 => [sw0,sw1,sw2,sw138,sw3,sw12]
  | 12 => [sw134,sw0,sw1,sw2,sw3,sw65]
  | _ => []
noncomputable def s34_h6 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[],[],[],[9],[12],[16],[],[],[],[6],[],[]]
  | 1 => [[],[],[],[],[13],[],[],[12],[20],[2001],[],[],[12],[],[]]
  | 2 => [[],[],[],[],[22],[],[],[],[22],[2001],[],[],[18],[],[]]
  | 3 => [[],[],[],[],[24],[],[18],[],[24],[],[2001],[],[18],[],[]]
  | 4 => [[],[],[],[],[13],[],[],[],[25],[],[2001],[],[12],[],[]]
  | 5 => [[],[],[],[],[13],[],[],[12],[27],[2001],[2001],[],[],[],[]]
  | 6 => [[],[],[],[],[],[],[],[],[],[],[],[],[18],[12],[16],[],[],[],[2001],[],[]]
  | 7 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[12],[16],[],[],[]]
  | 8 => [[11],[11],[11],[11],[1],[38],[38],[29],[29],[39]]
  | 9 => [[],[],[],[16],[11],[],[],[38],[5],[],[29],[],[39],[],[16]]
  | 10 => [[],[16],[11],[],[],[],[5],[],[],[],[],[],[],[],[]]
  | 11 => [[62],[],[11],[],[],[],[38],[],[],[],[29],[],[],[],[]]
  | 12 => [[],[46],[],[],[],[63],[29],[],[2003],[],[],[],[29],[],[]]
  | _ => []
noncomputable def s34_chk6 (j : Nat) : Bool := stOKF false s34_T s34_t 5 0 s34_st5 (s34_st6 j) (s34_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C6 : ∀ j, 0 ≤ j → j < 13 → s34_chk6 j = true := span_ok (by decide +kernel : span s34_chk6 13 0 = true)
theorem s34_I6 : LevelNF false s34_T 6 13 s34_st6 := levelStepF s34_B s34_W s34_I5 s34_C6
noncomputable def s34_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw90,sw84,sw74]
  | 1 => [sw0,sw1,sw2,sw3,sw90,sw139,sw74]
  | 2 => [sw0,sw1,sw72,sw2,sw3,sw90,sw74]
  | 3 => [sw0,sw1,sw2,sw3,sw52,sw90,sw74]
  | 4 => [sw0,sw1,sw140,sw2,sw3,sw90,sw74]
  | 5 => [sw0,sw1,sw2,sw3,sw90,sw87,sw74]
  | 6 => [sw0,sw1,sw2,sw130,sw3,sw90,sw74]
  | 7 => [sw0,sw1,sw2,sw3,sw90,sw131,sw74]
  | 8 => [sw0,sw1,sw2,sw141,sw3,sw12,sw74]
  | 9 => [sw5,sw0,sw1,sw2,sw3,sw65,sw74]
  | 10 => [sw5,sw0,sw1,sw125,sw2,sw3,sw12,sw74]
  | 11 => [sw0,sw135,sw2,sw3,sw12,sw142]
  | 12 => [sw0,sw143,sw2,sw3,sw12,sw74]
  | 13 => [sw0,sw1,sw2,sw3,sw12,sw144,sw74]
  | 14 => [sw0,sw1,sw2,sw3,sw144,sw74]
  | 15 => [sw0,sw1,sw2,sw3,sw12,sw15,sw142]
  | 16 => [sw6,sw134,sw1,sw2,sw3,sw12]
  | 17 => [sw0,sw1,sw2,sw145,sw3,sw12,sw142]
  | 18 => [sw0,sw1,sw2,sw3,sw12,sw146,sw142]
  | 19 => [sw0,sw1,sw2,sw3,sw12,sw147,sw74]
  | 20 => [sw62,sw0,sw1,sw2,sw3,sw12,sw139,sw74]
  | 21 => [sw0,sw1,sw2,sw148,sw3,sw12,sw142]
  | 22 => [sw0,sw1,sw2,sw3,sw12,sw149,sw74]
  | 23 => [sw150,sw1,sw2,sw3,sw12,sw74]
  | 24 => [sw0,sw1,sw2,sw151,sw12,sw74]
  | 25 => [sw0,sw1,sw2,sw152,sw3,sw12,sw74]
  | 26 => [sw0,sw1,sw2,sw3,sw12,sw105,sw74]
  | 27 => [sw0,sw1,sw2,sw3,sw12,sw153,sw74]
  | 28 => [sw0,sw1,sw2,sw3,sw154,sw12,sw74]
  | 29 => [sw0,sw1,sw2,sw155,sw3,sw12,sw142]
  | 30 => [sw0,sw1,sw2,sw3,sw114,sw65,sw74]
  | 31 => [sw0,sw1,sw2,sw3,sw156,sw12,sw74]
  | 32 => [sw134,sw0,sw1,sw2,sw157,sw3,sw12]
  | 33 => [sw134,sw0,sw1,sw2,sw3,sw158,sw12]
  | 34 => [sw134,sw0,sw1,sw2,sw3,sw12,sw159]
  | 35 => [sw134,sw0,sw1,sw72,sw2,sw3,sw12]
  | 36 => [sw134,sw0,sw1,sw2,sw3,sw52,sw12]
  | 37 => [sw134,sw0,sw1,sw2,sw3,sw12,sw84]
  | 38 => [sw134,sw0,sw1,sw2,sw3,sw12,sw139]
  | 39 => [sw0,sw1,sw2,sw3,sw12,sw65,sw142]
  | 40 => [sw0,sw1,sw2,sw3,sw65,sw142]
  | 41 => [sw25,sw1,sw2,sw3,sw12,sw142]
  | 42 => [sw0,sw1,sw2,sw3,sw160,sw12]
  | 43 => [sw0,sw1,sw2,sw161,sw3,sw12,sw142]
  | 44 => [sw0,sw1,sw2,sw3,sw12,sw162,sw84]
  | 45 => [sw0,sw1,sw2,sw3,sw12,sw162]
  | 46 => [sw0,sw1,sw2,sw163,sw3,sw65,sw74]
  | 47 => [sw0,sw1,sw2,sw3,sw12,sw65,sw164]
  | 48 => [sw0,sw1,sw2,sw3,sw65,sw164]
  | 49 => [sw165,sw0,sw1,sw2,sw3,sw65,sw74]
  | 50 => [sw0,sw166,sw1,sw2,sw3,sw65,sw74]
  | 51 => [sw0,sw1,sw2,sw3,sw65,sw167,sw74]
  | 52 => [sw0,sw1,sw2,sw52,sw65,sw74]
  | 53 => [sw0,sw1,sw2,sw3,sw12,sw168,sw74]
  | 54 => [sw25,sw1,sw2,sw3,sw12,sw168,sw74]
  | _ => []
noncomputable def s34_h7 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[11,12],[13],[],[],[],[0,12],[14],[],[15],[],[],[12],[2000],[],[0,12],[],[12,11]]
  | 1 => [[],[],[],[],[11,1],[13],[],[],[],[0,12],[17],[18],[6],[10000,12],[],[3,12],[],[],[0,3,12],[],[11,12]]
  | 2 => [[],[11,1],[],[],[],[19],[0,19],[],[],[],[19],[],[],[2000,10064],[11,2000,16],[2001],[],[],[2000],[],[]]
  | 3 => [[],[],[],[11,18],[],[21],[],[],[0,18],[],[21],[2001],[],[],[],[],[18],[],[18,2001,10128],[18,11],[]]
  | 4 => [[],[11,1],[],[],[],[23],[0,10],[],[],[],[23],[],[2000,2001,18,10192],[],[11,2001,16],[],[2001],[],[2001],[],[]]
  | 5 => [[],[],[],[],[11,12],[13],[],[],[],[0,12],[14],[],[2001],[],[],[12],[2000,10256],[],[],[],[12,11]]
  | 6 => [[],[],[11,1],[],[],[26],[],[0,10],[],[],[26],[2000,2001],[2000],[2001],[],[],[],[11,16],[18,12,10320],[],[]]
  | 7 => [[],[],[],[],[11,1],[13],[],[],[],[0,12],[17],[18],[12],[10384,12],[],[18,12,10320],[],[],[],[],[11,12]]
  | 8 => [[],[],[11,1],[],[],[19],[],[0,3],[],[],[19],[8,0],[2001],[],[],[2,0],[4,2002,12,10064],[5,2002,16],[],[],[]]
  | 9 => [[],[],[15,6],[3,30],[20,12,10064],[13,20,29],[],[],[],[],[31],[],[],[20],[20],[2001],[],[],[],[],[]]
  | 10 => [[],[],[0,10448],[],[],[10000],[29],[],[],[],[],[],[],[],[],[],[],[],[],[9],[20],[16],[],[],[],[],[],[]]
  | 11 => [[1],[1],[1],[1],[1,16,10512],[1],[38],[38],[16],[29],[29],[16],[39],[16],[16]]
  | 12 => [[11],[6],[3],[11],[11],[6],[3],[38],[11,16],[3],[6],[6],[3],[3],[11]]
  | 13 => [[],[],[],[11],[11],[11],[],[],[38],[0,12],[16],[],[6],[6],[],[3],[3],[],[],[11],[5,11]]
  | 14 => [[11],[6],[3],[11],[11],[6],[3],[38],[11,16],[3],[6],[6],[3],[3],[11]]
  | 15 => [[],[],[],[11],[11,1],[11],[],[],[38],[0,38],[],[],[29],[1,14],[],[39],[39],[],[],[16],[2004,16,10576]]
  | 16 => [[11],[1,11,10512],[],[11],[11],[1],[11],[11],[11],[1],[1],[1],[29],[29],[39]]
  | 17 => [[],[11],[11,16],[],[],[11],[21],[0,21],[],[],[],[],[],[],[],[1,21],[36,43],[43,16,10640],[],[],[]]
  | 18 => [[],[],[],[11],[11,1],[11],[],[],[38],[0,38],[],[],[46],[29,43],[],[46],[1,17],[16],[],[16],[16]]
  | 19 => [[38],[],[],[7],[2,7],[11],[],[],[12],[0,12],[16],[],[7],[1,2],[],[12],[3,8],[],[],[11],[11]]
  | 20 => [[],[],[],[],[12],[11,8],[],[],[],[],[],[11],[40],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 21 => [[19],[],[11,1],[19],[],[19],[],[0,19],[],[],[],[19],[39],[],[],[],[36,40],[38],[40],[38],[]]
  | 22 => [[],[],[],[12],[11,1],[13],[],[],[7],[0,12],[40],[6],[6],[6],[],[3],[2,3],[],[],[],[5,12]]
  | 23 => [[11],[2],[6],[7],[11],[2],[6],[7],[11,16],[2],[2],[2],[6],[6],[7]]
  | 24 => [[25,38],[2],[3],[7],[13,38],[2],[3],[7],[13,38],[2],[2],[2],[3],[3],[7]]
  | 25 => [[],[],[11,1],[],[],[40],[],[0,15],[],[],[39],[6],[6],[6],[],[2,4],[2,3],[5,39],[6],[],[]]
  | 26 => [[],[],[],[11],[8,1],[11],[],[],[12],[0,12],[16],[],[12],[15,2],[],[40],[1,8],[],[],[11],[5,11]]
  | 27 => [[],[],[],[12],[11,1],[13],[],[],[20],[0,12],[29],[],[15],[8,2],[],[12],[2,8],[],[],[],[5,12]]
  | 28 => [[],[],[],[11,1],[],[40],[],[],[0,3],[],[39],[],[6],[6],[],[2,0],[6],[],[4,12],[5,16],[]]
  | 29 => [[26],[],[11,1],[26],[],[26],[],[0,26],[26],[],[],[29,43],[46],[],[],[],[26],[38],[40],[38],[]]
  | 30 => [[],[],[],[2000],[1],[13],[],[],[],[0],[2006],[7],[15,6],[],[],[3,12],[],[],[0,3,12],[13],[]]
  | 31 => [[],[],[],[11,1],[22],[60],[],[],[0,7],[7],[57],[7],[7],[],[],[3,8],[7],[],[7],[5,16],[]]
  | 32 => [[],[38],[11],[],[39],[2008],[38],[11],[11],[],[],[],[1,38],[],[],[],[],[],[2009,32],[36,2003],[]]
  | 33 => [[],[38],[39],[11],[],[11],[38],[11],[],[11],[],[],[],[1,32],[],[32],[29,32],[],[],[],[36,32]]
  | 34 => [[],[36],[2008],[11],[11],[],[38],[11],[],[11],[11],[],[],[38],[1,36],[],[2003],[29,2003],[36],[2003],[]]
  | 35 => [[],[19],[11,2009,29,10704],[],[],[],[19],[11,1],[29],[],[],[1,19],[],[],[],[],[],[29,2003,10768],[29],[],[]]
  | 36 => [[],[21],[],[32],[11,32],[],[21],[29],[],[11,32],[],[],[],[1,21],[],[29],[],[],[],[32],[32,36]]
  | 37 => [[],[36],[],[],[2003],[11,2000,2003],[40],[29],[],[],[11,2003],[],[],[],[1,38],[],[29],[],[39],[2003],[]]
  | 38 => [[],[36],[],[],[],[11,32],[40],[39],[],[],[11,32],[],[],[],[1,32],[32],[39],[29,32],[32],[],[]]
  | 39 => [[],[],[],[57,63],[11,1],[2003],[],[],[20,2006],[0,38],[],[29],[29],[29],[],[39],[39],[29],[],[29],[29]]
  | 40 => [[20,63],[29],[39],[2006],[29,10768],[20,29],[20,39],[20,2006],[],[29],[29],[29],[39],[29],[29]]
  | 41 => [[11,16],[11,16],[11,16],[11,16],[11,16],[21,38],[21,32],[21,38],[],[32],[39],[16],[32],[16],[16]]
  | 42 => [[64,65],[29,39],[32],[32,11],[57],[29,39],[32],[32],[57],[29,32],[29,32],[29,39],[32],[32],[32]]
  | 43 => [[],[],[11,1],[46],[],[2003],[],[0,38],[25],[],[],[19,36],[39],[39],[],[],[26,39],[39],[39],[39],[]]
  | 44 => [[],[],[],[],[2000],[2010],[],[],[],[36],[61,40],[],[29],[],[],[39],[],[46],[],[],[]]
  | 45 => [[66,40],[29,43],[46,39],[40,61],[2010,11],[29,40],[46,39],[40],[61],[29,39],[29,34],[29,34],[40,39],[46,39],[34]]
  | 46 => [[70],[],[2002,31],[],[],[46],[],[],[],[2011],[29],[6],[6],[],[],[3],[58,12],[13,29],[],[],[]]
  | 47 => [[],[],[],[57,71],[16,62],[46],[],[],[57,2000],[62,59],[29],[6],[6],[6],[],[3],[3],[],[],[29],[29]]
  | 48 => [[2002,71],[6],[3],[2000],[29,46],[6],[3],[2011],[29],[3,6],[6],[6],[3],[3],[29]]
  | 49 => [[],[20,2011],[15,6],[3,30],[],[13,29],[],[],[],[31],[31],[],[],[63],[2006],[2012],[],[],[],[],[]]
  | 50 => [[20,31],[20],[],[],[63],[63],[],[15,6],[3,30],[],[13,20,29],[],[],[20],[20],[2013],[],[],[],[],[]]
  | 51 => [[],[],[],[12],[2000],[13],[],[],[20],[],[2006],[2007],[],[15,6],[],[],[3,12],[],[],[],[13]]
  | 52 => [[2001,73],[6,15],[6],[2012,73],[29,46],[6],[6],[2013,2007],[29],[],[6],[6],[6],[6],[29]]
  | 53 => [[38],[],[],[7],[2,7],[11],[],[],[12],[0,12],[16],[],[],[1,2],[],[],[1,8],[],[],[],[11]]
  | 54 => [[38],[],[],[7],[],[11],[],[],[38],[21,38],[16],[],[],[7],[],[],[6,8],[],[],[],[11]]
  | _ => []
noncomputable def s34_chk7 (j : Nat) : Bool := stOKF false s34_T s34_t 6 13 s34_st6 (s34_st7 j) (s34_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C7_0 : ∀ j, 0 ≤ j → j < 32 → s34_chk7 j = true := span_ok (by decide +kernel : span s34_chk7 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C7_1 : ∀ j, 32 ≤ j → j < 55 → s34_chk7 j = true := span_ok (by decide +kernel : span s34_chk7 23 32 = true)
private theorem s34_C7 : ∀ j, 0 ≤ j → j < 55 → s34_chk7 j = true := (range_split s34_C7_0 s34_C7_1)
theorem s34_I7 : LevelNF false s34_T 7 55 s34_st7 := levelStepF s34_B s34_W s34_I6 s34_C7
noncomputable def s34_st8 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw50,sw3,sw12,sw74]
  | 1 => [sw0,sw1,sw2,sw3,sw12,sw90,sw74]
  | 2 => [sw0,sw1,sw2,sw3,sw90,sw74]
  | 3 => [sw5,sw0,sw1,sw72,sw2,sw3,sw12,sw74]
  | 4 => [sw5,sw0,sw1,sw2,sw3,sw52,sw12,sw74]
  | 5 => [sw5,sw0,sw1,sw2,sw3,sw12,sw84,sw74]
  | 6 => [sw5,sw0,sw1,sw2,sw3,sw12,sw139,sw74]
  | 7 => [sw0,sw1,sw135,sw2,sw3,sw12,sw74]
  | 8 => [sw169,sw0,sw1,sw2,sw3,sw12,sw74]
  | 9 => [sw6,sw0,sw1,sw2,sw3,sw12,sw15,sw74]
  | 10 => [sw0,sw1,sw2,sw3,sw12,sw15,sw74]
  | 11 => [sw6,sw69,sw1,sw2,sw3,sw12,sw74]
  | 12 => [sw6,sw0,sw1,sw2,sw3,sw12,sw142]
  | 13 => [sw6,sw0,sw1,sw2,sw3,sw12,sw84,sw74]
  | 14 => [sw0,sw1,sw170,sw2,sw3,sw12,sw74]
  | 15 => [sw0,sw1,sw2,sw145,sw3,sw12,sw74]
  | 16 => [sw69,sw0,sw1,sw2,sw3,sw12,sw146,sw74]
  | 17 => [sw0,sw1,sw2,sw3,sw12,sw146,sw74]
  | 18 => [sw69,sw0,sw1,sw2,sw3,sw12,sw142]
  | 19 => [sw0,sw1,sw2,sw3,sw12,sw171,sw74]
  | 20 => [sw0,sw7,sw1,sw2,sw3,sw12,sw84,sw74]
  | 21 => [sw62,sw0,sw1,sw2,sw3,sw12,sw74]
  | 22 => [sw0,sw1,sw2,sw70,sw3,sw12,sw142]
  | 23 => [sw0,sw1,sw2,sw148,sw3,sw12,sw74]
  | 24 => [sw0,sw1,sw2,sw3,sw12,sw172,sw74]
  | 25 => [sw0,sw1,sw2,sw70,sw3,sw12,sw139,sw74]
  | 26 => [sw0,sw1,sw2,sw173,sw3,sw12,sw74]
  | 27 => [sw0,sw1,sw2,sw3,sw12,sw30,sw74]
  | 28 => [sw14,sw0,sw1,sw2,sw3,sw12,sw74]
  | 29 => [sw0,sw1,sw2,sw3,sw45,sw12,sw142]
  | 30 => [sw0,sw1,sw57,sw2,sw3,sw12,sw74]
  | 31 => [sw0,sw1,sw2,sw3,sw45,sw12,sw84,sw74]
  | 32 => [sw174,sw0,sw1,sw2,sw3,sw12,sw74]
  | 33 => [sw0,sw1,sw2,sw3,sw12,sw114,sw142]
  | 34 => [sw0,sw1,sw72,sw2,sw3,sw12,sw114,sw74]
  | 35 => [sw0,sw1,sw2,sw3,sw52,sw12,sw114,sw74]
  | 36 => [sw0,sw1,sw175,sw2,sw3,sw12,sw114,sw74]
  | 37 => [sw0,sw1,sw175,sw2,sw3,sw12,sw74]
  | 38 => [sw0,sw1,sw2,sw155,sw3,sw12,sw114,sw74]
  | 39 => [sw0,sw1,sw2,sw155,sw3,sw12,sw74]
  | 40 => [sw134,sw0,sw1,sw2,sw3,sw12]
  | 41 => [sw0,sw1,sw72,sw2,sw3,sw12,sw142]
  | 42 => [sw0,sw1,sw2,sw3,sw52,sw12,sw142]
  | 43 => [sw0,sw1,sw2,sw3,sw12,sw84,sw142]
  | 44 => [sw0,sw1,sw2,sw3,sw12,sw139,sw142]
  | 45 => [sw0,sw1,sw72,sw2,sw163,sw3,sw12,sw74]
  | 46 => [sw0,sw1,sw2,sw163,sw3,sw12,sw74]
  | 47 => [sw0,sw1,sw72,sw2,sw3,sw12,sw65,sw74]
  | 48 => [sw0,sw1,sw72,sw2,sw3,sw65,sw74]
  | 49 => [sw0,sw1,sw2,sw3,sw12,sw65,sw74]
  | 50 => [sw0,sw1,sw2,sw3,sw65,sw74]
  | 51 => [sw0,sw1,sw72,sw2,sw3,sw12,sw164]
  | 52 => [sw0,sw1,sw72,sw2,sw52,sw12,sw74]
  | 53 => [sw25,sw0,sw1,sw2,sw3,sw12,sw74]
  | 54 => [sw25,sw1,sw2,sw3,sw12,sw74]
  | 55 => [sw0,sw176,sw2,sw3,sw12,sw74]
  | 56 => [sw177,sw0,sw1,sw2,sw3,sw12,sw84,sw74]
  | 57 => [sw177,sw0,sw1,sw2,sw3,sw12,sw74]
  | 58 => [sw0,sw178,sw1,sw2,sw3,sw12,sw84,sw74]
  | 59 => [sw0,sw1,sw2,sw3,sw84,sw139,sw74]
  | 60 => [sw0,sw1,sw2,sw161,sw3,sw12,sw74]
  | 61 => [sw179,sw0,sw1,sw2,sw3,sw12,sw74]
  | 62 => [sw0,sw1,sw125,sw2,sw3,sw12,sw74]
  | _ => []
noncomputable def s34_h8 : Nat → List (List Nat)
  | 0 => [[0],[1],[1],[1],[1],[1],[0],[0],[0],[0],[0],[],[2],[2],[2],[2,3],[2,4],[2,5],[6],[6],[7]]
  | 1 => [[0],[1],[1],[1],[1],[1],[0],[0],[0],[0],[0],[2000,2001],[9,10,10000],[2001,15,2],[11,16],[9,10,10064],[2000,3,8],[11,16],[],[9,10,16],[11,12,16]]
  | 2 => [[0],[1],[1],[1],[1],[0],[0],[0],[0],[10128,10192],[10256,10320],[11,16],[10384,10448],[11,16],[11,16]]
  | 3 => [[],[],[0,3,19,2002,10512],[15,2],[3,8],[7,19,2000,10128],[19,29],[],[11,1],[],[],[],[19],[0,19],[],[],[],[19],[],[],[9,2002,2003,10576],[11,2002,16],[2001],[],[],[],[],[]]
  | 4 => [[],[],[15,21,2],[3,21,8],[0,21,2],[7,21,2001,10192],[21,29,32],[],[],[],[11,33],[],[21],[],[],[0,21],[],[21],[2001],[],[],[],[],[33],[],[33,9,10],[33,11],[]]
  | 5 => [[],[],[14,2],[6,30],[4,14,10,10000],[0,14,2],[13,14,29,34],[],[],[],[],[11,2001],[35],[],[],[],[0,14],[14],[],[10],[],[],[2002],[2002],[],[],[],[36]]
  | 6 => [[],[],[17,6],[3,8],[4,17,10,10064],[0,17,8],[13,17,32],[],[],[],[],[11,1],[36],[],[],[],[0,17],[17],[33],[2002],[10640,33],[],[10],[],[],[],[],[11,16]]
  | 7 => [[1],[1],[1],[1],[1],[1],[],[1],[1,30],[1,38],[1,16,10704],[1],[38,3],[38,4],[11,16],[15,30],[15,40],[11,16],[40],[11,16],[11,16]]
  | 8 => [[],[3,38,10768],[],[],[3,10832,10896],[3,11,28],[11],[6],[3],[11],[11],[6],[3],[19,38],[11,16],[3],[6],[6],[3],[3],[11]]
  | 9 => [[],[11,38],[],[11,30],[11],[],[11],[],[],[11],[11],[11],[11],[15],[],[38],[1,38],[16],[],[15],[1,2],[],[30],[6,30],[],[],[11],[11]]
  | 10 => [[11,9],[11,7],[11,9],[7,11,9],[11,9],[11,35],[15,7],[41,30],[7,12,38],[41,12,38],[11,16,10960],[15,7],[7,15],[15,7],[11,7],[7,12,30],[2000,3,8],[11,16],[],[7,12,16],[11,42]]
  | 11 => [[6,11,8],[1,11],[],[6,11],[11],[11],[1,6],[6],[],[6],[6],[1,6],[1,6],[1,38],[1,11,16],[6],[6],[6],[6],[6],[11]]
  | 12 => [[],[1,16,10704],[],[11,16,32],[11,16,10960],[11,16],[1],[1],[1,16],[1],[1,16,11024],[1],[1],[1],[],[29],[29],[16],[39],[16],[16]]
  | 13 => [[],[14,40],[],[6],[4,7],[],[13,29],[],[],[6],[],[11,1],[35],[15],[],[],[1,2],[29],[2],[2,7,15],[],[],[6],[6],[],[],[],[2,11]]
  | 14 => [[1],[1],[1],[1],[1],[1],[],[1,6],[1],[1],[1],[38,15],[1],[38,4],[11,16],[3,6],[40],[11,6],[3,40],[3,16],[11,16]]
  | 15 => [[11,21],[2,11],[2,8],[3,6],[7],[11,43],[2],[2,0],[3,6],[7],[11,16,11088],[],[2],[2],[2],[2,1],[2,4],[2,5],[3,6],[3,6],[7]]
  | 16 => [[],[3,38],[3,6],[],[3],[],[3,11],[],[6],[],[11],[8,1],[11],[],[3],[38],[1,38],[16],[],[6],[6],[],[3],[1,3],[],[],[11],[11]]
  | 17 => [[11,9],[11,6],[3,9],[9,11],[11,9],[11,44],[45,6],[3,38],[9,12,38],[45,12,38],[11,16,11152],[3,6],[9,6],[2005,15,2],[11,6],[3,12],[3,12,4],[3,16],[],[9,11,12],[11,12,16]]
  | 18 => [[],[1],[11,16,11088],[],[11,16,11152],[11,16],[1],[1,16],[1],[1],[1],[1],[1],[1],[],[39],[39,46],[16],[46,32],[16],[16]]
  | 19 => [[0],[1],[1],[1],[1],[1],[0],[0],[0],[0],[0],[15,7],[7,15],[15,7],[13,7],[7,12,30],[2000,3,8],[13,29],[],[7,12],[13,5,16]]
  | 20 => [[14,9],[],[15],[],[],[38,1],[41],[],[],[6],[4,7],[],[13,14,29,34],[],[6],[],[0,2],[14],[],[2],[],[],[6],[6],[],[],[],[2,29,48]]
  | 21 => [[],[1],[1],[6,11,8],[7,11,11216],[11],[1],[1],[1,6],[1,7],[1,11,50],[1],[1],[1],[1],[6],[7],[11],[6,11280],[6,11],[7,11]]
  | 22 => [[0,1],[1],[1],[1],[1],[1],[0],[],[0],[0],[],[],[29,39],[29,40],[29],[38,11344],[38,36],[38],[40],[38],[38]]
  | 23 => [[19],[6],[3,1],[3],[7,19],[38,46],[6],[3,38],[3],[7,38],[19,38,11344],[3,0],[3,2],[6],[6],[],[3,11408],[3,16,28],[3],[3],[7,39]]
  | 24 => [[14,38],[2],[6],[7],[2,11,11472],[13,38],[2],[6],[7],[],[13,38],[2],[2],[],[2],[6],[2,3,11536],[6],[],[7],[2,5]]
  | 25 => [[],[],[11280,6],[],[],[38,1],[40],[],[],[],[],[0,30],[39],[],[6],[6],[6],[],[3,6],[4,6],[6,30,11600],[13,6],[6],[],[],[],[],[38,29]]
  | 26 => [[0],[1],[1],[1],[1],[1],[0],[0],[0],[0],[0],[],[2,3],[2],[2],[2,3],[2,4],[2,5],[3,6],[3,6],[7]]
  | 27 => [[0],[1],[1],[1],[1],[1],[0],[0],[0],[0],[0],[3,6],[40,6],[2005,15,2],[13,6],[3,12],[3,12,4],[3,46],[],[13],[13,5,16]]
  | 28 => [[],[1],[11,2],[1],[11,11664],[11],[1],[1,11],[1],[1],[1],[1],[1],[1],[1],[8],[30,2000],[11],[8],[8],[11]]
  | 29 => [[0],[1],[1],[1],[1],[1],[0],[0],[],[0],[],[32],[32,29],[39],[32],[],[32],[32],[32,36],[32],[32]]
  | 30 => [[19],[15,1],[15],[6,8],[38,19],[29,55],[15,38],[15],[6,8],[19,38],[19,29],[],[6,8],[15,11728],[15,16,28],[6],[15],[15],[6,8],[6,8],[29]]
  | 31 => [[],[],[],[2000,9],[],[38,1],[40],[],[],[],[],[0,6],[39],[],[6],[6],[],[],[],[6],[3,6],[],[4,12],[30,6,11792],[13,29],[],[],[6,38]]
  | 32 => [[],[1],[11,2],[11,8],[1],[11],[1],[1,11],[1],[1],[1],[1],[1],[1],[1],[2000,2001],[9,10],[11],[9,10],[11],[9,10]]
  | 33 => [[0,1],[1],[1],[1],[1],[1],[0],[0],[0],[],[],[2006,57],[36,40],[38,29],[38],[36,40],[38,11856],[38],[],[36,38],[38]]
  | 34 => [[],[38,1],[],[],[19],[2000],[58],[0,38],[],[],[19],[],[2006],[],[],[4,2000,11920],[3,2000,38],[13,2000,59],[7],[],[15,2],[],[],[3,2000],[],[],[],[43,29]]
  | 35 => [[],[],[],[38,7],[21],[2001,21],[60],[],[],[0,7],[7],[],[57],[7],[],[],[7],[],[],[7],[3,8],[],[7,4],[7,2001,11984],[7,13,36],[],[],[43,29]]
  | 36 => [[],[38],[38],[],[23],[38],[38],[0,4],[],[],[23],[],[38],[],[2000,57],[4,0],[],[13,59],[],[],[7],[],[],[2007],[],[],[],[38]]
  | 37 => [[23],[15,1],[15],[30],[7,23],[29,61],[15,4],[15],[23,30],[7,38],[23,29],[],[15,8],[7,15,0],[15,16,28],[15],[7],[15],[7,30],[29],[7,29]]
  | 38 => [[],[],[38],[38],[26],[38],[38],[],[0,4],[38],[26],[],[38],[2000,7],[2000],[],[2007],[],[],[4,0],[],[13,38],[12],[38],[38],[],[],[38]]
  | 39 => [[26],[6],[3,1],[3],[38,26],[38,46],[6],[3,4],[3,38],[26,38],[26,38,11856],[3,2],[3],[6],[6],[],[3,0],[3,16],[3,52],[3,46],[38,40]]
  | 40 => [[],[1],[11,12048],[11,12112],[11,12176],[1],[1,11024],[1],[1],[1],[1],[1],[12240,12304],[36,12368],[36,12432]]
  | 41 => [[19],[29,1],[29],[39],[57,19],[29,12240],[19,29,38],[19,29],[19,32],[19,2006],[],[],[],[29,12496,12560],[29,28],[29],[29],[29],[39],[29],[29]]
  | 42 => [[21],[29,21],[32],[32,16,12624],[57],[32,12304],[21,39],[21,32],[21,32,0],[21,57],[],[29],[],[29,39],[29],[],[32],[32],[32,36,56],[32,12688],[32]]
  | 43 => [[14,40],[29,41],[46,39],[36,41],[2010,16,1],[34,12368],[14,40],[14,39],[14,40],[14,40],[],[29,39],[29],[],[29],[36,39],[46,12752,32],[34],[],[34],[34,12816,12880]]
  | 44 => [[17,40],[39],[32],[36,45],[32,16],[32,12432],[17,39],[17,32],[17,40],[17,32,0],[],[32],[36,39],[32,29],[32],[32],[],[32],[],[32],[32]]
  | 45 => [[69],[3,19],[],[2002,19],[],[],[46],[3],[],[],[],[],[29],[],[],[],[3,2011,12944],[3,29,59],[6],[6],[],[],[3],[7,2000],[29],[],[],[]]
  | 46 => [[19,38],[15,6],[38],[3,19],[38],[38],[15,6],[],[3,30],[19,38],[19,29,38],[15,6],[3,6],[15,6],[15,6],[3,30],[38,4],[38,28],[3,30],[3,29],[38]]
  | 47 => [[],[3,31],[],[],[58,31],[2000],[46],[3,2011],[],[],[58,2000],[19,2000],[29],[],[],[3],[],[3,29,13008],[6],[6],[6],[],[3],[3],[],[],[29],[29]]
  | 48 => [[2002,31],[3,31],[6],[3],[2000],[29,46],[3,12944],[6],[3],[2011],[29],[],[],[],[3,29,13072],[3,6],[6],[6],[3],[3],[29]]
  | 49 => [[2003,31],[15,6],[3,30],[7,58,31],[2000,11,1],[13,58],[15,6],[3,30],[7,58,11920],[2011,0,38],[13,29,12496],[3,6,7],[7,15,6],[15,6],[13,6],[3,12,30],[3,12,4],[3,29],[],[7,46,12,29],[13,5,16]]
  | 50 => [[10576,31],[15,6],[3,30],[13136,31],[46,72],[15,6],[3,30],[13200,13264],[46,29,12560],[3,6,13328],[15,6],[15,6],[3,30],[3,29],[46,29]]
  | 51 => [[2002,74],[3,74],[6],[3],[57,74],[29,46],[3,59],[6],[3],[57,2000],[29],[],[],[3,13008,13072],[],[3,6],[6],[6],[3],[3],[29]]
  | 52 => [[2001,75],[3,6],[2,15],[2],[7],[29,43],[3,6],[2],[2],[7],[29],[],[],[3,6,7,13328],[3,6],[],[2],[2],[2],[2],[7]]
  | 53 => [[],[11,38],[11,2],[6,8],[7,11,13392],[11,5],[11,38],[11,2],[6,8],[7,11,76],[11,77],[21,2],[6,8],[7,38],[11,16],[6],[7],[11],[6,8],[6,8],[7,11]]
  | 54 => [[11,38],[11,2],[6,8],[7,13456],[11,77],[30,2],[6,8],[7,38],[11,16,12624],[6],[7],[11,2],[6,8],[6,8],[7,16]]
  | 55 => [[0],[1],[1],[1],[1],[0],[0],[0],[0],[6],[7],[30,2],[6,8],[6,8],[7,32]]
  | 56 => [[],[14,40],[2],[6],[4,7],[],[42],[2001],[2],[6],[7],[2],[35],[],[],[],[41,2],[2010],[],[2],[],[],[6],[6],[],[],[],[2,11]]
  | 57 => [[],[11,38],[11,2],[6,11,8],[7,11,35],[11,5],[11],[11,2],[6,9],[7,9,35],[11],[38],[6,38],[7,38],[11,16],[6],[7],[11],[6,42],[6,11],[7,11]]
  | 58 => [[14,9],[14],[],[],[],[41],[41],[],[2],[6],[4,7],[],[13,14,29,34],[2],[6],[],[2],[14],[],[2],[],[],[6],[6],[],[],[],[2,40,61]]
  | 59 => [[2002,79],[6],[6],[6],[30],[13,46],[6],[6],[6],[30],[13,39],[6],[],[6],[6],[6],[],[6],[6,30,72],[6],[13]]
  | 60 => [[2002,80],[6],[3,1],[3],[7,58],[43,46],[6],[3,38],[3],[7,58],[43,39,12752],[3,2],[3,2],[6],[6],[],[3,58,72],[3,16],[3],[3],[7,39]]
  | 61 => [[],[11,38],[11,2],[8],[9,11,44],[11],[11],[11],[8],[9],[11],[30,38],[8],[9,38],[11,16],[8],[9,47],[11],[8],[8],[9,11]]
  | 62 => [[10640,81],[15,1],[15],[6,8],[7,58],[29,58],[15,38],[15],[6,8],[7,58],[29],[],[6,8],[7,15,58,72],[15,16,28],[6,7],[7,6],[15],[6,8],[6,8],[7,29]]
  | _ => []
noncomputable def s34_chk8 (j : Nat) : Bool := stOKF false s34_T s34_t 7 55 s34_st7 (s34_st8 j) (s34_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C8_0 : ∀ j, 0 ≤ j → j < 32 → s34_chk8 j = true := span_ok (by decide +kernel : span s34_chk8 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C8_1 : ∀ j, 32 ≤ j → j < 63 → s34_chk8 j = true := span_ok (by decide +kernel : span s34_chk8 31 32 = true)
private theorem s34_C8 : ∀ j, 0 ≤ j → j < 63 → s34_chk8 j = true := (range_split s34_C8_0 s34_C8_1)
theorem s34_I8 : LevelNF false s34_T 8 63 s34_st8 := levelStepF s34_B s34_W s34_I7 s34_C8
noncomputable def s34_st9 : Nat → List Nat
  | 0 => [sw5,sw0,sw1,sw2,sw3,sw12,sw74]
  | 1 => [sw6,sw0,sw1,sw2,sw3,sw12,sw74]
  | 2 => [sw69,sw0,sw1,sw2,sw3,sw12,sw74]
  | 3 => [sw0,sw7,sw1,sw2,sw3,sw12,sw74]
  | 4 => [sw0,sw1,sw2,sw70,sw3,sw12,sw74]
  | 5 => [sw0,sw38,sw1,sw2,sw3,sw12,sw74]
  | 6 => [sw0,sw1,sw2,sw3,sw45,sw12,sw74]
  | 7 => [sw0,sw1,sw2,sw3,sw12,sw114,sw74]
  | 8 => [sw0,sw1,sw2,sw3,sw12,sw142]
  | 9 => [sw0,sw1,sw72,sw2,sw3,sw12,sw74]
  | 10 => [sw0,sw1,sw2,sw3,sw52,sw12,sw74]
  | 11 => [sw0,sw1,sw2,sw3,sw12,sw84,sw74]
  | 12 => [sw0,sw1,sw2,sw3,sw12,sw139,sw74]
  | _ => []
noncomputable def s34_h9 : Nat → List (List Nat)
  | 0 => [[],[],[0,10000],[0,8],[0,10064,10128],[0,28],[0],[1],[1],[1],[1],[0],[0],[0],[0],[10192,10256],[10,10320],[11,16],[10,10384],[11,16],[10,16]]
  | 1 => [[],[1,38,10448],[],[11,10512,30,8],[11,4,10576,10640],[11,5,28],[1],[1],[11,10704,1],[11,1],[11,37],[1,38],[1,30],[1,38],[1,16,10768],[15,30],[15,10832],[11,16],[42,30],[11,16],[11,16]]
  | 2 => [[],[1,38,10896],[3,10512,6,10960],[],[3,4,11024,11088],[3,5,11,28],[1],[11,10704,1],[1],[11,1],[11,37],[1,6],[1,8],[1,38],[1,16,11152],[3,6],[47,6],[11,6],[3,8],[3,8],[11,16]]
  | 3 => [[0,1],[0],[1],[1],[1],[1],[],[],[0,8],[0,11216],[0,28],[0],[0],[0],[0],[15,30],[15,11280],[15,29],[49,30],[39],[48]]
  | 4 => [[0,1],[38,1],[38,11344,1],[6,1],[7,1],[38,51],[0],[],[0,38],[0,38],[0,38,11408],[],[6],[7],[38,2],[6,11472,8],[7,4,11536],[38,5,28],[6,11600],[6,46],[7,40]]
  | 5 => [[0,1],[0],[1],[1],[1],[1],[],[0,11664],[],[0,11728],[0,28],[0],[0],[0],[0],[3,6],[52,6],[46],[3,8],[3,8],[46,53]]
  | 6 => [[0,1],[30,1],[8],[8,11792],[38,1],[38,54],[0,38],[0],[],[0,38],[0,32,11856],[8],[8,11920],[30,11984],[30,32],[],[8],[8],[8,4],[8,5],[38,32]]
  | 7 => [[0,1],[38,1],[38,1],[4,1],[38,12048,1],[36,56],[0,38],[0,38],[0],[],[0,38,12112],[12176,12240],[4],[12304,12368,38,11536],[36,56],[4],[12432,12496,38,8],[36,56],[],[4],[36,38,28]]
  | 8 => [[0,1],[10768,1],[11152,1],[56,1],[28,12560],[0,11408],[0,11856],[0,12112],[],[12624,12688],[56,12752],[28],[56,12816],[28],[28]]
  | 9 => [[10192,67],[3,10512,67],[15,6],[3,8],[58,67],[46,68],[3,0,12880,12944],[15,6],[3,8],[58,12176],[46,29,12624],[],[],[3,4,13008,13072,13136,13200],[3,5,29,13264,28],[6,13328],[15,6],[15,6],[3,8],[3,8],[46,29]]
  | 10 => [[10256,76],[30,2],[6,8],[8,13392,13456],[7,76],[43,78],[30,2],[6,8],[8,0,13520],[7,12240],[43,32,12688],[6,13328],[],[7],[30,2],[],[6,8],[6,8],[7,8,4],[8,5],[7,32]]
  | 11 => [[10320,35],[10832,2],[6,35],[4],[13584,13648,2,1],[36,56],[11280,2],[6,11984],[4],[13712,0,2,11536],[36,34,12752],[6],[4],[],[36,2],[4,13776],[6,13840,8],[6,34],[],[4],[36,56]]
  | 12 => [[10384,44],[30,44],[8],[4],[8,13904],[36,56],[30,11600],[8],[4],[8,0],[36,32,12816],[8],[4,13776],[8,13968],[30,32],[4],[],[8],[],[4],[8,5]]
  | _ => []
noncomputable def s34_chk9 (j : Nat) : Bool := stOKF false s34_T s34_t 8 63 s34_st8 (s34_st9 j) (s34_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C9 : ∀ j, 0 ≤ j → j < 13 → s34_chk9 j = true := span_ok (by decide +kernel : span s34_chk9 13 0 = true)
theorem s34_I9 : LevelNF false s34_T 9 13 s34_st9 := levelStepF s34_B s34_W s34_I8 s34_C9
noncomputable def s34_st10 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw12,sw74]
  | _ => []
noncomputable def s34_h10 : Nat → List (List Nat)
  | 0 => [[10000,37],[10064,37],[10128,37],[4,37],[5],[10192,10256],[10320,10384],[4,10448],[5,10512],[10576,10640],[4,10704],[5],[4,10768],[5],[4,5]]
  | _ => []
noncomputable def s34_chk10 (j : Nat) : Bool := stOKF false s34_T s34_t 9 13 s34_st9 (s34_st10 j) (s34_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C10 : ∀ j, 0 ≤ j → j < 1 → s34_chk10 j = true := span_ok (by decide +kernel : span s34_chk10 1 0 = true)
theorem s34_I10 : LevelNF false s34_T 10 1 s34_st10 := levelStepF s34_B s34_W s34_I9 s34_C10
theorem s34_L : LowN false s34_R s34_T 11 := lowSearchF s34_B s34_I10 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 10 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (17213013553676609664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 11 := s34_L
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 10 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=11) mtopL k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=10) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 12]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79104__k11_aux

theorem PEqualNP.Outside.V_meta_79104__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013553676609664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213013553676609664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79104__k11_aux.upper, PEqualNP.Outside.V_meta_79104__k11_aux.lower⟩
