import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79862__k13_aux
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
def sw3 : Nat := 0xfcfcfcfcfcfcfcfc
def sw4 : Nat := 0xffccffccffccffcc
def sw5 : Nat := 0xfff0fff0fff0fff0
def sw6 : Nat := 0xfe00fe00fe00fe
def sw7 : Nat := 0xffaaffaaffaaffaa
def sw8 : Nat := 0xfefefefefefefefe
def sw9 : Nat := 0xff00ff00ff00ff00
def sw10 : Nat := 0xee00ee00ee00ee
def sw11 : Nat := 0xeeeeeeeeeeeeeeee
def sw12 : Nat := 0xff88ff88ff88ff88
def sw13 : Nat := 0x44cc44cc44cc44cc
def sw14 : Nat := 0xc8c8c8c8c8c8c8c8
def sw15 : Nat := 0xc0c0c0c0c0c0c0c0
def sw16 : Nat := 0xff0cff0cff0cff0c
def sw17 : Nat := 0xc0ccc0ccc0ccc0cc
def sw18 : Nat := 0x8888888888888888
def sw19 : Nat := 0xaa00aa00aa00aa
def sw20 : Nat := 0x4444444444444444
def sw21 : Nat := 0xcc00cc00cc00cc
def sw22 : Nat := 0x2aaa2aaa2aaa2aaa
def sw23 : Nat := 0xa0a0a0a0a0a0a0a0
def sw24 : Nat := 0x8080808080808080
def sw25 : Nat := 0xaaa0aaa0aaa0aaa
def sw26 : Nat := 0xffff0000ffff0000
def sw27 : Nat := 0x22aa22aa22aa22aa
def sw28 : Nat := 0x33ff20a033ff20a0
def sw29 : Nat := 0xaa88aa88aa88aa88
def sw30 : Nat := 0xffffa0a0ffffa0a0
def sw31 : Nat := 0xfafac800fafac800
def sw32 : Nat := 0xffccff80ffccff80
def sw33 : Nat := 0x33007f0033007f00
def sw34 : Nat := 0xfafa0000fafa
def sw35 : Nat := 0xffffa080ffffa080
def sw36 : Nat := 0xfaf80000faf8
def sw37 : Nat := 0xa2a2a2a2a2a2a2a2
def sw38 : Nat := 0x8880888088808880
def sw39 : Nat := 0x7770777077707770
def sw40 : Nat := 0xaaa0aaa0aaa0aaa0
def sw41 : Nat := 0xfafafafafafafafa
def sw42 : Nat := 0x4c4c4c4c4c4c4c4c
def sw43 : Nat := 0xffffcc00ffffcc00
def sw44 : Nat := 0x3300330033003300
def sw45 : Nat := 0xaaaa8800aaaa8800
def sw46 : Nat := 0x3333202033332020
def sw47 : Nat := 0xf0f0c000f0f0c000
def sw48 : Nat := 0xff00a000ff00a0
def sw49 : Nat := 0xeca0eca0eca0eca0
def sw50 : Nat := 0x32fa32fa32fa32fa
def sw51 : Nat := 0xcc00cc00cc00cc00
def sw52 : Nat := 0xb3a0b3a0b3a0b3a0
def sw53 : Nat := 0xa080a080a080a080
def sw54 : Nat := 0xfaf8faf8faf8faf8
def sw55 : Nat := 0xc800c800c800c8
def sw56 : Nat := 0x3700370037003700
def sw57 : Nat := 0xfac8fac8fac8fac8
def sw58 : Nat := 0xaf8caf8caf8caf8c
def sw59 : Nat := 0x7350735073507350
def sw60 : Nat := 0xcae0cae0cae0cae
def sw61 : Nat := 0x222a222a222a222a
def sw62 : Nat := 0xf8f8f8f8f8f8f8f8
def sw63 : Nat := 0x88008800880088
def sw64 : Nat := 0xe0e0e0e0e0e0e0e0
def sw65 : Nat := 0xeeee0000eeee
def sw66 : Nat := 0x3232323232323232
def sw67 : Nat := 0xf0c0f0c0f0c0f0c0
def sw68 : Nat := 0xfa00fa00fa00fa
def sw69 : Nat := 0xa0a0a0a0a0a0a0a
def sw70 : Nat := 0x5050505050505050
def sw71 : Nat := 0x88aa88aa88aa88aa
def sw72 : Nat := 0xa8a8a8a8a8a8a8a8
def sw73 : Nat := 0xc0c0c0c0c0c0c0c
def sw74 : Nat := 0xffff3030ffff3030
def sw75 : Nat := 0xfffff000fffff000
def sw76 : Nat := 0xa0aaa0aaa0aaa0aa
def sw77 : Nat := 0x2222222222222222
def sw78 : Nat := 0xaa00aa00aa00aa00
def sw79 : Nat := 0x3030303030303030
def sw80 : Nat := 0xf000f000f000f000
def sw81 : Nat := 0xf000f000f000f0
def sw82 : Nat := 0xfffff0f0fffff0f0
def sw83 : Nat := 0xffffff00ffffff00
def sw84 : Nat := 0xffff8888ffff8888
def sw85 : Nat := 0xfff80000fff8
def sw86 : Nat := 0xccc0ccc0ccc0ccc0
def sw87 : Nat := 0x7777777077777770
def sw88 : Nat := 0xfff8fff8fff8fff8
def sw89 : Nat := 0xf8f80000f8f8
def sw90 : Nat := 0xfffffff0fffffff0
def sw91 : Nat := 0xfff00000fff0
def sw92 : Nat := 0x222222aa222222aa
def sw93 : Nat := 0xaaaaaaa0aaaaaaa0
def sw94 : Nat := 0x888800008888
def sw95 : Nat := 0xf0f0fafaf0f0fafa
def sw96 : Nat := 0xaa000000aa
def sw97 : Nat := 0xaaaa0000aaaa
def sw98 : Nat := 0xcccc0000cccc
def sw99 : Nat := 0x3332333233323332
def sw100 : Nat := 0xfffafffafffafffa
def sw101 : Nat := 0x5550555055505550
def sw102 : Nat := 0xeeeeeeee
def sw103 : Nat := 0xeee0eee0eee0eee0
def sw104 : Nat := 0xffffffff00000000
def sw105 : Nat := 0xf5c4f5c4f5c4f5c4
def sw106 : Nat := 0xfc00fc00fc00fc
def sw107 : Nat := 0xfee0fee0fee0f000
def sw108 : Nat := 0xffffeee8ffffeee8
def sw109 : Nat := 0xfffffffffff08880
def sw110 : Nat := 0xfff0fff0fff08880
def sw111 : Nat := 0xfaaaf888faaaf888
def sw112 : Nat := 0xaaaa8888aaaa8888
def sw113 : Nat := 0xffffccccffffcccc
def sw114 : Nat := 0xffffffffeee0eee0
def sw115 : Nat := 0xffffffffffff0000
def sw116 : Nat := 0xeee0eee0eee00000
def sw117 : Nat := 0xfff0ccc0fff0ccc0
def sw118 : Nat := 0xffffaaa0ffffaaa0
def sw119 : Nat := 0xfff08880fff08880
def sw120 : Nat := 0xfffffffff000f000
def sw121 : Nat := 0xfffffffff0f08080
def sw122 : Nat := 0xffffffffffff8888
def sw123 : Nat := 0xf888f888f888f888
def sw124 : Nat := 0xfffff888fffff888
def sw125 : Nat := 0xfffffffff888f888
def sw126 : Nat := 0xffffeeeef000e000
def sw127 : Nat := 0xfff0eee0fff0eee0
def sw128 : Nat := 0xfeeefeeef000f000
def sw129 : Nat := 0xeeeeeeee00000000
def sw130 : Nat := 0xfff0fff0eee0eee0
def sw131 : Nat := 0xeeeeeeeee000e000
def sw132 : Nat := 0xffffeeeeffffe000
def sw133 : Nat := 0xffffeee0ffffeee0
def sw134 : Nat := 0xeeeeeeeee0e0e0e0
def sw135 : Nat := 0xeeeeeeeeee00ee00
def sw136 : Nat := 0xfafac8c8fafac8c8
def sw137 : Nat := 0xffffffffff00ff00
def sw138 : Nat := 0xfafafafafa00fa00
def sw139 : Nat := 0xfff0aaa0fff0aaa0
def sw140 : Nat := 0xffffaaaaffffaaaa
def sw141 : Nat := 0xfff0fff0fff0aaa0
def sw142 : Nat := 0xfff0fff0fff0ccc0
def sw143 : Nat := 0xeeeceeeceeeceeec
def sw144 : Nat := 0xffffaaaaffff8888
def sw145 : Nat := 0xfaaafaaaf888f888
def sw146 : Nat := 0xaaaaaaaaa000a000
def sw147 : Nat := 0xeeeeeeeeeaaaeaaa
def sw148 : Nat := 0xffffccccffffc000
def sw149 : Nat := 0xfaaafaaafaaaf000
def sw150 : Nat := 0xfff0f8f0fff0f8f0
def sw151 : Nat := 0xffff8888f0f08080
def sw152 : Nat := 0xf0f08080f0f08080
def sw153 : Nat := 0xfffff8f8fffff8f8
def sw154 : Nat := 0xffffffff88888888
def sw155 : Nat := 0xfffffffff0f0f0f0
def sw156 : Nat := 0xfef0fef0fef0fef0
def sw157 : Nat := 0xffffeeeeffffeeee
def sw158 : Nat := 0xffffeeeef0f0e0e0
def sw159 : Nat := 0xffffffffeeeeeeee
def sw160 : Nat := 0xeeeeeee0eeeeeee0
def sw161 : Nat := 0xeeeeeeeeeee0eee0
def sw162 : Nat := 0xeeeeeeeeeeeee0e0
def sw163 : Nat := 0xffffeeeeffffe0e0
def sw164 : Nat := 0xececececec00ec00
def sw165 : Nat := 0xfaf0c8c0faf0c8c0
def sw166 : Nat := 0xffffaa00ffffaa00
def sw167 : Nat := 0xeac0eac0eac0eac0
def sw168 : Nat := 0xffffeac0ffffeac0
def sw169 : Nat := 0xffffffffeac0eac0
def sw170 : Nat := 0xfaf0eac0faf0eac0
def sw171 : Nat := 0xecececececa0eca0
def sw172 : Nat := 0xfffffac8fffffac8
def sw173 : Nat := 0xfffffffffac8fac8
def sw174 : Nat := 0xfafafac8fafafac8
def sw175 : Nat := 0xfafafafafac8fac8
def sw176 : Nat := 0xfffaffc8fffaffc8
def sw177 : Nat := 0xfffffffffafac8c8
def sw178 : Nat := 0xfafafafafafac8c8
def sw179 : Nat := 0xfafafafafafafa00
def sw180 : Nat := 0xfefefefefeccfecc
def sw181 : Nat := 0xfffffafafffffa00
def sw182 : Nat := 0xfcfca8a8fcfca8a8
def sw183 : Nat := 0xfffcffa8fffcffa8
def sw184 : Nat := 0xfffffffffcfca8a8
def sw185 : Nat := 0xfff0fcf0fff0fcf0
def sw186 : Nat := 0xffffffffcccccccc
def sw187 : Nat := 0xffffaaaaf000a000
def sw188 : Nat := 0xffffffffffffaaaa
def sw189 : Nat := 0xfffffffffff0aaa0
def sw190 : Nat := 0xffffaaaafff0aaa0
def sw191 : Nat := 0xf0f0a0a0f0f0a0a0
def sw192 : Nat := 0xfff0faf0fff0faf0
def sw193 : Nat := 0xffffffffaaaaaaaa
def sw194 : Nat := 0xeaeaeaeaea00ea00
def sw195 : Nat := 0xeaeaeac0eaeaeac0
def sw196 : Nat := 0xeaeaeaeaeac0eac0
def sw197 : Nat := 0xeaeaeaeaeaeac0c0
def sw198 : Nat := 0xfcfcfcfcfcfcfc00
def sw199 : Nat := 0xfcfcfcfcfc00fc00
def sw200 : Nat := 0xfffffcfcfffffc00
def sw201 : Nat := 0xfafaf8f8fafaf8f8
def sw202 : Nat := 0xffaaff88ffaaff88
def sw203 : Nat := 0xf0f0c0c0f0f0c0c0
def sw204 : Nat := 0xffffccccf000c000
def sw205 : Nat := 0xffffffffffffcccc
def sw206 : Nat := 0xfffffffffff0ccc0
def sw207 : Nat := 0xaaaaaaaaaaa0aaa0
def sw208 : Nat := 0xffffccccfff0ccc0
def sw209 : Nat := 0xaaaaaaaaa0a0a0a0
def sw210 : Nat := 0xffffccccf0f0c0c0
def sw211 : Nat := 0xaaaaaaaa88888888
def sw212 : Nat := 0xeeeeeeeeeccceccc
def sw213 : Nat := 0xffffaaaaffffa000
def sw214 : Nat := 0xccccccccc000c000
def sw215 : Nat := 0xeeeaeeeaeeeaeeea
def sw216 : Nat := 0xffffccc0ffffccc0
def sw217 : Nat := 0xaaaaaaaaaaaa0000
def sw218 : Nat := 0xccccccccc0c0c0c0
def sw219 : Nat := 0xeeeeeeeeecececec
def sw220 : Nat := 0xf0f0f0f0f000f000
def sw221 : Nat := 0xffffaaaaffffaa00
def sw222 : Nat := 0xeeeeeeeeeaeaeaea
def sw223 : Nat := 0xffffccccffffcc00
def sw224 : Nat := 0xfaf0faf0faf0faf0
def sw225 : Nat := 0xffffffffe0e0e0e0
def sw226 : Nat := 0xee00ee00ee00ee00
def sw227 : Nat := 0xfffffffffff0fff0
def sw228 : Nat := 0xfffffffffffff0f0
def sw229 : Nat := 0xecececececececec
def sw230 : Nat := 0xffffffffaa00aa00
def sw231 : Nat := 0xffffffffa0a0a0a0
def sw232 : Nat := 0xffffffffcc00cc00
def sw233 : Nat := 0xffffffccffffffcc
def sw234 : Nat := 0xffffffffffccffcc
def sw235 : Nat := 0xff00cc00ff00cc00
def sw236 : Nat := 0xffffffffffffff00
def sw237 : Nat := 0xcccccccccc00cc00
def sw238 : Nat := 0xfffffffff0f0a0a0
def sw239 : Nat := 0xff00aa00ff00aa00
def sw240 : Nat := 0xffffaaaaf0f0a0a0
def sw241 : Nat := 0xffffccccaaaa8888
def sw242 : Nat := 0xfcccfcccfcccfccc
def sw243 : Nat := 0xeaeaeaeaeaeaeaea
def sw244 : Nat := 0xffffc0c0ffffc0c0
def sw245 : Nat := 0xaaaaa0a0aaaaa0a0
def sw246 : Nat := 0xffa8ffa8ffa8ffa8
def sw247 : Nat := 0xfc00fc00fc00fc00
def sw248 : Nat := 0xffffa8a8ffffa8a8
def sw249 : Nat := 0xffffffffaaaa8888
def sw250 : Nat := 0xfffffffff0f0c0c0
def sw251 : Nat := 0xfffff0f0ff00f000
def sw252 : Nat := 0xffffaaaaffffa0a0
def sw253 : Nat := 0xff00ff00f000f000
def sw254 : Nat := 0xffffccccffffc0c0
def sw255 : Nat := 0xfafafafafaaafaaa
def sw256 : Nat := 0xfcfcfcfcfcccfccc
def sw257 : Nat := 0xfffff0f0fffff000
def sw258 : Nat := 0xf0a0f0a0f0a0f0a0
def sw259 : Nat := 0xfffffafafffffafa
def sw260 : Nat := 0xfffffffffafafafa
def sw261 : Nat := 0xfcf0fcf0fcf0fcf0
def sw262 : Nat := 0xffffffffc0c0c0c0
def sw263 : Nat := 0xfffcfffcfffcfffc
def sw264 : Nat := 0xfffffcfcfffffcfc
def sw265 : Nat := 0xfffffffffcfcfcfc
def sw266 : Nat := 0xfaaafaaafaaafaaa

def s7_T : Nat := 0xe8e8e8e8e8e8e8e8
def s7_R : List Nat := [0, 1, 2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s7_Y : ∀ i < 0, SliceN true s7_R s7_T (s7_zAt i) := by omega
def s7_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s7_cutAt (i : Nat) : CutV := mkCutF true s7_zAt (s7_cAt i)
def s7_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s7_permAt (_ : Nat) : List Nat := []
def s7_t : FTabs := ⟨0, s7_cutAt, [3,5,6], 0, s7_kwAt, 0, s7_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_W : FTabsP true s7_R s7_T s7_t :=
  ⟨cutsGoodF s7_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s7_T (s7_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s7_T (s7_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s7_st2 (_ : Nat) : List Nat := []
theorem s7_I2 : LevelNF true s7_T 2 0 s7_st2 := by intro j hj; omega
noncomputable def s7_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2]
  | _ => []
noncomputable def s7_h3 : Nat → List (List Nat)
  | 0 => [[],[],[]]
  | _ => []
noncomputable def s7_chk3 (j : Nat) : Bool := stOKF true s7_T s7_t 2 0 s7_st2 (s7_st3 j) (s7_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s7_C3 : ∀ j, 0 ≤ j → j < 1 → s7_chk3 j = true := span_ok (by decide +kernel : span s7_chk3 1 0 = true)
theorem s7_I3 : LevelNF true s7_T 3 1 s7_st3 := levelStepF s7_B s7_W s7_I2 s7_C3
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchF s7_B s7_I3 (by omega) (by decide +kernel)

def s17_T : Nat := 0xfee8fee8fee8fee8
def s17_R : List Nat := [0, 1, 2, 3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s17_B s7_B s7_L (by decide +kernel)
theorem s17_S1 : SliceN true s17_R s17_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s17_B s7_B s7_L (by decide +kernel)
theorem s17_S2 : SliceN true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s17_B s7_B s7_L (by decide +kernel)
theorem s17_S3 : SliceN true s17_R s17_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s17_B s7_B s7_L (by decide +kernel)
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
noncomputable def s17_st3 : Nat → List Nat
  | 0 => [sw0,sw3,sw4,sw5]
  | 1 => [sw6,sw0,sw1,sw2]
  | _ => []
noncomputable def s17_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[2],[1],[1]]
  | 1 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s17_chk3 (j : Nat) : Bool := stOKF true s17_T s17_t 2 0 s17_st2 (s17_st3 j) (s17_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C3 : ∀ j, 0 ≤ j → j < 2 → s17_chk3 j = true := span_ok (by decide +kernel : span s17_chk3 2 0 = true)
theorem s17_I3 : LevelNF true s17_T 3 2 s17_st3 := levelStepF s17_B s17_W s17_I2 s17_C3
noncomputable def s17_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw7,sw4]
  | 1 => [sw0,sw1,sw2,sw8,sw9]
  | 2 => [sw10,sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s17_h4 : Nat → List (List Nat)
  | 0 => [[10006],[],[],[0],[],[1],[],[],[],[0]]
  | 1 => [[],[],[],[],[],[],[],[],[],[3,10064]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 2 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C4 : ∀ j, 0 ≤ j → j < 3 → s17_chk4 j = true := span_ok (by decide +kernel : span s17_chk4 3 0 = true)
theorem s17_I4 : LevelNF true s17_T 4 3 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
noncomputable def s17_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw11,sw2,sw9]
  | _ => []
noncomputable def s17_h5 : Nat → List (List Nat)
  | 0 => [[0,1],[0,1],[10010,0],[10011,0],[0],[10004,1],[10005,1],[2,10064,10129],[3,10065,10128],[]]
  | _ => []
noncomputable def s17_chk5 (j : Nat) : Bool := stOKF true s17_T s17_t 4 3 s17_st4 (s17_st5 j) (s17_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C5 : ∀ j, 0 ≤ j → j < 1 → s17_chk5 j = true := span_ok (by decide +kernel : span s17_chk5 1 0 = true)
theorem s17_I5 : LevelNF true s17_T 5 1 s17_st5 := levelStepF s17_B s17_W s17_I4 s17_C5
noncomputable def s17_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s17_h6 : Nat → List (List Nat)
  | 0 => [[0,10000,1],[0,10002,2],[0,10003,3],[1,10007,2],[1,10008,3],[2,10009,3]]
  | _ => []
noncomputable def s17_chk6 (j : Nat) : Bool := stOKF true s17_T s17_t 5 1 s17_st5 (s17_st6 j) (s17_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C6 : ∀ j, 0 ≤ j → j < 1 → s17_chk6 j = true := span_ok (by decide +kernel : span s17_chk6 1 0 = true)
theorem s17_I6 : LevelNF true s17_T 6 1 s17_st6 := levelStepF s17_B s17_W s17_I5 s17_C6
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchF s17_B s17_I6 (by omega) (by decide +kernel)

def s12_T : Nat := 0xa880a880a880a880
def s12_R : List Nat := [0, 1, 2, 3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s12_B s7_B s7_L (by decide +kernel)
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
noncomputable def s12_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s12_h4 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[],[],[]]
  | _ => []
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C4 : ∀ j, 0 ≤ j → j < 1 → s12_chk4 j = true := span_ok (by decide +kernel : span s12_chk4 1 0 = true)
theorem s12_I4 : LevelNF true s12_T 4 1 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchF s12_B s12_I4 (by omega) (by decide +kernel)

def s10_T : Nat := 0xeae8eae8eae8eae8
def s10_R : List Nat := [0, 1, 2, 3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s10_B s7_B s7_L (by decide +kernel)
def s10_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 1, SliceN true s10_R s10_T (s10_zAt i) := by
  intro i hi; interval_cases i
  · exact s10_S0
def s10_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s10_permAt (_ : Nat) : List Nat := []
def s10_t : FTabs := ⟨1, s10_cutAt, [3,5,6,9,14], 0, s10_kwAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st3 (_ : Nat) : List Nat := []
theorem s10_I3 : LevelNF true s10_T 3 0 s10_st3 := by intro j hj; omega
noncomputable def s10_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s10_h4 : Nat → List (List Nat)
  | 0 => [[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s10_chk4 (j : Nat) : Bool := stOKF true s10_T s10_t 3 0 s10_st3 (s10_st4 j) (s10_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s10_C4 : ∀ j, 0 ≤ j → j < 1 → s10_chk4 j = true := span_ok (by decide +kernel : span s10_chk4 1 0 = true)
theorem s10_I4 : LevelNF true s10_T 4 1 s10_st4 := levelStepF s10_B s10_W s10_I3 s10_C4
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchF s10_B s10_I4 (by omega) (by decide +kernel)

def s19_T : Nat := 0xeaa8eaa8eaa8eaa8
def s19_R : List Nat := [0, 1, 2, 3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 0, SliceN true s19_R s19_T (s19_zAt i) := by omega
def s19_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
def s19_t : FTabs := ⟨0, s19_cutAt, [3,5,7,9,11,13,14], 0, s19_kwAt, 6, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s19_st2 (_ : Nat) : List Nat := []
theorem s19_I2 : LevelNF true s19_T 2 0 s19_st2 := by intro j hj; omega
noncomputable def s19_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw12]
  | 1 => [sw13,sw0,sw2,sw9]
  | 2 => [sw0,sw14,sw2,sw9]
  | 3 => [sw10,sw0,sw1,sw2]
  | 4 => [sw0,sw15,sw3,sw9]
  | 5 => [sw0,sw1,sw2,sw16]
  | 6 => [sw0,sw17,sw2,sw9]
  | _ => []
noncomputable def s19_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[]]
  | 2 => [[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[]]
  | 5 => [[],[],[],[],[],[]]
  | 6 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s19_chk3 (j : Nat) : Bool := stOKF true s19_T s19_t 2 0 s19_st2 (s19_st3 j) (s19_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C3 : ∀ j, 0 ≤ j → j < 7 → s19_chk3 j = true := span_ok (by decide +kernel : span s19_chk3 7 0 = true)
theorem s19_I3 : LevelNF true s19_T 3 7 s19_st3 := levelStepF s19_B s19_W s19_I2 s19_C3
noncomputable def s19_st4 : Nat → List Nat
  | 0 => [sw18,sw0,sw1,sw2,sw9]
  | 1 => [sw0,sw1,sw11,sw2,sw9]
  | 2 => [sw19,sw0,sw1,sw2,sw9]
  | 3 => [sw20,sw0,sw1,sw2,sw9]
  | 4 => [sw0,sw15,sw1,sw2,sw9]
  | 5 => [sw0,sw1,sw2,sw3,sw9]
  | 6 => [sw21,sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s19_h4 : Nat → List (List Nat)
  | 0 => [[],[],[10001,10068],[10000,10069],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[10130,10193],[10131,10192],[]]
  | 2 => [[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[],[],[],[],[],[10256],[],[]]
  | 5 => [[],[],[],[],[10256],[],[],[],[],[]]
  | 6 => [[],[],[10321,10388],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s19_chk4 (j : Nat) : Bool := stOKF true s19_T s19_t 3 7 s19_st3 (s19_st4 j) (s19_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C4 : ∀ j, 0 ≤ j → j < 7 → s19_chk4 j = true := span_ok (by decide +kernel : span s19_chk4 7 0 = true)
theorem s19_I4 : LevelNF true s19_T 4 7 s19_st4 := levelStepF s19_B s19_W s19_I3 s19_C4
noncomputable def s19_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s19_h5 : Nat → List (List Nat)
  | 0 => [[10000,10064,10132,10192],[10002,10066,10129,10194],[10003,10067,10128,10195],[10256,10320,10385,10388],[10257,10321,10384,10389],[10260,10324,10386,10387]]
  | _ => []
noncomputable def s19_chk5 (j : Nat) : Bool := stOKF true s19_T s19_t 4 7 s19_st4 (s19_st5 j) (s19_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C5 : ∀ j, 0 ≤ j → j < 1 → s19_chk5 j = true := span_ok (by decide +kernel : span s19_chk5 1 0 = true)
theorem s19_I5 : LevelNF true s19_T 5 1 s19_st5 := levelStepF s19_B s19_W s19_I4 s19_C5
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchF s19_B s19_I5 (by omega) (by decide +kernel)

def s13_T : Nat := 0xe880e880e880e880
def s13_R : List Nat := [0, 1, 2, 3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s13_B s7_B s7_L (by decide +kernel)
theorem s13_S1 : SliceN true s13_R s13_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s13_B s7_B s7_L (by decide +kernel)
theorem s13_S2 : SliceN true s13_R s13_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s13_B s7_B s7_L (by decide +kernel)
theorem s13_S3 : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s13_B s7_B s7_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xff00ff00ff00ff00,4,[0,1,2])
  | 3 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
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
def s13_t : FTabs := ⟨4, s13_cutAt, [7,11,13,14], 0, s13_kwAt, 11, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s13_st2 (_ : Nat) : List Nat := []
theorem s13_I2 : LevelNF true s13_T 2 0 s13_st2 := by intro j hj; omega
noncomputable def s13_st3 : Nat → List Nat
  | 0 => [sw22,sw1,sw2,sw9]
  | 1 => [sw18,sw23,sw15,sw9]
  | _ => []
noncomputable def s13_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | 1 => [[0],[1],[],[0],[],[]]
  | _ => []
noncomputable def s13_chk3 (j : Nat) : Bool := stOKF true s13_T s13_t 2 0 s13_st2 (s13_st3 j) (s13_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C3 : ∀ j, 0 ≤ j → j < 2 → s13_chk3 j = true := span_ok (by decide +kernel : span s13_chk3 2 0 = true)
theorem s13_I3 : LevelNF true s13_T 3 2 s13_st3 := levelStepF s13_B s13_W s13_I2 s13_C3
noncomputable def s13_st4 : Nat → List Nat
  | 0 => [sw24,sw0,sw1,sw2,sw9]
  | 1 => [sw25,sw0,sw1,sw2,sw9]
  | 2 => [sw18,sw23,sw1,sw2,sw9]
  | _ => []
noncomputable def s13_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[2,10006],[],[],[],[],[],[]]
  | 1 => [[],[],[],[],[],[],[],[],[],[]]
  | 2 => [[0],[],[3],[],[0],[],[],[10064],[],[]]
  | _ => []
noncomputable def s13_chk4 (j : Nat) : Bool := stOKF true s13_T s13_t 3 2 s13_st3 (s13_st4 j) (s13_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C4 : ∀ j, 0 ≤ j → j < 3 → s13_chk4 j = true := span_ok (by decide +kernel : span s13_chk4 3 0 = true)
theorem s13_I4 : LevelNF true s13_T 4 3 s13_st4 := levelStepF s13_B s13_W s13_I3 s13_C4
noncomputable def s13_st5 : Nat → List Nat
  | 0 => [sw18,sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s13_h5 : Nat → List (List Nat)
  | 0 => [[0],[1],[10000,3,10073],[10001,2,10074],[0,1],[10128,1],[10129,1],[10132,0],[10133,0],[]]
  | _ => []
noncomputable def s13_chk5 (j : Nat) : Bool := stOKF true s13_T s13_t 4 3 s13_st4 (s13_st5 j) (s13_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C5 : ∀ j, 0 ≤ j → j < 1 → s13_chk5 j = true := span_ok (by decide +kernel : span s13_chk5 1 0 = true)
theorem s13_I5 : LevelNF true s13_T 5 1 s13_st5 := levelStepF s13_B s13_W s13_I4 s13_C5
noncomputable def s13_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s13_h6 : Nat → List (List Nat)
  | 0 => [[10000,0,1],[10002,1,3],[10003,1,2],[10007,0,3],[10008,0,2],[10009,2,3]]
  | _ => []
noncomputable def s13_chk6 (j : Nat) : Bool := stOKF true s13_T s13_t 5 1 s13_st5 (s13_st6 j) (s13_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C6 : ∀ j, 0 ≤ j → j < 1 → s13_chk6 j = true := span_ok (by decide +kernel : span s13_chk6 1 0 = true)
theorem s13_I6 : LevelNF true s13_T 6 1 s13_st6 := levelStepF s13_B s13_W s13_I5 s13_C6
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchF s13_B s13_I6 (by omega) (by decide +kernel)

def s18_T : Nat := 0xeaa8e880eaa8e880
def s18_R : List Nat := [0, 1, 2, 3, 4]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_S0 : SliceN true s18_R s18_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s18_B s17_B s17_L (by decide +kernel)
theorem s18_S1 : SliceN true s18_R s18_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_S2 : SliceN true s18_R s18_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s18_B s7_B s7_L (by decide +kernel)
theorem s18_S3 : SliceN true s18_R s18_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S4 : SliceN true s18_R s18_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S5 : SliceN true s18_R s18_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_S6 : SliceN true s18_R s18_T (0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s18_B s19_B s19_L (by decide +kernel)
theorem s18_S7 : SliceN true s18_R s18_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s18_B s13_B s13_L (by decide +kernel)
theorem s18_S8 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s18_B s12_B s12_L (by decide +kernel)
theorem s18_S9 : SliceN true s18_R s18_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s18_B s7_B s7_L (by decide +kernel)
theorem s18_S10 : SliceN true s18_R s18_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s18_B s10_B s10_L (by decide +kernel)
theorem s18_S11 : SliceN true s18_R s18_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s18_B s7_B s7_L (by decide +kernel)
def s18_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0x3333333333333333,5,[0,2,3,4])
  | 2 => (0x2222222222222222,4,[2,3,4])
  | 3 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 4 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 5 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 6 => (0xffff0000ffff0000,6,[0,1,2,3])
  | 7 => (0xffff0000ffff,7,[0,1,2,3])
  | 8 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 9 => (0xcccc0000cccc,4,[0,2,3])
  | 10 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 11 => (0xff000000ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 12, SliceN true s18_R s18_T (s18_zAt i) := by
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
def s18_cAt : Nat → Nat × List (Nat × Nat × Nat)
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
  | 10 => (7,[(0,1,2)])
  | 11 => (10,[])
  | 12 => (0,[(1,0,1)])
  | 13 => (11,[])
  | _ => (0,[])
def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s18_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
def s18_t : FTabs := ⟨14, s18_cutAt, [7,11,13,14,19,21,25,30], 0, s18_kwAt, 6, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s18_st5 (_ : Nat) : List Nat := []
theorem s18_I5 : LevelNF true s18_T 5 0 s18_st5 := by intro j hj; omega
noncomputable def s18_st6 : Nat → List Nat
  | 0 => [sw0,sw15,sw3,sw9,sw26]
  | _ => []
noncomputable def s18_h6 : Nat → List (List Nat)
  | 0 => [[1],[2],[2],[2],[1,3],[1],[1],[3],[3],[9]]
  | _ => []
noncomputable def s18_chk6 (j : Nat) : Bool := stOKF true s18_T s18_t 5 0 s18_st5 (s18_st6 j) (s18_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C6 : ∀ j, 0 ≤ j → j < 1 → s18_chk6 j = true := span_ok (by decide +kernel : span s18_chk6 1 0 = true)
theorem s18_I6 : LevelNF true s18_T 6 1 s18_st6 := levelStepF s18_B s18_W s18_I5 s18_C6
noncomputable def s18_st7 : Nat → List Nat
  | 0 => [sw0,sw15,sw1,sw2,sw9,sw26]
  | 1 => [sw0,sw1,sw2,sw3,sw9,sw26]
  | 2 => [sw21,sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s18_h7 : Nat → List (List Nat)
  | 0 => [[1,0,2],[1,2],[2],[2],[2],[1],[1,3],[1,4,5],[1,6,7],[1,8,10000],[1],[1],[8],[8],[9,10]]
  | 1 => [[1,2],[8,2,11],[3,12],[12],[9,12],[1,8,10000],[3],[1,3],[1,3],[1],[8,11],[8,9],[3,5,4],[3,7,6],[9]]
  | 2 => [[1,0,2],[1],[1,11,8],[1,3],[1,6,7],[1],[2],[2],[2],[1],[1,4],[1],[4],[9,13],[4]]
  | _ => []
noncomputable def s18_chk7 (j : Nat) : Bool := stOKF true s18_T s18_t 6 1 s18_st6 (s18_st7 j) (s18_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C7 : ∀ j, 0 ≤ j → j < 3 → s18_chk7 j = true := span_ok (by decide +kernel : span s18_chk7 3 0 = true)
theorem s18_I7 : LevelNF true s18_T 7 3 s18_st7 := levelStepF s18_B s18_W s18_I6 s18_C7
noncomputable def s18_st8 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s18_h8 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[10000,10064,10129,10132],[10001,10065,10128,10133],[7],[10004,10068,10130,10131],[7],[7]]
  | _ => []
noncomputable def s18_chk8 (j : Nat) : Bool := stOKF true s18_T s18_t 7 3 s18_st7 (s18_st8 j) (s18_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C8 : ∀ j, 0 ≤ j → j < 1 → s18_chk8 j = true := span_ok (by decide +kernel : span s18_chk8 1 0 = true)
theorem s18_I8 : LevelNF true s18_T 8 1 s18_st8 := levelStepF s18_B s18_W s18_I7 s18_C8
theorem s18_L : LowN true s18_R s18_T 9 := lowSearchF s18_B s18_I8 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe8a8e880e8a8e880
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s1_B s13_B s13_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 1, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
def s1_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt (_ : Nat) : List Nat := []
def s1_t : FTabs := ⟨1, s1_cutAt, [7,11,13,14,19,21,30], 0, s1_kwAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st6 (_ : Nat) : List Nat := []
theorem s1_I6 : LevelNF true s1_T 6 0 s1_st6 := by intro j hj; omega
noncomputable def s1_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s1_h7 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s1_chk7 (j : Nat) : Bool := stOKF true s1_T s1_t 6 0 s1_st6 (s1_st7 j) (s1_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C7 : ∀ j, 0 ≤ j → j < 1 → s1_chk7 j = true := span_ok (by decide +kernel : span s1_chk7 1 0 = true)
theorem s1_I7 : LevelNF true s1_T 7 1 s1_st7 := levelStepF s1_B s1_W s1_I6 s1_C7
theorem s1_L : LowN true s1_R s1_T 8 := lowSearchF s1_B s1_I7 (by omega) (by decide +kernel)

def s15_T : Nat := 0xfefefee8fefefee8
def s15_R : List Nat := [0, 1, 2, 3, 4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_S0 : SliceN true s15_R s15_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s15_B s17_B s17_L (by decide +kernel)
def s15_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,7,[0,1,2,4])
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
def s15_t : FTabs := ⟨1, s15_cutAt, [3,5,6,9,10,12,17,18,20], 0, s15_kwAt, 0, s15_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_W : FTabsP true s15_R s15_T s15_t :=
  ⟨cutsGoodF s15_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s15_T (s15_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s15_T (s15_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s15_st6 (_ : Nat) : List Nat := []
theorem s15_I6 : LevelNF true s15_T 6 0 s15_st6 := by intro j hj; omega
noncomputable def s15_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s15_h7 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]
  | _ => []
noncomputable def s15_chk7 (j : Nat) : Bool := stOKF true s15_T s15_t 6 0 s15_st6 (s15_st7 j) (s15_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s15_C7 : ∀ j, 0 ≤ j → j < 1 → s15_chk7 j = true := span_ok (by decide +kernel : span s15_chk7 1 0 = true)
theorem s15_I7 : LevelNF true s15_T 7 1 s15_st7 := levelStepF s15_B s15_W s15_I6 s15_C7
theorem s15_L : LowN true s15_R s15_T 8 := lowSearchF s15_B s15_I7 (by omega) (by decide +kernel)

def s20_T : Nat := 0xfeeefee8feeefee8
def s20_R : List Nat := [0, 1, 2, 3, 4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s20_B s17_B s17_L (by decide +kernel)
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
def s20_t : FTabs := ⟨1, s20_cutAt, [3,5,6,9,10,12,17,18,28], 0, s20_kwAt, 0, s20_permAt⟩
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
  | 0 => [sw0,sw1,sw2,sw9,sw26]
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

def s2_T : Nat := 0xeee8eee8eee8eee8
def s2_R : List Nat := [0, 1, 2, 3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s2_B s7_B s7_L (by decide +kernel)
def s2_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 1, SliceN true s2_R s2_T (s2_zAt i) := by
  intro i hi; interval_cases i
  · exact s2_S0
def s2_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | _ => (0,[])
def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s2_permAt (_ : Nat) : List Nat := []
def s2_t : FTabs := ⟨1, s2_cutAt, [3,5,6,9,10], 0, s2_kwAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st3 (_ : Nat) : List Nat := []
theorem s2_I3 : LevelNF true s2_T 3 0 s2_st3 := by intro j hj; omega
noncomputable def s2_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s2_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[0]]
  | _ => []
noncomputable def s2_chk4 (j : Nat) : Bool := stOKF true s2_T s2_t 3 0 s2_st3 (s2_st4 j) (s2_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s2_C4 : ∀ j, 0 ≤ j → j < 1 → s2_chk4 j = true := span_ok (by decide +kernel : span s2_chk4 1 0 = true)
theorem s2_I4 : LevelNF true s2_T 4 1 s2_st4 := levelStepF s2_B s2_W s2_I3 s2_C4
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchF s2_B s2_I4 (by omega) (by decide +kernel)

def s23_T : Nat := 0xeac8eac8eac8eac8
def s23_R : List Nat := [0, 1, 2, 3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 0, SliceN true s23_R s23_T (s23_zAt i) := by omega
def s23_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s23_permAt (_ : Nat) : List Nat := []
def s23_t : FTabs := ⟨0, s23_cutAt, [3,6,9], 0, s23_kwAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st2 (_ : Nat) : List Nat := []
theorem s23_I2 : LevelNF true s23_T 2 0 s23_st2 := by intro j hj; omega
noncomputable def s23_st3 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s23_h3 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[]]
  | _ => []
noncomputable def s23_chk3 (j : Nat) : Bool := stOKF true s23_T s23_t 2 0 s23_st2 (s23_st3 j) (s23_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C3 : ∀ j, 0 ≤ j → j < 1 → s23_chk3 j = true := span_ok (by decide +kernel : span s23_chk3 1 0 = true)
theorem s23_I3 : LevelNF true s23_T 3 1 s23_st3 := levelStepF s23_B s23_W s23_I2 s23_C3
theorem s23_L : LowN true s23_R s23_T 4 := lowSearchF s23_B s23_I3 (by omega) (by decide +kernel)

def s22_T : Nat := 0xeac8e880eac8e880
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s22_B s2_B s2_L (by decide +kernel)
theorem s22_S1 : SliceN true s22_R s22_T (0xaaaaaaaaaaaaaaaa,5,[1, 3, 2, 4]) := mkSlice (w:=1) s22_B s2_B s2_L (by decide +kernel)
theorem s22_S2 : SliceN true s22_R s22_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S3 : SliceN true s22_R s22_T (0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S4 : SliceN true s22_R s22_T (0xff00ff00ff00ff,5,[1, 0, 2, 4]) := mkSlice (w:=0) s22_B s12_B s12_L (by decide +kernel)
theorem s22_S5 : SliceN true s22_R s22_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S6 : SliceN true s22_R s22_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S7 : SliceN true s22_R s22_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S8 : SliceN true s22_R s22_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s22_B s13_B s13_L (by decide +kernel)
theorem s22_S9 : SliceN true s22_R s22_T (0xffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s22_B s23_B s23_L (by decide +kernel)
theorem s22_S10 : SliceN true s22_R s22_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S11 : SliceN true s22_R s22_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s22_B s7_B s7_L (by decide +kernel)
theorem s22_S12 : SliceN true s22_R s22_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s22_B s7_B s7_L (by decide +kernel)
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
noncomputable def s22_st4 : Nat → List Nat
  | 0 => [sw27,sw14,sw2,sw9,sw26]
  | 1 => [sw28,sw0,sw1,sw2,sw9]
  | 2 => [sw29,sw1,sw2,sw9,sw30]
  | 3 => [sw0,sw1,sw2,sw31,sw9]
  | 4 => [sw0,sw1,sw2,sw32,sw30]
  | 5 => [sw33,sw0,sw1,sw2,sw30]
  | 6 => [sw29,sw14,sw2,sw9,sw26]
  | 7 => [sw34,sw29,sw1,sw2,sw9]
  | 8 => [sw29,sw1,sw2,sw9,sw35]
  | 9 => [sw36,sw29,sw1,sw2,sw9]
  | _ => []
noncomputable def s22_h4 : Nat → List (List Nat)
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
noncomputable def s22_chk4 (j : Nat) : Bool := stOKF true s22_T s22_t 3 0 s22_st3 (s22_st4 j) (s22_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C4 : ∀ j, 0 ≤ j → j < 10 → s22_chk4 j = true := span_ok (by decide +kernel : span s22_chk4 10 0 = true)
theorem s22_I4 : LevelNF true s22_T 4 10 s22_st4 := levelStepF s22_B s22_W s22_I3 s22_C4
noncomputable def s22_st5 : Nat → List Nat
  | 0 => [sw18,sw37,sw1,sw2,sw9,sw26]
  | 1 => [sw38,sw0,sw1,sw2,sw9,sw26]
  | 2 => [sw39,sw0,sw1,sw2,sw9,sw26]
  | 3 => [sw18,sw40,sw1,sw2,sw9,sw26]
  | 4 => [sw27,sw1,sw2,sw41,sw9,sw26]
  | 5 => [sw21,sw42,sw0,sw2,sw9,sw26]
  | 6 => [sw19,sw0,sw1,sw2,sw43]
  | 7 => [sw23,sw0,sw1,sw2,sw9,sw43]
  | 8 => [sw0,sw1,sw2,sw41,sw9,sw43]
  | 9 => [sw21,sw0,sw1,sw2,sw9,sw30]
  | 10 => [sw44,sw0,sw1,sw2,sw9,sw30]
  | 11 => [sw45,sw0,sw1,sw2,sw9,sw43]
  | 12 => [sw46,sw0,sw1,sw2,sw9,sw30]
  | 13 => [sw0,sw1,sw47,sw2,sw9,sw43]
  | 14 => [sw48,sw0,sw1,sw2,sw9,sw30]
  | 15 => [sw0,sw1,sw49,sw2,sw9,sw26]
  | 16 => [sw50,sw0,sw1,sw2,sw9,sw26]
  | 17 => [sw23,sw29,sw1,sw2,sw9,sw26]
  | 18 => [sw34,sw0,sw51,sw1,sw2,sw9]
  | 19 => [sw0,sw52,sw1,sw2,sw9,sw26]
  | 20 => [sw29,sw1,sw2,sw41,sw9,sw26]
  | 21 => [sw21,sw0,sw14,sw2,sw9,sw26]
  | 22 => [sw44,sw0,sw14,sw2,sw9,sw26]
  | 23 => [sw53,sw29,sw1,sw2,sw9,sw26]
  | 24 => [sw29,sw1,sw2,sw54,sw9,sw26]
  | 25 => [sw55,sw0,sw14,sw2,sw9,sw26]
  | 26 => [sw56,sw0,sw14,sw2,sw9,sw26]
  | 27 => [sw0,sw1,sw2,sw57,sw9,sw26]
  | 28 => [sw34,sw0,sw1,sw2,sw9,sw4]
  | 29 => [sw34,sw21,sw0,sw1,sw2,sw9]
  | 30 => [sw0,sw58,sw1,sw2,sw9,sw26]
  | 31 => [sw34,sw44,sw0,sw1,sw2,sw9]
  | 32 => [sw59,sw0,sw1,sw2,sw9,sw26]
  | 33 => [sw60,sw0,sw1,sw2,sw9,sw26]
  | 34 => [sw61,sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s22_h5 : Nat → List (List Nat)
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
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 10 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_0 : ∀ j, 0 ≤ j → j < 32 → s22_chk5 j = true := span_ok (by decide +kernel : span s22_chk5 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C5_1 : ∀ j, 32 ≤ j → j < 35 → s22_chk5 j = true := span_ok (by decide +kernel : span s22_chk5 3 32 = true)
private theorem s22_C5 : ∀ j, 0 ≤ j → j < 35 → s22_chk5 j = true := (range_split s22_C5_0 s22_C5_1)
theorem s22_I5 : LevelNF true s22_T 5 35 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
noncomputable def s22_st6 : Nat → List Nat
  | 0 => [sw18,sw0,sw1,sw2,sw62,sw9,sw26]
  | 1 => [sw63,sw18,sw0,sw1,sw2,sw9,sw26]
  | 2 => [sw19,sw18,sw0,sw1,sw2,sw9,sw26]
  | 3 => [sw18,sw0,sw1,sw2,sw9,sw5,sw26]
  | 4 => [sw0,sw1,sw64,sw9,sw26]
  | 5 => [sw10,sw0,sw1,sw2,sw26]
  | 6 => [sw65,sw0,sw1,sw2,sw9]
  | 7 => [sw27,sw0,sw1,sw2,sw9,sw26]
  | 8 => [sw0,sw1,sw2,sw9,sw30]
  | 9 => [sw19,sw0,sw51,sw1,sw2,sw26]
  | 10 => [sw23,sw0,sw51,sw1,sw2,sw9,sw26]
  | 11 => [sw23,sw0,sw1,sw2,sw9,sw4,sw26]
  | 12 => [sw21,sw23,sw0,sw1,sw2,sw9,sw26]
  | 13 => [sw44,sw23,sw0,sw1,sw2,sw9,sw26]
  | 14 => [sw29,sw0,sw1,sw2,sw9,sw26]
  | 15 => [sw29,sw1,sw2,sw9,sw26]
  | 16 => [sw66,sw0,sw2,sw9,sw26]
  | 17 => [sw0,sw1,sw2,sw41,sw9,sw4,sw26]
  | 18 => [sw21,sw0,sw1,sw2,sw41,sw9,sw26]
  | 19 => [sw44,sw0,sw1,sw2,sw41,sw9,sw26]
  | 20 => [sw0,sw1,sw67,sw9,sw26]
  | 21 => [sw68,sw0,sw1,sw2,sw26]
  | 22 => [sw34,sw0,sw1,sw2,sw9]
  | 23 => [sw21,sw69,sw0,sw1,sw2,sw9,sw26]
  | 24 => [sw21,sw70,sw0,sw1,sw2,sw9,sw26]
  | 25 => [sw71,sw0,sw1,sw2,sw9,sw26]
  | 26 => [sw44,sw70,sw0,sw1,sw2,sw9,sw26]
  | 27 => [sw72,sw0,sw1,sw2,sw9,sw26]
  | 28 => [sw37,sw0,sw1,sw2,sw9,sw26]
  | 29 => [sw19,sw73,sw0,sw1,sw2,sw9,sw26]
  | 30 => [sw0,sw1,sw2,sw9,sw74]
  | 31 => [sw0,sw1,sw2,sw9,sw75]
  | 32 => [sw40,sw0,sw1,sw2,sw9,sw26]
  | 33 => [sw76,sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s22_h6 : Nat → List (List Nat)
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
noncomputable def s22_chk6 (j : Nat) : Bool := stOKF true s22_T s22_t 5 35 s22_st5 (s22_st6 j) (s22_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_0 : ∀ j, 0 ≤ j → j < 32 → s22_chk6 j = true := span_ok (by decide +kernel : span s22_chk6 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C6_1 : ∀ j, 32 ≤ j → j < 34 → s22_chk6 j = true := span_ok (by decide +kernel : span s22_chk6 2 32 = true)
private theorem s22_C6 : ∀ j, 0 ≤ j → j < 34 → s22_chk6 j = true := (range_split s22_C6_0 s22_C6_1)
theorem s22_I6 : LevelNF true s22_T 6 34 s22_st6 := levelStepF s22_B s22_W s22_I5 s22_C6
noncomputable def s22_st7 : Nat → List Nat
  | 0 => [sw18,sw0,sw1,sw2,sw9,sw26]
  | 1 => [sw0,sw1,sw11,sw2,sw9,sw26]
  | 2 => [sw77,sw0,sw1,sw2,sw9,sw26]
  | 3 => [sw23,sw0,sw1,sw2,sw9,sw26]
  | 4 => [sw0,sw1,sw2,sw41,sw9,sw26]
  | 5 => [sw21,sw0,sw1,sw2,sw9,sw26]
  | 6 => [sw44,sw0,sw1,sw2,sw9,sw26]
  | 7 => [sw78,sw0,sw1,sw2,sw9,sw26]
  | 8 => [sw0,sw1,sw2,sw3,sw9,sw26]
  | 9 => [sw19,sw0,sw1,sw2,sw9,sw26]
  | 10 => [sw79,sw0,sw1,sw2,sw9,sw26]
  | 11 => [sw0,sw1,sw80,sw2,sw9,sw26]
  | 12 => [sw0,sw1,sw2,sw9,sw5,sw26]
  | 13 => [sw81,sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s22_h7 : Nat → List (List Nat)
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
noncomputable def s22_chk7 (j : Nat) : Bool := stOKF true s22_T s22_t 6 34 s22_st6 (s22_st7 j) (s22_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C7 : ∀ j, 0 ≤ j → j < 14 → s22_chk7 j = true := span_ok (by decide +kernel : span s22_chk7 14 0 = true)
theorem s22_I7 : LevelNF true s22_T 7 14 s22_st7 := levelStepF s22_B s22_W s22_I6 s22_C7
noncomputable def s22_st8 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s22_h8 : Nat → List (List Nat)
  | 0 => [[10000,10064,10128,10129],[10192,10256,10321,10385],[10448,10513,10576,10641],[8,15],[10449,10512,10577,10640],[10193,10257,10320,10384],[8,15],[10704,10768,10832,10833],[8,15],[8,15]]
  | _ => []
noncomputable def s22_chk8 (j : Nat) : Bool := stOKF true s22_T s22_t 7 14 s22_st7 (s22_st8 j) (s22_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s22_C8 : ∀ j, 0 ≤ j → j < 1 → s22_chk8 j = true := span_ok (by decide +kernel : span s22_chk8 1 0 = true)
theorem s22_I8 : LevelNF true s22_T 8 1 s22_st8 := levelStepF s22_B s22_W s22_I7 s22_C8
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchF s22_B s22_I8 (by omega) (by decide +kernel)

def s24_T : Nat := 0xeee8e880eee8e880
def s24_R : List Nat := [0, 1, 2, 3, 4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s24_B s17_B s17_L (by decide +kernel)
theorem s24_S1 : SliceN true s24_R s24_T (0xcccccccccccccccc,7,[0, 2, 3, 4]) := mkSlice (w:=2) s24_B s17_B s17_L (by decide +kernel)
theorem s24_S2 : SliceN true s24_R s24_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s24_B s12_B s12_L (by decide +kernel)
theorem s24_S3 : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4]) := mkSlice (w:=0) s24_B s13_B s13_L (by decide +kernel)
theorem s24_S4 : SliceN true s24_R s24_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s24_B s12_B s12_L (by decide +kernel)
theorem s24_S5 : SliceN true s24_R s24_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S6 : SliceN true s24_R s24_T (0xaa00aa00aa00aa,4,[1, 2, 4]) := mkSlice (w:=1) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S7 : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s24_B s2_B s2_L (by decide +kernel)
theorem s24_S8 : SliceN true s24_R s24_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s24_B s2_B s2_L (by decide +kernel)
theorem s24_S9 : SliceN true s24_R s24_T (0xf000f000f000f0,4,[0, 1, 4]) := mkSlice (w:=4) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S10 : SliceN true s24_R s24_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S11 : SliceN true s24_R s24_T (0xf0f00000f0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S12 : SliceN true s24_R s24_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S13 : SliceN true s24_R s24_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s24_B s13_B s13_L (by decide +kernel)
theorem s24_S14 : SliceN true s24_R s24_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s24_B s13_B s13_L (by decide +kernel)
theorem s24_S15 : SliceN true s24_R s24_T (0xc0c0c0c0c0c0c0c,4,[0, 3, 4]) := mkSlice (w:=2) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S16 : SliceN true s24_R s24_T (0x4444444444444444,4,[2, 3, 4]) := mkSlice (w:=2) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S17 : SliceN true s24_R s24_T (0xf000f000f000f00,4,[0, 1, 4]) := mkSlice (w:=8) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S18 : SliceN true s24_R s24_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s24_B s7_B s7_L (by decide +kernel)
theorem s24_S19 : SliceN true s24_R s24_T (0xff000000ff0000,4,[0, 1, 2]) := mkSlice (w:=16) s24_B s7_B s7_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0xcccccccccccccccc,7,[0,2,3,4])
  | 2 => (0x5555555555555555,5,[1,2,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f,7,[0,1,3,4])
  | 4 => (0x3333333333333333,5,[0,2,3,4])
  | 5 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 6 => (0xaa00aa00aa00aa,4,[1,2,4])
  | 7 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 8 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 9 => (0xf000f000f000f0,4,[0,1,4])
  | 10 => (0xf0f00000f0f0,4,[0,1,3])
  | 11 => (0xf0f00000f0f0000,4,[0,1,3])
  | 12 => (0xaaaa0000aaaa,4,[1,2,3])
  | 13 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | 14 => (0xffff0000ffff,7,[0,1,2,3])
  | 15 => (0xc0c0c0c0c0c0c0c,4,[0,3,4])
  | 16 => (0x4444444444444444,4,[2,3,4])
  | 17 => (0xf000f000f000f00,4,[0,1,4])
  | 18 => (0x2222222222222222,4,[2,3,4])
  | 19 => (0xff000000ff0000,4,[0,1,2])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 20, SliceN true s24_R s24_T (s24_zAt i) := by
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
def s24_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (0,[(1,0,1),(1,0,2)])
  | 7 => (0,[(1,0,2),(1,0,3),(1,2,3)])
  | 8 => (6,[])
  | 9 => (7,[])
  | 10 => (8,[])
  | 11 => (9,[])
  | 12 => (10,[])
  | 13 => (0,[(1,0,1)])
  | 14 => (11,[])
  | 15 => (0,[(1,0,3),(1,1,3)])
  | 16 => (3,[(0,0,1)])
  | 17 => (0,[(1,1,2),(2,4,0)])
  | 18 => (0,[(1,0,1),(1,4,2)])
  | 19 => (12,[])
  | 20 => (0,[(1,0,1),(1,4,2),(2,5,3)])
  | 21 => (0,[(1,0,1),(2,4,3)])
  | 22 => (13,[])
  | 23 => (13,[(0,0,1)])
  | 24 => (14,[])
  | 25 => (14,[(0,0,1)])
  | 26 => (15,[])
  | 27 => (3,[(0,0,1),(0,4,2)])
  | 28 => (3,[(0,0,1),(3,4,2)])
  | 29 => (13,[(0,0,1),(3,4,2)])
  | 30 => (0,[(1,1,2)])
  | 31 => (3,[(0,0,1),(0,0,2),(0,1,2)])
  | 32 => (16,[])
  | 33 => (3,[(0,0,1),(0,0,2)])
  | 34 => (1,[(1,1,2)])
  | 35 => (17,[])
  | 36 => (0,[(1,1,3),(1,2,3)])
  | 37 => (0,[(1,1,2),(1,1,3),(1,2,3)])
  | 38 => (0,[(1,1,2),(1,4,3),(3,0,5)])
  | 39 => (0,[(1,1,2),(1,4,3)])
  | 40 => (0,[(1,1,2),(2,4,3)])
  | 41 => (18,[])
  | 42 => (19,[])
  | 43 => (13,[(0,1,3),(3,4,0)])
  | 44 => (3,[(0,0,2),(0,1,2)])
  | 45 => (3,[(0,0,2)])
  | 46 => (1,[(1,1,3),(1,2,3)])
  | 47 => (1,[(1,1,2),(1,1,3),(1,2,3)])
  | 48 => (1,[(1,1,2),(1,4,3)])
  | 49 => (1,[(1,1,2),(2,4,3)])
  | _ => (0,[])
def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s24_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [2]
  | 3 => [3,2]
  | 4 => [2,3]
  | 5 => [2,3,2]
  | 6 => [0]
  | 7 => [0,3]
  | 8 => [0,3,2]
  | 9 => [0,2,3]
  | _ => []
def s24_t : FTabs := ⟨50, s24_cutAt, [7,11,13,14,15,19,21,22,25,26], 0, s24_kwAt, 10, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 10 0 = true) i (Nat.zero_le i) hi⟩
def s24_st3 (_ : Nat) : List Nat := []
theorem s24_I3 : LevelNF true s24_T 3 0 s24_st3 := by intro j hj; omega
noncomputable def s24_st4 : Nat → List Nat
  | 0 => [sw39,sw0,sw1,sw82,sw83]
  | _ => []
noncomputable def s24_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 0 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C4 : ∀ j, 0 ≤ j → j < 1 → s24_chk4 j = true := span_ok (by decide +kernel : span s24_chk4 1 0 = true)
theorem s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
noncomputable def s24_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw12,sw84,sw83]
  | 1 => [sw85,sw18,sw0,sw1,sw2,sw9]
  | 2 => [sw39,sw0,sw1,sw2,sw26,sw83]
  | 3 => [sw18,sw40,sw86,sw2,sw9,sw26]
  | 4 => [sw18,sw0,sw1,sw5,sw82,sw83]
  | 5 => [sw87,sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s24_h5 : Nat → List (List Nat)
  | 0 => [[7],[],[],[],[],[],[],[],[],[],[],[],[8],[2],[2]]
  | 1 => [[],[],[],[],[],[],[],[],[],[20],[],[],[],[],[]]
  | 2 => [[],[],[],[12],[],[],[],[],[],[],[],[],[10000],[],[]]
  | 3 => [[9],[5],[],[],[],[5],[],[],[],[],[],[],[31],[],[]]
  | 4 => [[],[],[11,10000],[11,10001],[14,10004],[37],[],[],[],[],[],[],[8],[5],[5]]
  | 5 => [[0],[1],[],[],[],[38],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s24_chk5 (j : Nat) : Bool := stOKF true s24_T s24_t 4 1 s24_st4 (s24_st5 j) (s24_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C5 : ∀ j, 0 ≤ j → j < 6 → s24_chk5 j = true := span_ok (by decide +kernel : span s24_chk5 6 0 = true)
theorem s24_I5 : LevelNF true s24_T 5 6 s24_st5 := levelStepF s24_B s24_W s24_I4 s24_C5
noncomputable def s24_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw62,sw9,sw12,sw26]
  | 1 => [sw18,sw0,sw1,sw2,sw9,sw84,sw82]
  | 2 => [sw18,sw0,sw1,sw2,sw9,sw88,sw26]
  | 3 => [sw89,sw18,sw0,sw1,sw2,sw9,sw26]
  | 4 => [sw38,sw0,sw1,sw2,sw9,sw5,sw26]
  | 5 => [sw39,sw18,sw0,sw1,sw2,sw9,sw26]
  | 6 => [sw39,sw0,sw1,sw2,sw9,sw5,sw26]
  | 7 => [sw39,sw0,sw1,sw2,sw9,sw26]
  | 8 => [sw18,sw40,sw1,sw2,sw9,sw5,sw26]
  | 9 => [sw18,sw0,sw1,sw2,sw9,sw82,sw83]
  | 10 => [sw18,sw0,sw1,sw2,sw9,sw26,sw90]
  | 11 => [sw91,sw18,sw0,sw1,sw2,sw9,sw26]
  | 12 => [sw37,sw0,sw1,sw2,sw9,sw26,sw83]
  | 13 => [sw92,sw0,sw1,sw2,sw9,sw26,sw83]
  | 14 => [sw40,sw0,sw86,sw1,sw2,sw9,sw26]
  | 15 => [sw0,sw1,sw5,sw82,sw83]
  | 16 => [sw93,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s24_h6 : Nat → List (List Nat)
  | 0 => [[6],[],[],[],[],[],[],[],[],[],[],[],[10003],[5,9],[],[8,10],[5,9],[],[],[],[]]
  | 1 => [[],[],[10002,14],[],[12],[2],[15],[],[],[],[2],[],[],[],[4],[],[5],[],[],[],[2]]
  | 2 => [[],[],[],[],[17],[],[18],[],[],[1,0],[],[],[],[0,1],[],[],[],[],[],[],[19,10064]]
  | 3 => [[2,5],[],[],[],[],[],[],[],[],[],[14,12],[21],[],[],[],[],[],[],[],[],[]]
  | 4 => [[],[],[8,3],[3,8],[17],[14,12],[],[],[],[],[],[],[],[],[],[27],[],[],[],[],[]]
  | 5 => [[9],[1,0],[0,1],[],[],[],[],[],[],[],[],[17],[],[],[],[],[],[],[],[],[]]
  | 6 => [[],[],[3,8],[8,3],[2],[],[],[],[],[],[],[],[],[],[],[28],[],[],[],[],[]]
  | 7 => [[1,0],[0,1],[2,8],[2,3],[12,14],[],[],[],[],[],[],[],[],[10130,28],[10128,29]]
  | 8 => [[9],[],[9],[10],[9],[],[26],[],[],[0],[],[],[],[10192,32],[],[33],[],[],[],[],[]]
  | 9 => [[],[],[11,14],[35,11],[11,10129],[14,10132],[36],[],[],[],[],[],[],[],[],[10256],[],[5],[8],[],[5]]
  | 10 => [[],[],[9,14],[10,11],[14,12],[2,9,10320],[39],[],[],[],[2,0],[],[],[],[4,1],[],[],[],[],[],[]]
  | 11 => [[2,12,14],[],[],[],[],[],[],[],[9,14],[10,11],[12,14],[40],[],[],[],[],[],[],[],[],[]]
  | 12 => [[],[],[],[],[],[2,10,41],[],[],[],[],[2,5],[],[],[],[],[],[],[5,9],[11],[],[]]
  | 13 => [[],[],[],[],[],[1,0,2,41],[],[],[],[],[2,41],[],[],[],[],[],[],[],[43],[],[]]
  | 14 => [[],[2,5],[26,4],[],[],[],[5,2],[10192],[],[],[],[],[],[],[],[],[],[],[44],[],[]]
  | 15 => [[10256,37,47],[11],[11],[14],[11],[11],[14],[11,22],[11,14,3],[11,14,3]]
  | 16 => [[2],[2],[2],[2],[9],[10],[12],[9],[9],[10]]
  | _ => []
noncomputable def s24_chk6 (j : Nat) : Bool := stOKF true s24_T s24_t 5 6 s24_st5 (s24_st6 j) (s24_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C6 : ∀ j, 0 ≤ j → j < 17 → s24_chk6 j = true := span_ok (by decide +kernel : span s24_chk6 17 0 = true)
theorem s24_I6 : LevelNF true s24_T 6 17 s24_st6 := levelStepF s24_B s24_W s24_I5 s24_C6
noncomputable def s24_st7 : Nat → List Nat
  | 0 => [sw18,sw0,sw1,sw2,sw62,sw9,sw26]
  | 1 => [sw0,sw1,sw2,sw62,sw9,sw26]
  | 2 => [sw94,sw0,sw1,sw2,sw9,sw26]
  | 3 => [sw18,sw0,sw1,sw2,sw9,sw5,sw26]
  | 4 => [sw37,sw0,sw1,sw2,sw9,sw26]
  | 5 => [sw0,sw1,sw2,sw95,sw9,sw26]
  | 6 => [sw96,sw0,sw1,sw2,sw9,sw26]
  | 7 => [sw97,sw21,sw0,sw1,sw2,sw9,sw26]
  | 8 => [sw97,sw98,sw0,sw1,sw2,sw9]
  | 9 => [sw97,sw0,sw1,sw2,sw9,sw5,sw26]
  | 10 => [sw40,sw0,sw1,sw2,sw9,sw5,sw26]
  | 11 => [sw40,sw0,sw1,sw2,sw9,sw26]
  | 12 => [sw0,sw1,sw2,sw9,sw82,sw83]
  | 13 => [sw0,sw1,sw2,sw9,sw26,sw90]
  | 14 => [sw91,sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s24_h7 : Nat → List (List Nat)
  | 0 => [[2],[2,4],[2,5],[2,5],[2,10000,11],[2,10001,12],[2,4,13],[2],[1,0],[],[],[4],[0,1],[],[],[2],[10068,16],[10069,16],[8,10128,10193],[19,10129,10192],[]]
  | 1 => [[2,5],[2,5],[2,5],[2,5],[2,5],[4,9],[4,9,1],[4,11],[4,12],[2],[5,9,11],[5,9,12],[9,8,10],[9,12],[11]]
  | 2 => [[2],[2,4],[2,9,3],[2,10,8],[2,14],[2],[2],[2],[2],[4],[4],[4],[14],[14],[14]]
  | 3 => [[26],[5],[3,10068,9,16],[8,10065,10,23],[2,10256,10128,9,10320,10384,10448],[12,14],[5,26,30],[],[],[2,10512,0,30],[],[],[],[4,10518,1,34],[],[5,8,16],[8],[10580,16],[5],[10577,23],[19,10640,10704]]
  | 4 => [[2],[2,0,3],[2,1,0],[2,10,8],[2,14,12],[2,4],[2,9],[2],[2],[4,9,5],[4,26],[4,26],[5,9],[5,9],[11,10768,12]]
  | 5 => [[2,5],[2,5],[2,5],[2,5],[2,5],[5,9],[9,4,1],[11],[12],[2],[5,9],[5,9,12],[9,8,10],[5,9,0],[11]]
  | 6 => [[2],[2,1,4],[2,9,3],[2,10],[2,8],[2],[2],[2],[2],[14],[8,10],[14],[8,10],[14],[8,10]]
  | 7 => [[2,4,19,41],[32],[4,1],[26,11],[8,10],[8],[2,0],[8],[5,12],[32],[12,14],[],[],[32],[32,41],[],[8,32],[32],[],[],[]]
  | 8 => [[14,0],[14,24],[14,1],[14],[14],[14,0],[14,19],[14],[14],[32],[14],[32],[14],[32],[14]]
  | 9 => [[12],[14,26,10776],[3,9],[8,10],[2,12,14,19],[5],[],[],[],[2,0],[12,5],[],[],[41,12,32],[12,14],[5,8,14],[8],[12],[5],[12],[12,19,14]]
  | 10 => [[9],[10256,26,10840],[3,9],[8,3],[5],[12],[10512,30],[9],[10],[5,9],[12],[],[],[10896,9,32],[],[5,8,45],[8],[9,12],[5],[10,11],[12]]
  | 11 => [[2],[2,1,4],[2,9,0],[2,3,0],[2,14,12],[2,30],[2,9],[2,10],[2,12],[5,9],[8,10],[12,32],[5,9],[5,9],[8,10]]
  | 12 => [[10576,36,46],[11],[11],[11],[14],[11],[11],[11],[14],[11,10960],[11],[11,14,3],[11,22],[11,12],[11,14,3]]
  | 13 => [[10640,39,48],[9],[10],[12],[9,2,11024,0],[9],[10],[12],[9,4,11030,1],[9],[9],[9],[10],[9,10],[9,12]]
  | 14 => [[12,2,0],[12,4,1],[12],[11,10],[9],[10704,40,49],[12],[11,10],[12,14],[12],[11,10],[12,14],[11],[12],[11,10]]
  | _ => []
noncomputable def s24_chk7 (j : Nat) : Bool := stOKF true s24_T s24_t 6 17 s24_st6 (s24_st7 j) (s24_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C7 : ∀ j, 0 ≤ j → j < 15 → s24_chk7 j = true := span_ok (by decide +kernel : span s24_chk7 15 0 = true)
theorem s24_I7 : LevelNF true s24_T 7 15 s24_st7 := levelStepF s24_B s24_W s24_I6 s24_C7
noncomputable def s24_st8 : Nat → List Nat
  | 0 => [sw18,sw0,sw1,sw2,sw9,sw26]
  | 1 => [sw97,sw0,sw1,sw2,sw9,sw26]
  | 2 => [sw0,sw1,sw2,sw9,sw5,sw26]
  | _ => []
noncomputable def s24_h8 : Nat → List (List Nat)
  | 0 => [[0,1],[0],[2,3,10000,10064,10132,16],[2,22,10002,10066,10129,23],[2,24,10003,10067,10128,25],[0,1],[0],[0],[0],[1],[1],[1],[16,10192,23],[16,10193,25],[23,10196,25]]
  | 1 => [[0,24],[2,10128,19,1,10264],[2,3,14,10320,10386],[2,22,19,10322,10384],[0],[0],[0],[0],[0,24],[14,32,10450],[42,32,10448],[19,24,10512],[14,10576,42],[14],[19,14]]
  | 2 => [[10192,30,34],[3],[11,10],[10640,10704,9,0,10387,30],[12,30,10576],[3],[11,10],[10646,10710,9,1,10392,34],[12,34,10582],[3,22],[3,22],[3,10772],[3],[11,10,10769,22],[12,24,10832,10896]]
  | _ => []
noncomputable def s24_chk8 (j : Nat) : Bool := stOKF true s24_T s24_t 7 15 s24_st7 (s24_st8 j) (s24_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C8 : ∀ j, 0 ≤ j → j < 3 → s24_chk8 j = true := span_ok (by decide +kernel : span s24_chk8 3 0 = true)
theorem s24_I8 : LevelNF true s24_T 8 3 s24_st8 := levelStepF s24_B s24_W s24_I7 s24_C8
noncomputable def s24_st9 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s24_h9 : Nat → List (List Nat)
  | 0 => [[10000,0,1],[3,0,10068],[22,0,10065],[24,0,10064],[3,1,10073],[22,1,10071],[24,1,10070],[3,10128,22],[3,10129,24],[22,10132,24]]
  | _ => []
noncomputable def s24_chk9 (j : Nat) : Bool := stOKF true s24_T s24_t 8 3 s24_st8 (s24_st9 j) (s24_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C9 : ∀ j, 0 ≤ j → j < 1 → s24_chk9 j = true := span_ok (by decide +kernel : span s24_chk9 1 0 = true)
theorem s24_I9 : LevelNF true s24_T 9 1 s24_st9 := levelStepF s24_B s24_W s24_I8 s24_C9
theorem s24_L : LowN true s24_R s24_T 10 := lowSearchF s24_B s24_I9 (by omega) (by decide +kernel)

def s14_T : Nat := 0xe8a8e8a8e8a8e8a8
def s14_R : List Nat := [0, 1, 2, 3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s14_B s7_B s7_L (by decide +kernel)
def s14_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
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
def s14_t : FTabs := ⟨1, s14_cutAt, [3,5,11,13,14], 0, s14_kwAt, 0, s14_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_W : FTabsP true s14_R s14_T s14_t :=
  ⟨cutsGoodF s14_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s14_T (s14_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s14_T (s14_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s14_st3 (_ : Nat) : List Nat := []
theorem s14_I3 : LevelNF true s14_T 3 0 s14_st3 := by intro j hj; omega
noncomputable def s14_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s14_h4 : Nat → List (List Nat)
  | 0 => [[],[],[0],[],[0],[0]]
  | _ => []
noncomputable def s14_chk4 (j : Nat) : Bool := stOKF true s14_T s14_t 3 0 s14_st3 (s14_st4 j) (s14_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s14_C4 : ∀ j, 0 ≤ j → j < 1 → s14_chk4 j = true := span_ok (by decide +kernel : span s14_chk4 1 0 = true)
theorem s14_I4 : LevelNF true s14_T 4 1 s14_st4 := levelStepF s14_B s14_W s14_I3 s14_C4
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchF s14_B s14_I4 (by omega) (by decide +kernel)

def s26_T : Nat := 0xfeeafeeafeeafeea
def s26_R : List Nat := [0, 1, 2, 3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN true s26_R s26_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s26_B s7_B s7_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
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
def s26_t : FTabs := ⟨1, s26_cutAt, [1,3,5,6,9,10,12], 0, s26_kwAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st3 (_ : Nat) : List Nat := []
theorem s26_I3 : LevelNF true s26_T 3 0 s26_st3 := by intro j hj; omega
noncomputable def s26_st4 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9]
  | _ => []
noncomputable def s26_h4 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[],[],[]]
  | _ => []
noncomputable def s26_chk4 (j : Nat) : Bool := stOKF true s26_T s26_t 3 0 s26_st3 (s26_st4 j) (s26_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C4 : ∀ j, 0 ≤ j → j < 1 → s26_chk4 j = true := span_ok (by decide +kernel : span s26_chk4 1 0 = true)
theorem s26_I4 : LevelNF true s26_T 4 1 s26_st4 := levelStepF s26_B s26_W s26_I3 s26_C4
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchF s26_B s26_I4 (by omega) (by decide +kernel)

def s27_T : Nat := 0xfeeaeee8feeaeee8
def s27_R : List Nat := [0, 1, 2, 3, 4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (0x3333333333333333,6,[0, 2, 3, 4]) := mkSlice (w:=0) s27_B s19_B s19_L (by decide +kernel)
theorem s27_S1 : SliceN true s27_R s27_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s27_B s14_B s14_L (by decide +kernel)
theorem s27_S2 : SliceN true s27_R s27_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s27_B s10_B s10_L (by decide +kernel)
theorem s27_S3 : SliceN true s27_R s27_T (0xf0f00000f0f,4,[0, 1, 3]) := mkSlice (w:=0) s27_B s7_B s7_L (by decide +kernel)
theorem s27_S4 : SliceN true s27_R s27_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s27_B s10_B s10_L (by decide +kernel)
theorem s27_S5 : SliceN true s27_R s27_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s27_B s26_B s26_L (by decide +kernel)
theorem s27_S6 : SliceN true s27_R s27_T (0x5555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) s27_B s7_B s7_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,6,[0,2,3,4])
  | 1 => (0x5555555555555555,5,[1,2,3,4])
  | 2 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 3 => (0xf0f00000f0f,4,[0,1,3])
  | 4 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 5 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 6 => (0x5555000055550000,4,[1,2,3])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 7, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
  · exact s27_S1
  · exact s27_S2
  · exact s27_S3
  · exact s27_S4
  · exact s27_S5
  · exact s27_S6
def s27_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (0,[(1,0,1)])
  | 3 => (2,[])
  | 4 => (3,[])
  | 5 => (4,[])
  | 6 => (5,[])
  | 7 => (6,[])
  | 8 => (0,[(1,1,2)])
  | _ => (0,[])
def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s27_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
def s27_t : FTabs := ⟨9, s27_cutAt, [3,5,6,9,10,13,17,19,21,22,26,28], 0, s27_kwAt, 2, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s27_st3 (_ : Nat) : List Nat := []
theorem s27_I3 : LevelNF true s27_T 3 0 s27_st3 := by intro j hj; omega
noncomputable def s27_st4 : Nat → List Nat
  | 0 => [sw99,sw0,sw2,sw9,sw26]
  | _ => []
noncomputable def s27_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s27_chk4 (j : Nat) : Bool := stOKF true s27_T s27_t 3 0 s27_st3 (s27_st4 j) (s27_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C4 : ∀ j, 0 ≤ j → j < 1 → s27_chk4 j = true := span_ok (by decide +kernel : span s27_chk4 1 0 = true)
theorem s27_I4 : LevelNF true s27_T 4 1 s27_st4 := levelStepF s27_B s27_W s27_I3 s27_C4
noncomputable def s27_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw7,sw5,sw26]
  | 1 => [sw0,sw1,sw2,sw9,sw100,sw26]
  | 2 => [sw68,sw0,sw1,sw2,sw9,sw26]
  | 3 => [sw101,sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s27_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[3],[],[],[1],[4],[]]
  | 1 => [[],[],[],[],[],[],[],[0,10000],[],[],[],[],[],[],[4,6]]
  | 2 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | 3 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s27_chk5 (j : Nat) : Bool := stOKF true s27_T s27_t 4 1 s27_st4 (s27_st5 j) (s27_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C5 : ∀ j, 0 ≤ j → j < 4 → s27_chk5 j = true := span_ok (by decide +kernel : span s27_chk5 4 0 = true)
theorem s27_I5 : LevelNF true s27_T 5 4 s27_st5 := levelStepF s27_B s27_W s27_I4 s27_C5
noncomputable def s27_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw41,sw9,sw26]
  | 1 => [sw0,sw1,sw2,sw9,sw5,sw26]
  | _ => []
noncomputable def s27_h6 : Nat → List (List Nat)
  | 0 => [[2],[1,3],[1,3],[],[],[2],[0,2],[],[2],[1],[10001,3],[4],[5,10064,10128],[4,7],[]]
  | 1 => [[],[10001,3],[10000,5],[1,10064,10192],[],[8],[8],[0,8],[8],[3,5],[3,5],[3,4],[3],[4],[4]]
  | _ => []
noncomputable def s27_chk6 (j : Nat) : Bool := stOKF true s27_T s27_t 5 4 s27_st5 (s27_st6 j) (s27_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C6 : ∀ j, 0 ≤ j → j < 2 → s27_chk6 j = true := span_ok (by decide +kernel : span s27_chk6 2 0 = true)
theorem s27_I6 : LevelNF true s27_T 6 2 s27_st6 := levelStepF s27_B s27_W s27_I5 s27_C6
noncomputable def s27_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s27_h7 : Nat → List (List Nat)
  | 0 => [[0],[1,10000,3],[1,10001,5],[1,6,4],[0],[0],[0],[3,10064,5],[3,4],[4,6]]
  | _ => []
noncomputable def s27_chk7 (j : Nat) : Bool := stOKF true s27_T s27_t 6 2 s27_st6 (s27_st7 j) (s27_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C7 : ∀ j, 0 ≤ j → j < 1 → s27_chk7 j = true := span_ok (by decide +kernel : span s27_chk7 1 0 = true)
theorem s27_I7 : LevelNF true s27_T 7 1 s27_st7 := levelStepF s27_B s27_W s27_I6 s27_C7
theorem s27_L : LowN true s27_R s27_T 8 := lowSearchF s27_B s27_I7 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfeeaeee8fee0e880
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,3,35)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x3333333333333333,9,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0x5555555555555555,8,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,8,[2, 3, 5, 1, 4]) := mkSlice (w:=1) s0_B s15_B s15_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0xcccccccccccccccc,8,[2, 3, 0, 5, 4]) := mkSlice (w:=2) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,9,[0, 3, 1, 5, 4]) := mkSlice (w:=0) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0xff00ff00ff00ff,9,[0, 2, 1, 5, 4]) := mkSlice (w:=0) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0xffff0000ffff,10,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xaaaa0000aaaa,7,[1, 2, 3, 5]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xffffffff,10,[2, 3, 0, 1, 4]) := mkSlice (w:=0) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s27_B s27_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0xa0a0a0a0a0a0a0a,5,[3, 5, 1, 4]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0xc0c0c0c0c0c0c0c,5,[3, 0, 5, 4]) := mkSlice (w:=2) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xaaaaaaaa,5,[2, 3, 1, 4]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0x55555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xcc00cc00cc00cc,5,[2, 0, 5, 4]) := mkSlice (w:=2) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0x202020202020202,4,[3, 4, 5]) := mkSlice (w:=1) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0xffff000000000000,5,[0, 1, 2, 3]) := mkSlice (w:=48) s0_B s26_B s26_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0x3030303030303030,5,[0, 3, 4, 5]) := mkSlice (w:=4) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (0xf0f0f0f0,7,[0, 1, 3, 4]) := mkSlice (w:=4) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (0x2222222222222222,7,[2, 3, 4, 5]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0x5500550055005500,5,[1, 2, 4, 5]) := mkSlice (w:=8) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (0xcccc0000cccc,7,[0, 2, 3, 5]) := mkSlice (w:=2) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0x444400004444,4,[2, 3, 5]) := mkSlice (w:=2) s0_B s7_B s7_L (by decide +kernel)
theorem s0_S30 : SliceN true s0_R s0_T (0xf0f00000f0f,7,[0, 1, 3, 5]) := mkSlice (w:=0) s0_B s13_B s13_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,9,[0,2,3,4,5])
  | 1 => (0x5555555555555555,8,[1,2,3,4,5])
  | 2 => (0xaaaaaaaaaaaaaaaa,8,[2,3,5,1,4])
  | 3 => (0xcccccccccccccccc,8,[2,3,0,5,4])
  | 4 => (0xf0f0f0f0f0f0f0f,9,[0,3,1,5,4])
  | 5 => (0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5])
  | 6 => (0xff00ff00ff00ff,9,[0,2,1,5,4])
  | 7 => (0xff00ff00ff00ff00,8,[0,1,2,4,5])
  | 8 => (0xffff0000ffff,10,[0,1,2,3,5])
  | 9 => (0xaaaa0000aaaa,7,[1,2,3,5])
  | 10 => (0xffffffff,10,[2,3,0,1,4])
  | 11 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 12 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 13 => (0xa0a0a0a0a0a0a0a,5,[3,5,1,4])
  | 14 => (0x50505050,4,[1,3,4])
  | 15 => (0xc0c0c0c0c0c0c0c,5,[3,0,5,4])
  | 16 => (0xff00ff00000000,5,[0,1,2,4])
  | 17 => (0xaaaaaaaa,5,[2,3,1,4])
  | 18 => (0x55555555,7,[1,2,3,4])
  | 19 => (0xcc00cc00cc00cc,5,[2,0,5,4])
  | 20 => (0x202020202020202,4,[3,4,5])
  | 21 => (0xaa000000aa,4,[1,2,5])
  | 22 => (0xffff000000000000,5,[0,1,2,3])
  | 23 => (0x3030303030303030,5,[0,3,4,5])
  | 24 => (0xf0f0f0f0,7,[0,1,3,4])
  | 25 => (0x2222222222222222,7,[2,3,4,5])
  | 26 => (0x5500550055005500,5,[1,2,4,5])
  | 27 => (0x55550000,4,[1,2,3])
  | 28 => (0xcccc0000cccc,7,[0,2,3,5])
  | 29 => (0x444400004444,4,[2,3,5])
  | 30 => (0xf0f00000f0f,7,[0,1,3,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 31, SliceN true s0_R s0_T (s0_zAt i) := by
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
  | 12 => (4,[(1,0,2),(2,5,3)])
  | 13 => (12,[])
  | 14 => (13,[])
  | 15 => (14,[])
  | 16 => (15,[])
  | 17 => (16,[])
  | 18 => (17,[])
  | 19 => (11,[(1,2,3)])
  | 20 => (18,[])
  | 21 => (19,[])
  | 22 => (20,[])
  | 23 => (21,[])
  | 24 => (22,[])
  | 25 => (9,[(1,1,2)])
  | 26 => (6,[(1,0,2),(2,5,3)])
  | 27 => (4,[(1,0,2)])
  | 28 => (23,[])
  | 29 => (5,[(1,0,1)])
  | 30 => (24,[(1,0,1)])
  | 31 => (4,[(1,0,2),(0,5,1)])
  | 32 => (6,[(1,0,2)])
  | 33 => (10,[(1,2,3)])
  | 34 => (25,[])
  | 35 => (4,[(2,0,2)])
  | 36 => (25,[(1,0,1)])
  | 37 => (26,[])
  | 38 => (27,[])
  | 39 => (6,[(2,0,2)])
  | 40 => (28,[])
  | 41 => (24,[])
  | 42 => (8,[(2,0,3)])
  | 43 => (29,[])
  | 44 => (4,[(2,0,1)])
  | 45 => (6,[(1,1,2)])
  | 46 => (0,[(1,1,2)])
  | 47 => (30,[])
  | 48 => (8,[(1,2,3)])
  | _ => (0,[])
def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
def s0_t : FTabs := ⟨49, s0_cutAt, [7,11,13,14,21,22,25,26,28,35,37,38,41,42,49,51,54,60], 0, s0_kwAt, 2, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s0_st7 (_ : Nat) : List Nat := []
theorem s0_I7 : LevelNF true s0_T 7 0 s0_st7 := by intro j hj; omega
noncomputable def s0_st8 : Nat → List Nat
  | 0 => [sw102,sw0,sw1,sw2,sw9,sw5,sw26]
  | 1 => [sw0,sw1,sw103,sw2,sw9,sw26,sw104]
  | 2 => [sw0,sw1,sw2,sw105,sw9,sw26,sw104]
  | _ => []
noncomputable def s0_h8 : Nat → List (List Nat)
  | 0 => [[13,14,15],[13,16,15],[12],[13,17],[13,15,18,19],[13,19],[15,12,14],[12],[15,14],[15,20,2],[15,14],[12],[17,16,21],[22,15,3,16],[22,16],[12,17],[12,17],[12],[12],[17,23],[23,15,24,25]]
  | 1 => [[15,14],[15,14],[14],[15,14],[15,14],[15],[22,16],[14,15],[21],[22,16,25],[15,16,22],[14,15],[21,25,14],[23,25],[15,30],[14,21,31],[14,15],[14,15],[21,23],[15,30],[15,25]]
  | 2 => [[14],[14],[14],[14],[14],[14],[14],[14,3,0],[22],[22],[22],[14],[14],[14],[14],[14,0,1],[14,24,8],[14,11,10],[37],[37],[43]]
  | _ => []
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 0 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8 : ∀ j, 0 ≤ j → j < 3 → s0_chk8 j = true := span_ok (by decide +kernel : span s0_chk8 3 0 = true)
theorem s0_I8 : LevelNF true s0_T 8 3 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_st9 : Nat → List Nat
  | 0 => [sw102,sw0,sw1,sw2,sw9,sw26]
  | 1 => [sw0,sw1,sw11,sw2,sw9,sw5,sw26,sw104]
  | 2 => [sw77,sw0,sw1,sw2,sw9,sw5,sw26,sw104]
  | 3 => [sw19,sw0,sw1,sw2,sw3,sw9,sw26,sw104]
  | _ => []
noncomputable def s0_h9 : Nat → List (List Nat)
  | 0 => [[2],[3],[11],[11],[9],[2],[2],[2],[2],[3],[3],[3],[12,10000,26],[9],[9]]
  | 1 => [[15,28],[14,25],[12,14],[15,14],[15,1,2],[15,14],[15],[15],[12,15],[21],[22,15,3,16],[22,16,25],[15,16,22],[12,14,5],[21,6,7],[25,29,10064],[23,25],[15,25,30,10000],[12,21,27],[15,21],[12,15],[12,15],[12],[21,23],[15,30],[23,15,25],[15,18,29,30],[15,25]]
  | 2 => [[15],[15,25],[15],[15,7,6],[15,1,5,34],[15,36],[15],[15,28],[15],[15],[15],[15],[15],[15],[21],[15,0,3],[22,16],[15],[15,21,35],[15],[15],[15],[15,16],[21,37],[15],[15,9,38],[15],[15]]
  | 3 => [[15],[15,3,0],[15],[15,1,3,10129],[15,22],[15,43],[15],[15],[15],[15],[15,21],[15],[15],[15,34],[15,34],[21],[22,21],[15],[15],[15],[15],[15],[15,6,7],[15,9,38],[15],[21,43],[15],[15]]
  | _ => []
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 3 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : ∀ j, 0 ≤ j → j < 4 → s0_chk9 j = true := span_ok (by decide +kernel : span s0_chk9 4 0 = true)
theorem s0_I9 : LevelNF true s0_T 9 4 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_st10 : Nat → List Nat
  | 0 => [sw0,sw1,sw11,sw2,sw9,sw26,sw104]
  | 1 => [sw77,sw0,sw1,sw2,sw9,sw26,sw104]
  | 2 => [sw0,sw1,sw2,sw41,sw9,sw26,sw104]
  | 3 => [sw19,sw0,sw1,sw2,sw9,sw26,sw104]
  | 4 => [sw0,sw1,sw2,sw3,sw9,sw26,sw104]
  | 5 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104]
  | _ => []
noncomputable def s0_h10 : Nat → List (List Nat)
  | 0 => [[0,1],[0],[1,2],[1,2],[1,2],[1,2],[0,1],[0],[0],[0,3],[0],[2,4,5],[2,6,7],[2,8,9],[2,10,11,10000],[27,10064,32],[9],[20,33],[9],[20,33],[9]]
  | 1 => [[0],[0,1],[1,5,4],[1,7,6],[1,34],[1,11,10],[0,1],[1],[1],[1],[1],[0],[0],[0],[0],[35,10128,39],[9,40],[20],[9,40],[20],[9,20]]
  | 2 => [[1,2],[1,4],[2],[1,2],[1,2],[1,2],[4],[2,0,3],[34],[9],[20,34],[1],[4],[4],[4],[2,6,7],[2,8,9],[2,10,11],[9],[20,41],[9]]
  | 3 => [[1],[1,3,0],[1,5,4],[1,2],[1,42],[1,11,10],[1],[1],[1,6],[1],[1],[34,10192,44],[6],[9,42],[20],[6],[9,42],[20],[6],[6],[9,20]]
  | 4 => [[0],[4],[3,1,2],[45,34,10192],[40],[30,34,41],[0,3],[0,3],[0],[0],[0],[0],[4],[4],[4],[3,6,7],[3,8,40],[3,10,11],[40],[30,41],[30,40]]
  | 5 => [[46,10064,10128],[4],[6],[5,1,2],[47,48],[30,41],[4],[6],[5,0,3],[46,48],[30,41],[4,5],[4,5],[4],[4],[4],[6],[6],[5,8,48],[5,10,11],[30,41]]
  | _ => []
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 4 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10 : ∀ j, 0 ≤ j → j < 6 → s0_chk10 j = true := span_ok (by decide +kernel : span s0_chk10 6 0 = true)
theorem s0_I10 : LevelNF true s0_T 10 6 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
noncomputable def s0_st11 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26,sw104]
  | _ => []
noncomputable def s0_h11 : Nat → List (List Nat)
  | 0 => [[0,10000,10064],[4,10128,10193],[6,10129,10192],[8],[10],[0,10256,4],[0,10257,6],[0,8],[0,10],[4,10320,6],[4,8],[4,10],[6,8],[6,10],[8]]
  | _ => []
noncomputable def s0_chk11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 6 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C11 : ∀ j, 0 ≤ j → j < 1 → s0_chk11 j = true := span_ok (by decide +kernel : span s0_chk11 1 0 = true)
theorem s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
theorem s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def s46_T : Nat := 0xeaa8e880eaa8e880
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 9 := lower_down s18_L

def s29_T : Nat := 0xe8a8e880e8a8e880
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_L : LowN false s29_R s29_T 8 := lower_down s1_L

def s48_T : Nat := 0xfeeefee8feeefee8
def s48_R : List Nat := [0, 1, 2, 3, 4]
def s48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_L : LowN false s48_R s48_T 8 := lower_down s20_L

def s45_T : Nat := 0xfee8fee8fee8fee8
def s45_R : List Nat := [0, 1, 2, 3]
def s45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_L : LowN false s45_R s45_T 7 := lower_down s17_L

def s50_T : Nat := 0xeac8e880eac8e880
def s50_R : List Nat := [0, 1, 2, 3, 4]
def s50_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_L : LowN false s50_R s50_T 9 := lower_down s22_L

def s52_T : Nat := 0xeee8e880eee8e880
def s52_R : List Nat := [0, 1, 2, 3, 4]
def s52_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_L : LowN false s52_R s52_T 10 := lower_down s24_L

def s38_T : Nat := 0xeae8eae8eae8eae8
def s38_R : List Nat := [0, 1, 2, 3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 5 := lower_down s10_L

def s30_T : Nat := 0xeee8eee8eee8eee8
def s30_R : List Nat := [0, 1, 2, 3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_L : LowN false s30_R s30_T 5 := lower_down s2_L

def s35_T : Nat := 0xe8e8e8e8e8e8e8e8
def s35_R : List Nat := [0, 1, 2]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_L : LowN false s35_R s35_T 4 := lower_down s7_L

def s41_T : Nat := 0xe880e880e880e880
def s41_R : List Nat := [0, 1, 2, 3]
def s41_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
theorem s41_L : LowN false s41_R s41_T 7 := lower_down s13_L

def s47_T : Nat := 0xeaa8eaa8eaa8eaa8
def s47_R : List Nat := [0, 1, 2, 3]
def s47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_L : LowN false s47_R s47_T 6 := lower_down s19_L

def s40_T : Nat := 0xa880a880a880a880
def s40_R : List Nat := [0, 1, 2, 3]
def s40_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_L : LowN false s40_R s40_T 5 := lower_down s12_L

def s25_T : Nat := 0xfeeafce8feeafce8
def s25_R : List Nat := [0, 1, 2, 3, 4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0x555500005555,4,[1, 2, 3]) := mkSlice (w:=0) s25_B s7_B s7_L (by decide +kernel)
theorem s25_S1 : SliceN true s25_R s25_T (0x3333333333333333,4,[0, 2, 3, 4]) := mkSlice (w:=0) s25_B s23_B s23_L (by decide +kernel)
theorem s25_S2 : SliceN true s25_R s25_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S3 : SliceN true s25_R s25_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s25_B s26_B s26_L (by decide +kernel)
theorem s25_S4 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) s25_B s23_B s23_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0x555500005555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3,4])
  | 2 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 3 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 4 => (0xf0f0f0f0f0f0f0f,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 5, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
  · exact s25_S3
  · exact s25_S4
def s25_cAt : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | _ => (0,[])
def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt : Nat → List Nat
  | 0 => []
  | _ => []
def s25_t : FTabs := ⟨5, s25_cutAt, [3,5,6,10,12,17,22,25,26], 0, s25_kwAt, 1, s25_permAt⟩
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
  | 0 => [sw106,sw0,sw1,sw2,sw26]
  | _ => []
noncomputable def s25_h4 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[],[],[]]
  | _ => []
noncomputable def s25_chk4 (j : Nat) : Bool := stOKF true s25_T s25_t 3 0 s25_st3 (s25_st4 j) (s25_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C4 : ∀ j, 0 ≤ j → j < 1 → s25_chk4 j = true := span_ok (by decide +kernel : span s25_chk4 1 0 = true)
theorem s25_I4 : LevelNF true s25_T 4 1 s25_st4 := levelStepF s25_B s25_W s25_I3 s25_C4
noncomputable def s25_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw3,sw9,sw26]
  | _ => []
noncomputable def s25_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[1],[],[],[],[],[],[],[2,10000],[3,0],[]]
  | _ => []
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 1 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5 : ∀ j, 0 ≤ j → j < 1 → s25_chk5 j = true := span_ok (by decide +kernel : span s25_chk5 1 0 = true)
theorem s25_I5 : LevelNF true s25_T 5 1 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_st6 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26]
  | _ => []
noncomputable def s25_h6 : Nat → List (List Nat)
  | 0 => [[0],[0],[0],[0],[1,10000,4],[1,2],[0,3],[2],[0,3],[0]]
  | _ => []
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF true s25_T s25_t 5 1 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6 : ∀ j, 0 ≤ j → j < 1 → s25_chk6 j = true := span_ok (by decide +kernel : span s25_chk6 1 0 = true)
theorem s25_I6 : LevelNF true s25_T 6 1 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchF s25_B s25_I6 (by omega) (by decide +kernel)

def s53_T : Nat := 0xfeeafce8feeafce8
def s53_R : List Nat := [0, 1, 2, 3, 4]
def s53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_L : LowN false s53_R s53_T 7 := lower_down s25_L

def s54_T : Nat := 0xfeeafeeafeeafeea
def s54_R : List Nat := [0, 1, 2, 3]
def s54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_L : LowN false s54_R s54_T 5 := lower_down s26_L

def s51_T : Nat := 0xeac8eac8eac8eac8
def s51_R : List Nat := [0, 1, 2, 3]
def s51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_L : LowN false s51_R s51_T 4 := lower_down s23_L

def s55_T : Nat := 0xfeeaeee8feeaeee8
def s55_R : List Nat := [0, 1, 2, 3, 4]
def s55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s55_B : baseOK s55_T s55_R s55_E = true := by decide +kernel
theorem s55_L : LowN false s55_R s55_T 8 := lower_down s27_L

def s43_T : Nat := 0xfefefee8fefefee8
def s43_R : List Nat := [0, 1, 2, 3, 4]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
theorem s43_L : LowN false s43_R s43_T 8 := lower_down s15_L

def s28_T : Nat := 0xfeeaeee8fee0e880
def s28_R : List Nat := [0, 1, 2, 3, 4, 5]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,3,35)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN false s28_R s28_T (0x3333333333333333,9,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s28_B s46_B s46_L (by decide +kernel)
theorem s28_S1 : SliceN false s28_R s28_T (0x5555555555555555,8,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s28_B s29_B s29_L (by decide +kernel)
theorem s28_S2 : SliceN false s28_R s28_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 4, 5]) := mkSlice (w:=4) s28_B s48_B s48_L (by decide +kernel)
theorem s28_S3 : SliceN false s28_R s28_T (0x2222222222222222,7,[2, 3, 4, 5]) := mkSlice (w:=1) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S4 : SliceN false s28_R s28_T (0xff00ff00ff00ff,9,[0, 2, 1, 5, 4]) := mkSlice (w:=0) s28_B s50_B s50_L (by decide +kernel)
theorem s28_S5 : SliceN false s28_R s28_T (0xffff0000ffff,10,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s28_B s52_B s52_L (by decide +kernel)
theorem s28_S6 : SliceN false s28_R s28_T (0xffffffff,10,[2, 3, 0, 1, 4]) := mkSlice (w:=0) s28_B s52_B s52_L (by decide +kernel)
theorem s28_S7 : SliceN false s28_R s28_T (0x5500550055005500,5,[1, 2, 4, 5]) := mkSlice (w:=8) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S8 : SliceN false s28_R s28_T (0xf000f000f000f0,5,[0, 1, 4, 5]) := mkSlice (w:=4) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S9 : SliceN false s28_R s28_T (0xaaaa0000aaaa,7,[1, 2, 3, 5]) := mkSlice (w:=1) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S10 : SliceN false s28_R s28_T (0x55005500,4,[1, 2, 4]) := mkSlice (w:=8) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S11 : SliceN false s28_R s28_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S12 : SliceN false s28_R s28_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S13 : SliceN false s28_R s28_T (0x3333333300000000,6,[0, 2, 3, 4]) := mkSlice (w:=32) s28_B s47_B s47_L (by decide +kernel)
theorem s28_S14 : SliceN false s28_R s28_T (0x55555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S15 : SliceN false s28_R s28_T (0xf0f0f0f0,7,[0, 1, 3, 4]) := mkSlice (w:=4) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S16 : SliceN false s28_R s28_T (0x303030303030303,5,[0, 3, 4, 5]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S17 : SliceN false s28_R s28_T (0x202020202020202,4,[3, 4, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S18 : SliceN false s28_R s28_T (0xa0a00000a0a,4,[1, 3, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S19 : SliceN false s28_R s28_T (0x33003300330033,5,[0, 2, 4, 5]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S20 : SliceN false s28_R s28_T (0xcccc0000cccc,7,[0, 2, 3, 5]) := mkSlice (w:=2) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S21 : SliceN false s28_R s28_T (0xc0c00000c0c,4,[0, 3, 5]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S22 : SliceN false s28_R s28_T (0xf0f00000f0f,7,[0, 1, 3, 5]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S23 : SliceN false s28_R s28_T (0xffff0000ffff0000,7,[0, 2, 3, 1, 5]) := mkSlice (w:=16) s28_B s53_B s53_L (by decide +kernel)
theorem s28_S24 : SliceN false s28_R s28_T (0xffff000000000000,5,[0, 1, 2, 3]) := mkSlice (w:=48) s28_B s54_B s54_L (by decide +kernel)
theorem s28_S25 : SliceN false s28_R s28_T (0x3030303030303030,5,[0, 3, 4, 5]) := mkSlice (w:=4) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S26 : SliceN false s28_R s28_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S27 : SliceN false s28_R s28_T (0xf0f00000f0f0000,4,[0, 3, 1, 5]) := mkSlice (w:=16) s28_B s51_B s51_L (by decide +kernel)
theorem s28_S28 : SliceN false s28_R s28_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s28_B s55_B s55_L (by decide +kernel)
theorem s28_S29 : SliceN false s28_R s28_T (0x555500005555,5,[1, 2, 3, 5]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S30 : SliceN false s28_R s28_T (0x333300003333,5,[0, 2, 3, 5]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S31 : SliceN false s28_R s28_T (0x30303030,4,[0, 3, 4]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S32 : SliceN false s28_R s28_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S33 : SliceN false s28_R s28_T (0xffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S34 : SliceN false s28_R s28_T (0x5050505050505050,5,[1, 3, 4, 5]) := mkSlice (w:=4) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S35 : SliceN false s28_R s28_T (0xffff0000,5,[2, 3, 0, 1]) := mkSlice (w:=16) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S36 : SliceN false s28_R s28_T (0xf0f0f0f0f0f0f0f,9,[0, 3, 1, 5, 4]) := mkSlice (w:=0) s28_B s50_B s50_L (by decide +kernel)
theorem s28_S37 : SliceN false s28_R s28_T (0xf0f0f0f,5,[3, 0, 1, 4]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S38 : SliceN false s28_R s28_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s28_B s48_B s48_L (by decide +kernel)
theorem s28_S39 : SliceN false s28_R s28_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S40 : SliceN false s28_R s28_T (0x3333000033330000,5,[0, 2, 3, 5]) := mkSlice (w:=16) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S41 : SliceN false s28_R s28_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S42 : SliceN false s28_R s28_T (0x22002200220022,4,[2, 4, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S43 : SliceN false s28_R s28_T (0x444400004444,4,[2, 3, 5]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S44 : SliceN false s28_R s28_T (0xff000000ff0000,4,[0, 2, 1, 5]) := mkSlice (w:=16) s28_B s51_B s51_L (by decide +kernel)
theorem s28_S45 : SliceN false s28_R s28_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S46 : SliceN false s28_R s28_T (0xff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S47 : SliceN false s28_R s28_T (0xff00ff00,7,[0, 1, 2, 4]) := mkSlice (w:=8) s28_B s45_B s45_L (by decide +kernel)
theorem s28_S48 : SliceN false s28_R s28_T (0xcc00cc00cc00cc,5,[2, 0, 5, 4]) := mkSlice (w:=2) s28_B s38_B s38_L (by decide +kernel)
theorem s28_S49 : SliceN false s28_R s28_T (0xf0f0,4,[0, 1, 3]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S50 : SliceN false s28_R s28_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S51 : SliceN false s28_R s28_T (0xcccccccccccccccc,8,[2, 3, 0, 5, 4]) := mkSlice (w:=2) s28_B s48_B s48_L (by decide +kernel)
theorem s28_S52 : SliceN false s28_R s28_T (0xaaaaaaaaaaaaaaaa,8,[2, 3, 5, 1, 4]) := mkSlice (w:=1) s28_B s43_B s43_L (by decide +kernel)
theorem s28_S53 : SliceN false s28_R s28_T (0xf0000000f00,4,[0, 1, 5]) := mkSlice (w:=8) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S54 : SliceN false s28_R s28_T (0xff00ff,5,[2, 0, 1, 4]) := mkSlice (w:=0) s28_B s40_B s40_L (by decide +kernel)
theorem s28_S55 : SliceN false s28_R s28_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s28_B s30_B s30_L (by decide +kernel)
theorem s28_S56 : SliceN false s28_R s28_T (0xf000f0,4,[0, 1, 4]) := mkSlice (w:=4) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S57 : SliceN false s28_R s28_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S58 : SliceN false s28_R s28_T (0x222200002222,4,[2, 3, 5]) := mkSlice (w:=1) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S59 : SliceN false s28_R s28_T (0x33330000,4,[0, 2, 3]) := mkSlice (w:=16) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S60 : SliceN false s28_R s28_T (0x33333333,7,[0, 2, 3, 4]) := mkSlice (w:=0) s28_B s41_B s41_L (by decide +kernel)
theorem s28_S61 : SliceN false s28_R s28_T (0xcccc,4,[0, 2, 3]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S62 : SliceN false s28_R s28_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s28_B s35_B s35_L (by decide +kernel)
theorem s28_S63 : SliceN false s28_R s28_T (0xf0f00000000,4,[0, 1, 3]) := mkSlice (w:=32) s28_B s35_B s35_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,9,[0,2,3,4,5])
  | 1 => (0x5555555555555555,8,[1,2,3,4,5])
  | 2 => (0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5])
  | 3 => (0x2222222222222222,7,[2,3,4,5])
  | 4 => (0xff00ff00ff00ff,9,[0,2,1,5,4])
  | 5 => (0xffff0000ffff,10,[0,1,2,3,5])
  | 6 => (0xffffffff,10,[2,3,0,1,4])
  | 7 => (0x5500550055005500,5,[1,2,4,5])
  | 8 => (0xf000f000f000f0,5,[0,1,4,5])
  | 9 => (0xaaaa0000aaaa,7,[1,2,3,5])
  | 10 => (0x55005500,4,[1,2,4])
  | 11 => (0xf0000000f0,4,[0,1,5])
  | 12 => (0xff000000ff,7,[0,1,2,5])
  | 13 => (0x3333333300000000,6,[0,2,3,4])
  | 14 => (0x55555555,7,[1,2,3,4])
  | 15 => (0xf0f0f0f0,7,[0,1,3,4])
  | 16 => (0x303030303030303,5,[0,3,4,5])
  | 17 => (0x202020202020202,4,[3,4,5])
  | 18 => (0xa0a00000a0a,4,[1,3,5])
  | 19 => (0x33003300330033,5,[0,2,4,5])
  | 20 => (0xcccc0000cccc,7,[0,2,3,5])
  | 21 => (0xc0c00000c0c,4,[0,3,5])
  | 22 => (0xf0f00000f0f,7,[0,1,3,5])
  | 23 => (0xffff0000ffff0000,7,[0,2,3,1,5])
  | 24 => (0xffff000000000000,5,[0,1,2,3])
  | 25 => (0x3030303030303030,5,[0,3,4,5])
  | 26 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 27 => (0xf0f00000f0f0000,4,[0,3,1,5])
  | 28 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 29 => (0x555500005555,5,[1,2,3,5])
  | 30 => (0x333300003333,5,[0,2,3,5])
  | 31 => (0x30303030,4,[0,3,4])
  | 32 => (0xaaaa,4,[1,2,3])
  | 33 => (0xffff,7,[0,1,2,3])
  | 34 => (0x5050505050505050,5,[1,3,4,5])
  | 35 => (0xffff0000,5,[2,3,0,1])
  | 36 => (0xf0f0f0f0f0f0f0f,9,[0,3,1,5,4])
  | 37 => (0xf0f0f0f,5,[3,0,1,4])
  | 38 => (0xff00ff00ff00ff00,8,[0,1,2,4,5])
  | 39 => (0x55550000,4,[1,2,3])
  | 40 => (0x3333000033330000,5,[0,2,3,5])
  | 41 => (0x5555000000000000,4,[1,2,3])
  | 42 => (0x22002200220022,4,[2,4,5])
  | 43 => (0x444400004444,4,[2,3,5])
  | 44 => (0xff000000ff0000,4,[0,2,1,5])
  | 45 => (0x44444444,4,[2,3,4])
  | 46 => (0xff00ff00000000,5,[0,1,2,4])
  | 47 => (0xff00ff00,7,[0,1,2,4])
  | 48 => (0xcc00cc00cc00cc,5,[2,0,5,4])
  | 49 => (0xf0f0,4,[0,1,3])
  | 50 => (0xaa000000aa,4,[1,2,5])
  | 51 => (0xcccccccccccccccc,8,[2,3,0,5,4])
  | 52 => (0xaaaaaaaaaaaaaaaa,8,[2,3,5,1,4])
  | 53 => (0xf0000000f00,4,[0,1,5])
  | 54 => (0xff00ff,5,[2,0,1,4])
  | 55 => (0xffff00000000,5,[0,1,2,3])
  | 56 => (0xf000f0,4,[0,1,4])
  | 57 => (0xf000f00,4,[0,1,4])
  | 58 => (0x222200002222,4,[2,3,5])
  | 59 => (0x33330000,4,[0,2,3])
  | 60 => (0x33333333,7,[0,2,3,4])
  | 61 => (0xcccc,4,[0,2,3])
  | 62 => (0xcc000000cc,4,[0,2,5])
  | 63 => (0xf0f00000000,4,[0,1,3])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 64, SliceN false s28_R s28_T (s28_zAt i) := by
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
  · exact s28_S12
  · exact s28_S13
  · exact s28_S14
  · exact s28_S15
  · exact s28_S16
  · exact s28_S17
  · exact s28_S18
  · exact s28_S19
  · exact s28_S20
  · exact s28_S21
  · exact s28_S22
  · exact s28_S23
  · exact s28_S24
  · exact s28_S25
  · exact s28_S26
  · exact s28_S27
  · exact s28_S28
  · exact s28_S29
  · exact s28_S30
  · exact s28_S31
  · exact s28_S32
  · exact s28_S33
  · exact s28_S34
  · exact s28_S35
  · exact s28_S36
  · exact s28_S37
  · exact s28_S38
  · exact s28_S39
  · exact s28_S40
  · exact s28_S41
  · exact s28_S42
  · exact s28_S43
  · exact s28_S44
  · exact s28_S45
  · exact s28_S46
  · exact s28_S47
  · exact s28_S48
  · exact s28_S49
  · exact s28_S50
  · exact s28_S51
  · exact s28_S52
  · exact s28_S53
  · exact s28_S54
  · exact s28_S55
  · exact s28_S56
  · exact s28_S57
  · exact s28_S58
  · exact s28_S59
  · exact s28_S60
  · exact s28_S61
  · exact s28_S62
  · exact s28_S63
def s28_cAt_0 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (0,[])
  | 1 => (1,[])
  | 2 => (2,[])
  | 3 => (3,[])
  | 4 => (4,[])
  | 5 => (5,[])
  | 6 => (6,[])
  | 7 => (5,[(0,0,1),(1,5,2)])
  | 8 => (0,[(1,2,3)])
  | 9 => (7,[])
  | 10 => (8,[])
  | 11 => (9,[])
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
  | 22 => (1,[(0,1,2)])
  | 23 => (20,[])
  | 24 => (21,[])
  | 25 => (0,[(0,1,2)])
  | 26 => (22,[(0,0,1)])
  | 27 => (23,[])
  | 28 => (24,[])
  | 29 => (12,[(0,0,1)])
  | 30 => (0,[(0,1,2),(1,1,2)])
  | 31 => (25,[])
  | 32 => (22,[(0,0,1),(0,4,2)])
  | 33 => (26,[])
  | 34 => (27,[])
  | 35 => (14,[(0,1,2)])
  | 36 => (0,[(1,1,2)])
  | 37 => (9,[(1,1,2)])
  | 38 => (3,[(1,0,1)])
  | 39 => (5,[(1,2,3),(0,0,1)])
  | 40 => (28,[(1,2,3)])
  | 41 => (29,[])
  | 42 => (30,[])
  | 43 => (31,[])
  | 44 => (32,[])
  | 45 => (33,[(0,0,1)])
  | 46 => (23,[(1,1,2)])
  | 47 => (5,[(0,0,1)])
  | 48 => (34,[])
  | 49 => (4,[(0,0,2),(1,5,4)])
  | 50 => (35,[])
  | 51 => (36,[])
  | 52 => (5,[(0,0,1),(1,2,4)])
  | 53 => (37,[])
  | 54 => (38,[])
  | 55 => (36,[(0,0,2),(1,5,4)])
  | 56 => (28,[])
  | 57 => (39,[])
  | 58 => (40,[])
  | 59 => (41,[])
  | 60 => (3,[(1,0,2)])
  | 61 => (42,[])
  | 62 => (36,[(0,0,2),(1,5,4),(0,1,6)])
  | 63 => (13,[(1,1,2),(0,1,2)])
  | _ => (0,[])
def s28_cAt_1 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (43,[])
  | 1 => (44,[])
  | 2 => (13,[(1,1,2)])
  | 3 => (14,[(0,1,3)])
  | 4 => (45,[])
  | 5 => (0,[(1,1,3)])
  | 6 => (36,[(0,0,2),(1,5,4),(0,6,3)])
  | 7 => (5,[(0,0,1),(1,5,4)])
  | 8 => (46,[])
  | 9 => (36,[(0,0,2)])
  | 10 => (4,[(0,0,2)])
  | 11 => (13,[(0,1,2)])
  | 12 => (47,[])
  | 13 => (36,[(0,0,1)])
  | 14 => (4,[(0,0,1)])
  | 15 => (36,[(1,0,2)])
  | 16 => (6,[(1,2,3)])
  | 17 => (48,[])
  | 18 => (15,[(1,0,1),(1,1,3)])
  | 19 => (49,[])
  | 20 => (33,[(0,2,3)])
  | 21 => (50,[])
  | 22 => (51,[(1,0,1)])
  | 23 => (38,[(1,0,1),(1,1,3)])
  | 24 => (20,[(1,1,2)])
  | 25 => (47,[(1,0,1),(1,1,3)])
  | 26 => (6,[(1,2,3),(1,3,4)])
  | 27 => (51,[(1,0,3)])
  | 28 => (9,[(1,1,3)])
  | 29 => (33,[])
  | 30 => (2,[(1,0,1)])
  | 31 => (15,[(1,0,1)])
  | 32 => (36,[(1,0,2),(0,5,1)])
  | 33 => (4,[(1,0,2)])
  | 34 => (6,[(1,2,3),(0,5,0)])
  | 35 => (4,[(1,0,2),(0,5,1)])
  | 36 => (36,[(1,0,2),(0,5,3)])
  | 37 => (52,[(1,1,2)])
  | 38 => (51,[(1,1,3)])
  | 39 => (36,[(1,0,2),(1,1,3)])
  | 40 => (38,[(1,0,1)])
  | 41 => (53,[])
  | 42 => (54,[])
  | 43 => (36,[(1,0,2),(1,1,3),(0,5,6)])
  | 44 => (9,[(1,2,3)])
  | 45 => (15,[(1,0,1),(1,4,3)])
  | 46 => (38,[(1,0,1),(1,5,3)])
  | 47 => (6,[(1,2,3),(1,5,4)])
  | 48 => (4,[(1,1,3)])
  | 49 => (6,[(1,2,3),(0,0,1)])
  | 50 => (4,[(1,0,2),(0,5,3)])
  | 51 => (6,[(0,0,1)])
  | 52 => (6,[(0,0,1),(1,5,4)])
  | 53 => (36,[(1,0,2),(0,5,1),(1,6,3)])
  | 54 => (55,[])
  | 55 => (47,[(1,0,1)])
  | 56 => (9,[(1,1,2),(1,4,3)])
  | 57 => (22,[])
  | 58 => (56,[])
  | 59 => (4,[(1,0,2),(1,1,3)])
  | 60 => (4,[(1,0,2),(1,1,3),(0,5,6)])
  | 61 => (57,[])
  | 62 => (9,[(1,1,3),(1,2,3)])
  | 63 => (14,[(0,0,1)])
  | _ => (0,[])
def s28_cAt_2 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (36,[(1,1,3)])
  | 1 => (20,[(1,2,3)])
  | 2 => (2,[(1,1,3)])
  | 3 => (58,[])
  | 4 => (15,[(1,1,3)])
  | 5 => (4,[(0,1,2)])
  | 6 => (59,[])
  | 7 => (36,[(0,1,2)])
  | 8 => (13,[(0,0,2)])
  | 9 => (22,[(0,1,2)])
  | 10 => (3,[(1,2,3)])
  | 11 => (36,[(1,1,2)])
  | 12 => (33,[(0,0,2)])
  | 13 => (38,[(1,1,3)])
  | 14 => (47,[(1,1,3)])
  | 15 => (60,[(0,0,1)])
  | 16 => (12,[(0,0,2)])
  | 17 => (2,[(1,1,2)])
  | 18 => (20,[(1,0,1)])
  | 19 => (15,[(1,1,2)])
  | 20 => (38,[(1,0,2)])
  | 21 => (3,[(1,1,2)])
  | 22 => (61,[])
  | 23 => (4,[(1,0,1)])
  | 24 => (4,[(1,2,3)])
  | 25 => (60,[])
  | 26 => (62,[])
  | 27 => (13,[(1,0,1)])
  | 28 => (28,[(1,0,2)])
  | 29 => (4,[(1,0,1),(0,5,3)])
  | 30 => (6,[(1,2,4)])
  | 31 => (2,[(1,0,3)])
  | 32 => (15,[(1,0,3)])
  | 33 => (4,[(1,1,2)])
  | 34 => (3,[(1,1,3)])
  | 35 => (15,[(1,0,3),(1,1,3)])
  | 36 => (6,[(0,0,1),(1,2,4),(1,3,4)])
  | 37 => (38,[(1,0,3),(1,1,3)])
  | 38 => (6,[(1,2,4),(1,3,4)])
  | 39 => (60,[(0,1,2)])
  | 40 => (36,[(1,2,3)])
  | 41 => (6,[(0,0,1),(1,2,4)])
  | 42 => (5,[(1,2,3)])
  | 43 => (38,[(1,0,3)])
  | 44 => (5,[(1,2,3),(0,0,5)])
  | 45 => (6,[(1,2,4),(0,5,0)])
  | 46 => (3,[(1,0,3)])
  | 47 => (5,[(1,2,4)])
  | 48 => (5,[(1,2,4),(0,5,0)])
  | 49 => (4,[(1,0,3)])
  | 50 => (9,[(1,0,1)])
  | 51 => (20,[(1,0,3)])
  | 52 => (36,[(1,0,3)])
  | 53 => (12,[(0,1,2)])
  | 54 => (1,[(0,0,2)])
  | 55 => (38,[(1,1,2)])
  | 56 => (15,[(1,2,3)])
  | 57 => (12,[(0,0,3)])
  | 58 => (51,[(1,0,2),(1,1,2)])
  | 59 => (63,[])
  | 60 => (6,[(1,3,4)])
  | 61 => (6,[(0,0,1),(1,3,4)])
  | 62 => (22,[(0,1,2),(0,0,2)])
  | 63 => (5,[(1,2,3),(0,5,1)])
  | _ => (0,[])
def s28_cAt_3 : Nat → Nat × List (Nat × Nat × Nat)
  | 0 => (6,[(1,3,4),(0,0,5)])
  | 1 => (0,[(0,1,3)])
  | 2 => (22,[(0,0,3)])
  | 3 => (4,[(1,1,3),(0,5,0)])
  | 4 => (5,[(1,2,4),(0,5,1)])
  | 5 => (36,[(1,2,3),(0,5,0)])
  | 6 => (4,[(1,2,3),(0,5,0)])
  | 7 => (6,[(0,0,1),(1,5,3)])
  | 8 => (22,[(0,1,3)])
  | 9 => (36,[(0,0,1),(1,2,5)])
  | 10 => (5,[(1,2,3),(1,5,4)])
  | 11 => (5,[(1,3,4)])
  | 12 => (36,[(0,0,3)])
  | 13 => (5,[(1,2,4),(1,3,4)])
  | _ => (0,[])
def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) :=
  match i / 64 with
  | 0 => s28_cAt_0 (i % 64)
  | 1 => s28_cAt_1 (i % 64)
  | 2 => s28_cAt_2 (i % 64)
  | 3 => s28_cAt_3 (i % 64)
  | _ => (0,[])
def s28_cutAt (i : Nat) : CutV := mkCutF false s28_zAt (s28_cAt i)
def s28_kwAt : Nat → KwD
  | 0 => (13,20,12,21,5,28)
  | 1 => (14,48,12,38,5,28)
  | 2 => (38,3,48,7,5,35)
  | 3 => (14,52,12,38,5,28)
  | 4 => (37,50,36,49,33,38)
  | 5 => (28,5,16,13,44,7)
  | 6 => (28,5,20,13,44,7)
  | 7 => (26,33,50,41,10,49)
  | 8 => (7,20,6,21,5,22)
  | 9 => (35,5,33,7,3,37)
  | 10 => (7,50,6,35,19,22)
  | 11 => (7,44,6,13,5,14)
  | 12 => (28,5,20,13,12,21)
  | 13 => (7,9,5,11,19,13)
  | 14 => (28,5,20,13,44,21)
  | 15 => (22,33,50,37,6,49)
  | 16 => (21,56,20,49,17,28)
  | 17 => (22,9,19,13,6,25)
  | 18 => (26,6,19,14,10,22)
  | 19 => (13,19,9,7,5,26)
  | 20 => (22,9,52,11,18,13)
  | 21 => (21,50,20,35,19,22)
  | 22 => (37,6,33,22,5,38)
  | 23 => (38,5,52,7,6,37)
  | 24 => (13,52,12,21,5,28)
  | 25 => (26,33,24,35,18,41)
  | 26 => (13,52,12,37,5,28)
  | 27 => (37,3,33,7,5,35)
  | 28 => (38,19,34,22,6,35)
  | 29 => (22,33,20,35,6,49)
  | 30 => (35,5,33,21,3,37)
  | 31 => (13,19,9,21,5,25)
  | 32 => (14,52,12,38,6,28)
  | _ => (0,0,0,0,0,0)
def s28_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
def s28_t : FTabs := ⟨206, s28_cutAt, [7,11,13,14,21,22,25,26,28,35,37,38,41,42,49], 33, s28_kwAt, 2, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP false s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 33 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s28_st4 (_ : Nat) : List Nat := []
theorem s28_I4 : LevelNF false s28_T 4 0 s28_st4 := by intro j hj; omega
noncomputable def s28_st5 : Nat → List Nat
  | 0 => [sw0,sw1,sw103,sw107,sw26,sw104]
  | _ => []
noncomputable def s28_h5 : Nat → List (List Nat)
  | 0 => [[],[],[],[],[],[],[],[2005],[],[],[],[2011],[],[],[]]
  | _ => []
noncomputable def s28_chk5 (j : Nat) : Bool := stOKF false s28_T s28_t 4 0 s28_st4 (s28_st5 j) (s28_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C5 : ∀ j, 0 ≤ j → j < 1 → s28_chk5 j = true := span_ok (by decide +kernel : span s28_chk5 1 0 = true)
theorem s28_I5 : LevelNF false s28_T 5 1 s28_st5 := levelStepF s28_B s28_W s28_I4 s28_C5
noncomputable def s28_st6 : Nat → List Nat
  | 0 => [sw0,sw103,sw80,sw84,sw104]
  | 1 => [sw0,sw103,sw2,sw9,sw84,sw108,sw104]
  | 2 => [sw0,sw1,sw80,sw5,sw84,sw109]
  | 3 => [sw0,sw1,sw80,sw110,sw84,sw104]
  | 4 => [sw11,sw111,sw5,sw26,sw104]
  | 5 => [sw112,sw103,sw80,sw26,sw104]
  | 6 => [sw0,sw103,sw80,sw26,sw113,sw104,sw114]
  | 7 => [sw0,sw103,sw80,sw113,sw104,sw115]
  | 8 => [sw0,sw1,sw103,sw80,sw26,sw114,sw115]
  | 9 => [sw0,sw1,sw116,sw103,sw80,sw26,sw104]
  | 10 => [sw0,sw1,sw80,sw117,sw118,sw104]
  | _ => []
noncomputable def s28_h6 : Nat → List (List Nat)
  | 0 => [[9,19],[9,19],[9],[9],[19],[2001,2002],[12],[19],[12,19],[12]]
  | 1 => [[58],[],[],[],[9],[],[],[],[],[],[],[2002],[],[19],[],[],[19],[],[],[],[12]]
  | 2 => [[12],[],[],[],[],[],[12],[43],[],[],[],[63],[],[63],[12]]
  | 3 => [[12],[],[],[],[12],[],[],[34],[],[34],[],[34],[],[63],[12]]
  | 4 => [[20],[9],[20],[12],[9],[20],[12],[9],[9],[12]]
  | 5 => [[9],[9],[9],[9],[19,20],[20],[12],[19,20],[12,20],[12]]
  | 6 => [[],[],[],[12],[],[82],[],[],[],[],[],[],[],[],[],[],[2005],[20],[],[12],[]]
  | 7 => [[],[20],[24],[20],[19],[20],[],[2005],[2005],[],[20],[20],[24],[19],[]]
  | 8 => [[],[],[],[],[95],[],[],[],[2005],[],[],[],[],[],[2011],[],[],[],[],[],[20]]
  | 9 => [[],[19],[],[],[],[],[9],[],[],[2005],[],[],[10000],[12],[20],[],[],[2011],[],[],[]]
  | 10 => [[],[34],[],[],[],[34],[],[],[],[34],[34],[34],[],[],[]]
  | _ => []
noncomputable def s28_chk6 (j : Nat) : Bool := stOKF false s28_T s28_t 5 1 s28_st5 (s28_st6 j) (s28_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6 : ∀ j, 0 ≤ j → j < 11 → s28_chk6 j = true := span_ok (by decide +kernel : span s28_chk6 11 0 = true)
theorem s28_I6 : LevelNF false s28_T 6 11 s28_st6 := levelStepF s28_B s28_W s28_I5 s28_C6
noncomputable def s28_st7 : Nat → List Nat
  | 0 => [sw0,sw1,sw80,sw119,sw5,sw26,sw104]
  | 1 => [sw0,sw1,sw80,sw5,sw84,sw104,sw115]
  | 2 => [sw0,sw11,sw2,sw9,sw84,sw120]
  | 3 => [sw0,sw11,sw80,sw5,sw84,sw104]
  | 4 => [sw0,sw103,sw2,sw9,sw84,sw104]
  | 5 => [sw0,sw11,sw2,sw9,sw84,sw121]
  | 6 => [sw0,sw1,sw80,sw119,sw5,sw84,sw104]
  | 7 => [sw0,sw1,sw80,sw5,sw84,sw104,sw122]
  | 8 => [sw0,sw1,sw2,sw9,sw5,sw84,sw109]
  | 9 => [sw0,sw1,sw2,sw9,sw110,sw84,sw104]
  | 10 => [sw0,sw11,sw123,sw5,sw26,sw104]
  | 11 => [sw18,sw0,sw103,sw80,sw26,sw104]
  | 12 => [sw0,sw1,sw123,sw5,sw26,sw124,sw104]
  | 13 => [sw0,sw1,sw123,sw5,sw26,sw104,sw125]
  | 14 => [sw0,sw1,sw123,sw5,sw26,sw104,sw115]
  | 15 => [sw11,sw2,sw111,sw9,sw26,sw104]
  | 16 => [sw112,sw11,sw2,sw9,sw26,sw120]
  | 17 => [sw112,sw11,sw80,sw5,sw26,sw104]
  | 18 => [sw112,sw103,sw2,sw9,sw26,sw104]
  | 19 => [sw0,sw103,sw80,sw5,sw26,sw113,sw104]
  | 20 => [sw0,sw103,sw80,sw26,sw113,sw104]
  | 21 => [sw0,sw11,sw80,sw5,sw113,sw104,sw115]
  | 22 => [sw0,sw103,sw2,sw9,sw26,sw113,sw104,sw114]
  | 23 => [sw0,sw103,sw2,sw9,sw113,sw104,sw115]
  | 24 => [sw0,sw1,sw2,sw9,sw26,sw126]
  | 25 => [sw0,sw1,sw80,sw127,sw5,sw26,sw104]
  | 26 => [sw0,sw1,sw80,sw127,sw26,sw104]
  | 27 => [sw0,sw1,sw11,sw128,sw5,sw26]
  | 28 => [sw0,sw1,sw103,sw129,sw80,sw26]
  | 29 => [sw0,sw1,sw80,sw130,sw26,sw104]
  | 30 => [sw0,sw1,sw131,sw2,sw9,sw26,sw132]
  | 31 => [sw40,sw0,sw1,sw103,sw80,sw26,sw104]
  | 32 => [sw0,sw1,sw80,sw5,sw26,sw133,sw104]
  | 33 => [sw0,sw1,sw103,sw80,sw26,sw133,sw104]
  | 34 => [sw0,sw1,sw103,sw80,sw26,sw104,sw114]
  | 35 => [sw0,sw1,sw103,sw80,sw26,sw104,sw115]
  | 36 => [sw0,sw1,sw103,sw2,sw9,sw133,sw104,sw115]
  | 37 => [sw0,sw1,sw103,sw2,sw9,sw26,sw114,sw115]
  | 38 => [sw0,sw1,sw116,sw103,sw2,sw9,sw26,sw104]
  | 39 => [sw0,sw1,sw134,sw135,sw2,sw9,sw26]
  | 40 => [sw0,sw1,sw2,sw136,sw9,sw137,sw115]
  | 41 => [sw0,sw1,sw2,sw138,sw9,sw113,sw115]
  | 42 => [sw0,sw1,sw80,sw139,sw5,sw113,sw104]
  | 43 => [sw0,sw1,sw80,sw117,sw5,sw140,sw113,sw104]
  | 44 => [sw0,sw1,sw2,sw9,sw139,sw117,sw113,sw104]
  | 45 => [sw0,sw1,sw80,sw141,sw26,sw104]
  | 46 => [sw0,sw1,sw111,sw5,sw26,sw113,sw104]
  | 47 => [sw0,sw1,sw2,sw111,sw9,sw113,sw104,sw115]
  | 48 => [sw0,sw1,sw111,sw5,sw26,sw104]
  | 49 => [sw0,sw1,sw80,sw5,sw118,sw113,sw104]
  | 50 => [sw40,sw0,sw86,sw80,sw26,sw113,sw104]
  | 51 => [sw40,sw0,sw1,sw80,sw117,sw26,sw104]
  | 52 => [sw0,sw1,sw80,sw142,sw26,sw104]
  | 53 => [sw0,sw143,sw2,sw9,sw5,sw118,sw113,sw104]
  | 54 => [sw0,sw1,sw2,sw9,sw117,sw118,sw104]
  | 55 => [sw0,sw1,sw80,sw5,sw26,sw144,sw104]
  | 56 => [sw0,sw1,sw145,sw5,sw26,sw104]
  | 57 => [sw146,sw1,sw147,sw2,sw9,sw26]
  | 58 => [sw146,sw0,sw1,sw2,sw9,sw148]
  | 59 => [sw40,sw0,sw86,sw143,sw80,sw26,sw104]
  | 60 => [sw0,sw1,sw149,sw5,sw26,sw104]
  | _ => []
noncomputable def s28_h7 : Nat → List (List Nat)
  | 0 => [[],[],[9],[],[9],[],[],[18,13],[],[31],[],[4,32],[],[32],[32],[],[2,9],[12,2000,33],[9],[12],[12]]
  | 1 => [[12],[],[],[],[12],[9,12],[],[12],[14],[],[18,24],[],[],[26],[18,26],[],[12],[12],[12],[9,12],[]]
  | 2 => [[],[12,19],[12,19],[12,35],[12,15],[18,19],[19],[19],[15,19],[18,12],[18,19],[15],[21,12],[15],[15]]
  | 3 => [[],[9,19],[9],[9],[9],[18,19],[9,19,10000],[19],[12],[],[18,19],[12,19],[9],[9],[12]]
  | 4 => [[9,37],[9],[9],[9],[9],[19,31],[9],[2003,10064],[12],[9,19,10000],[19,31],[12],[9],[9],[12]]
  | 5 => [[],[18,19],[19],[19,41],[15],[18,19],[19],[19],[15,19],[18,19],[18,19],[15],[41],[15],[15]]
  | 6 => [[9],[],[9],[],[9],[],[],[18,24],[9],[31],[],[18,62],[],[62],[62],[],[],[12,2000,10128],[9],[12],[12]]
  | 7 => [[12],[],[],[],[12],[9,12],[],[12],[34],[],[18,24],[],[],[34],[18,34],[],[12],[12,34,10192],[12],[],[]]
  | 8 => [[12],[],[],[12],[],[],[],[],[15,12],[43],[],[43,12,10128],[],[],[],[],[],[],[41,12],[66],[12]]
  | 9 => [[12],[],[],[1,3],[],[12],[],[],[0,23],[43],[],[34,12,10192],[15,21],[],[43],[12],[],[12],[9,12],[9,66],[12]]
  | 10 => [[],[9,19],[9],[9],[9],[18,19],[9],[19],[12],[9],[18,19],[12],[9],[9],[12]]
  | 11 => [[],[9],[9,19],[9,20,10000],[9],[9,19],[9,19],[9],[9],[19],[20],[12],[19],[12,19],[12]]
  | 12 => [[19],[19],[],[19],[9,19],[],[18],[18],[18],[18],[],[18],[18],[],[],[26],[2004,9],[],[],[],[12,63]]
  | 13 => [[12],[12],[],[],[12],[9,12],[18],[12],[],[],[18],[12],[18],[],[],[],[12],[12],[],[20,63],[]]
  | 14 => [[12],[],[],[],[12],[9,12],[],[12],[43],[],[18,24],[12],[],[],[18,63],[],[12],[12],[],[],[]]
  | 15 => [[19,20],[20],[20],[20],[12,20],[19,20],[19,9,20,10256],[19,20],[12,20],[22],[20],[12,35],[20],[12],[12,20]]
  | 16 => [[],[12,20],[12],[12,20,35],[12,35],[19],[20],[20],[20],[19,12],[19,20],[19,20],[20],[35],[20]]
  | 17 => [[],[9,20,10256],[9],[9],[9],[19],[9,20,10320],[20],[12],[],[19,20],[12,20],[9],[9],[12]]
  | 18 => [[9],[9],[9],[9],[9],[20,37],[9],[20,37],[12],[9,20,10320],[20],[12],[9],[9],[12]]
  | 19 => [[19],[20],[20],[19],[9,24],[],[20],[],[20],[13],[],[],[20],[20],[20],[20],[24],[82],[],[82],[]]
  | 20 => [[20],[19,20],[20],[20,24,10320],[20],[19,20],[20],[24],[82,10384],[19,20],[19,20],[19,20],[],[20,10448],[24]]
  | 21 => [[],[20],[],[24],[20],[19],[20],[20,82,10448],[14],[20],[20,83],[],[],[20],[20],[],[82],[82],[24],[19],[]]
  | 22 => [[],[],[],[],[12],[],[82],[],[],[],[],[],[],[10384],[],[],[],[],[],[],[],[],[],[2006],[20],[],[12],[]]
  | 23 => [[11],[],[],[88],[37],[19],[],[],[42],[2006],[2006,44],[20,85,10448],[],[82],[],[],[89],[],[82],[38],[]]
  | 24 => [[19],[19],[19],[19],[19],[19],[19],[19],[19],[19],[19],[19],[20],[28],[20]]
  | 25 => [[],[19],[2,19],[19],[],[],[19],[2,19],[19],[],[],[4,19],[],[19],[19],[],[2,20],[12,33],[20],[109],[]]
  | 26 => [[19],[19],[19],[19],[19],[19],[19],[19],[19],[19],[19],[19],[20],[109,2007],[20]]
  | 27 => [[12],[],[12,19],[12],[12,19],[],[19],[19],[19,20],[19,53],[19,95],[19,20],[95],[20],[20]]
  | 28 => [[12,19],[12,19],[12],[12,19],[12,19],[19],[12,19],[19],[19,20],[12,95],[19],[20],[12,19],[12,20],[19]]
  | 29 => [[12,19],[12,19],[12,19],[12,19],[12],[19],[19],[19],[12,19],[19],[19],[12,19],[20],[12,33],[12,20]]
  | 30 => [[],[20],[],[],[20],[15,19],[],[],[],[24],[15,24],[20],[50],[20],[],[],[20],[19,20],[59],[61,59],[]]
  | 31 => [[],[9,19],[],[9,19],[9,20],[9,12],[9],[19],[19],[],[9],[2],[19],[20],[],[19],[],[],[],[19],[]]
  | 32 => [[],[20],[],[],[2,19],[],[20],[],[],[2,24],[],[],[20],[4,20],[20],[20],[19,20],[],[],[34],[12,33]]
  | 33 => [[20],[],[20],[],[9,19],[],[],[20],[20],[19,24],[],[20],[20],[],[],[20],[19,20],[20],[],[2010],[12,2007]]
  | 34 => [[12],[],[117],[],[],[9,95],[],[117],[10384],[],[19,95],[117],[],[95],[],[],[117],[19,117],[10512],[20,2007],[]]
  | 35 => [[12],[],[20],[],[20],[9,19],[],[20],[24,10448],[],[19,24],[20],[2010],[10512],[10576,2007],[],[20],[19,20],[],[],[]]
  | 36 => [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[28],[2013],[2010],[],[],[],[],[],[],[],[12],[]]
  | 37 => [[],[],[],[],[],[95],[],[],[],[],[2006],[],[],[],[],[28],[],[2011],[10512],[],[],[],[],[],[],[],[],[20]]
  | 38 => [[],[19],[],[],[],[],[],[9],[],[],[],[2006],[],[],[31],[9],[12],[20],[],[],[2013],[2011],[10576],[],[],[],[],[]]
  | 39 => [[15],[],[],[],[],[],[],[],[],[],[59],[15],[106],[61],[59],[19],[53],[59],[],[],[]]
  | 40 => [[44],[],[],[],[57],[],[],[14],[],[],[44],[],[],[13],[],[],[42,59],[17],[],[44],[11]]
  | 41 => [[44],[],[15],[],[],[],[],[],[],[],[44],[13],[],[],[],[45],[106,42],[11],[],[44],[17]]
  | 42 => [[19],[19],[14],[19],[9],[],[19],[18],[19],[],[],[19],[],[19],[19],[],[31],[63],[2022],[163],[]]
  | 43 => [[],[],[],[],[],[],[],[],[19],[],[],[],[],[],[],[],[],[],[],[31],[],[],[2022],[24],[],[31],[],[]]
  | 44 => [[],[],[],[],[],[],[],[],[],[],[19],[],[],[2022],[],[],[],[],[],[],[],[],[31],[],[],[],[],[]]
  | 45 => [[12,19],[12,19],[12,19],[12,19],[12,19],[19],[19],[19],[12,19],[19],[19],[12,19],[20],[12,33],[12,20]]
  | 46 => [[20,24],[],[2026],[19],[9,19],[],[24],[2026],[19],[],[],[2004],[2027],[26],[],[24],[2026],[],[],[2026],[12,24]]
  | 47 => [[24],[],[],[],[],[],[],[],[14],[],[],[],[19],[],[2026],[],[],[],[],[11],[43],[15],[],[],[],[],[12],[]]
  | 48 => [[9,24,10256],[9],[9],[9],[9],[19,24],[9],[19,24],[12],[9],[20,26],[12],[9],[9],[12]]
  | 49 => [[20],[34],[],[14],[9],[],[34],[163],[18],[],[],[],[34],[34],[34],[19],[163,34,10640],[],[9,18],[34],[34]]
  | 50 => [[],[20,19],[19],[2028],[2023],[],[19],[19],[19],[9,2026],[43],[19],[19],[],[],[19],[19],[19],[],[132],[12]]
  | 51 => [[],[2028,24],[190],[19,24],[2028,10640],[43],[],[190],[],[],[43],[190],[2],[],[],[190],[190],[190],[],[],[]]
  | 52 => [[24],[24],[2028,2029],[24],[33],[24],[24],[24],[24],[24],[24],[24],[24],[33],[24]]
  | 53 => [[],[],[],[],[],[],[],[],[],[37],[],[9],[],[2028],[],[],[],[],[],[],[],[],[38],[2029],[],[9],[],[]]
  | 54 => [[],[],[],[1],[],[],[],[],[37],[],[],[34,65,10640],[],[],[],[],[],[],[9],[28],[]]
  | 55 => [[],[],[],[9],[9],[],[],[],[24],[18,24],[],[],[24],[4,24],[24],[9],[9],[],[],[12],[12]]
  | 56 => [[9,24],[9],[9],[9],[9],[19,24],[9],[19,24],[12],[9],[24,2025],[12],[9],[9],[12]]
  | 57 => [[15],[],[19],[53],[20],[15],[15],[15],[15],[19],[19],[19],[19],[19],[20]]
  | 58 => [[],[15,53],[19],[53],[53],[15],[19],[19],[19],[15],[15],[15],[19],[19],[57]]
  | 59 => [[],[19],[],[19],[9],[12],[19],[2],[19],[],[9],[],[19],[],[],[19],[2023],[12],[],[19],[]]
  | 60 => [[9],[9],[9],[9,83],[9],[2007],[9],[20,83],[12],[9],[20,83],[12],[9],[9],[12]]
  | _ => []
noncomputable def s28_chk7 (j : Nat) : Bool := stOKF false s28_T s28_t 6 11 s28_st6 (s28_st7 j) (s28_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7_0 : ∀ j, 0 ≤ j → j < 32 → s28_chk7 j = true := span_ok (by decide +kernel : span s28_chk7 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7_1 : ∀ j, 32 ≤ j → j < 61 → s28_chk7 j = true := span_ok (by decide +kernel : span s28_chk7 29 32 = true)
private theorem s28_C7 : ∀ j, 0 ≤ j → j < 61 → s28_chk7 j = true := (range_split s28_C7_0 s28_C7_1)
theorem s28_I7 : LevelNF false s28_T 7 61 s28_st7 := levelStepF s28_B s28_W s28_I6 s28_C7
noncomputable def s28_st8_0 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26,sw84,sw120]
  | 1 => [sw0,sw1,sw80,sw5,sw26,sw84,sw104]
  | 2 => [sw0,sw1,sw80,sw2,sw9,sw84,sw104,sw115]
  | 3 => [sw0,sw1,sw2,sw9,sw119,sw5,sw26,sw104]
  | 4 => [sw0,sw1,sw2,sw9,sw119,sw26,sw104]
  | 5 => [sw0,sw1,sw2,sw9,sw5,sw84,sw104,sw115]
  | 6 => [sw0,sw1,sw2,sw9,sw150,sw26,sw84,sw104]
  | 7 => [sw0,sw1,sw2,sw9,sw26,sw84,sw121]
  | 8 => [sw0,sw1,sw2,sw9,sw26,sw151,sw104]
  | 9 => [sw0,sw11,sw80,sw2,sw9,sw84,sw104]
  | 10 => [sw0,sw11,sw2,sw9,sw5,sw84,sw104]
  | 11 => [sw0,sw11,sw152,sw2,sw9,sw84,sw104]
  | 12 => [sw0,sw11,sw2,sw9,sw84,sw153,sw104]
  | 13 => [sw0,sw1,sw2,sw9,sw84,sw120]
  | 14 => [sw0,sw1,sw80,sw5,sw84,sw104]
  | 15 => [sw0,sw1,sw80,sw2,sw9,sw84,sw104,sw122]
  | 16 => [sw0,sw1,sw2,sw9,sw119,sw5,sw84,sw104]
  | 17 => [sw0,sw1,sw2,sw9,sw119,sw84,sw104]
  | 18 => [sw0,sw1,sw2,sw9,sw5,sw84,sw104,sw122]
  | 19 => [sw0,sw1,sw2,sw9,sw150,sw84,sw104]
  | 20 => [sw0,sw1,sw2,sw9,sw84,sw121]
  | 21 => [sw0,sw1,sw152,sw2,sw9,sw84,sw104,sw137]
  | 22 => [sw0,sw1,sw2,sw9,sw151,sw84,sw104]
  | 23 => [sw0,sw1,sw80,sw5,sw26,sw104,sw154]
  | 24 => [sw0,sw11,sw2,sw123,sw9,sw26,sw104]
  | 25 => [sw18,sw0,sw11,sw2,sw9,sw26,sw120]
  | 26 => [sw18,sw0,sw11,sw80,sw5,sw26,sw104]
  | 27 => [sw18,sw0,sw103,sw2,sw9,sw26,sw104]
  | 28 => [sw0,sw1,sw123,sw5,sw26,sw104]
  | 29 => [sw0,sw1,sw2,sw123,sw9,sw26,sw124,sw104]
  | 30 => [sw0,sw1,sw2,sw123,sw9,sw26,sw104,sw125]
  | 31 => [sw0,sw1,sw2,sw123,sw9,sw26,sw104,sw115]
  | 32 => [sw18,sw0,sw1,sw80,sw5,sw26,sw104,sw115]
  | 33 => [sw112,sw11,sw80,sw2,sw9,sw26,sw104]
  | 34 => [sw112,sw11,sw2,sw9,sw5,sw26,sw104]
  | 35 => [sw0,sw11,sw2,sw9,sw113,sw75,sw104]
  | 36 => [sw0,sw11,sw2,sw9,sw26,sw113,sw120]
  | 37 => [sw0,sw11,sw80,sw5,sw26,sw113,sw104]
  | 38 => [sw0,sw11,sw80,sw2,sw9,sw113,sw104,sw115]
  | 39 => [sw0,sw103,sw2,sw9,sw5,sw26,sw113,sw104]
  | 40 => [sw0,sw103,sw2,sw9,sw26,sw113,sw104]
  | 41 => [sw0,sw11,sw2,sw9,sw5,sw113,sw104,sw115]
  | 42 => [sw0,sw11,sw2,sw9,sw113,sw155,sw115]
  | 43 => [sw0,sw1,sw64,sw156,sw9,sw26,sw104]
  | 44 => [sw0,sw1,sw103,sw2,sw9,sw26,sw104]
  | 45 => [sw0,sw1,sw64,sw135,sw2,sw9,sw26,sw104]
  | 46 => [sw0,sw1,sw2,sw9,sw26,sw157,sw120]
  | 47 => [sw0,sw1,sw80,sw5,sw26,sw157,sw104]
  | 48 => [sw0,sw1,sw2,sw9,sw127,sw5,sw26,sw104]
  | 49 => [sw0,sw1,sw2,sw9,sw127,sw26,sw104]
  | 50 => [sw0,sw1,sw2,sw9,sw26,sw158,sw104]
  | 51 => [sw0,sw1,sw11,sw2,sw128,sw9,sw26]
  | 52 => [sw0,sw1,sw129,sw11,sw80,sw5,sw26]
  | 53 => [sw0,sw1,sw103,sw129,sw2,sw9,sw26]
  | 54 => [sw0,sw1,sw80,sw5,sw26,sw104,sw159]
  | 55 => [sw0,sw1,sw2,sw9,sw130,sw26,sw104]
  | 56 => [sw0,sw1,sw131,sw11,sw2,sw9,sw26,sw104]
  | 57 => [sw0,sw1,sw131,sw2,sw9,sw26,sw104]
  | 58 => [sw146,sw0,sw1,sw11,sw2,sw9,sw26,sw120]
  | 59 => [sw0,sw1,sw131,sw11,sw2,sw9,sw26,sw120]
  | 60 => [sw0,sw1,sw131,sw11,sw2,sw9,sw26]
  | 61 => [sw0,sw1,sw131,sw2,sw9,sw26,sw120]
  | 62 => [sw0,sw1,sw131,sw2,sw9,sw26]
  | 63 => [sw40,sw0,sw1,sw11,sw80,sw5,sw26,sw104]
  | _ => []
noncomputable def s28_st8_1 : Nat → List Nat
  | 0 => [sw0,sw1,sw103,sw11,sw80,sw5,sw26,sw104]
  | 1 => [sw0,sw1,sw103,sw11,sw80,sw26,sw104]
  | 2 => [sw0,sw1,sw103,sw80,sw5,sw26,sw104]
  | 3 => [sw0,sw1,sw103,sw80,sw26,sw104]
  | 4 => [sw0,sw1,sw11,sw80,sw5,sw26,sw104,sw115]
  | 5 => [sw40,sw0,sw1,sw103,sw2,sw9,sw26,sw104]
  | 6 => [sw0,sw1,sw2,sw9,sw5,sw26,sw133,sw104]
  | 7 => [sw0,sw1,sw103,sw2,sw9,sw26,sw133,sw104]
  | 8 => [sw0,sw1,sw103,sw2,sw9,sw26,sw104,sw114]
  | 9 => [sw0,sw1,sw103,sw2,sw9,sw26,sw104,sw115]
  | 10 => [sw0,sw1,sw160,sw2,sw9,sw26,sw104]
  | 11 => [sw0,sw1,sw161,sw11,sw2,sw9,sw26,sw104]
  | 12 => [sw0,sw1,sw161,sw2,sw9,sw26,sw104]
  | 13 => [sw0,sw1,sw162,sw2,sw9,sw26,sw104]
  | 14 => [sw0,sw1,sw134,sw11,sw2,sw9,sw26,sw137]
  | 15 => [sw0,sw1,sw134,sw2,sw9,sw26,sw163,sw104]
  | 16 => [sw0,sw1,sw134,sw2,sw9,sw26,sw137]
  | 17 => [sw0,sw1,sw134,sw2,sw9,sw26,sw115]
  | 18 => [sw0,sw1,sw164,sw2,sw9,sw26,sw104]
  | 19 => [sw0,sw1,sw2,sw165,sw9,sw26,sw104]
  | 20 => [sw0,sw1,sw2,sw3,sw9,sw166,sw104,sw115]
  | 21 => [sw0,sw1,sw2,sw9,sw30,sw137,sw115]
  | 22 => [sw0,sw1,sw167,sw2,sw9,sw26,sw168,sw104]
  | 23 => [sw0,sw1,sw167,sw2,sw9,sw26,sw104,sw169]
  | 24 => [sw0,sw1,sw167,sw2,sw9,sw26,sw104,sw115]
  | 25 => [sw0,sw1,sw2,sw170,sw9,sw26,sw113,sw104]
  | 26 => [sw0,sw1,sw171,sw2,sw9,sw26,sw104,sw137]
  | 27 => [sw0,sw1,sw2,sw57,sw9,sw26,sw172,sw104]
  | 28 => [sw0,sw1,sw2,sw57,sw9,sw26,sw104,sw173]
  | 29 => [sw0,sw1,sw2,sw57,sw9,sw26,sw104,sw115]
  | 30 => [sw0,sw1,sw2,sw174,sw9,sw26,sw104]
  | 31 => [sw0,sw1,sw2,sw175,sw9,sw26,sw104]
  | 32 => [sw0,sw1,sw2,sw136,sw9,sw113,sw104,sw115]
  | 33 => [sw0,sw1,sw2,sw136,sw9,sw176,sw26,sw104]
  | 34 => [sw0,sw1,sw2,sw136,sw9,sw26,sw104,sw177]
  | 35 => [sw0,sw1,sw2,sw136,sw9,sw26,sw104,sw137]
  | 36 => [sw0,sw1,sw2,sw136,sw9,sw104,sw115]
  | 37 => [sw0,sw1,sw2,sw138,sw9,sw26,sw113,sw104]
  | 38 => [sw0,sw1,sw2,sw41,sw9,sw113,sw137,sw115]
  | 39 => [sw0,sw1,sw2,sw178,sw9,sw26,sw104]
  | 40 => [sw0,sw1,sw2,sw179,sw9,sw26,sw104]
  | 41 => [sw0,sw1,sw2,sw138,sw180,sw9,sw26,sw104]
  | 42 => [sw0,sw1,sw2,sw138,sw9,sw26,sw181,sw104]
  | 43 => [sw0,sw1,sw2,sw138,sw9,sw26,sw115]
  | 44 => [sw0,sw1,sw2,sw182,sw9,sw183,sw26,sw104]
  | 45 => [sw0,sw1,sw2,sw182,sw9,sw26,sw104,sw184]
  | 46 => [sw0,sw1,sw2,sw182,sw9,sw26,sw104,sw137]
  | 47 => [sw0,sw1,sw2,sw9,sw140,sw113,sw120]
  | 48 => [sw0,sw1,sw80,sw5,sw140,sw113,sw104]
  | 49 => [sw0,sw1,sw2,sw9,sw139,sw5,sw113,sw104]
  | 50 => [sw0,sw1,sw2,sw9,sw139,sw113,sw104]
  | 51 => [sw0,sw1,sw2,sw9,sw117,sw5,sw140,sw113,sw104]
  | 52 => [sw0,sw1,sw2,sw9,sw185,sw140,sw113,sw104]
  | 53 => [sw0,sw1,sw80,sw5,sw26,sw140,sw104,sw186]
  | 54 => [sw0,sw1,sw2,sw9,sw26,sw187,sw104]
  | 55 => [sw0,sw1,sw2,sw9,sw26,sw187,sw120]
  | 56 => [sw40,sw0,sw1,sw80,sw5,sw26,sw140,sw104]
  | 57 => [sw0,sw1,sw80,sw139,sw5,sw26,sw140,sw104]
  | 58 => [sw0,sw1,sw80,sw139,sw5,sw26,sw104]
  | 59 => [sw0,sw1,sw80,sw5,sw26,sw104,sw188]
  | 60 => [sw0,sw1,sw2,sw9,sw139,sw26,sw104,sw189]
  | 61 => [sw0,sw1,sw2,sw9,sw26,sw190,sw104]
  | 62 => [sw0,sw1,sw2,sw9,sw141,sw26,sw104]
  | 63 => [sw0,sw1,sw191,sw9,sw192,sw26,sw104]
  | _ => []
noncomputable def s28_st8_2 : Nat → List Nat
  | 0 => [sw0,sw1,sw80,sw5,sw26,sw113,sw104,sw193]
  | 1 => [sw0,sw1,sw194,sw2,sw9,sw26,sw104]
  | 2 => [sw0,sw1,sw195,sw2,sw9,sw26,sw104]
  | 3 => [sw0,sw1,sw196,sw2,sw9,sw26,sw104]
  | 4 => [sw0,sw1,sw197,sw2,sw9,sw26,sw104]
  | 5 => [sw0,sw1,sw2,sw198,sw9,sw26,sw104]
  | 6 => [sw0,sw1,sw2,sw199,sw9,sw26,sw200,sw104]
  | 7 => [sw0,sw1,sw2,sw201,sw9,sw202,sw26,sw113,sw104]
  | 8 => [sw0,sw1,sw2,sw201,sw9,sw84,sw113,sw104]
  | 9 => [sw0,sw1,sw203,sw201,sw9,sw26,sw104]
  | 10 => [sw0,sw1,sw2,sw111,sw9,sw26,sw113,sw104]
  | 11 => [sw112,sw0,sw1,sw80,sw5,sw26,sw113,sw104]
  | 12 => [sw112,sw0,sw1,sw80,sw2,sw9,sw113,sw104,sw115]
  | 13 => [sw112,sw0,sw1,sw203,sw2,sw9,sw104,sw115]
  | 14 => [sw0,sw1,sw2,sw111,sw9,sw26,sw104]
  | 15 => [sw112,sw0,sw1,sw2,sw9,sw26,sw120]
  | 16 => [sw112,sw0,sw1,sw80,sw5,sw26,sw104]
  | 17 => [sw0,sw1,sw2,sw9,sw26,sw204,sw104]
  | 18 => [sw0,sw1,sw2,sw9,sw26,sw204,sw120]
  | 19 => [sw40,sw0,sw1,sw80,sw5,sw26,sw113,sw104]
  | 20 => [sw0,sw86,sw80,sw5,sw26,sw113,sw104]
  | 21 => [sw0,sw1,sw80,sw117,sw5,sw26,sw113,sw104]
  | 22 => [sw0,sw1,sw80,sw117,sw5,sw26,sw104]
  | 23 => [sw0,sw1,sw80,sw5,sw113,sw104,sw115]
  | 24 => [sw0,sw1,sw80,sw5,sw26,sw104,sw205]
  | 25 => [sw40,sw0,sw143,sw2,sw9,sw5,sw26,sw113,sw104]
  | 26 => [sw40,sw0,sw1,sw2,sw9,sw5,sw118,sw113,sw104]
  | 27 => [sw0,sw1,sw2,sw9,sw5,sw118,sw113,sw104]
  | 28 => [sw40,sw0,sw86,sw2,sw9,sw26,sw113,sw104]
  | 29 => [sw40,sw0,sw1,sw2,sw9,sw117,sw26,sw113,sw104]
  | 30 => [sw40,sw0,sw1,sw2,sw9,sw117,sw26,sw104]
  | 31 => [sw0,sw1,sw2,sw9,sw117,sw113,sw104,sw115]
  | 32 => [sw0,sw1,sw2,sw9,sw117,sw26,sw104,sw206]
  | 33 => [sw207,sw1,sw2,sw9,sw26,sw113,sw104]
  | 34 => [sw0,sw1,sw2,sw9,sw26,sw208,sw104]
  | 35 => [sw0,sw1,sw2,sw9,sw142,sw26,sw104]
  | 36 => [sw0,sw1,sw203,sw9,sw185,sw26,sw104]
  | 37 => [sw0,sw1,sw203,sw2,sw9,sw113,sw137,sw115]
  | 38 => [sw209,sw0,sw1,sw2,sw9,sw113,sw115]
  | 39 => [sw0,sw1,sw2,sw9,sw210,sw113,sw115]
  | 40 => [sw0,sw1,sw2,sw9,sw210,sw115]
  | 41 => [sw0,sw1,sw80,sw2,sw9,sw26,sw144,sw104]
  | 42 => [sw0,sw1,sw2,sw9,sw5,sw26,sw144,sw104]
  | 43 => [sw0,sw1,sw2,sw145,sw9,sw26,sw104]
  | 44 => [sw211,sw0,sw1,sw80,sw5,sw26,sw104]
  | 45 => [sw146,sw0,sw1,sw212,sw2,sw9,sw26,sw120]
  | 46 => [sw0,sw1,sw212,sw2,sw9,sw26,sw120]
  | 47 => [sw0,sw1,sw2,sw9,sw26,sw213,sw120]
  | 48 => [sw146,sw0,sw214,sw1,sw2,sw9,sw26]
  | 49 => [sw0,sw1,sw147,sw2,sw9,sw26,sw120]
  | 50 => [sw0,sw1,sw2,sw9,sw26,sw148,sw120]
  | 51 => [sw0,sw1,sw2,sw9,sw148,sw120]
  | 52 => [sw40,sw0,sw1,sw143,sw80,sw5,sw26,sw104]
  | 53 => [sw0,sw1,sw143,sw80,sw5,sw26,sw104]
  | 54 => [sw40,sw0,sw1,sw80,sw5,sw26,sw118,sw104]
  | 55 => [sw0,sw1,sw80,sw5,sw26,sw118,sw104]
  | 56 => [sw40,sw0,sw86,sw1,sw80,sw26,sw104]
  | 57 => [sw0,sw1,sw215,sw80,sw5,sw26,sw104]
  | 58 => [sw0,sw1,sw80,sw5,sw26,sw216,sw104]
  | 59 => [sw217,sw0,sw1,sw80,sw5,sw26,sw104]
  | 60 => [sw0,sw1,sw2,sw149,sw9,sw26,sw104]
  | 61 => [sw0,sw1,sw143,sw2,sw9,sw5,sw26,sw118,sw104]
  | 62 => [sw40,sw0,sw86,sw143,sw2,sw9,sw26,sw104]
  | 63 => [sw0,sw86,sw143,sw2,sw9,sw26,sw104]
  | _ => []
noncomputable def s28_st8_3 : Nat → List Nat
  | 0 => [sw40,sw0,sw86,sw1,sw2,sw9,sw26,sw118,sw104]
  | 1 => [sw40,sw1,sw215,sw2,sw9,sw26,sw104]
  | 2 => [sw0,sw218,sw219,sw2,sw9,sw26,sw104]
  | 3 => [sw0,sw1,sw220,sw2,sw9,sw26,sw221,sw104]
  | 4 => [sw209,sw1,sw222,sw2,sw9,sw26,sw104]
  | 5 => [sw0,sw1,sw220,sw2,sw9,sw26,sw223,sw104]
  | _ => []
noncomputable def s28_st8 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s28_st8_0 (i % 64)
  | 1 => s28_st8_1 (i % 64)
  | 2 => s28_st8_2 (i % 64)
  | 3 => s28_st8_3 (i % 64)
  | _ => []
noncomputable def s28_h8_0 : Nat → List (List Nat)
  | 0 => [[15,20],[18,19],[21,19],[20,26,19],[26],[15],[15],[15],[15],[15],[15],[18,26],[18,20,26],[18,26],[15],[20,21,26,28],[21,28],[15],[],[15],[15]]
  | 1 => [[9,19,20],[9,19],[9],[9,19],[9,19],[9,12],[18],[18,30],[18,24,30],[18,24],[12,24],[],[18,20,26],[18,26],[12,26],[20,26,9],[2000,10000,2],[12],[],[12,26,10064],[12,34,33]]
  | 2 => [[20],[12,11],[],[],[],[35],[9,19],[15,23],[],[],[14],[],[18,24],[],[],[26,27],[12,26,15],[18,26,15],[26,12,10064],[],[26],[18,26],[],[29],[21,9],[34],[18,17,34],[]]
  | 3 => [[],[],[],[9],[9],[9],[],[],[],[18,13],[31],[31],[],[31,9,10000],[18,2],[],[31],[],[4,9],[],[9],[],[],[2,9],[12,2000,40],[32,9],[12],[12]]
  | 4 => [[9,41],[9,31],[9],[9,41],[9,41],[9,12],[31],[31,9],[31,41,5],[31,41,42],[12,42],[32,9],[32,31],[32,31],[12,31],[41,9],[32,9],[12],[32,41,0],[12,41,15],[12,41]]
  | 5 => [[12],[],[],[12],[],[12],[9,12],[],[],[15,12],[14],[],[18,43],[26,12,10064],[],[],[43],[18,31],[],[],[12],[12],[41,12],[12,15],[12,44,45],[12],[9,12],[]]
  | 6 => [[41],[31],[],[1,3],[29,41],[29],[],[31],[],[0,23],[21,31],[21,13],[],[21],[],[29,31],[31,41],[],[21,9],[21,29],[4,29],[],[29,31],[31,41],[12,15],[],[29,43],[17,43]]
  | 7 => [[15,20],[18,19],[41],[20,26,19],[26],[15],[15],[15],[15],[15],[15],[18,26],[18,20,26],[18,26],[15],[20,26,28],[28,41],[15],[],[15],[15]]
  | 8 => [[15],[41],[41],[28],[28,1],[15],[15],[15],[15],[15],[15],[53],[28],[28,18],[15],[28,41],[28,4],[15],[15],[15],[15]]
  | 9 => [[],[9,19,3],[9,19],[9,19],[9,22],[9,22],[18,19],[18,19],[19],[19],[12,19],[],[],[18,19,57],[12,19,15,10128],[9,19,10192],[18,19],[12,19],[21,9],[12],[12,35]]
  | 10 => [[],[9,31],[9],[9,3],[9],[9],[19],[9],[9,37,10256],[37],[12],[9,19,10192],[],[19,31],[12],[],[9],[9],[9,41],[9,12],[12]]
  | 11 => [[],[18,1,19,3],[18,19],[19],[19,41],[19,41],[18,19],[18,19],[19],[19],[19],[],[18,19,9],[],[18,12,19,15,10320],[18,19],[19],[18,19],[41],[57,59],[41]]
  | 12 => [[],[19,31],[41,19,60],[41,48],[41,48,1],[41,43,19],[19],[60],[41,19],[48,60],[43,57],[19,31],[19],[],[19,31],[41,57],[48,61],[43,57],[],[41,57],[43,12,15]]
  | 13 => [[15,10128],[18,19],[21,19],[35,19],[15],[15],[15],[15],[15],[18,49],[18,28],[15],[21,28],[15],[15]]
  | 14 => [[9,19,10192],[9,19],[9],[9,19],[9,12],[18],[18,30],[18,30],[12,30],[],[18,49],[12,49],[10384,9],[12],[12,10448]]
  | 15 => [[35],[12,35],[],[],[],[35],[9,19],[15,64],[],[],[34],[],[18,24],[],[],[34],[12,34,15],[18,34,15],[34,12,10448],[],[34],[18,34],[],[65],[21,34],[34],[],[]]
  | 16 => [[9],[],[],[9],[9],[9],[],[],[],[18,31],[31,42],[31],[],[31,9,10384],[18,31],[],[31],[],[9],[],[9],[],[],[],[12,2000,10512],[9],[12],[12]]
  | 17 => [[9,41],[9,31],[9],[9,41],[9,41],[9,12],[31],[31,9],[31,41,7],[31,41,42],[12,42],[62,9],[41,31],[41,31],[12,31],[41,9],[41,9],[12],[],[12,41,15],[12,41]]
  | 18 => [[12],[],[],[12],[],[12],[9,12],[],[],[15,12],[43],[],[18,43],[34,12,10448],[],[],[43],[18,31],[],[],[12],[12],[41,12],[12,15],[12,46,10576],[12],[],[]]
  | 19 => [[21,31,48],[31],[21,48],[31,1],[41],[41,43],[21,31],[21],[21,31],[21,31],[21,31],[21,31],[],[31,41],[31],[21,31],[21,46],[21,43],[31,41],[31,12],[41,43]]
  | 20 => [[15,10320],[18,19],[41,19],[41],[15],[15],[15],[15],[15],[18,55],[18,28],[15],[41,28],[15],[15]]
  | 21 => [[59],[9,59],[],[],[],[],[41,19],[15,68],[],[],[],[],[18,24],[],[21,9],[],[12,28],[18,28],[],[28],[28],[18,28],[],[67],[],[28],[28,41],[]]
  | 22 => [[15,41],[41],[41],[28,1],[28],[15],[15],[15],[15],[15],[15],[70,31],[28,18],[28],[15],[28,21],[28,41],[15],[],[15],[15]]
  | 23 => [[9,12],[9,12],[9],[9,12],[9,12],[9,12],[18],[12],[18,30],[12],[12,17],[],[18,33],[12,33],[12,33],[12],[12],[12],[12],[12,33],[]]
  | 24 => [[],[9,19],[9,19],[9,19],[9,20],[9,22],[18,19],[18,19],[19],[19],[12,19],[18],[18,9,19,10640],[18,19],[12,19],[18,9],[18,19,20],[12,19],[20],[12],[12,20]]
  | 25 => [[],[],[12,15],[12],[12,15,20,10128],[12,15],[],[12,19],[12,19],[12,20],[12,15],[18,19],[19],[19],[15,19],[18,12],[18,19],[15],[20],[15],[15]]
  | 26 => [[],[],[9,19,10640],[9],[9,20,10192],[9],[],[9,19],[9],[9],[9],[18,19],[9,19,10704],[19],[12],[],[18,19],[12,19],[9],[9],[12]]
  | 27 => [[],[9],[9],[9],[9,37,10256],[9],[9,37],[9],[9],[9],[9],[19,31],[9],[20,37],[12],[9,19,10704],[19,20],[12],[9],[9],[12]]
  | 28 => [[9,19,10640],[9,19],[9],[9,19],[9,12],[18],[18,30],[18,30],[12,30],[18,30],[18,10768],[12,10832],[26,9],[12],[12,10896]]
  | 29 => [[19],[],[18,19],[],[19],[9,19],[],[],[18],[],[18],[18],[],[18],[18,21,10768],[18],[18],[],[18,21],[18],[],[18,28],[21],[21],[],[],[],[12,75]]
  | 30 => [[19],[],[12,19],[],[],[19],[9,19],[],[15,18],[],[],[],[18],[18],[18,12,10832],[],[18],[18],[18,12],[18,28],[12],[],[],[21],[21],[],[20,75],[]]
  | 31 => [[20],[],[12,11],[],[],[35],[9,19],[],[11,14],[],[75],[],[18,24],[20,7],[26,12,10896],[],[26],[18,26],[13,12],[5,26],[6,15],[18,44,75],[],[29],[21,9],[],[],[]]
  | 32 => [[],[],[12,26,10896],[12],[12,26,10064],[12],[9,12,33],[12],[],[],[],[12],[9,12],[],[12],[43],[],[18,24],[],[],[26],[18,26],[],[12],[12],[],[],[]]
  | 33 => [[],[9,20,22,10960],[9,20],[9],[9,20,22],[9,12],[19,20],[19,20],[20],[20],[12,20],[],[],[19,11,20],[12,20,35,11024],[9,20,11088],[19,20],[12,20],[20],[12],[12,20]]
  | 34 => [[],[9],[9],[9],[9],[9],[20],[9],[9,37,11152],[20],[12],[9,20,11088],[],[20],[12],[],[9],[9],[9,11],[9,12],[12]]
  | 35 => [[],[19],[20],[20,24],[20],[20],[19],[20],[20,14],[20],[20],[19,20],[19,20],[19,20],[19,20],[24],[20],[57],[20],[24],[20,15]]
  | 36 => [[],[19],[20],[20],[20,24,11024],[20],[19],[20],[20],[20,14],[20],[19,20],[19,20],[19,20],[19,15],[20],[24],[59],[],[20,15],[24]]
  | 37 => [[],[19,20],[20],[20],[20,24,11088],[20],[19,20],[20,11216,11280],[20],[20,14],[20],[],[19,20],[19,20],[19,20],[20],[24],[82],[],[20,11344],[24]]
  | 38 => [[],[20,11],[],[],[24],[20],[19],[20,11],[20],[20],[14],[20],[20,83,84],[],[],[20,23],[20,15],[20,15],[20,85,11344],[],[20],[],[],[85],[],[24],[19],[]]
  | 39 => [[20],[],[],[37],[37],[9,86],[],[],[],[],[37],[13],[],[20,81,11216],[],[],[],[],[],[],[],[],[37],[86],[82],[],[82],[]]
  | 40 => [[37],[20],[37],[20,37],[37,86,11152],[37],[20,37],[37],[20,37],[86],[82,11408],[20,81,11280,37],[20],[20,24],[20,82],[20,37],[81],[81,87],[],[20,37,11472],[82,24]]
  | 41 => [[],[],[],[37],[88],[37],[19],[],[],[37,82,11472],[14],[37],[37,83],[20,85,11344],[],[],[82],[],[],[],[89],[],[88],[44,82,15],[82,44],[82],[36],[]]
  | 42 => [[],[20],[57,20],[57,59],[15,57],[15],[20],[92],[24,52],[15,92],[15,92,93],[20,82],[20,24],[],[15],[59],[15],[15],[15,59],[15],[15]]
  | 43 => [[19],[19],[37],[37],[20],[37],[19],[19,24],[19,24],[19,24,37],[19,24],[],[19,4,37],[19,20,37],[19,95],[37],[20,31],[43],[20,37],[43,95],[20,37]]
  | 44 => [[9,19],[9,19],[9,19],[9],[9,19],[9,12],[19,24],[19],[19,9],[19,24,37],[12,24],[19,31],[37],[20,37],[12,95],[19,61,96],[19,20],[12,31],[20,9],[12],[12,37]]
  | 45 => [[101],[9,15],[33,3],[44],[],[],[],[15,68],[3,23],[68],[],[102],[],[18,106,94,15],[],[61,107,9,104],[44,59],[12,107,15],[18,2007,94],[3,53],[11,34],[101],[61],[44],[107],[],[61],[108]]
  | 46 => [[19],[19],[19],[19],[],[19],[19],[19],[19],[],[19],[19],[19],[19,26],[19],[20],[19,4],[28],[],[20],[19,28,11536]]
  | 47 => [[19],[19],[19],[19],[],[19],[19],[19],[19],[],[19],[],[19],[19,4],[19],[20],[19,11600,11664],[109],[],[20],[19,12,17]]
  | 48 => [[],[],[],[2,19],[37],[],[],[],[],[2,24],[19,24],[],[],[19,61,11600],[18,37],[],[],[],[4,37],[],[],[],[],[2,37],[12,33],[20,37],[109],[]]
  | 49 => [[19],[19],[37],[37],[20],[37],[19],[19,24],[19,24],[19,24],[19,24],[19,61,11664,37],[19,37],[19,20],[19,109],[37],[20,37],[61,110],[20,37],[109,2008,15],[20,37]]
  | 50 => [[19],[19],[57,19],[20],[28,1],[28],[19],[19,24],[19,24],[19,24],[19,24],[19,53],[19,20],[19,28,3],[19,28],[20,28],[28,4],[28],[20,28],[20,28],[28,3]]
  | 51 => [[19],[],[19],[19],[19],[19],[],[19],[19],[19],[19,20],[19,100],[19,53,100],[19,61,114],[19,20],[19],[19,61,11728],[19],[61],[20],[20]]
  | 52 => [[12],[12],[],[12,19],[12],[12,19],[12,19],[],[19],[19],[19,20],[],[12,19,95,11728],[12],[12,20],[19],[19,95,11792],[19,20],[],[19],[20]]
  | 53 => [[12,19],[12,19],[12],[12,19],[12],[12,19],[19,24],[12,24],[19],[19,12],[19,24,37],[12,95],[19,37],[37],[20,37],[12,43,95],[12,95],[12,37],[19,61,11792,12],[19,20],[20,12]]
  | 54 => [[12,19],[12,19],[12],[12,19],[12],[],[19],[19],[19],[12,19],[],[],[19],[12,19],[19],[20],[12],[19,95,11856],[12,20],[19,13],[]]
  | 55 => [[12,19],[12,19],[12],[12,19],[12,19],[12],[19],[19,12],[19,24],[19,24],[12,24],[19,61,11856,12],[19,37],[19,20],[12,33],[37],[20,12],[12],[20,37],[12,33],[12,33]]
  | 56 => [[15],[1,0],[],[],[],[],[19],[0,1],[],[],[],[20],[15],[],[18,16],[21,9],[11,20],[19],[19],[61],[20],[19,15,53],[],[],[19],[],[61],[20]]
  | 57 => [[15],[15],[19],[59,19],[20],[15,53],[15],[15],[15],[15],[15],[19,53],[53,6],[20,53,27],[15,53,3],[19,53],[19,20],[15,19],[20,59],[15,53],[15,20]]
  | 58 => [[],[15],[],[18,19],[21,61],[20],[],[12,15],[],[],[],[19],[15],[],[],[],[20],[15],[19],[61],[20],[19,15,53],[],[],[],[],[],[15]]
  | 59 => [[15],[15],[],[],[],[],[19],[15],[],[],[],[20],[15],[],[18,19],[21,61],[20],[],[19],[61],[20],[15],[],[],[19],[],[61],[20]]
  | 60 => [[15,19],[19],[],[19],[19],[19],[15,19],[],[15,19],[15,19],[15,19,20],[],[19],[61],[20],[19],[19,61],[19,20],[19],[19],[20]]
  | 61 => [[15],[15],[19],[59,19],[20],[15,53],[15],[15],[15],[15],[15],[19,53],[53,17],[20,53,28],[],[19,53],[19,20],[15,19],[20,59],[15,53],[15,20]]
  | 62 => [[15,19],[53,19],[19],[61],[20],[15,24],[15,19],[15,24],[15,24],[19,53],[53,106],[20,11920],[19,100],[19,20],[20,85]]
  | 63 => [[],[9,19],[],[9,19],[],[9,20],[9,12],[9],[],[19],[9],[],[9],[],[19],[19],[20],[],[10,19],[19,9,11984],[13,19],[12],[],[],[19],[],[],[]]
  | _ => []
noncomputable def s28_h8_1 : Nat → List (List Nat)
  | 0 => [[9],[9,19],[],[19],[19],[],[],[18,19],[],[19],[19],[20],[],[],[18,19],[],[20],[12,95],[19],[19],[20],[19,12,95],[],[],[19],[20],[95],[]]
  | 1 => [[19],[19],[],[19],[19],[19],[19],[],[19],[19,20],[19],[],[19],[20],[95,2007],[19],[19,20],[19,95,11792],[19],[19],[20]]
  | 2 => [[9,19],[9,19],[9,19,96],[9,11984,19],[9,19],[9,12],[19,24],[19,96],[19,9,24],[19,24,11216],[12,24],[19,96],[],[20,2009,12048],[12,95],[],[19,20],[12,95,96],[20,9,94],[12,95],[12,95]]
  | 3 => [[19,10704],[11984,19],[19,96],[20],[95,19],[19,24],[19,96],[19,24,11280],[19,24],[19,96],[20,12112],[95,12176],[19,20],[19,96],[20,12240]]
  | 4 => [[12],[],[20],[],[],[20],[9,19],[],[20],[],[24,11344],[],[18,24],[13,20],[20,95,12240],[13,20],[20,12,17],[20,83],[],[],[20],[18,20],[],[95],[95],[],[],[]]
  | 5 => [[],[9,24],[],[9,31],[9],[9,37],[9,12],[9],[9,37],[],[],[],[9],[2,1],[],[],[37],[],[19,2],[9],[13,37],[12],[19,9,11984],[],[],[],[],[]]
  | 6 => [[],[],[],[37],[],[2,19],[],[],[],[58,24],[],[2,24],[],[20,65,12048],[],[],[18,37],[],[],[],[4,37],[],[37],[37],[50,28],[],[46],[12,33]]
  | 7 => [[37],[37],[],[],[],[9,19],[],[58,24],[],[],[37],[19,24],[],[20,37],[37],[37],[],[50,28],[20,85,12112],[],[19,37],[],[],[37],[],[],[12304],[12,2014]]
  | 8 => [[12],[12,15],[],[],[],[],[9,95],[15,59],[],[],[11408],[],[19,95],[33,43],[72,12],[118,28],[95],[],[95,119,12176],[],[],[19,31],[],[],[37,9],[12368],[20,2014],[]]
  | 9 => [[12],[12,11],[],[],[],[37],[9,19],[15,16],[],[],[88,11472],[],[19,24],[11,13],[11,12],[5,12304,27],[6,12368,15],[12432,44,2014,15],[20,85,12240],[],[95],[19,31],[],[119],[61,9],[],[],[]]
  | 10 => [[9,20],[9,20],[9,20],[9],[9,20],[9,12],[31,24],[20,24],[31,9],[20,24,37],[12,24],[20,31],[37],[20,37],[12,59],[20,9],[20],[12,31],[20,9],[12],[12,37]]
  | 11 => [[9],[1,15],[],[],[],[],[],[0,15],[],[],[],[59],[],[],[3,31],[3,9],[11,57],[95],[94],[104],[120],[95],[],[],[],[],[],[15]]
  | 12 => [[9,15],[9,15],[9,31],[9],[9,59],[9,12],[15],[15],[15],[15,59],[12,15],[94],[104],[120,59],[12,95],[94],[94],[12,15],[104],[12],[12,15]]
  | 13 => [[15],[15],[20],[48,20],[20],[15],[15],[15],[15],[15,57],[15],[20,31],[2010,4,9],[20,57],[15,92],[20,31],[20],[15],[20,57],[15],[15]]
  | 14 => [[15],[],[],[],[],[],[],[],[],[],[],[59],[],[],[16],[21],[59],[19,15],[53,95],[124,125],[126],[126,15,12496],[],[],[19],[],[],[15]]
  | 15 => [[],[28,20],[],[],[],[15,19],[],[28,24],[],[],[],[15,24],[],[20,50],[53,125],[53],[],[53,50],[],[],[19,53],[20],[59],[124,59],[59],[],[59],[53]]
  | 16 => [[15],[15],[53,95],[59,125],[59],[15],[15],[15],[15],[15],[15],[53,6],[53,4,125],[53,59],[15,53,100],[53,95],[53,59],[15,19],[124,59],[],[15]]
  | 17 => [[15],[15],[20],[59,20],[20],[15],[15],[15],[15],[15],[15],[20,53,6],[53,125,76],[20,59],[15,53,11],[20,95],[20],[15,19,100],[20,59],[15],[]]
  | 18 => [[9,18],[9,18,0],[9,18],[9],[9,19],[9,12],[18,1],[18],[18,9],[18],[12,18],[18],[18,6],[18,27],[12,18,4],[18],[18],[12,18],[81,9],[12],[12,33]]
  | 19 => [[31,42],[32,57,13],[42,3],[13,131],[13,42],[43,57],[31,42],[31,42],[13,42],[13,42],[31,42],[32,13,42,1],[13],[13,42],[32,13],[13,42,9],[13,42],[42,15],[13],[13,59],[13,42]]
  | 20 => [[],[],[12,11],[],[],[64],[48],[],[],[],[23],[],[58],[],[],[],[13],[10],[13],[13],[12,13],[44,10,13],[],[13],[10],[],[10,13],[]]
  | 21 => [[12,16],[12,16],[12],[12,16],[12,16],[12,16],[33],[65,12],[28],[28],[28],[33],[28],[28],[28],[28],[],[28],[28],[16],[28]]
  | 22 => [[],[21,20],[],[],[],[48,3],[],[21],[],[],[],[3,21],[],[20,13],[13,21],[21],[],[21,28],[],[],[19,10],[],[],[3,21],[],[],[2016],[68,136]]
  | 23 => [[],[21,15],[],[],[],[],[48,3],[15,21],[],[],[],[],[3,21],[21,59],[21],[21,28],[21],[],[],[],[],[19,10],[],[],[3,21],[136],[13,136],[]]
  | 24 => [[],[12,11],[],[],[],[64],[48,3],[15,14],[],[],[68],[],[3,64],[20,13],[11,12],[5,2016,27],[6,136],[21,44,136],[],[],[13],[19,10],[],[105],[10,105],[],[],[]]
  | 25 => [[20],[57],[41,3],[],[19],[57],[],[64],[0,14],[],[19],[],[],[18,13],[],[57],[19,13,57],[],[3,24],[5,27],[131,57],[43,15],[],[13,57,131],[],[],[57],[57]]
  | 26 => [[],[9],[],[],[],[],[9,122],[9],[33],[9],[],[],[3,9],[33],[4,9],[13,28],[6,12],[18,9],[],[],[33],[18,9],[],[9],[],[33],[59],[]]
  | 27 => [[],[],[21,61],[],[],[9,3],[],[],[21],[],[],[3,21],[],[21,13],[],[],[19,10],[],[13,21],[21],[],[21,28],[],[3,9],[],[],[],[12,2017]]
  | 28 => [[],[],[12,33],[],[],[],[9,3],[],[15,21],[],[],[],[3,21],[21,43],[],[],[],[19,10],[21],[21,28],[12],[],[],[],[3,9],[],[13,2017],[]]
  | 29 => [[],[],[12,11],[],[],[64],[9,3],[],[11,14],[],[68],[],[3,24],[20,13],[],[],[13],[19,10],[11,12],[5,27],[6,15],[21,44,2017,15],[],[105],[10,9],[],[],[]]
  | 30 => [[9,24],[9,13],[9,61],[9],[9,57],[9,12],[24],[61,24],[13,9],[13,24],[12,24],[24,13],[13],[13],[12,13],[13,9],[13,57],[12,59],[13],[12],[12,57]]
  | 31 => [[9,24],[9,43],[9,61],[9],[9,59],[9,12],[24],[43,24],[43,9],[24],[12,24],[24,43],[24,9],[24],[12,33],[61,9],[24,59],[12,33],[24,9],[12],[12,33]]
  | 32 => [[11],[],[7,11],[],[11],[11],[3],[],[11],[],[],[],[3,42],[23,7],[],[26,43],[59],[],[14,89],[],[42,15],[42,15],[42,57],[59],[],[42,57],[3,42,57],[]]
  | 33 => [[85],[],[9,61],[],[57,3],[61],[],[],[42],[],[3,42],[42],[],[42,9],[],[19,13],[],[],[13],[],[13,42],[12,2016],[],[],[],[42],[43,59],[2018]]
  | 34 => [[44],[],[28,33],[],[59],[],[57,3],[],[15,42],[],[42],[],[3,24],[28,43],[],[],[],[19,13],[42,2016],[42],[42],[],[],[59],[13,59],[59],[3,42],[]]
  | 35 => [[44],[],[9,33],[],[59],[],[57,3],[],[15,14],[],[43],[],[3,24],[28,9],[],[],[13],[19,13],[4,9],[13,15],[6,59],[42,59],[],[13],[],[59,12560],[11,57],[]]
  | 36 => [[11],[11],[11],[11],[11],[11],[26,43],[11],[42,68],[42,43],[42,44,3,57],[26,43],[26,43],[26,43,132],[26,43],[42,2018],[42,59],[42,17,57],[43,59,12560],[44,57],[]]
  | 37 => [[44],[],[15,3],[],[59],[9,44],[],[],[0,23],[],[43],[],[],[15,13],[],[],[33,10],[13],[3,45],[5,59],[106,42,59],[3,14],[],[10,9],[13],[],[59,12624],[12,33]]
  | 38 => [[44],[],[],[],[],[57],[],[],[15,68],[],[],[],[44],[],[],[],[13],[],[14,89],[108,59,12560],[108,59,12624],[45,15],[],[],[44],[59,122],[16],[11]]
  | 39 => [[43,24],[24,43],[57,44],[57,44],[24,44],[43,33],[24],[43,24],[43,24],[24],[43],[24,43],[24,43],[24],[24,33],[2019,4,2018,9],[24,57],[43,33],[24,57],[43,33],[24,33]]
  | 40 => [[9,44],[9,13],[9,44],[9],[9,44],[9,12],[33,13],[155,2007,23],[13,9],[13,57],[12,33],[33,13],[13],[13],[12,13],[13,9],[13,57],[12,33],[13],[12],[12,33]]
  | 41 => [[],[],[64,24],[9,44],[],[],[],[],[43],[],[],[],[],[24,43],[33,10],[],[],[122],[],[61,68],[23,2004],[43,81],[106],[13,59],[106],[],[61],[2020]]
  | 42 => [[],[],[28,44],[],[],[9,44],[],[],[58,2004],[],[59],[43,59],[],[28,13],[],[],[33,10],[13],[13,50],[106],[],[44,28],[],[10,9],[13],[],[59],[12,33]]
  | 43 => [[35,44],[17],[35,44],[13,44],[13,44],[35,33],[17],[106,2020],[13,105],[13,59,12624],[44,33],[17],[13],[13],[17],[13,17],[13,106,59],[44,33],[13],[13,44,157,33],[]]
  | 44 => [[],[],[9,19],[],[19],[19],[],[],[18],[],[3,18],[18],[],[18],[],[3,13],[],[],[13],[],[13,9],[12,2014],[],[],[],[13,41],[68,2021],[]]
  | 45 => [[],[],[18,19],[],[19],[19],[19],[],[15,18],[],[18],[],[3,18],[18],[],[],[],[3,13],[18,2014],[18,28],[18],[],[],[2021],[13,2021],[],[13,41],[]]
  | 46 => [[],[],[9,14],[],[68],[],[41,3],[],[15,33],[],[68],[],[3,23],[28,10],[],[],[13],[18,13],[4,9],[13,9],[6,2021,15],[18,106,2021,9],[],[13],[],[129],[13,58],[]]
  | 47 => [[19],[19],[14],[],[19],[19],[19],[14],[19],[],[19],[14],[19],[19],[19],[14],[14],[14],[19,15],[19],[28]]
  | 48 => [[19],[14],[19],[],[19],[19],[14],[19],[19],[],[19],[],[14],[14],[14],[19,12688],[12752,24],[163],[19,30],[19],[163,24]]
  | 49 => [[37],[],[],[14],[38],[9],[],[],[],[18],[19,38],[],[],[19,61,12688],[],[],[],[],[],[],[],[],[],[31],[66],[12816,46],[163],[]]
  | 50 => [[19,37],[19],[38],[38],[38],[38],[19],[19,38],[19,38],[],[19,38],[19,38],[19,38],[19,46],[19,163],[38],[61,46],[61,165],[41,42,46],[41,64,15],[64]]
  | 51 => [[],[],[],[],[],[],[],[],[],[],[19],[42],[],[],[],[12752],[],[],[],[],[],[],[],[],[],[],[],[31],[],[],[12816],[46],[],[31],[],[]]
  | 52 => [[61],[61],[],[41,3],[],[48],[],[],[],[3,61],[21],[],[],[14],[],[],[42],[],[14],[],[14],[],[163,41,64],[42,19],[44,28],[46,31],[46],[]]
  | 53 => [[],[19],[],[12],[],[],[9,19],[],[],[19],[18,19],[],[],[],[19],[18,19],[19],[13,19],[],[160],[],[160],[],[],[13,24],[12,19],[19,24,43],[]]
  | 54 => [[19],[19],[41],[20],[28,1],[28],[19],[19,61],[19,28],[19,28],[19,28],[19,53],[19,20],[19,28],[19,28],[20,28],[28,4],[28],[20,28],[20,28],[28,4]]
  | 55 => [[19],[19],[59],[20],[28,15],[28],[19],[19,61],[19,28],[19,28],[19,28],[19,53],[19,20],[19,28],[19,28],[20,28],[28,4],[28],[20,28],[20,28],[]]
  | 56 => [[],[9,19],[9,19],[],[9,20],[],[9,12],[],[19],[],[9],[],[9],[],[19],[19],[19],[],[],[19],[10,19],[19],[],[9],[],[],[],[12]]
  | 57 => [[],[19],[9,14],[19],[9],[],[],[],[19],[19],[19],[19],[],[13,19],[],[19],[13,19],[19],[],[13,20],[],[12,160],[],[9],[160],[],[],[12,19]]
  | 58 => [[9,19],[9,19,144],[9,19],[9,19],[9,19],[9,12],[13,19],[19,2023,24],[19,9],[13,144,12688],[12,160],[13,144],[],[13,144],[12,144],[],[13,144],[12,160],[13],[12,160],[12,83]]
  | 59 => [[12,19],[12,19],[12],[12,19],[12,19],[],[19],[19],[19],[12,19],[19],[],[19],[12,19],[19],[20],[12],[19,160,12880],[12,20],[],[]]
  | 60 => [[],[],[],[12,41],[12],[41],[9,41],[],[],[15,64],[64],[64],[19,64],[],[28,72],[],[],[19,13],[28,12],[],[],[13,9],[41],[41],[],[41],[13,41],[]]
  | 61 => [[9,41],[9,13],[9],[9,28],[9,28,1],[9,12],[64],[13,9],[13,28],[28,0],[12,28],[13],[13],[28,3],[12,13],[13],[13,9],[12],[13,28,2],[12,28],[12,28]]
  | 62 => [[12,19],[12,19],[12],[12,19],[12,19],[12,37],[19],[19,12],[19,38],[19,37,38],[12,33],[19,61,12880,12],[19,37],[19,20],[12,33],[37],[20,12],[12],[20,37],[12,33],[12,33]]
  | 63 => [[19],[19],[13,19],[37],[13,37],[37],[19,38],[13,38],[19,13],[13,37,38],[19,38],[13,37],[],[13,20],[19,41],[13],[13],[13,105],[13],[83],[13,37]]
  | _ => []
noncomputable def s28_h8_2 : Nat → List (List Nat)
  | 0 => [[19],[],[],[19],[9,19],[19],[],[19],[19],[19],[],[],[18,19],[],[19],[19],[19],[13,19],[20],[132],[],[132],[],[63],[13,19],[12,33],[2004,12,19],[]]
  | 1 => [[15],[15],[33,44],[61,101],[44],[15],[15],[15],[15],[15],[15],[33,106,1],[61,101],[44,106,27],[15],[33,105],[33,105],[15],[44,85],[15,61],[15]]
  | 2 => [[48,20],[48,20],[20],[13,20],[13,20],[48,20],[58,64],[20,13],[13,61],[13,58],[58,64],[20,13],[13,105],[13,58],[68,127],[13],[13],[20,13],[13],[13,105],[13,58]]
  | 3 => [[15],[15],[33,48],[48,61,105],[48,61],[15],[15],[15],[15],[15],[15],[33,48],[61,105],[64,2025,27],[15],[33,48],[33,48],[15],[61,105],[15],[15]]
  | 4 => [[15],[15],[20],[48,20],[20,58],[15],[15],[15],[15],[15],[15],[20,48],[2019,4,2018,9],[20,58],[15],[20,48],[20],[15],[20,58],[15],[15]]
  | 5 => [[15],[18],[18,3],[13,19],[13,19],[15],[15],[15],[13,15],[13,15],[15],[15],[13],[13],[15],[13,18,9],[13,18,27],[15],[13],[13,15],[13,15]]
  | 6 => [[],[],[18,19],[],[19],[19],[],[],[18],[],[],[15,18],[],[18],[],[],[15,10],[13],[13,50],[18],[],[18,28],[106],[10,105],[],[],[],[17,15]]
  | 7 => [[186],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2026],[],[],[42],[],[],[24,13],[],[42,48],[],[],[],[42],[],[],[42,9],[],[],[],[]]
  | 8 => [[57,24,146],[],[23,3],[],[7],[1,19],[],[],[0,23],[],[7],[],[],[],[31],[41],[19,42,31],[31],[21,31],[3,7],[31,3],[43],[],[42,9],[],[],[43],[12,43]]
  | 9 => [[19,20],[19],[26],[13,19],[13,19],[43,19],[19],[19,13,23],[13,24],[13,19,24],[19,24],[],[13,26,9],[13,20],[19,26,59],[13],[13,26],[43],[13],[13,59],[13,26,132]]
  | 10 => [[20,24],[],[23,3],[],[19],[9,19],[],[],[0,14,24],[],[19],[],[],[18,7],[24,29,12944],[],[19,24],[],[13,29],[3,2027,27],[26],[43,15],[],[29],[],[],[13008],[12,24]]
  | 11 => [[],[18,24],[13,2026,24,12944],[2004,13],[13,2026,30],[],[43,187],[20,24],[],[2026],[19],[19],[],[24],[2026],[19],[],[],[],[24],[19,24],[24],[24],[2026],[],[],[2026],[12,24]]
  | 12 => [[],[14],[14,13008],[],[],[],[84],[34],[24],[],[],[],[],[],[],[23],[],[],[],[],[19],[],[],[26],[28],[27],[2026],[],[],[],[],[],[],[],[12],[]]
  | 13 => [[],[23],[11,26],[42,26,132],[105],[42],[27],[20,23],[11],[26],[],[57],[19],[7],[23],[],[],[19,27],[],[26],[26],[26],[],[26],[],[59],[],[]]
  | 14 => [[9,19,20,24,10960],[9,19],[9,19],[9],[9,19],[9,12],[19],[19,24],[19,9],[19,24],[12,24],[19,22],[19,9,26,13072],[19,20],[12,26],[22],[20,26],[12,35],[20,9],[12],[12,26]]
  | 15 => [[],[12,15,24,26],[12,18,26],[12,4,29],[12,13,26,35,15],[12,35,15],[12,19,20,24,11024],[12,19],[12],[12,19],[12,35],[19],[19,12],[19,24],[19,24],[19,12],[19,20],[19,26],[20,12],[29],[20,26]]
  | 16 => [[],[9,14],[9,26,13072],[9],[9,26,30],[9,12],[9,24,11088],[9],[9],[9],[9],[19],[9],[19,24],[12],[],[19,20],[12,26],[9],[9],[12]]
  | 17 => [[15],[24,53],[59],[24,28],[28,1],[15,53],[15],[15],[15],[15],[15],[24,53],[24],[24,28],[15],[24,28],[28,4],[15],[15],[15],[15]]
  | 18 => [[15],[24,53],[59],[24,28],[28,35],[15,53],[15],[15],[15],[15],[15],[24,53],[24],[24,28],[15],[24,28],[28,4],[15],[15],[15],[]]
  | 19 => [[],[18,2028,24],[13,144],[],[13,2028,13136],[9,2004,2023,24],[43,132],[20],[144],[],[19],[9,2026,19],[43],[144],[19,130,13200],[19],[],[],[],[144],[10,144],[144],[130],[130,2028,13264],[],[],[132],[12,132]]
  | 20 => [[18,19,20],[13,19],[130,13200],[13,19],[2026,9,19],[43,19],[13,18,137],[],[13,18,30],[],[18,30],[],[13,137],[13,24,137],[13,132,137],[13,130],[130],[43],[],[13,83,132],[43,24]]
  | 21 => [[24],[],[2004,19],[2028],[12752],[2026,24],[],[24],[18,130],[130],[24],[],[],[13,24],[],[24],[13,24],[24],[],[24],[],[43,132],[24],[13,24],[132],[],[132],[43,24]]
  | 22 => [[31,24],[13,137],[2026,9,2029,19],[130,13264],[13,137],[43,132],[13,24,137],[31,24],[31,24],[13,24],[31,24],[13,137],[],[13,137],[13,132,137],[],[13,130],[43,132],[13,130],[43,132],[13,83]]
  | 23 => [[43,24,11344],[14],[132],[2026,24],[43,132],[83,34,19],[14],[43,132],[],[43],[43,83,30,24],[],[14],[14],[14],[132],[43,132],[83,132],[43,132],[34,30,17],[]]
  | 24 => [[24],[24],[132],[24],[33],[24,9],[24],[24],[24],[24],[],[],[24],[24],[24],[24],[33],[24,132,13328],[24],[],[]]
  | 25 => [[],[],[],[],[],[13392],[9],[],[],[],[],[],[],[9],[],[],[],[37],[],[9],[],[2028],[],[],[],[],[],[],[],[],[41],[2029],[],[],[],[]]
  | 26 => [[],[13392],[],[],[],[],[9],[],[],[],[],[],[],[9],[],[],[],[2030],[],[],[],[2028],[],[],[],[],[],[],[],[],[38],[2029],[],[9],[],[]]
  | 27 => [[37],[],[],[41,37],[14],[9],[],[],[],[58,163],[18],[],[],[34,65,13136],[],[],[],[],[],[],[],[],[38,41,27],[163,46,13456],[50,28],[9,30],[46],[46]]
  | 28 => [[],[0,37,38],[3,13],[3,38],[13,2030,58],[42,2023,24,58],[43,15],[20,38,37],[],[],[19],[9,2026],[43],[],[],[19],[],[],[19,61,13200],[],[2],[],[],[9],[],[],[132],[12]]
  | 29 => [[],[24],[],[],[41,24],[46],[42,24],[],[],[],[],[],[],[2026],[],[],[],[38],[],[],[],[2028],[],[],[],[],[],[],[],[],[37],[],[],[],[],[]]
  | 30 => [[],[31,2029,24,86],[24,13],[13,87],[1,42,37,86],[13,2029,46,13456],[43,132],[],[],[],[1,19],[],[43],[],[],[2,37],[],[],[130,141,13264],[19,2],[],[],[10,9],[],[],[2,38],[12,59],[]]
  | 31 => [[88],[],[],[42,11],[42],[131],[46],[],[],[15,42],[],[],[31,42],[],[23,14],[43],[132],[],[14,46],[46],[142],[],[],[42,15],[42,15],[42],[42],[]]
  | 32 => [[],[],[],[42,131],[],[131],[131],[],[],[15,42],[],[42],[31,42],[],[28,43],[],[],[24,13],[28,33],[],[],[13,87],[42],[42],[],[42],[13,42],[]]
  | 33 => [[15,57],[41,13],[13,57],[13,28],[28,1],[15],[15],[13,15],[13,15],[],[15],[13],[13],[28,33],[15],[13],[13,28],[13,15],[],[13,15],[15]]
  | 34 => [[15,59],[59],[13,59],[13,28],[28,1],[15],[15],[13,15],[13,15],[15],[15],[13],[13],[28,18],[15],[13],[13,28],[13,15],[13,15],[13,15],[15]]
  | 35 => [[43,24],[24,43],[72,89],[2029,1,3],[24,46],[40],[24],[43,24],[43,24],[24],[40],[24,72,13328,40],[24,40],[24],[24,33],[40],[24,46],[40],[24,46],[40],[24,33]]
  | 36 => [[31,24],[24,42,61],[13,105],[130,57],[13,42],[43,131],[24],[13,24],[31,23],[13,24],[31,24],[13,42],[],[13,24],[24,42],[13],[13],[13,105],[13,27],[43],[13,42]]
  | 37 => [[59],[57,59],[57],[],[59],[57],[],[15,14],[68],[],[],[],[28],[],[14,89],[],[28],[28],[],[28],[28],[],[28],[],[28],[28,42],[28],[23]]
  | 38 => [[],[15,57],[41,57,90],[41,57,142],[41,42,28],[15],[15,57],[41,57,132],[41,57],[41,57],[15],[15],[15],[],[15],[194,132],[57],[15],[57],[15],[15]]
  | 39 => [[15,59],[24,59],[57,59],[28,42],[28,42],[15],[15],[15],[15],[],[15],[24,132],[24,28],[24,42,28],[15],[28],[28,42],[15],[],[15],[15]]
  | 40 => [[15],[53,131],[59,125],[42,28],[15],[15],[15],[15],[15],[53,125],[42,28],[15],[42,28],[15],[15]]
  | 41 => [[],[1,22],[],[],[9],[9,13],[],[24],[],[],[24],[18,24],[],[],[],[23,24,27],[4,24,27],[12,24,28],[24,9,13520],[24],[18,2],[],[9],[4,9],[],[],[12],[12,33]]
  | 42 => [[],[],[],[1,9],[9],[9],[],[],[],[43],[43],[18,24],[],[24,9,13520],[],[43],[18,2],[],[],[9],[4,9],[],[23,9],[9,41],[12],[],[12],[12]]
  | 43 => [[9,19,24],[9,19],[9,19],[9],[9,19],[9,12],[19],[19,24],[19,9],[19,24],[12,24],[19,22],[19,9,43,13584],[19,24],[12,33],[22],[24,2025,27],[12,33],[24,9],[12],[12,33]]
  | 44 => [[],[9,17],[9,197,13584],[9],[9,13520],[9,12],[9,24],[9],[9],[9],[9],[19],[9],[19,24],[12],[],[19,24],[12,197],[9],[9],[12]]
  | 45 => [[],[12,15],[],[19,53],[35,106],[24,59],[],[12],[12,15],[],[],[],[15],[],[53],[12],[59],[15,53],[19,53],[61,12],[20,28],[53],[],[],[],[],[],[15]]
  | 46 => [[15],[15],[19],[35,19],[24],[15],[],[15,24],[15,24],[15,24],[15],[19,24],[24,4],[24],[15,24,100],[19,24],[19,24],[15],[24],[15],[15]]
  | 47 => [[35,20],[20],[35,20],[20,35],[28,15],[28],[20,122],[65,125],[20,28],[28,15],[28],[20,122],[20,28],[20,28],[20,28],[20,28],[28,4],[28],[],[20,28],[28]]
  | 48 => [[],[15,53,100],[15,53],[19],[53],[53],[15,19,13648],[15],[19],[19],[19],[],[15],[15],[15,57,13712],[15],[15],[15],[19],[19],[61]]
  | 49 => [[15],[],[18,19],[19],[19],[15,19,13648],[15],[15],[15],[15],[15],[18,19],[19,4],[19,13],[15,19,100],[18,19],[18,19],[15],[20],[15],[15]]
  | 50 => [[15],[18,19],[21,19],[24,59],[28,35],[15,57],[15],[15],[15],[15],[15],[18,122],[18,24,28],[18,28],[15],[21,28],[21,28],[15],[],[15],[15]]
  | 51 => [[15],[18,19],[21,19],[59],[15,13712],[15],[15],[15],[15],[18,122],[18,28],[15],[21,28],[15],[15]]
  | 52 => [[],[9],[],[9,201],[],[9,2028],[9,12],[9],[2,9],[201],[],[],[9],[],[201],[19,9,13776],[2028],[12],[10,201],[2012,11984],[13,2023],[12],[],[],[201],[],[],[]]
  | 53 => [[9,19],[9,19],[9,19,24],[9],[9,19],[9,12],[],[19,24],[19,94],[19,24],[12,24],[19,24],[24,94,96],[24],[12,24],[],[19,24],[12,24],[24],[12],[12,24]]
  | 54 => [[],[9,2028],[9,144],[],[9],[],[9,12],[],[144],[],[9],[2,9],[9],[],[2028],[2028],[19,2023],[],[],[144],[10,144],[144],[9],[9],[],[],[12],[12]]
  | 55 => [[9,20],[9,20,144],[9],[9,20],[9,20],[9,12],[13,144],[159],[13,34,13136],[2021,18,24],[12,160],[],[13,144],[13,34,144],[12,144],[13,144],[144],[12],[],[12,34,160],[12,34,33]]
  | 56 => [[],[9,19,11984,96],[9,19,13776],[9,19],[9,2028],[9,12],[9,19],[9,19],[9,19],[9,19],[9,17],[],[19],[19],[12,17],[19],[19,13200],[12,17],[19],[12,17,19],[12,17]]
  | 57 => [[9,18,30],[],[9,19],[9,94],[9,19],[9,12,19],[18,19,2],[18,19],[18,9],[18,19,20],[12,19],[18,19],[19,94,96],[19,13],[12,19,17],[],[18,19],[12,19],[20],[12],[12,20]]
  | 58 => [[18,19],[13,19],[130],[13,19],[2025,9,19],[43,19],[13,18,137],[18,13],[13,18,24],[18,24],[18,24],[],[13,137],[13,34,137],[13,132,137],[13,130],[130],[43],[],[13,34,132],[43,34,33]]
  | 59 => [[],[9,24],[9,185,13840],[9],[9,17],[9,12],[9],[9],[9],[9,83],[9],[20,185],[9],[20,83],[12],[],[20],[12,185],[9],[9],[12]]
  | 60 => [[9,20],[9,20],[9,20],[9],[9,20,84],[9,12],[20,48],[2007,0,23],[72,9],[20,84],[12,33],[20,22],[20,9,48,13840],[20],[12,33],[22],[20,84],[12,33],[20,9],[12],[12,33]]
  | 61 => [[],[],[],[],[],[],[],[],[],[],[],[2031],[13392],[31],[],[],[],[37,9],[13],[13,24],[],[2028],[],[],[],[],[],[],[],[],[41],[38,9],[],[],[],[]]
  | 62 => [[],[1,9,38],[],[9,31],[9],[9,2031],[9,12],[1,38],[2],[],[],[],[9],[],[],[],[57],[12],[2],[9],[2023],[12],[19,9,13776],[],[],[],[],[]]
  | 63 => [[9,19],[9,19],[9,19],[9],[9,19],[9,12],[],[19],[19,9],[19,38,57],[12,38,59],[19,24,2],[38],[24,58],[12,24],[19,9],[19,24],[12,31],[24,9],[12],[12,88]]
  | _ => []
noncomputable def s28_h8_3 : Nat → List (List Nat)
  | 0 => [[],[1,37],[2031],[],[],[9],[],[],[37],[],[],[],[],[],[],[],[],[],[57],[19,37],[],[],[],[2030],[2023],[],[2028],[],[],[],[],[],[],[],[],[]]
  | 1 => [[9,0,38],[],[9,31],[9],[9,37],[9,12,15],[19,37],[19],[19,9],[19,37],[12,38],[19],[37],[20],[12,37,16],[19,9],[19,20],[12,31],[20,9],[12],[12,37]]
  | 2 => [[15],[15],[19],[48,19],[24,19],[15],[],[15],[15,9],[15,57],[15],[19,24,2],[91,10],[24],[15,53],[19,31],[19,24],[15],[24,59],[15],[15]]
  | 3 => [[],[1,35],[],[],[9],[9,19],[],[34,64],[],[],[28],[15,24],[],[],[22,9],[28],[18,28],[12,28],[9],[28],[18,10],[28],[],[10,9],[],[],[],[12,15]]
  | 4 => [[15],[],[19,31],[48,53,125],[20,53],[15],[15],[15],[15],[15],[15],[19,2],[92,10],[20],[15,53],[19,31],[19,20],[15,19],[20,59],[15],[15]]
  | 5 => [[],[18,3],[],[],[19],[9,19],[],[0,15],[],[],[15],[15],[],[],[18,50],[18,27],[18,27],[15],[87],[18],[18],[15],[105],[10,9],[],[],[15],[12,15]]
  | _ => []
noncomputable def s28_h8 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s28_h8_0 (i % 64)
  | 1 => s28_h8_1 (i % 64)
  | 2 => s28_h8_2 (i % 64)
  | 3 => s28_h8_3 (i % 64)
  | _ => []
noncomputable def s28_chk8 (j : Nat) : Bool := stOKF false s28_T s28_t 7 61 s28_st7 (s28_st8 j) (s28_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8_0 : ∀ j, 0 ≤ j → j < 32 → s28_chk8 j = true := span_ok (by decide +kernel : span s28_chk8 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8_1 : ∀ j, 32 ≤ j → j < 64 → s28_chk8 j = true := span_ok (by decide +kernel : span s28_chk8 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8_2 : ∀ j, 64 ≤ j → j < 96 → s28_chk8 j = true := span_ok (by decide +kernel : span s28_chk8 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8_3 : ∀ j, 96 ≤ j → j < 128 → s28_chk8 j = true := span_ok (by decide +kernel : span s28_chk8 32 96 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8_4 : ∀ j, 128 ≤ j → j < 160 → s28_chk8 j = true := span_ok (by decide +kernel : span s28_chk8 32 128 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8_5 : ∀ j, 160 ≤ j → j < 192 → s28_chk8 j = true := span_ok (by decide +kernel : span s28_chk8 32 160 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8_6 : ∀ j, 192 ≤ j → j < 198 → s28_chk8 j = true := span_ok (by decide +kernel : span s28_chk8 6 192 = true)
private theorem s28_C8 : ∀ j, 0 ≤ j → j < 198 → s28_chk8 j = true := (range_split s28_C8_0 (range_split s28_C8_1 (range_split s28_C8_2 (range_split s28_C8_3 (range_split s28_C8_4 (range_split s28_C8_5 s28_C8_6))))))
theorem s28_I8 : LevelNF false s28_T 8 198 s28_st8 := levelStepF s28_B s28_W s28_I7 s28_C8
noncomputable def s28_st9_0 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw62,sw9,sw26,sw83,sw104]
  | 1 => [sw0,sw1,sw80,sw2,sw9,sw26,sw84,sw104]
  | 2 => [sw0,sw1,sw2,sw9,sw5,sw26,sw84,sw104]
  | 3 => [sw0,sw1,sw2,sw9,sw84,sw82,sw104]
  | 4 => [sw0,sw1,sw152,sw2,sw9,sw26,sw84,sw104]
  | 5 => [sw0,sw1,sw2,sw9,sw26,sw84,sw104,sw155]
  | 6 => [sw0,sw1,sw2,sw9,sw84,sw104,sw115]
  | 7 => [sw0,sw11,sw2,sw9,sw84,sw104]
  | 8 => [sw0,sw1,sw80,sw2,sw9,sw84,sw104]
  | 9 => [sw0,sw1,sw2,sw9,sw5,sw84,sw104]
  | 10 => [sw0,sw1,sw152,sw2,sw9,sw84,sw104]
  | 11 => [sw0,sw1,sw2,sw9,sw84,sw153,sw104]
  | 12 => [sw0,sw1,sw2,sw9,sw84,sw104,sw155]
  | 13 => [sw0,sw1,sw2,sw9,sw84,sw104,sw122]
  | 14 => [sw0,sw1,sw80,sw2,sw9,sw26,sw104,sw154]
  | 15 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104,sw154]
  | 16 => [sw0,sw1,sw2,sw9,sw26,sw82,sw104,sw154]
  | 17 => [sw18,sw0,sw11,sw80,sw2,sw9,sw26,sw104]
  | 18 => [sw18,sw0,sw11,sw2,sw9,sw5,sw26,sw104]
  | 19 => [sw0,sw1,sw2,sw123,sw9,sw26,sw104]
  | 20 => [sw18,sw0,sw1,sw2,sw9,sw26,sw75,sw104]
  | 21 => [sw18,sw0,sw1,sw2,sw9,sw26,sw120]
  | 22 => [sw18,sw0,sw1,sw80,sw5,sw26,sw104]
  | 23 => [sw18,sw0,sw1,sw80,sw2,sw9,sw26,sw104,sw115]
  | 24 => [sw18,sw0,sw1,sw2,sw9,sw26,sw90,sw104]
  | 25 => [sw18,sw0,sw1,sw2,sw9,sw5,sw26,sw104,sw115]
  | 26 => [sw0,sw1,sw11,sw2,sw224,sw9,sw26,sw104]
  | 27 => [sw112,sw11,sw2,sw9,sw26,sw104]
  | 28 => [sw0,sw11,sw80,sw2,sw9,sw26,sw113,sw104]
  | 29 => [sw0,sw11,sw2,sw9,sw5,sw26,sw113,sw104]
  | 30 => [sw0,sw11,sw2,sw9,sw26,sw113,sw104,sw155]
  | 31 => [sw0,sw11,sw2,sw9,sw113,sw104,sw115]
  | 32 => [sw0,sw1,sw11,sw2,sw156,sw9,sw26,sw104]
  | 33 => [sw0,sw1,sw11,sw2,sw9,sw26,sw104,sw225]
  | 34 => [sw0,sw1,sw64,sw226,sw2,sw9,sw26,sw104]
  | 35 => [sw0,sw1,sw64,sw129,sw2,sw9,sw26]
  | 36 => [sw0,sw1,sw64,sw11,sw2,sw9,sw26,sw104,sw137]
  | 37 => [sw0,sw1,sw80,sw2,sw9,sw26,sw157,sw104]
  | 38 => [sw0,sw1,sw2,sw9,sw5,sw26,sw157,sw104]
  | 39 => [sw0,sw1,sw2,sw9,sw26,sw157,sw104,sw155]
  | 40 => [sw0,sw1,sw129,sw11,sw80,sw2,sw9,sw26]
  | 41 => [sw0,sw1,sw129,sw11,sw2,sw9,sw5,sw26]
  | 42 => [sw0,sw1,sw80,sw2,sw9,sw26,sw104,sw159]
  | 43 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104,sw159]
  | 44 => [sw0,sw1,sw11,sw2,sw9,sw26,sw75,sw104]
  | 45 => [sw0,sw1,sw11,sw2,sw9,sw26,sw104,sw120]
  | 46 => [sw0,sw1,sw11,sw2,sw9,sw26,sw120]
  | 47 => [sw0,sw1,sw11,sw80,sw5,sw26,sw104]
  | 48 => [sw0,sw1,sw11,sw80,sw2,sw9,sw26,sw104,sw115]
  | 49 => [sw40,sw0,sw1,sw11,sw2,sw9,sw5,sw26,sw104]
  | 50 => [sw0,sw1,sw103,sw11,sw2,sw9,sw5,sw26,sw104]
  | 51 => [sw0,sw1,sw103,sw11,sw2,sw9,sw26,sw104]
  | 52 => [sw0,sw1,sw103,sw2,sw9,sw5,sw26,sw104]
  | 53 => [sw0,sw1,sw103,sw2,sw9,sw26,sw104]
  | 54 => [sw0,sw1,sw11,sw2,sw9,sw26,sw90,sw104]
  | 55 => [sw0,sw1,sw11,sw2,sw9,sw26,sw104,sw227]
  | 56 => [sw0,sw1,sw11,sw2,sw9,sw5,sw26,sw104,sw115]
  | 57 => [sw0,sw1,sw11,sw2,sw9,sw26,sw82,sw104,sw137]
  | 58 => [sw0,sw1,sw11,sw2,sw9,sw26,sw104,sw228]
  | 59 => [sw0,sw1,sw134,sw11,sw2,sw9,sw26,sw104,sw155]
  | 60 => [sw0,sw1,sw134,sw11,sw2,sw9,sw26,sw104]
  | 61 => [sw0,sw1,sw134,sw2,sw9,sw26,sw104,sw155]
  | 62 => [sw0,sw1,sw134,sw2,sw9,sw26,sw104]
  | 63 => [sw0,sw1,sw11,sw2,sw9,sw26,sw155,sw137]
  | _ => []
noncomputable def s28_st9_1 : Nat → List Nat
  | 0 => [sw0,sw1,sw11,sw220,sw2,sw9,sw26,sw104,sw137]
  | 1 => [sw0,sw1,sw11,sw2,sw9,sw26,sw155,sw115]
  | 2 => [sw0,sw1,sw229,sw2,sw9,sw26,sw104,sw137]
  | 3 => [sw0,sw1,sw2,sw224,sw9,sw26,sw140,sw104]
  | 4 => [sw0,sw1,sw2,sw224,sw9,sw26,sw113,sw104]
  | 5 => [sw0,sw15,sw1,sw2,sw9,sw26,sw166,sw104]
  | 6 => [sw0,sw1,sw2,sw3,sw9,sw26,sw166,sw104]
  | 7 => [sw0,sw1,sw2,sw9,sw30,sw113,sw104]
  | 8 => [sw0,sw1,sw2,sw9,sw26,sw30,sw104,sw186]
  | 9 => [sw0,sw1,sw2,sw9,sw30,sw83,sw104]
  | 10 => [sw0,sw1,sw2,sw9,sw26,sw30,sw104,sw137]
  | 11 => [sw0,sw1,sw2,sw9,sw30,sw104,sw115]
  | 12 => [sw0,sw1,sw2,sw3,sw9,sw26,sw104,sw230]
  | 13 => [sw0,sw1,sw2,sw9,sw26,sw113,sw104,sw231]
  | 14 => [sw0,sw1,sw2,sw9,sw26,sw82,sw104,sw230]
  | 15 => [sw0,sw1,sw167,sw2,sw9,sw26,sw104]
  | 16 => [sw23,sw0,sw1,sw2,sw9,sw26,sw43,sw104]
  | 17 => [sw23,sw0,sw1,sw2,sw9,sw26,sw104,sw232]
  | 18 => [sw23,sw0,sw51,sw1,sw2,sw9,sw26,sw104,sw115]
  | 19 => [sw23,sw0,sw1,sw2,sw9,sw26,sw233,sw104]
  | 20 => [sw23,sw0,sw1,sw2,sw9,sw26,sw104,sw234]
  | 21 => [sw23,sw0,sw1,sw2,sw9,sw4,sw26,sw104,sw115]
  | 22 => [sw23,sw0,sw1,sw2,sw235,sw9,sw26,sw113,sw104]
  | 23 => [sw23,sw0,sw1,sw2,sw9,sw113,sw104,sw115]
  | 24 => [sw23,sw0,sw1,sw2,sw9,sw26,sw104,sw205]
  | 25 => [sw23,sw0,sw1,sw2,sw9,sw26,sw104,sw236]
  | 26 => [sw23,sw0,sw237,sw1,sw2,sw9,sw26,sw104,sw137]
  | 27 => [sw23,sw0,sw1,sw2,sw9,sw26,sw137,sw115]
  | 28 => [sw0,sw1,sw2,sw57,sw9,sw4,sw26,sw104]
  | 29 => [sw0,sw1,sw2,sw57,sw9,sw26,sw104]
  | 30 => [sw0,sw1,sw2,sw41,sw9,sw26,sw233,sw104]
  | 31 => [sw0,sw1,sw2,sw41,sw9,sw26,sw104,sw234]
  | 32 => [sw0,sw1,sw2,sw41,sw9,sw4,sw26,sw104,sw115]
  | 33 => [sw0,sw1,sw2,sw136,sw9,sw26,sw113,sw104]
  | 34 => [sw0,sw1,sw2,sw136,sw9,sw26,sw104]
  | 35 => [sw0,sw1,sw2,sw41,sw9,sw26,sw113,sw104,sw137]
  | 36 => [sw0,sw1,sw2,sw41,sw9,sw113,sw104,sw115]
  | 37 => [sw0,sw1,sw2,sw41,sw9,sw26,sw104,sw205]
  | 38 => [sw0,sw1,sw2,sw41,sw9,sw26,sw83,sw104,sw186]
  | 39 => [sw0,sw1,sw2,sw41,sw9,sw26,sw104,sw236]
  | 40 => [sw0,sw1,sw2,sw138,sw9,sw26,sw104,sw137]
  | 41 => [sw0,sw1,sw2,sw138,sw9,sw26,sw104]
  | 42 => [sw0,sw1,sw2,sw41,sw9,sw26,sw137,sw115]
  | 43 => [sw0,sw1,sw2,sw182,sw9,sw26,sw104]
  | 44 => [sw0,sw1,sw2,sw3,sw9,sw26,sw140,sw104,sw137]
  | 45 => [sw0,sw1,sw80,sw2,sw9,sw140,sw113,sw104]
  | 46 => [sw0,sw1,sw2,sw9,sw5,sw140,sw113,sw104]
  | 47 => [sw0,sw1,sw203,sw2,sw9,sw140,sw113,sw104]
  | 48 => [sw0,sw1,sw2,sw9,sw140,sw113,sw104,sw155]
  | 49 => [sw0,sw1,sw80,sw2,sw9,sw26,sw140,sw104,sw186]
  | 50 => [sw0,sw1,sw2,sw9,sw5,sw26,sw140,sw104,sw186]
  | 51 => [sw0,sw1,sw2,sw9,sw140,sw75,sw104]
  | 52 => [sw0,sw1,sw2,sw9,sw26,sw140,sw104,sw120]
  | 53 => [sw0,sw1,sw2,sw9,sw26,sw140,sw120]
  | 54 => [sw0,sw1,sw80,sw5,sw26,sw140,sw104]
  | 55 => [sw0,sw1,sw80,sw2,sw9,sw26,sw104,sw188]
  | 56 => [sw40,sw0,sw1,sw2,sw9,sw5,sw26,sw140,sw104]
  | 57 => [sw0,sw1,sw2,sw9,sw139,sw5,sw26,sw140,sw104]
  | 58 => [sw0,sw1,sw2,sw9,sw139,sw5,sw26,sw104]
  | 59 => [sw0,sw1,sw2,sw9,sw139,sw26,sw140,sw104]
  | 60 => [sw0,sw1,sw2,sw9,sw139,sw26,sw104]
  | 61 => [sw0,sw1,sw2,sw9,sw26,sw140,sw104,sw227]
  | 62 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104,sw188]
  | 63 => [sw0,sw1,sw2,sw9,sw192,sw26,sw140,sw104]
  | _ => []
noncomputable def s28_st9_2 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26,sw140,sw104,sw238]
  | 1 => [sw0,sw1,sw191,sw2,sw239,sw9,sw26,sw104]
  | 2 => [sw0,sw1,sw191,sw2,sw9,sw26,sw140,sw104,sw137]
  | 3 => [sw0,sw1,sw2,sw9,sw26,sw140,sw155,sw137]
  | 4 => [sw0,sw1,sw220,sw2,sw9,sw26,sw140,sw104,sw137]
  | 5 => [sw0,sw1,sw2,sw9,sw26,sw240,sw140,sw104]
  | 6 => [sw0,sw1,sw2,sw9,sw26,sw240,sw104,sw155]
  | 7 => [sw0,sw1,sw2,sw9,sw26,sw240,sw104]
  | 8 => [sw0,sw1,sw2,sw3,sw9,sw26,sw83,sw104,sw193]
  | 9 => [sw0,sw1,sw80,sw2,sw9,sw26,sw113,sw104,sw193]
  | 10 => [sw0,sw1,sw2,sw9,sw5,sw26,sw113,sw104,sw193]
  | 11 => [sw0,sw1,sw2,sw9,sw26,sw241,sw113,sw104]
  | 12 => [sw0,sw1,sw2,sw242,sw9,sw26,sw104,sw193]
  | 13 => [sw0,sw1,sw2,sw9,sw26,sw75,sw104,sw193]
  | 14 => [sw0,sw1,sw80,sw5,sw26,sw104,sw193]
  | 15 => [sw0,sw1,sw243,sw2,sw9,sw26,sw104,sw137]
  | 16 => [sw0,sw1,sw2,sw9,sw244,sw83,sw104]
  | 17 => [sw0,sw1,sw2,sw9,sw26,sw244,sw104,sw137]
  | 18 => [sw0,sw1,sw2,sw9,sw244,sw104,sw115]
  | 19 => [sw0,sw1,sw2,sw9,sw26,sw82,sw104,sw232]
  | 20 => [sw245,sw0,sw51,sw1,sw2,sw9,sw26,sw104]
  | 21 => [sw209,sw0,sw51,sw1,sw2,sw9,sw26,sw104]
  | 22 => [sw217,sw0,sw15,sw1,sw2,sw9,sw26,sw104]
  | 23 => [sw72,sw0,sw1,sw2,sw3,sw9,sw246,sw26,sw104]
  | 24 => [sw0,sw1,sw2,sw54,sw9,sw4,sw26,sw104]
  | 25 => [sw72,sw0,sw1,sw2,sw247,sw9,sw26,sw104]
  | 26 => [sw0,sw1,sw2,sw9,sw26,sw248,sw104]
  | 27 => [sw72,sw0,sw1,sw2,sw9,sw26,sw83,sw104]
  | 28 => [sw245,sw0,sw1,sw2,sw9,sw4,sw26,sw104]
  | 29 => [sw0,sw1,sw2,sw3,sw9,sw26,sw104,sw236]
  | 30 => [sw209,sw0,sw1,sw2,sw9,sw4,sw26,sw104]
  | 31 => [sw0,sw1,sw2,sw199,sw9,sw26,sw104,sw137]
  | 32 => [sw0,sw1,sw2,sw199,sw9,sw26,sw104]
  | 33 => [sw0,sw1,sw2,sw3,sw9,sw26,sw137,sw115]
  | 34 => [sw217,sw0,sw1,sw2,sw3,sw9,sw26,sw104]
  | 35 => [sw112,sw0,sw1,sw2,sw201,sw9,sw26,sw113,sw104]
  | 36 => [sw0,sw1,sw2,sw201,sw9,sw26,sw113,sw104]
  | 37 => [sw112,sw0,sw1,sw2,sw9,sw84,sw113,sw104]
  | 38 => [sw0,sw1,sw2,sw9,sw26,sw113,sw104,sw249]
  | 39 => [sw112,sw0,sw1,sw80,sw2,sw9,sw26,sw113,sw104]
  | 40 => [sw112,sw0,sw1,sw2,sw9,sw5,sw26,sw113,sw104]
  | 41 => [sw112,sw0,sw1,sw203,sw2,sw9,sw26,sw104]
  | 42 => [sw112,sw0,sw1,sw2,sw9,sw113,sw104,sw115]
  | 43 => [sw112,sw0,sw1,sw80,sw2,sw9,sw26,sw104]
  | 44 => [sw112,sw0,sw1,sw2,sw9,sw5,sw26,sw104]
  | 45 => [sw0,sw1,sw2,sw9,sw113,sw75,sw104]
  | 46 => [sw0,sw1,sw2,sw9,sw26,sw113,sw104,sw120]
  | 47 => [sw0,sw1,sw2,sw9,sw26,sw113,sw120]
  | 48 => [sw0,sw1,sw80,sw5,sw26,sw113,sw104]
  | 49 => [sw0,sw1,sw80,sw2,sw9,sw113,sw104,sw115]
  | 50 => [sw0,sw1,sw80,sw2,sw9,sw26,sw104,sw205]
  | 51 => [sw40,sw0,sw1,sw2,sw9,sw5,sw26,sw113,sw104]
  | 52 => [sw40,sw0,sw1,sw2,sw9,sw26,sw113,sw104]
  | 53 => [sw0,sw86,sw2,sw9,sw5,sw26,sw113,sw104]
  | 54 => [sw0,sw1,sw2,sw9,sw117,sw5,sw26,sw113,sw104]
  | 55 => [sw0,sw1,sw2,sw9,sw117,sw5,sw26,sw104]
  | 56 => [sw0,sw1,sw2,sw9,sw117,sw26,sw113,sw104]
  | 57 => [sw0,sw1,sw2,sw9,sw117,sw26,sw104]
  | 58 => [sw0,sw1,sw2,sw9,sw26,sw113,sw104,sw227]
  | 59 => [sw0,sw1,sw2,sw9,sw5,sw113,sw104,sw115]
  | 60 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104,sw205]
  | 61 => [sw0,sw1,sw2,sw9,sw185,sw26,sw113,sw104]
  | 62 => [sw0,sw1,sw2,sw9,sw26,sw113,sw104,sw250]
  | 63 => [sw0,sw1,sw203,sw2,sw235,sw9,sw26,sw104]
  | _ => []
noncomputable def s28_st9_3 : Nat → List Nat
  | 0 => [sw0,sw1,sw203,sw2,sw9,sw26,sw113,sw104,sw137]
  | 1 => [sw0,sw1,sw203,sw2,sw9,sw113,sw104,sw115]
  | 2 => [sw209,sw0,sw1,sw2,sw9,sw26,sw113,sw104]
  | 3 => [sw0,sw1,sw2,sw9,sw26,sw113,sw155,sw137]
  | 4 => [sw0,sw1,sw220,sw2,sw9,sw26,sw113,sw104,sw137]
  | 5 => [sw0,sw1,sw2,sw9,sw113,sw155,sw115]
  | 6 => [sw0,sw1,sw2,sw9,sw26,sw210,sw113,sw104]
  | 7 => [sw0,sw1,sw2,sw9,sw26,sw210,sw104,sw155]
  | 8 => [sw0,sw1,sw2,sw9,sw26,sw210,sw104]
  | 9 => [sw0,sw1,sw2,sw9,sw26,sw144,sw104]
  | 10 => [sw211,sw0,sw1,sw80,sw2,sw9,sw26,sw104]
  | 11 => [sw211,sw0,sw1,sw2,sw9,sw5,sw26,sw104]
  | 12 => [sw211,sw0,sw1,sw2,sw9,sw26,sw82,sw104]
  | 13 => [sw0,sw1,sw2,sw9,sw26,sw75,sw104,sw186]
  | 14 => [sw0,sw1,sw80,sw5,sw26,sw104,sw186]
  | 15 => [sw146,sw0,sw1,sw2,sw9,sw26,sw120]
  | 16 => [sw0,sw214,sw1,sw2,sw9,sw26,sw120]
  | 17 => [sw40,sw0,sw1,sw80,sw5,sw26,sw104]
  | 18 => [sw0,sw86,sw1,sw80,sw5,sw26,sw104]
  | 19 => [sw0,sw1,sw80,sw5,sw26,sw104,sw115]
  | 20 => [sw217,sw0,sw1,sw80,sw2,sw9,sw26,sw104]
  | 21 => [sw40,sw0,sw1,sw143,sw2,sw9,sw5,sw26,sw104]
  | 22 => [sw0,sw1,sw143,sw2,sw9,sw5,sw26,sw104]
  | 23 => [sw40,sw0,sw1,sw2,sw9,sw5,sw26,sw118,sw104]
  | 24 => [sw0,sw1,sw2,sw9,sw5,sw26,sw118,sw104]
  | 25 => [sw40,sw0,sw86,sw1,sw2,sw9,sw26,sw104]
  | 26 => [sw0,sw1,sw2,sw9,sw26,sw118,sw104]
  | 27 => [sw0,sw1,sw215,sw2,sw9,sw5,sw26,sw104]
  | 28 => [sw0,sw1,sw2,sw9,sw5,sw26,sw216,sw104]
  | 29 => [sw207,sw1,sw2,sw9,sw26,sw104]
  | 30 => [sw217,sw0,sw1,sw2,sw9,sw5,sw26,sw104]
  | 31 => [sw209,sw0,sw1,sw2,sw9,sw26,sw83,sw104]
  | 32 => [sw0,sw1,sw2,sw9,sw26,sw251,sw104,sw137]
  | 33 => [sw0,sw1,sw219,sw2,sw9,sw26,sw104,sw155]
  | 34 => [sw0,sw1,sw2,sw9,sw26,sw252,sw104,sw155]
  | 35 => [sw209,sw0,sw218,sw1,sw2,sw9,sw26,sw104]
  | 36 => [sw209,sw0,sw1,sw2,sw253,sw9,sw26,sw104]
  | 37 => [sw0,sw1,sw2,sw9,sw26,sw252,sw104]
  | 38 => [sw209,sw0,sw1,sw2,sw9,sw26,sw115]
  | 39 => [sw0,sw1,sw222,sw2,sw9,sw26,sw104,sw155]
  | 40 => [sw0,sw1,sw2,sw9,sw26,sw254,sw104,sw155]
  | 41 => [sw0,sw218,sw1,sw2,sw253,sw9,sw26,sw104]
  | 42 => [sw0,sw1,sw2,sw255,sw9,sw26,sw104,sw137]
  | 43 => [sw0,sw1,sw2,sw256,sw9,sw26,sw104,sw137]
  | 44 => [sw0,sw1,sw2,sw9,sw26,sw257,sw104,sw137]
  | _ => []
noncomputable def s28_st9 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s28_st9_0 (i % 64)
  | 1 => s28_st9_1 (i % 64)
  | 2 => s28_st9_2 (i % 64)
  | 3 => s28_st9_3 (i % 64)
  | _ => []
noncomputable def s28_h9_0 : Nat → List (List Nat)
  | 0 => [[7,8],[9,10],[9,10,11],[9],[7],[9,1,3],[9,12],[8],[8],[8],[7],[8],[8],[],[10,9],[7],[13],[12,10,13],[10,4,9],[7],[13,14,2],[12,10,13],[7],[],[10,9],[],[7],[12,13,15]]
  | 1 => [[18,19,20],[18,1,19,3],[18,19],[21,19],[20,22,19],[22,19],[22,19],[18,0,23],[18],[18,21],[18,24,25],[18,24],[18,24],[],[],[18,7,20,26,27],[18,26,27],[18,16,26,15,10000],[26,29,10064],[18,20,26],[18,26],[18,26],[20,21,26,29],[21,29],[21,29],[],[20,26,10128],[35,34,33]]
  | 2 => [[9,36,37],[9,31],[9],[9,1,3],[9,37,38],[9,37],[9,12],[26,31],[29,9],[30,36],[26,30,36],[30,36],[12,36],[26,29,10064],[],[26,39,31],[26,31],[12,31],[],[26,39,9],[29,9],[12],[26,39,9,27],[2000,10192,41,10256,2,27],[12,16,15],[],[12,39,10320],[12,46,40]]
  | 3 => [[31,11],[26,11],[48,11],[27],[26,1,11],[43,11],[26,23],[31,23],[27],[26,0,23],[31,23],[26,31],[26,27],[],[26,28],[27],[26,49,27],[43,28],[26,0,27],[27],[26,16,27]]
  | 4 => [[18,19,20],[18,1,19,3],[18,19],[41],[20,26,19],[26],[41],[18,0,7],[18],[18,24],[18,24,27],[18,24],[18,24],[],[18,26,10385],[18,7,20,26,0],[],[18,16,26,15,10448],[18,26],[18,20,26],[26],[18,26],[20,26,27],[27,41],[50,28],[],[20,26,27],[27,41]]
  | 5 => [[15,16],[16],[16],[16],[16],[15],[15,1],[15],[15],[15],[15],[15],[15],[26,31],[26,52,28],[26,28],[15,16],[],[26,52,28],[28,10],[15],[15,29],[],[15],[15,7],[15],[15,28,10512],[]]
  | 6 => [[15,11],[16],[16],[16],[15,16],[15,1],[15],[15],[15],[15],[15],[10128,10320],[27],[15],[15,55],[27],[15],[15,49],[15,16],[15,0],[]]
  | 7 => [[],[1,3],[1,3],[1],[1],[3],[3],[3],[3],[10576,10640],[10704,10768],[16],[10705,10769],[16],[16]]
  | 8 => [[18,19,10576],[18,1,19,3],[18,19],[21,19],[22,19],[22,19],[18,0,23],[18],[18,21],[18,25],[18,25],[],[],[18,49,27],[18,16,49,15,10832],[49,55,10896],[18,55],[18,55],[21,49],[21,49],[35,10960]]
  | 9 => [[9,36,10640],[9,31],[9],[9,1,3],[9,38],[9,12],[30,31],[30,9],[30,36],[30,36],[12,36],[49,55,10896],[],[55,31],[12,31],[],[49,9],[12],[11024,11088,9,27],[12,16,15],[12,11152]]
  | 10 => [[18,19,10704],[18,1,19,3],[18,19],[41,19],[41],[41,19],[18,0,23],[18],[18,64],[18,27],[18,64],[],[18,49,55,11217],[],[18,16,55,15,11280],[18,55],[27,55],[18,55],[41,27],[67,11344],[41,27]]
  | 11 => [[31,60,10768],[48],[48,60],[27],[27,1],[43,28],[31],[31,69],[27],[27,0],[31,28],[55,31],[27,55],[],[43],[27],[27,49],[43,28],[],[27],[27,16]]
  | 12 => [[15,16],[16],[16],[16],[15],[15,1],[15],[15],[15],[15],[15],[55,31],[55,28],[15,16],[],[11345,28],[15],[15,49],[15],[15,11408],[]]
  | 13 => [[15,16],[16],[16],[16],[15,16],[15,1],[15],[15],[15],[15],[15],[10960,11152],[27],[15],[15,55],[27],[15],[15,49],[15,16],[],[]]
  | 14 => [[12,19],[12,19,3],[12,19],[12],[12,19],[12,22],[12,22,17],[18,0,25],[18],[18,12],[18,25],[12,25],[12,18,25],[],[],[18,33,28],[12,33,15],[12,4,33,15],[12,33,11472],[18,33],[12,33],[12,18,33],[21,12],[12,33],[12,4,33],[12,33],[12,13,33],[]]
  | 15 => [[9,12],[9,12],[9],[9,1,3],[9,12],[9,12],[9,12],[30,31],[12],[12,0],[30,36],[12],[12,17],[12,33,11472],[],[33,31],[12,31],[12,2],[],[12],[12],[12],[12,45],[12,15],[12,16,2],[12],[12,40],[]]
  | 16 => [[31,43],[33,31],[48,57],[28],[28,1],[28,43],[28,23],[31],[31,43],[28],[28,0],[28],[28,11],[33,31],[28,33],[],[28],[28,20],[28],[28,72],[28],[28,10],[],[28],[28],[28],[28,16,2],[]]
  | 17 => [[],[],[9,18,19,11536],[9,18],[9],[9,19,20,10576],[9,12],[],[9,19,3],[9,19],[9,19],[9,20],[9,22],[18,19],[18,19],[19],[19],[12,19],[],[],[18,11,19,20],[12,19,15,11600],[9,19,11664],[18,19],[12,19],[20],[12],[12,20]]
  | 18 => [[],[],[9],[9],[9],[9,37,10640],[9],[],[9,31],[9],[9,3],[9],[9],[19],[9],[9,37,11728],[20],[12],[9,19,11664],[],[19,20],[12],[],[9],[9],[9,11],[9,12],[12]]
  | 19 => [[18,19,11536],[18,19],[18,1,19,3],[21,19],[22,19],[22,19],[18],[18,0,4],[18,21],[18,25],[18,25],[18,25],[18,73,74,11792],[18,26],[18,73],[18,2,21,0],[18,5,11856,27],[18,6,11920,15],[21,29],[21,74],[26,11984]]
  | 20 => [[],[],[18,20,13],[18,4,21,29],[18,13,26,57,27],[18,13,0,26,57,27],[18,50,57],[19,20],[18,19],[21,19],[20,19],[20,1,3],[57],[18],[18,21],[18,24,57],[18,24,23],[18,24],[18,26],[18,20],[18,20,7],[18,26],[20,21,26],[20,21,26,7],[21,29],[],[20,26],[20,12,26,15]]
  | 21 => [[],[],[15,17],[15,74],[15,10000,10832],[15],[15,11600],[18,19],[21,19],[26,19],[15],[15],[15],[15],[15],[18,73],[18,26],[15],[21,29],[15],[15]]
  | 22 => [[],[],[9,4,18,30,73,11792],[9,30,2],[9,14,30,10064,10896],[9,17,12,11472],[19,11664],[9,19],[9],[9,19],[9,12],[18],[18,30],[18,30],[12,30],[],[18,26],[12,73],[26,9],[12],[12,12048]]
  | 23 => [[],[],[12,13,14,35,26,11984],[20,13],[13,29],[13,35,26,10128],[17,33],[9,35,33],[20],[12,11],[],[],[],[35],[9,19],[15,23],[],[],[75],[],[18,24],[],[],[7,26],[12,26,15],[18,26,15],[26,12,12048],[],[26],[18,26],[],[29],[21,9],[],[],[]]
  | 24 => [[],[],[9,2],[9],[9,27],[9,0,2],[9,12],[9],[9],[9],[9],[9,1],[9],[26,31],[9],[26,31],[9,0],[12],[9],[26],[],[12],[9],[],[9],[],[12],[9,12]]
  | 25 => [[],[],[12,13,17],[12,76],[12,15,17],[12,39,10320],[12],[9,12,33,40],[12],[],[],[12],[],[12],[9,12],[],[],[15,12],[43],[],[18,43],[26,12,12048],[],[],[43],[18,31],[],[],[12],[12],[7,12],[12,15],[12,44,45],[],[],[]]
  | 26 => [[1],[],[1],[1],[1,37],[1],[1],[],[19,38],[19,31,23],[19,38],[19,37],[16],[19,37,77],[37,77],[37,4],[20,13,37],[16],[],[19,61,31],[19,20,37],[16],[37],[20,31,37],[16],[20,37],[16],[16]]
  | 27 => [[],[1],[1],[1],[1],[11],[11],[11],[11],[12112,12176],[11],[16],[11],[16],[11]]
  | 28 => [[],[19,20,3],[19],[20],[20],[20,24,12112],[20],[19,20,3],[19,20],[20],[20],[20,14],[20],[],[],[19,11,20,12240],[19,20,23],[19,20,59,12304],[20,81,12368],[19,20],[19,20],[19,20],[20],[24],[61,81],[],[20,12432],[24]]
  | 29 => [[],[20],[37],[37],[20,37],[37,86,12176],[37],[20],[37],[37,12496,12560],[20,37],[24,37,14],[37],[20,81,12368],[],[20],[20,24],[20,82],[],[20,37],[81],[81,87],[20,37],[86],[82,44,59],[],[20,37,12624],[82,24]]
  | 30 => [[],[20],[57,20],[20,59],[57,16,59],[44],[57,15,3],[20],[91],[20,91],[24,16,52],[44,90],[59,91],[20,82],[20],[20,24],[20],[],[20,57],[59],[44,15,59],[59,81],[],[20,15,59,12688],[20,15,57],[44,15],[59],[]]
  | 31 => [[],[11],[11],[11,23],[11],[11],[11],[11],[11,5],[11],[11,45,93],[12432,12624],[23],[44,15,12688],[44,15],[23],[44,15,12689],[44,15],[23],[23],[]]
  | 32 => [[19,37],[],[19],[37],[37],[20],[37],[],[19],[19,24],[19,24],[19,24,37],[19,24],[19,37,94,12752],[37,94,12816],[37,4],[20,13,37],[37,17],[],[19,61,97],[19,20,37],[19,31,94],[37],[20,31,37],[43,16,15],[20,37],[43,95],[20,37]]
  | 33 => [[15],[],[19],[59,19],[20],[15],[15,1],[],[15],[15],[15,59],[15],[15],[19,26,79],[91,72],[20,26,28],[15,91,98],[15,91,98],[19,79],[19,20],[15,19],[15,3],[20,59],[15],[15,61],[15],[15,11],[]]
  | 34 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3,11],[3],[19,4,96,99,12816],[],[19,4,96,99,12753],[11],[19,96,72],[19,96,99,12752],[],[11],[61,53,99,33],[19,61,96],[11],[19,96],[11],[61,99],[11]]
  | 35 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[19,6,53,98],[],[19,100,76],[11],[19,53,98],[53,98],[11],[19,100],[11],[11]]
  | 36 => [[101],[9,15],[],[44],[],[],[],[64,3],[15,16],[],[68],[],[102],[],[3,23],[],[],[61,103,9,104],[44,59],[12,103,15],[18,103,9,15],[44,95,101],[99,101],[105,101],[98],[101,2007,12880],[61],[44],[103],[18,103],[],[61],[],[108],[11,108],[]]
  | 37 => [[19],[19,3],[19],[19],[19],[],[19],[19,23],[19],[19],[19],[],[19],[],[],[19,20,27],[19,4,3],[19,28,12944],[19,61,13008],[19],[19,26],[19],[20],[19,4],[61],[],[20],[19,17]]
  | 38 => [[19],[19],[37],[37],[20],[],[37],[19],[19,24],[19,24],[19,24],[],[19,24],[19,61,13008],[],[19,20],[19,26,37,51],[19,109],[],[20,37],[37,4],[61,110],[20,37],[37,13072,13136],[109,44,28],[],[20,37],[37,12,17]]
  | 39 => [[19],[19],[57,19],[20],[],[28],[28,57],[19],[19,24],[19,24],[],[19,24],[19,24],[19,109],[19,20],[19,26,28,51],[19],[],[20,28],[28,10,112],[28],[28,61],[],[20,28],[20,28],[28,6],[28,13200,2],[]]
  | 40 => [[19],[19],[],[19,3],[19],[19],[19],[19],[],[19,23],[19],[19],[19,20],[],[19,113,13264],[19],[35,61],[20],[19,100,3],[19,100],[19,61,114],[19,20],[],[],[19,20],[19,61,13328],[19],[20]]
  | 41 => [[12],[12],[],[12,19],[12],[12,16,3],[12,19],[12,24],[],[19],[19,12],[19,12,23],[19,24,37],[],[12,43,95],[12,95],[12,16,95],[12,37],[19,95],[37,114],[37,95,13392],[20,37],[19,61,13328],[],[19,20],[],[20,12],[20,12,37]]
  | 42 => [[19],[19],[19],[19],[19],[19],[],[19],[19],[19],[19],[19],[],[],[],[19,20],[19,15],[19,4,3],[19,61,13456],[19],[19],[19,26],[20],[33],[19,4],[20],[19,13],[]]
  | 43 => [[12,19],[12,19],[12],[12,16,3],[12,19],[12],[],[19],[19,12],[19,12,23],[19,24],[12,24],[],[19,61,13456],[],[19,20],[12,33],[19,26,2],[],[20,12],[12],[37,4],[20,12,28],[12,16,15],[37,95,13520],[12,33],[20,13,37],[]]
  | 44 => [[19,20],[],[19],[20],[20],[20],[20],[],[19],[19,24],[19,20,24,12240],[19,20,23],[19,24],[19,20],[20,4],[20,27],[20,14,3],[20,50,116],[19,20],[19,20],[19,20],[19,20],[20],[20,8],[57,59],[],[20],[20,15]]
  | 45 => [[15],[],[19],[35,19],[20],[15,113],[15,1],[],[15],[15],[15,59],[15],[15],[19,26,17],[61,4,76],[20,14,28],[15,113],[15,13584,13648],[19,79],[19,20],[15,19],[15,19],[20,59],[15,61],[15,61],[15,20],[15,11],[]]
  | 46 => [[15,11600],[],[19],[61],[20],[13712,15],[],[15,19],[15,24],[15,24,12304],[15],[19,26,17],[61,4,76],[20,14,12944],[13776,13840,13904,13968,15],[19,79],[19,20],[19,15],[20,85],[61,15],[20,15]]
  | 47 => [[19,11664],[],[19,79],[14032,19],[20],[95,19],[],[19,79],[19,24],[19,24,12368],[19,24],[19,4,79],[14096,14160,14224,14288,19,2],[20,14,13008],[95,13328,17,19,13456],[],[19,20],[19,79],[20,94],[95],[20,14352]]
  | 48 => [[20],[],[16,11,20],[],[],[],[20],[20],[],[15,23,20],[],[],[24,12432],[],[18,24],[20,14,11],[20,26],[20,13,14],[13,20],[20,17],[20,83,84],[],[],[11,20],[16,20,15],[18,20,15],[20,85,14352],[],[20],[18,20],[],[85],[21,85],[],[],[]]
  | 49 => [[],[9,24],[],[9,31],[9],[],[9,37],[9,12],[9],[],[31],[9],[9,37],[],[9],[],[],[],[19,9],[37],[],[48],[9],[37,9,14416],[13,37],[12],[19,9,14032],[],[],[],[],[],[],[20,9],[12],[]]
  | 50 => [[9],[9,19],[],[],[],[37],[],[],[19,24],[],[],[],[19,24],[37],[],[],[19,31],[37],[],[20,37],[12,95],[94],[99,9],[19,9,37],[37],[37,12,95],[19,61,14096],[],[],[],[],[],[],[20,37],[95],[]]
  | 51 => [[19,37],[37],[],[19],[37],[20],[37],[19,24],[],[19],[19,24],[19,24,37],[19,24],[],[19,37],[37],[20,37],[95,2012,15],[19,96,37],[37,99],[20,37],[37,95,13392],[19,61,14160,37],[19,20],[19,94],[20,37],[61,104],[20,37]]
  | 52 => [[9,37],[9,37],[9,31],[9],[9,14416,37],[9,37],[9,12],[31,86],[31],[31,9],[31,38,86],[31,86,12496],[12,43],[94],[99,9],[],[37,2009,14480],[12,95],[94,99,14224],[],[37,31],[12,31],[],[37,9],[12],[37,9,94],[12,95],[12,95]]
  | 53 => [[38,11728],[14416,1,37],[96,37],[99,37],[37],[95,37],[38,86],[38,86],[38,86],[37,86,12560],[38,86],[96,94],[99,104],[37,14544,27],[95,14608,15],[96,99,14288,94],[37,94],[95],[37,104],[95,104],[37,14672]]
  | 54 => [[9],[],[9,20],[9],[9,20],[9,1,3],[9,12],[],[20,24],[31,9],[20,24,37],[31,0,23],[12,24],[20,26,2],[37,10],[20,13,27],[37,94,14736],[12,37,17],[20,9],[20],[],[12,31],[20,9],[],[12],[],[12,37],[12,16,15]]
  | 55 => [[9],[],[9,31],[9],[9,59],[9,12],[9,1,15],[],[15],[15],[15,59],[12,15],[15,0],[94],[104],[120,13,28],[12,95],[15,14800,14864],[94],[94],[12,15],[],[104],[12],[],[12,15],[15,11],[]]
  | 56 => [[12],[],[],[],[16,11],[],[37],[9,19],[],[],[],[15,23],[88,12624],[],[19,24],[26,13],[13,12],[37,95,14672],[13,37],[37,12,17],[37,83],[20,85,14352],[],[],[95],[19,31],[],[],[119],[61,9],[11,37],[16,95,15],[95,44],[],[],[]]
  | 57 => [[57],[],[],[],[],[9,44],[],[48,11],[],[],[],[57],[15,59],[],[19,23],[33,10],[10,105],[13,28],[108,59,105],[95],[108,59,122],[],[95],[],[59],[19,31],[],[61,9],[85],[],[],[59],[11,57],[12,59,15],[20,59,15],[]]
  | 58 => [[15],[],[20],[48,20],[20],[15],[15,1],[],[15],[15],[15,57],[15],[15],[20,26,2],[92,10],[20,13,27],[15,92,17],[15,92,14928],[20,31],[20],[15],[],[20,57],[15],[15,61],[15],[],[]]
  | 59 => [[15],[15],[],[],[],[],[],[68,15],[15],[],[],[],[59],[],[15],[],[19,16],[123,119],[20,59],[91],[],[53,31],[2015],[92],[91,15,53],[15],[],[],[19],[],[],[15],[2015],[15],[20,15],[]]
  | 60 => [[15,92],[68,19],[],[19],[68,19],[20],[44],[15,24],[],[15,19],[15,24],[15,24,91],[15],[],[19,91],[2015,61,104],[20,92],[44,91],[19,53,91],[91,12881],[20,92],[44,91,53,98],[19,94],[19,20],[19,15],[20,92],[44,15,14992],[20,15,92]]
  | 61 => [[15],[15],[48],[48,92],[48,59],[15],[15,53],[15],[15],[15],[15],[15],[15],[53],[53,76],[53,28],[15,53,6],[],[53],[53],[15,53],[],[92,59],[15],[15,53],[15],[15,53],[]]
  | 62 => [[15,91],[53,1,92],[53,92],[127,92],[92],[53,15],[15,91],[15,91],[15,91],[15,91],[15],[53,3,2],[53,4,125,54],[53,5,15056,27],[53,98],[53,94],[53,94],[53,98],[92,125],[53,15,15120],[53,15,15184]]
  | 63 => [[15],[],[16,95],[16,119],[16,59],[15],[15],[],[15],[15],[15,59],[15],[15],[103,95],[123,119],[126,13,28],[15,14992,15120],[15,14993,15121],[103,95],[103,59],[],[15,19],[123,59],[15,61],[],[15],[15],[15,79]]
  | _ => []
noncomputable def s28_h9_1 : Nat → List (List Nat)
  | 0 => [[9],[],[9,44,103,101],[],[],[],[],[35,15],[],[15,103,102],[],[],[59],[],[15],[103,44,101],[103],[72,9],[84,28],[113],[2007,106,15],[],[61,9],[44,59],[12,15],[],[9],[],[15],[15],[],[104],[],[15],[20,15],[]]
  | 1 => [[15],[],[16,20],[16,20],[16,20],[15,16],[15],[],[15],[15],[15,59,12688],[15],[15],[20,26,13],[92,13],[20,13,28],[15,92,15184],[15,92,93],[20,95],[20],[],[15,19,79],[20,59],[15],[15],[15],[],[15,11]]
  | 2 => [[9,16],[9,16],[9,16],[9],[9,16],[9,12],[9,1,3],[],[33,68],[81,9],[102],[12,16],[102],[33,68,15],[81,4,9],[102,14],[12,16],[102,106,15248],[33,9],[33,59],[12,16,128],[33,18,94],[81,9],[12,16],[],[12,16,129],[59,23,129],[]]
  | 3 => [[1],[1],[1],[1],[1],[],[1],[19,38],[19,13,23],[13,14],[13,14,38],[19,31,37],[16],[],[13,14],[13,14],[19,77,37],[16],[13,3,14],[13,5,14],[37,77],[16],[13],[13,14],[13,14],[],[13,14],[16]]
  | 4 => [[31,37],[57,13],[57,13,3],[13,14],[13,14,38],[57,1,37],[43,37],[31,64],[31,0,23],[13,14],[13,14],[],[31,43],[],[13,14],[13,14],[130],[43,59],[13,3,14],[13,5,14],[130,42,15312],[43,45,15],[13],[13,14],[13,14],[],[13,14,132],[43,57,132]]
  | 5 => [[20,1,11],[21,20],[20],[13,20],[13,127,20],[13,127,20],[64,20],[],[],[13,21,133],[13,20,58,27],[13,0,34,58,27],[20,16,58,28],[13],[13,21],[13,34,58],[13,0,34,23],[21,58],[13],[13,58],[13,18,2],[20,13],[13,21],[13,3,8],[13,105],[],[13,34,58],[13,17,34,15]]
  | 6 => [[48,64],[13],[13,1],[10,13],[13],[13,3],[48,64],[13],[],[10,13],[13,64],[13,23],[58,64],[],[10],[13],[13],[13],[10,4,13],[13,27],[13,14,2],[13,16],[10,13],[10,13],[10,13],[],[13,15376],[13,15]]
  | 7 => [[57,11],[24,11],[57,11],[24,11],[27,1],[50,11],[24],[58,24],[24,0],[],[50,24],[24,121],[24],[24,26,27,51],[24,28],[24,27],[27],[50,28],[24,1,0],[24,27],[27]]
  | 8 => [[16],[16],[16],[16],[16],[16],[16],[24],[24],[24],[24],[16],[],[24],[24],[24],[16],[24],[24,28],[24,28],[16],[24,134],[],[16],[24,27],[16],[24,26,15],[]]
  | 9 => [[9,11],[9,11],[9],[9,11],[9,1],[9,11],[26,121],[58,9],[26,27],[27],[12,28],[26,9],[26],[26,9],[12,28],[26,4,9],[],[12],[26,4,9],[12,27],[12,27]]
  | 10 => [[9,16],[9,16],[9],[9,16],[9,16],[9,12],[9,1,11],[33,105],[105],[28],[28,15],[12,16],[28,58],[33,9],[28,33],[28,33],[12,16,28],[28,20],[28],[28,4],[12,16],[],[],[12,16,28,15440],[28,27],[12,16,28,15],[28,26,15],[]]
  | 11 => [[16],[16],[16],[16],[16],[16],[26,121],[58,15377],[26,27],[16],[27],[26,121],[26],[16,121],[26,27],[26,27],[16,15440],[27],[16],[16],[]]
  | 12 => [[15],[33,10],[48,1,68],[10,68],[13,64],[15,48],[15,48],[15],[],[10,15],[13,15],[15],[15],[],[10],[13],[15],[15,18],[10,4,12],[13,14,28],[15],[15,18,16],[10,13],[10,15],[10,15],[13,15],[13,15],[]]
  | 13 => [[15,57],[24,57],[57],[24,28],[28,1],[15,57],[15,57],[15],[15],[15],[],[15],[15],[24,121],[24],[24,26,17],[15,24],[15,3],[24,28],[28,72],[15],[15,14],[],[15],[15,5],[15],[15,28,16],[]]
  | 14 => [[48,57],[33,10],[10,14],[13,14],[28,1],[28,48],[28,48],[33,10],[10,14],[13,14],[28,15],[28],[28,31],[10],[13,14],[],[28],[28,20],[10,13],[10,4,12],[10,14],[10,14],[],[13,14],[13,14],[28,15],[28,16,2],[]]
  | 15 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[21,23,77],[3],[21,5,15504,27],[21,6,15568,15],[21,77],[77],[77],[21,133],[21,133],[127,15632]]
  | 16 => [[],[3],[],[13,57,78],[13,24,57,27],[13,1,34,57,27],[18,50,57],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[13],[13,57],[13,18,2],[18,13],[13,78],[13,78],[13,57],[],[13,34,57],[13,12,34,33]]
  | 17 => [[],[3],[],[12,4,76],[12,14,33,28],[12,33,15],[12,33,1,15],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[18,12],[18,33],[12,33],[18,33],[59],[12,78],[33,78],[12,33],[33,11],[]]
  | 18 => [[],[12,13,14,137,138,15633],[15,23],[],[13,76],[13,137,58],[43,137,15],[9,137,15],[12,11],[],[],[],[],[64],[9,3],[],[20,17],[],[11,138,34,57],[12,138,33],[3,44,138,33],[],[],[68],[],[3,24],[],[],[13],[18,10],[],[105],[10,9],[],[],[]]
  | 19 => [[],[9,23],[],[9,54],[9,24,27],[9,1,23],[9,12],[9],[9],[9],[9],[9,1],[9],[24],[9],[24],[],[12],[9],[24],[9,18,26],[12],[9],[],[9],[],[12],[9,12]]
  | 20 => [[],[9,23],[],[9,54],[9,24],[9,12,15],[9,1,15],[9],[9],[9],[9],[9],[9,1],[24],[9],[24],[12],[],[9],[24],[12],[9,18,26],[9],[9],[],[12],[9,11],[]]
  | 21 => [[],[12,23],[],[12,76],[12,16,23],[12,24,15377],[12,15],[9,12,15],[],[],[],[12],[],[12],[9,3],[],[],[],[24],[],[3,24],[],[20,12,26],[],[24],[18,24],[],[],[12],[12],[11,12],[12],[12,44,140],[],[],[]]
  | 22 => [[],[21,24,23],[],[18,13,14,24,131,15697],[13,141],[13,24,27],[24,42,23],[24,28],[24],[],[41,3],[57],[57],[57],[],[],[3,11],[24],[24],[],[],[18,24],[],[],[24,131],[],[],[11,3],[],[57],[24],[24],[],[],[57],[57]]
  | 23 => [[],[24,15,57,23],[],[24,14,57,142],[24,57,23],[24,45,57,15],[24,45,34,57,15],[57],[11],[57],[57],[57],[57],[24],[68],[],[57],[57,3],[24,121],[24,57],[24,57,59],[24,34],[57],[57,59],[57],[57],[34,3,16],[]]
  | 24 => [[],[24,23],[],[24,142],[24,27],[24,15],[24,1,15],[24],[24],[57],[24],[33],[24,1],[24],[24],[24],[24],[],[24],[24],[24],[24,26],[24],[33],[24,78],[24],[],[]]
  | 25 => [[],[9,129],[],[9,54],[9,27],[9,12,15],[9,1,15],[9],[9],[9],[9],[9],[9,1],[33],[9],[57],[12],[9,3],[9],[33],[12,33],[9,18,26],[9],[9],[],[12],[],[]]
  | 26 => [[],[9,122,15760],[9,102],[],[9,54],[9,28],[9,12,15],[9,18,15],[9],[],[],[],[],[],[9,122],[],[33],[9],[59],[12],[],[33],[9],[],[],[9],[],[],[33],[18,9],[],[9],[],[33],[59],[]]
  | 27 => [[],[12,15,16,129],[],[12,14,16,76],[12,14,16,28,15440],[12,16,15],[12,16,15],[12,16],[16],[12],[12,16],[12,16],[12,16],[33],[105],[59],[33],[33],[33],[33],[33],[33],[59],[],[33,78],[33],[],[33,11]]
  | 28 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[],[3],[3],[21,145],[21],[21,145],[24],[12,125],[3],[],[21,146],[12,21,15],[],[21],[12],[21,146],[12,21,146],[12,146]]
  | 29 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[21,23,145],[21,145],[146,145],[147],[3],[21,5,15824,27],[21,6,15888,15],[21,148],[21,148],[146,15952]]
  | 30 => [[9,24],[9],[],[9],[9,57],[9,1,3],[9,12],[24],[61,8,23],[13,9],[13,24],[],[12,24],[],[13],[13],[24,19,2],[12,13],[13,14,9],[13,14,27],[146,149,16016],[12,13,28],[13],[],[12],[],[12,57],[12,16,146]]
  | 31 => [[9,24],[9],[],[9],[9,59],[9,12],[9,1,3],[24],[43,15,23],[43,9],[24],[12,24],[],[],[24,9],[24],[12,33],[24,19,2],[61,72,9],[24,43,28],[12,33],[146,147,16080],[24,9],[12],[],[12,33],[24,11,146],[]]
  | 32 => [[],[],[],[],[16,11],[],[64],[9,3],[],[15,23],[],[],[68],[],[3,24],[],[],[20,13],[],[13],[19,10],[14,12],[138,146,15952],[138,14],[138,12,76],[138,150],[],[],[105],[10,9],[11,57],[16,33],[61,44,9,33,146],[],[],[]]
  | 33 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[],[3],[24,42,7],[24,130],[11],[24,26,130],[24,59],[42,141],[3],[],[42,15],[11],[42,146],[57,59],[],[11,16144],[42,146]]
  | 34 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[26,130],[26,130],[11],[26,130],[42,4,16208,54],[3],[42,6,16272,15],[11],[132,16336],[11,16400]]
  | 35 => [[44],[],[],[],[59],[9,44],[],[57,3],[],[15,68],[],[43],[],[],[3,24],[],[],[],[33,10],[13],[19,13],[14,87],[14,28],[108,59,16336],[45,15],[108,59,16464],[],[10,9],[13],[],[],[59,16528],[11,57],[12,33],[59,122,146],[]]
  | 36 => [[11],[11],[],[11],[11],[11],[11],[43],[11,15],[43,68],[],[43],[43,44,3,57],[],[121,43],[121,43],[43,132],[44,43],[11,14],[11,16144,16400],[11,45,90],[11,45],[131,57],[43,59,16528],[44,57],[43,131,57],[44,3,57],[]]
  | 37 => [[43,24],[24],[],[57,44],[24,44],[43,33],[57,1,3],[24],[43,15,23],[43,24],[24],[43],[],[],[24,43],[24],[24,33],[24,19,2],[132,72],[24,43,27],[43,45,15],[132,146,16592],[24,57],[43,33],[146,10],[24,33],[],[]]
  | 38 => [[],[],[],[],[],[16,3],[],[9,11],[],[8,23],[],[],[3,24],[],[],[],[],[],[19,17],[],[20,10],[72,12],[23,28],[149,59,154],[12,28],[149,59,134],[61],[],[],[10,9],[],[],[11,57],[16,33],[13,43,9,24,146],[]]
  | 39 => [[9,44],[9],[],[9],[9,44],[9,12],[9,1,3],[33,13],[108,15],[13,9],[13,57],[12,33],[148,3],[],[13],[13],[12,13],[33,19,2],[13,14,9],[13,14,27],[12,13,15],[108,148,16656],[13],[12],[],[12,33],[],[]]
  | 40 => [[9,101],[9,17],[9,101],[9],[9,59],[9,12],[9,35,101],[17],[106,102],[106],[105,59],[12,17],[106,148],[17],[17],[17],[12,17],[17],[17],[105,59],[12,17],[],[105],[12,17],[],[12,17,156],[59,106,148],[]]
  | 41 => [[35,101],[17],[35,101],[35,101],[35,101],[17],[17],[106,0,16720,23],[106,148],[108,16464],[17],[17],[17],[17],[17],[17],[106,5,16784,27],[17],[106,148],[17],[17,16848]]
  | 42 => [[16,44],[16],[],[13,44],[13,44],[16,33],[16,33],[17],[17,15],[13,105],[13,59,16528],[122,33],[44,33],[],[13],[13],[17],[17],[13,14,17],[13,17,14],[17,156,16848],[17,45],[13],[],[13,44,151,33],[13,108],[],[33,108]]
  | 43 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[18,159],[18,23],[18,159],[18,4,16912,54],[18,2,23],[18,6,16976,15],[23],[160,17040],[23]]
  | 44 => [[],[],[9,44],[],[68],[],[],[48,3],[],[],[],[68],[15,68],[],[3,23],[],[],[],[33,10],[13],[19,13],[14,9],[14,28],[129,162,17040],[12,28],[19,2021,23],[],[10,105],[13],[],[],[129],[13,58],[17,15],[64,122,3,15],[]]
  | 45 => [[19],[14,3],[19],[14],[],[19],[19],[14,19,23],[19],[14],[19],[],[19],[],[],[14,3],[14,23],[14,28,17104],[14,19,17168],[19],[19],[19],[14],[14],[14],[19,25],[19],[164,24]]
  | 46 => [[19,37],[19],[14,19],[38],[],[38],[38],[19],[14,38],[19,38],[19,30],[],[19,38],[14,19,17168],[],[19],[19,46],[19,163],[],[14,19],[14,46],[14,165],[38,17232,17296],[17360,131,46],[163,50,28],[38,36],[38],[163,46]]
  | 47 => [[19],[19],[19],[19],[],[19],[19],[19],[19],[19],[19],[],[19],[],[19,17425],[19],[],[19,28],[19],[19],[19,23],[19],[19],[23],[50,28],[19,23,55],[19],[23]]
  | 48 => [[19,59],[19],[57,19],[],[28,16],[28],[28,57],[19],[19,68],[19,15],[],[19,28],[19,28],[19,163],[19],[19,28],[19],[],[28],[28],[28],[28,14],[28,15],[28],[28],[28],[28],[]]
  | 49 => [[],[16,3,19],[],[],[19],[],[],[19],[3,19],[],[],[19],[18,19],[],[],[],[],[19,24,28],[18,19,24,3],[16,19,28],[13,19,23],[19,61,17488],[],[18,17],[],[19],[],[21,19],[],[13,24],[],[],[13,24],[17,19],[19,24,167],[]]
  | 50 => [[],[],[],[16,3],[12],[],[],[9,19],[],[],[3,23],[38],[30,24],[],[],[19,61,17488],[],[],[24,17],[],[19,13],[],[],[72,12],[],[13,9],[23,28],[160,38,64],[16,28],[160,88,134],[],[],[13,46],[12,33],[38,43],[]]
  | 51 => [[19],[19],[14],[],[14],[50,19],[19],[14],[19,27],[14,23],[19,28],[14],[19,26],[14],[19,28],[14],[14],[14],[14],[27],[14]]
  | 52 => [[19],[19],[14],[14],[],[28,59],[28,1],[19],[14],[14,28],[19,15,28],[19,28],[19,28],[14],[14],[19,26,17],[19,28],[19,28],[14],[14],[14],[14],[],[14],[14],[28,17,15],[28,17552,3],[]]
  | 53 => [[19],[19],[14],[14],[],[59],[19],[14],[14,17104],[19,15,12944],[19,28],[14],[14],[19,26,17],[19,28],[14],[14],[14],[],[14],[28,17616,15]]
  | 54 => [[19],[14],[17680,19],[14],[],[160,19],[14],[19,159],[14,17168],[19,30,13008],[19,17488],[],[14],[14],[14],[14],[17744,17808,19,2],[160],[],[14],[160,19,17872]]
  | 55 => [[19],[19],[19],[19],[19],[19],[],[19],[19],[19],[19],[19],[19],[],[],[19,20],[19,15],[19,4,3],[19,61,17872],[19],[19],[19,26],[20],[33],[19,4],[20],[],[]]
  | 56 => [[],[9,38],[9,13],[9],[],[9,37],[],[9,12],[],[],[],[9],[9],[],[9],[],[],[19,9],[38],[31,37],[],[19,9,17680],[],[],[48],[],[],[],[9],[],[20,9],[9,37,41],[12],[],[],[12]]
  | 57 => [[],[],[],[9,14],[37],[9],[],[],[],[],[19,38],[19,38],[38],[38],[],[19,61,17744],[19,13],[],[],[105,13],[],[13,9],[],[],[13,9],[],[],[13,37],[],[12,160],[20,37],[9,19,37],[160],[],[],[12,37]]
  | 58 => [[9,37],[9,13],[9],[9,37],[9,41,37],[9,37],[9,12],[38,13],[13,9],[38,2023,86],[38,9,64],[13,172,17232],[12,160],[13,159,144,17808],[105,13],[],[13],[12,13],[13,9],[],[13],[12],[],[13,159],[12,160],[13,37,159],[12,160],[12,83]]
  | 59 => [[19],[19],[37],[37],[20,37],[],[37],[19],[19,38],[19,38],[19,37,38],[19,38],[19,38],[19,37],[19,37],[19,20],[19,41,37],[19,159],[37],[20,37],[37,41],[61,171],[20,37],[],[41,28],[],[20,37],[37,41]]
  | 60 => [[38],[41,37],[41,37],[41,1,3],[37,172],[41,37],[38,64],[38,64],[38,64,23],[37,64,17296],[38,64],[144,159],[41,3,159],[37,159],[160],[41,3,171],[37,144],[144,171],[37,41,1],[41,6,17936,15],[37,172]]
  | 61 => [[9,59],[9,13],[9],[9],[],[9,12],[9,1,28],[105,13],[13,9],[13,28],[28,15],[12,28],[28,3],[13],[13],[28,33],[12,13],[],[13],[13,9],[12],[],[],[12,28],[13,5,28],[12,28],[28,18000,2],[]]
  | 62 => [[12,19],[12,19],[12],[12,16,3],[12,19],[12,37],[],[19],[19,12],[19,12,38],[19,37,38],[12,33],[19,30,37],[19,61,17872],[],[19,20],[12,33],[19,26,2],[],[20,12],[12],[37,4],[20,12,27],[12,16,15],[37,160,18064],[12,33],[],[]]
  | 63 => [[19],[19],[13,14],[37],[13,14],[],[37],[19,38],[13,14],[19,13,23],[13,14,38],[19,31,37],[19,38],[13,14],[],[13],[19,159,37,18128],[19,13],[13,3,14],[13],[13,14],[13,14],[13,5,14],[37,159,172],[83,16,28],[],[13,14],[37,17]]
  | _ => []
noncomputable def s28_h9_2 : Nat → List (List Nat)
  | 0 => [[19],[19],[41,19],[20,59],[],[28,41],[28,1],[19],[19,64],[19,28],[19,15,28],[19,28],[19,28],[19,121],[19,20],[19,26,28],[19,28],[19,28],[20,28],[28,72],[28],[28,14],[],[20,28],[20,28],[28,173],[28,173],[]]
  | 1 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[],[13,18,4,41,172],[13,41,144,18129],[11],[19,41,72],[13,18,159,41,18128],[13],[11],[19,13],[],[11],[13,41,33],[11],[13,105],[11]]
  | 2 => [[],[9,14],[44],[],[59],[],[],[41,3],[61,129],[61],[],[28],[162],[],[3,24],[],[14,9],[14,16],[],[12,28],[19,28],[],[],[28],[28],[19,28],[],[105],[61],[],[],[28],[11,27],[28],[28,41,3],[]]
  | 3 => [[16,59],[16,13],[13,59],[13,16],[],[16,13],[16,28],[105,13],[13,105],[13,28],[28,15],[28],[28],[13],[13],[28,33],[],[28,19],[13],[13,28],[13,14],[],[],[13,28],[13,28],[28],[28],[28,14]]
  | 4 => [[],[9,44],[],[],[9],[],[],[35,19],[61,129],[],[],[28],[15,28],[],[19,24],[],[14,9],[14,28],[33,28],[12,28],[],[9],[],[33,28],[28],[28],[],[72,9],[105],[],[],[28],[20,28],[12,15],[28,106,15],[]]
  | 5 => [[19],[19],[41],[20,41],[28,1],[],[28],[19],[19,64],[19,28],[19,28],[19,41,28],[19,28],[19,159],[19,20],[19,28],[19,41,28],[19,28],[20,28],[28,14],[28,41],[28],[20,28],[],[20,28],[],[28],[28]]
  | 6 => [[48,59],[48],[13,59],[13,28],[28,2],[28],[28,41],[53],[13,125],[13,28],[28,15],[28],[28,53],[13],[13],[28,26],[28,53],[],[13],[13,28],[13,28],[13,53,28],[13,28],[13,28],[13,28],[28],[],[]]
  | 7 => [[41,64],[41,92],[41,92],[41],[41,1,3],[41,28],[53,64],[174,64],[41,28],[41,0,28,23],[53,28],[53,125],[41,28],[41,3,28,2],[53],[41,28],[41,4,28,54],[53,28],[28,2,1],[28,176],[28,3,15]]
  | 8 => [[],[],[9,11],[],[],[48,3],[64],[],[],[],[],[],[3,64],[],[8,23],[],[],[],[19,17],[],[24,10],[61,9],[11,28],[19,85,17,9],[12,28],[179,12],[61],[],[],[10,105],[],[],[13,58],[17,15],[13,68,58,3],[]]
  | 9 => [[19],[19],[],[],[19],[12,19],[19],[],[3,19,68],[],[],[19],[],[],[18,19],[],[],[11,19,20,28],[19,28],[19,15],[13,19,14,3],[19,61,18192],[],[19],[],[18,13],[],[61],[],[13,19],[],[75],[13,19],[12,33],[2004,35,19],[]]
  | 10 => [[20],[],[],[37],[19],[9,19],[37],[],[],[],[3,38],[19],[],[],[30,24],[19,61,18192],[],[],[19,17],[],[24,13],[],[],[61,9],[],[13,37],[37],[132,131],[44,15],[132,37,57],[],[66],[13,37,38],[12,33],[2024,12,24,19,37],[]]
  | 11 => [[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[3],[],[3],[2004,2024],[11],[28,24],[28,42],[28],[11],[28,14],[28,42],[28],[3],[],[11,15],[],[28],[28]]
  | 12 => [[19],[19],[19],[19],[19],[19],[],[19],[],[19],[19,68],[19],[19],[19],[19],[19],[19],[19],[19,3],[19,28],[19,15],[19,16,3],[20,61],[61],[19,4],[20,33],[19,14],[]]
  | 13 => [[19],[19],[20],[20],[20],[20],[],[19],[19,61],[19,20,28],[19,20,28],[19,28],[19,57,20],[19,20],[19,20],[19,20],[19,20],[19,20],[20],[20,11],[28],[20,4],[],[20],[20],[20,15],[20,14,3],[]]
  | 14 => [[12,19],[12,19],[12],[12,19],[12,17],[],[19],[17],[19,18192],[12,17],[12,30,19,13456],[],[19,20],[12,17,177],[12,4,19,177],[17],[12],[12,17],[12,17],[12,14,19,17872],[]]
  | 15 => [[15],[],[33,44],[61,101],[44,101],[15],[15,101],[15],[15],[15],[15],[15],[15],[33,44,16],[61,4,9],[44,14,28],[15],[15,101,18256],[33,95],[33,95],[15],[15,19],[44,85],[15,61],[],[15],[15,11],[]]
  | 16 => [[8],[26,121],[57,105],[26,27],[27],[50,28],[8],[8],[8],[8],[8],[26,105],[26],[26,27],[26,28],[26,4,8],[],[50,28],[8],[26,27],[27]]
  | 17 => [[15],[33,59],[57,59],[28],[28,9],[15],[15,57],[15],[15],[15],[15],[15],[15],[33,105],[28,33],[28,33],[15],[15,20],[28],[28,4],[15,105],[],[],[15],[15,20],[15],[15,20,26],[]]
  | 18 => [[15],[26,121],[57,138],[26,27],[15,153],[15],[15],[15],[15],[15],[15],[26,121],[26],[15],[15,26],[26,27],[15],[15],[15],[15,0],[]]
  | 19 => [[31,43],[33,10],[10,14],[13,14],[28,59],[28],[28,43],[31],[10,14],[13,14],[28,0],[28,31],[28,31],[10],[13,14],[],[28],[28,20],[10,13],[10,4,14],[10,14],[10,14],[],[13,14],[13,14],[28,15],[28,26,2],[]]
  | 20 => [[],[9,0,60,137,18321],[9,0,24,23],[9,3,10],[9,4,54],[9,3,24,58],[9,43,12,15],[9,19,11],[9,19],[9,10],[9],[9,19],[9,12],[],[10,20,2],[],[10,11,13,27],[10,12,43,59],[19],[9],[13,24],[12,24],[10],[13],[12,10],[10,9],[10,9],[12,58]]
  | 21 => [[],[9,0,15,182,18385],[9,0,15],[9,3,10],[9,4,54],[9,13,64,58],[9,3,12,15],[9,15,92],[9,15],[9,10],[9,10],[9,19],[9,12],[],[10,15,2],[],[10,15,57],[10,12,15],[15],[9],[13,15],[12,15],[10],[13],[12,10],[10,9],[10,9],[12,15]]
  | 22 => [[],[15,127,18448],[15],[20,48,2],[48,21,127,105],[20,58],[15],[15,11],[15],[20],[48,20],[20,58],[15],[],[],[15,9],[15,27],[15],[15],[15],[15],[15],[20,48],[20],[15],[20,58],[15],[15]]
  | 23 => [[],[18],[18],[],[10],[],[13,64],[18,68],[],[],[19],[],[2,3],[],[],[],[],[],[3,18],[],[],[],[],[3,2],[],[],[18,9],[3,18,9],[18,48],[12,48],[],[],[68],[13,64],[17,68],[]]
  | 24 => [[9,24],[9,10],[9,10,3],[9],[9,1,38],[9,38],[9,12],[21,10],[21,10,23],[10],[],[13,24],[12,24],[],[10],[21,145],[13],[12,10,145],[10,3,9],[21,145,3],[13,14,145],[12,10,15],[],[10,9],[10,9],[13,9,146],[12,16,146],[12,146]]
  | 25 => [[],[18],[2],[10,1,18,3],[10,18,183],[13,18,23],[17],[18],[2],[10,1,18,3],[10,19],[13,19],[17],[2],[10,3,18],[10,18],[13,18],[17],[2],[2],[2],[2],[],[10,18,23],[10,12,17],[10,13],[10,17],[13,17]]
  | 26 => [[1],[1],[1],[1],[1],[1],[23],[23],[23],[23],[16],[26,159],[23],[26,27],[16],[23,27],[27,4],[16],[],[16],[16]]
  | 27 => [[],[9,23],[9,7],[9],[9,23,27],[9,1,27],[9,12],[9],[9],[9],[9],[9,1],[9],[23],[9],[13,23],[9,3],[12],[9],[13],[9,18],[12],[9],[],[9],[],[12],[9,12]]
  | 28 => [[],[9,23],[9,14],[9],[9,1,23],[9,24],[9,12],[9],[9],[9],[9,1],[9],[9],[24],[9],[],[24],[12],[9],[9,20],[24],[12],[],[9],[9],[9,11],[9,12],[12]]
  | 29 => [[15],[33,13],[129,9],[13,105],[13,58],[15],[15,48],[15],[],[13,15],[13,15],[15],[15],[],[13],[13],[15],[15,18],[13,14,9],[13,14,27],[15],[15,18,18512],[13],[13,15],[],[13,15],[],[]]
  | 30 => [[],[9,23],[9,76],[9,54],[9,1,23],[9,64],[9,12],[9],[9,125],[9],[9,1],[9],[9],[15,64],[9],[],[15,64],[12],[9],[9,53],[64],[12],[],[9],[9],[9,41],[9,12],[12,64]]
  | 31 => [[15],[17],[106,101],[106],[105,2021],[15],[15,106],[15],[15],[15],[15],[15],[15],[15],[17],[17],[15],[15,17],[17],[105,106,28],[15],[],[105],[15,17],[],[15],[15,106],[]]
  | 32 => [[15,19],[17],[18,1,19,3],[106,19],[129,19],[17],[15,17],[15,18,23],[15,102],[15,102],[15],[17],[17],[17],[17],[17],[18,5,18576,27],[17],[106,183],[17],[17]]
  | 33 => [[15],[17],[17,16],[13,105],[13,129],[15,64],[15],[15],[],[13,15],[13,15],[15],[15],[],[13],[13],[15],[15],[13,14,17],[13,14,17],[15],[15],[13],[],[13,15,161],[13,15],[],[15,23]]
  | 34 => [[],[15,48,23],[48],[48,1,2],[48,183],[48,17],[48,15],[15,48],[48],[48,1],[48],[48,64],[48],[15],[],[15,64],[15,64],[15],[],[48],[48],[48],[48,185],[48,11],[48,12],[64],[68],[64]]
  | 35 => [[],[7],[24],[],[13,18640],[7,42,18704],[],[42,57],[57,24,146],[],[23,3],[],[57],[57],[],[],[3,23],[],[7],[],[],[],[2026],[],[26,42,48],[57],[29,2018],[3,7],[42,48],[45,28],[],[42,9],[],[],[57],[12,57]]
  | 36 => [[7,24,146],[24,13],[57,13,3],[13,60],[7,60],[7,24,60],[43,57],[24],[31,0,23],[13,24],[7],[],[31,24],[],[13,130],[7],[24,26,42,18768,2],[24,13,59],[13,14,130],[7],[42,130,3],[43,45,15],[7],[13,24,146],[13,59],[],[7,132],[42,16,24,132]]
  | 37 => [[],[3,23],[41,42,18704],[41,42,18705],[],[],[41,42,15],[3,23],[3],[3],[3],[3],[3],[3],[3],[3],[],[3],[2027,2026],[27],[23,42],[50,28],[27],[23,42],[50,28],[],[27],[23,12]]
  | 38 => [[15,57],[57],[57],[28],[28,1],[15,57],[15,23],[15],[15],[15],[],[15],[15],[187,2024],[28],[28,33],[15],[15,24],[28],[28,72],[15],[15,14],[],[15],[15,3],[15,28,16],[15,3],[]]
  | 39 => [[],[18,24],[24,2027,18832],[18,13],[13,29],[13,2027,25],[],[84,187],[20,24],[24,3],[],[],[19],[19],[],[3,23,24],[],[],[19],[],[],[],[],[7,24,27],[19,24,26,23],[24,28,59],[24,29,18896],[],[19,24],[],[],[29],[],[],[18960],[12,24]]
  | 40 => [[],[30,39],[24,2026,130],[13,2026,87,141],[41,2026,42,130],[13,2026,36],[],[43,2024],[37,24,86],[],[],[41,2026,57],[38],[37],[],[],[],[3,2026],[38],[],[],[24,29,18896],[],[],[26,48],[],[],[],[29,9],[],[39],[2026,42,9],[45,28],[],[2026],[12,86]]
  | 41 => [[],[19,23],[19,1,26,3],[19,26,42,18768],[42,105],[20,23,42,55],[42,33],[19,20,23],[19,1,3],[19,26],[57,19],[20,19],[57],[19,3,7],[19,23],[19,23],[19,23],[19,23],[],[19,26,9],[19,7,20,3],[19,12,26,59],[19,26],[19,20,23],[19,26],[20,23],[57,59],[20,23,19024]]
  | 42 => [[],[23],[42,57,132],[42,14,57,142],[],[42,45,90,28],[27],[23],[57],[57],[11],[45,57],[27],[23],[23],[],[23],[23,27,3],[18960,2026],[23,19024],[45,28,59],[27],[23,19025],[45,28,59],[27],[23],[23,16],[]]
  | 43 => [[],[9,18,22,14],[9,4,22,26,19088],[9,18,22,2],[9,4,29],[9,13,22,25],[9,17,12,33],[9,19,20,24,12112],[9,19,3],[9,19],[9],[9,19],[9,12],[19,3,23],[19],[19,9],[19,24],[12,24],[],[],[19,7,20,26],[12,26,35,19152],[9,26,19216],[19,20],[12,26],[20,9],[12],[12,26]]
  | 44 => [[],[9,14],[9,2],[9,54],[9,1,2],[9,36],[9,12],[9,86,12176],[9],[9],[9,1],[9],[9],[26,48],[9],[9,3],[26,39],[12],[9,26,19216],[],[26],[12],[],[9],[9],[9,7],[9,12],[12]]
  | 45 => [[57,24,12240],[24,121],[14],[27],[14,3],[50,28],[24],[14],[],[14],[50,24],[14],[24,26],[14],[24,28],[14],[14],[14],[14],[27],[14,15]]
  | 46 => [[15,59],[24,59],[14],[14,28],[28,35],[15,59],[15,57],[15],[14],[14],[],[15],[15],[14],[14],[24,26,17],[15,24],[15,24],[14],[14],[14],[14],[],[14,15],[14,15],[15,28,17],[15,28,19280],[]]
  | 47 => [[15,24,12304],[24,121],[14],[14,17104],[59,19152,12944],[59],[15,24],[14],[14],[],[15],[14],[14],[24,26,17],[24,15],[14],[14],[14],[],[14,15],[28,19344,15]]
  | 48 => [[30,24,12368],[14],[19408,130],[14,17168],[18896,19216,24,13008],[132,18192],[14],[30,19472,24],[14],[],[30,24],[],[14],[14],[14],[14],[19536,19600,24,2],[132],[],[14,19664],[132,24,19728]]
  | 49 => [[75,24,12432],[14,11],[24,121],[14],[18960,24],[84,189],[84,34,19],[14,23],[24],[14],[],[75],[75,18,84,25],[],[],[14,23],[14,15],[14,15],[14,121,19664],[24],[24,75,121],[24,34],[14],[14],[14],[84,189],[34,25,17],[]]
  | 50 => [[24],[24,138],[24],[65,72],[24],[33],[24,22],[24],[24],[24],[24],[24],[],[],[],[24],[24,15],[24,4,15],[24,72,19728],[24],[24],[24,26],[24],[33],[24,4],[24],[],[]]
  | 51 => [[],[30,19792,24,86],[24,13],[13,87],[],[13,19856,46,19920],[9,2026,2023,24,86],[43,132],[37],[],[],[37],[38],[9,2026,37],[43],[],[],[38,130,19984],[31],[],[],[130,141,19408],[],[],[77,2],[],[],[],[10,9],[],[130,37,64],[130,20048,20112],[57,59],[],[132],[12,132]]
  | 52 => [[],[38,57,23],[41,3,57,14],[41,3,57,121],[37,41,57,27],[41,42,1,57,23],[41,45,57],[38,37],[41,37],[41,37],[37,38],[41,57,1],[41,57],[38,64],[38,64],[37,38],[],[38,57],[144,130],[37,57],[57,77],[57],[37,57],[57,78],[57],[],[37,57],[57]]
  | 53 => [[30,36,37],[105,13],[13,38],[130,19984],[13,38],[2026,9,38],[43,38],[30,13],[13,36],[],[13,30,36],[],[30,36],[13,130,141,19472],[],[13],[105,13],[43],[],[13],[13,86,9],[13,87],[13,130,42,191],[130,42],[43,132],[],[13,83,132],[43,86]]
  | 54 => [[86],[],[],[2026,37],[20048,130],[17360],[2026,86],[],[],[],[30,130],[42,130],[31],[],[],[24,81,19536],[24,13],[],[],[105,13],[],[13,86],[],[],[13,86],[],[],[88],[],[43,132],[88],[13,24,86],[132],[],[132],[43,86]]
  | 55 => [[31,86],[105,13],[13,87],[2026,9,2029,37],[130,20112],[13,191],[43,132],[31],[13,86],[31,86],[31,42,86],[13,86],[31,43],[13,130,141,19600],[105,13],[],[13],[43],[13,87],[],[13],[13,87],[],[13,130],[43,132],[13,42,130],[43,132],[13,83]]
  | 56 => [[42,86],[24,130],[81,131],[42,3],[24,42,131],[42,86],[131],[24],[42],[42,0],[24,42],[],[42],[24,86],[24,42,14],[24],[24,42,86],[24,130],[42,86],[24,42],[42,86],[81,141],[24,42,5],[],[42,15],[],[24,42,20176],[42,86]]
  | 57 => [[42,86],[137,130],[181,131],[42,1,131,3],[42,131],[132,131],[42,86],[42,86],[42,0,5],[42],[42,86],[137,130],[42,23,130],[42,130],[132],[42,4,141],[42,141],[132,141],[42,2,0],[42,6,20240,15],[42,191]]
  | 58 => [[15,59],[59],[13,59],[13,28],[28,9],[15],[15,57,20304],[15],[13,15],[13,15],[],[15],[15,0],[13],[13],[28,33],[15],[],[13],[13,28],[13,15],[],[],[13,15],[13,5,15],[15],[15,28,20368],[]]
  | 59 => [[43,88,12624],[121,43],[14,89],[132,57],[2026,46],[43,132],[83,46,38],[43],[14,88],[43,15,132],[],[43],[43,83,36,46],[14,121,19664],[],[121,43],[43,132],[83],[],[14,46],[14,66,142],[14,46],[132,20176],[43,45,132,15],[83,132,45,93],[43,132],[46,36,17],[]]
  | 60 => [[43,24],[24,43],[72,89],[132,57],[24,46],[40],[40,9],[24],[43,24],[43,15,23],[24],[40],[],[24,72,19728],[],[24],[24,33],[24,26,2],[],[24,46],[40],[40,4],[24,43,27],[40],[40,132,20432],[24,33],[],[]]
  | 61 => [[31,24,86],[24,13,130],[13,14],[130,57],[13,14,17424],[42,48,24,86],[43,131],[24],[13,14],[31,0,130],[13,14],[],[31,24],[13,14],[],[13],[24,130,42,20496],[24,13],[13,14],[13],[13,14],[13,14],[13,14],[42,130,191],[43,45,15],[],[13,14,132],[42,17,24,86]]
  | 62 => [[15,59],[24,59],[57,59],[24,28],[28,59],[15],[15,57],[15],[15],[15],[],[15],[15],[24,121],[24],[24,26,28],[15,24],[15,23],[24,28],[28,72],[15],[15,14],[],[15],[15,5],[15,28,192],[15,28,192],[]]
  | 63 => [[23],[24,42,61],[24,131],[13,42,19],[13,131],[13,23],[131],[23],[23],[13,18,23],[13,23],[13,23],[23],[],[13,18,4,42,191],[13,42,141,20497],[13,23],[24,42,72],[13,18,130,42,20496],[13],[13,23],[24,13],[],[13,20,23],[13,42,33],[13,23],[13,105],[13,23]]
  | _ => []
noncomputable def s28_h9_3 : Nat → List (List Nat)
  | 0 => [[59],[57,59],[57],[],[28],[59],[],[57,19],[15,14],[68],[],[102],[],[],[18,23],[],[14,87],[14,15],[],[28],[18,28,24],[],[28],[28],[28],[18,28,24],[],[105],[81],[],[],[28,20560],[20,27],[28],[28,42,23],[]]
  | 1 => [[23],[24,57,121,11],[24,57,121],[57,131],[23,19024],[50,192],[27],[23],[23],[23],[],[23],[23,27,193],[],[24,14,121,142],[],[24,45,28,121,15],[24,27],[24,121],[23],[24,28,121],[24,27],[23],[50,28,20560],[27],[23,53,192],[23,27,192],[]]
  | 2 => [[],[15,57,23],[41,3,57,90],[41,14,57,141],[41,5,57,27],[41,42,1,28,57,23],[41,3,15],[15,57],[41,57,130],[41,57],[41,57],[41,57,1],[41,15],[15,64],[15,64],[15],[],[15],[194,130],[41,28],[57,53],[57],[41,28],[57,195],[57],[],[28,57,20624],[28,12,15]]
  | 3 => [[15,59],[59],[13,59],[13,28],[28,16],[15],[15],[15],[13,15],[13,15],[],[15],[15],[13],[13],[28,33],[],[15,24],[13],[13,28],[13,14],[],[],[13,15],[13,15],[15],[15],[15,14]]
  | 4 => [[59],[57,59],[],[],[28],[9,28],[],[59],[15],[],[],[15],[],[],[15],[],[14,87],[14,28],[33,28],[15],[],[87],[],[33,28],[15],[15],[],[72,9],[105],[],[],[15],[20,15],[12,15],[28,106,15],[]]
  | 5 => [[15,12688],[59,132],[59,16529],[59],[15,20624],[15],[15],[15],[],[15],[15],[121,132],[121,28],[],[15],[20561,28],[15],[15],[15,20688,20752],[15],[15]]
  | 6 => [[15,24,59],[24,59],[57,59],[24,28],[28,42],[28,42],[28],[15,24],[15,24],[15],[15,24],[],[15],[24,130],[24],[24,28],[24,42,28],[24,15],[24,28],[28,14],[28,42],[28],[24,28],[],[24,15,28,20688],[],[28],[28]]
  | 7 => [[15],[53],[13,59],[13,28],[28,16],[15],[15,53],[15],[13,15],[13,15],[15],[15],[15],[13],[13],[28,26],[15,53],[],[13],[13,28],[13,15],[13,53,15],[13,15],[13,15],[13,28],[15],[],[]]
  | 8 => [[15,91],[53,130],[59,125],[42,28],[42,1,28,3],[53,15],[15,91],[15,91],[15,28],[15,28,5],[15],[53,125],[42,28],[42,23,28,2],[53],[42,28],[42,4,28,54],[53,15],[28,2,0],[28,196,15,20752],[28,6,15]]
  | 9 => [[1],[1],[1],[1],[1],[1],[23],[23],[23],[23],[16],[20816,20880],[23,27],[27,26],[16],[23,27],[27,4],[16],[],[16],[16]]
  | 10 => [[],[9,18,22,17],[9,4,22,197,20944],[9,18,22,2],[9,4,54],[9,13,22,20816],[9,17,12,25],[9,19,24],[9,19,3],[9,19],[9],[9,19],[9,12],[19,3,23],[19],[19,9],[19,24],[12,24],[],[],[19,23,24,57],[12,33,197,15,56],[9,43,21008],[19,24],[12,33],[24,9],[12],[12,33]]
  | 11 => [[],[9,17],[9,2],[9,54],[9,1,2],[9,20880],[9,12],[9,43],[9],[9],[9,1],[9],[9],[38,43],[9],[9,3],[38,43],[12],[9,43,21008],[],[43],[12],[],[9],[9],[9,23],[9,12],[12]]
  | 12 => [[],[23],[24,43],[41,10,43,105],[23,43,27],[24,1,28,43,2],[41,11,28],[23],[24,43],[41,48],[23],[24,1,28,3],[41,28],[23],[23],[23],[23],[23],[24,43],[23],[],[24,28],[23],[24,198,28,9],[43],[],[23],[24,12,28,15]]
  | 13 => [[24],[24],[57,59],[24,28],[24,3],[28],[24,57],[24],[24],[24],[24],[24],[],[24],[24],[24],[24],[24],[24],[24,8],[28],[24,4],[],[24],[24],[24,15],[24,14,15],[]]
  | 14 => [[30,24],[24,152],[17],[24,17488],[17],[43,21008,24,13456],[24],[17],[24],[17],[],[],[24],[17,152],[24,4,152],[17],[17],[17],[17],[24,14,19728],[]]
  | 15 => [[],[15,21072,21136],[35,26,53,17],[35,4,106,76],[35,14,59,21200],[],[15,13712],[35,122],[35,125],[35,59],[15,56],[15,122],[15,125],[15,59],[15,21264],[53,122],[53,59],[53],[106,59],[53,15],[53,15,56]]
  | 16 => [[15,21328],[15],[18,19],[21,19],[200,19],[15,21264],[],[15,17],[15,76],[15,21392,21456],[],[15],[15],[15],[15],[18,122],[18,122],[15],[21,125],[15],[15]]
  | 17 => [[],[9,30,21520,21584],[9,4,77],[],[9,14,21648,21712],[9,17],[9,14032],[9,77],[2],[9,17680],[9,17],[77],[2,21776],[144,19408],[12,17],[],[77],[12,17,77],[2],[2],[12,17]]
  | 18 => [[18,30,21840],[18,30],[18,19],[2,21776],[137,19],[17],[],[18,4,133],[],[18,14,30,21904],[17],[18,133],[2],[18,30,19472],[17],[],[18,133],[17,133],[2],[2],[17]]
  | 19 => [[12048,14352],[14],[17],[14],[17],[83,21968,33,17872],[14],[17],[14,19664],[17],[83,30,33,19728],[],[14],[14],[14],[14],[17],[17],[14],[],[]]
  | 20 => [[],[9,18,22,24],[9,4,22,185,22032],[9,18,22,2],[9,4,54],[9,13,22,17],[9,17,12,14],[9,20],[9,20,11],[9,20],[9],[9,20,84],[9,12],[20,15,185,64],[20,48],[72,9],[20,84],[12,33],[],[],[20,11,27],[12,33,185,15,56],[9,48,21968],[20],[12,33],[20,9],[12],[12,33]]
  | 21 => [[],[9],[],[9,31],[9],[],[9,22096],[9,12],[9],[2,9],[],[],[9],[],[9],[],[],[],[38,9,22160],[19792],[12],[48],[9],[2012,14416,2],[13,2023],[12],[48,9,21520],[],[],[],[],[],[],[41,9],[12],[]]
  | 22 => [[9,24],[9,24,36],[9,31],[9],[9,1,38],[9,38],[9,12],[],[24],[31,9],[31,38,94,22224],[24,86],[12,24,86],[24,26,2],[81,4,9],[86,94,12816],[24,13,86],[12,24,40],[24,81,21584],[],[24],[12,31],[],[24,9],[12],[24,9,88],[12,16,94],[12,88]]
  | 23 => [[],[9,22096],[9,13],[9],[],[9],[],[9,12],[],[],[],[9],[9],[2,9],[9],[],[],[22288,9],[19856],[31,2023],[],[48,9,21648],[],[],[48],[],[],[],[9],[],[9,37,41],[9,41],[12],[],[12],[12]]
  | 24 => [[9,37],[9,13],[9],[9,1,37],[9,37],[9,37],[9,12],[105,13],[13,9],[159,58],[13,46,19920],[2032,30,46,86],[12,160],[13,159,144,21712],[],[13],[105,13],[12,13],[],[13],[13,9],[12],[13,159,37,172],[159,41,172],[12,16,28],[],[12,46,160],[12,46,40]]
  | 25 => [[],[9,0,38,14416,12816],[9,0,38,22160,22224],[2],[9,3,38],[9,42,22288,58],[9,17],[9,19,37,38,22352],[9,19],[2],[9],[9,19],[9,17],[],[2],[19,38,9],[19,37,38,57],[12,17],[2],[19,9],[19,38,19984],[12,17],[2,54,21776],[2],[2],[54],[12],[12,17]]
  | 26 => [[1],[1],[1],[1],[1],[1],[58,64],[58,64],[27],[27,0],[16],[144,159],[27],[27,3],[16],[27],[27,3],[16],[],[16],[16]]
  | 27 => [[9,30,36],[],[9,19],[9],[9,37,94,22352],[9,19,37],[9,12,37],[19,2,36],[19],[19,9],[19,9,36],[19,36,37],[12,36],[19,26,2],[37,4],[37,94,12816],[20,13,37],[12,37,17],[19,61,21840],[],[19,20],[12,31],[],[20,9],[12],[20,9,37],[12,44,15],[12,37]]
  | 28 => [[30,36],[105,13],[13,38],[130,57],[13,38],[2026,9,38],[43,38],[30,13],[13,36],[30,13,36],[13,30,36],[30,36],[30,36],[13,130,141,21904],[],[13],[105,13],[43],[],[13],[13,46,9],[13,87],[13,130,42,191],[130,42,191],[43,50,15],[],[13,46,132],[43,46,40]]
  | 29 => [[1],[1],[1],[1],[1],[2],[15,54],[15,20304],[15],[2],[2],[2],[54],[16],[16,56]]
  | 30 => [[],[9,86],[9,2],[9,54],[9,1,2],[9,17],[9,12],[9],[9],[9],[9,1],[9,83],[9],[48],[9],[9,15],[37,83],[12],[9,48,21968],[],[37,48],[12],[],[9],[9],[9,11],[9,12],[12]]
  | 31 => [[],[9,23],[9,13],[9,54],[9,27],[9,1,27],[9,12],[9],[9,13],[9],[9],[9,1],[9],[125],[9],[13,28],[9,15],[12],[9],[13],[9,53],[12],[9],[],[9],[],[12,57],[9,12]]
  | 32 => [[59],[17],[59],[28],[28,9],[17],[28,59],[17],[105],[28],[28,15],[17],[28,106],[17],[17],[17],[17],[17],[28],[17],[17],[],[28],[17,28],[28],[17,28,4],[],[]]
  | 33 => [[15],[15],[16],[16],[16],[15],[15,1],[],[15],[15,91],[15,59],[15],[15,22416],[24,26,2],[91,10],[24,13,28],[15,16],[15,91,98],[24,31],[24],[15,16],[],[24,59],[15],[15,81],[15],[15,23],[]]
  | 34 => [[16],[16],[13,16],[13,16],[16],[16],[16],[53,13],[13,125],[13,28],[28,15],[16],[28,58],[13],[13],[28,26],[16],[],[13,28],[13,28],[13,16,28],[13,22481,28],[],[13,16,28],[13,28,176],[16],[28,173,2],[]]
  | 35 => [[],[15,53,98],[15,53,22416],[2],[48,21,53,125],[48,42,53,58],[15],[15,92,22544],[15],[2],[48,125],[48,19],[15],[],[2],[15,9],[15,57],[15],[2],[15],[15],[15],[2],[2],[2],[125],[15],[15]]
  | 36 => [[],[12,15,35,81],[2],[10,1,35,53,76],[10,12,35,76],[12,13,35,22481],[12,17],[12,35],[2],[10,1,35],[10,12],[12,35],[12],[2],[10,15,53,64],[10,12],[13,59],[12,15],[2],[2],[2],[2],[],[10,41,13,57],[10,12,15,53,56],[10,12],[10,12,56],[12,15,56]]
  | 37 => [[1],[1],[1],[1],[1],[1],[58,64],[58,64],[27],[27,0],[16],[194,159],[27],[27,3],[16],[27],[27,4],[16],[],[16],[16]]
  | 38 => [[],[15,16],[16,6],[16,76],[16],[16],[15,16],[16,17],[16],[16],[16],[15,17],[15,64],[15,57,20624],[15],[194,17],[41,17],[56],[41,57],[56],[]]
  | 39 => [[15],[],[19],[48,19,92],[20],[15],[15,92,22544],[15],[15],[15],[15],[15],[15],[19,26,2],[92,10],[20,13,28],[15,92,6],[15,92,98],[19,31],[19,20],[15,19],[],[20,59],[15],[15,61],[15],[15,11],[]]
  | 40 => [[15],[53,13],[13,59],[13,28],[28,16],[15],[15,57],[15],[13,15],[13,15],[15],[15],[15],[13],[13,53],[28,26],[15,130],[],[13,28],[13,28],[13,15],[13,22609,15],[],[13,15],[13,28,196],[15],[15,28,192],[]]
  | 41 => [[15,61],[15],[2],[10,21,3],[10,21],[13,61],[15],[],[2],[10,0,15,21,76],[10,15,21],[13,15,22609],[15],[2],[10,0,15],[10,15],[13,15],[15],[2],[2],[2],[2],[],[10,21,58],[10,15],[10,13],[10,15],[13,15]]
  | 42 => [[9,44,101],[9,44],[],[9],[9,44],[9,12],[9,35,3],[33,122],[61,15,101],[61],[44,59],[12,33],[61,9,148],[33,44,16],[33,9],[33,59],[12,33,128],[33,19,128],[61,4,9],[44,14,28],[12,33],[101,17],[44,9],[12,61],[],[12,33,108],[44,9,108],[]]
  | 43 => [[15,102],[33,122],[68,9,101],[68,105],[68,129],[15],[15,64],[15],[],[15],[15],[15],[15],[15],[33,105],[33,105],[15],[15,18],[81,4,9],[102,14],[15],[15,18,17],[81,105],[15,81],[],[15],[15,23],[]]
  | 44 => [[57,59],[33,59],[57,59],[28],[28,9],[28],[28,57],[33,105],[105],[28],[28,15],[28],[28,58],[33,105],[28,33],[28,15],[28],[28,20],[28,105],[28,4],[28,105],[],[],[28],[28,26],[28,14],[28,17,14],[]]
  | _ => []
noncomputable def s28_h9 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s28_h9_0 (i % 64)
  | 1 => s28_h9_1 (i % 64)
  | 2 => s28_h9_2 (i % 64)
  | 3 => s28_h9_3 (i % 64)
  | _ => []
noncomputable def s28_chk9 (j : Nat) : Bool := stOKF false s28_T s28_t 8 198 s28_st8 (s28_st9 j) (s28_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9_0 : ∀ j, 0 ≤ j → j < 32 → s28_chk9 j = true := span_ok (by decide +kernel : span s28_chk9 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9_1 : ∀ j, 32 ≤ j → j < 64 → s28_chk9 j = true := span_ok (by decide +kernel : span s28_chk9 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9_2 : ∀ j, 64 ≤ j → j < 96 → s28_chk9 j = true := span_ok (by decide +kernel : span s28_chk9 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9_3 : ∀ j, 96 ≤ j → j < 128 → s28_chk9 j = true := span_ok (by decide +kernel : span s28_chk9 32 96 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9_4 : ∀ j, 128 ≤ j → j < 160 → s28_chk9 j = true := span_ok (by decide +kernel : span s28_chk9 32 128 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9_5 : ∀ j, 160 ≤ j → j < 192 → s28_chk9 j = true := span_ok (by decide +kernel : span s28_chk9 32 160 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9_6 : ∀ j, 192 ≤ j → j < 224 → s28_chk9 j = true := span_ok (by decide +kernel : span s28_chk9 32 192 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C9_7 : ∀ j, 224 ≤ j → j < 237 → s28_chk9 j = true := span_ok (by decide +kernel : span s28_chk9 13 224 = true)
private theorem s28_C9 : ∀ j, 0 ≤ j → j < 237 → s28_chk9 j = true := (range_split s28_C9_0 (range_split s28_C9_1 (range_split s28_C9_2 (range_split s28_C9_3 (range_split s28_C9_4 (range_split s28_C9_5 (range_split s28_C9_6 s28_C9_7)))))))
theorem s28_I9 : LevelNF false s28_T 9 237 s28_st9 := levelStepF s28_B s28_W s28_I8 s28_C9
noncomputable def s28_st10_0 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw62,sw9,sw26,sw104]
  | 1 => [sw0,sw1,sw2,sw9,sw26,sw84,sw104]
  | 2 => [sw0,sw1,sw2,sw9,sw84,sw104]
  | 3 => [sw0,sw1,sw2,sw9,sw26,sw104,sw154]
  | 4 => [sw18,sw0,sw11,sw2,sw9,sw26,sw104]
  | 5 => [sw18,sw0,sw1,sw80,sw2,sw9,sw26,sw104]
  | 6 => [sw18,sw0,sw1,sw2,sw9,sw5,sw26,sw104]
  | 7 => [sw18,sw0,sw1,sw2,sw9,sw26,sw82,sw104]
  | 8 => [sw18,sw0,sw1,sw2,sw9,sw26,sw104,sw155]
  | 9 => [sw18,sw0,sw1,sw2,sw9,sw26,sw104,sw115]
  | 10 => [sw23,sw0,sw1,sw11,sw2,sw9,sw26,sw104]
  | 11 => [sw0,sw11,sw2,sw9,sw26,sw113,sw104]
  | 12 => [sw0,sw1,sw64,sw11,sw2,sw9,sw26,sw104]
  | 13 => [sw0,sw1,sw2,sw8,sw9,sw26,sw104]
  | 14 => [sw0,sw1,sw2,sw9,sw26,sw157,sw104]
  | 15 => [sw0,sw1,sw129,sw11,sw2,sw9,sw26]
  | 16 => [sw0,sw1,sw2,sw9,sw26,sw104,sw159]
  | 17 => [sw0,sw1,sw11,sw80,sw2,sw9,sw26,sw104]
  | 18 => [sw0,sw1,sw11,sw2,sw9,sw5,sw26,sw104]
  | 19 => [sw0,sw1,sw11,sw2,sw9,sw26,sw82,sw104]
  | 20 => [sw0,sw1,sw11,sw2,sw9,sw26,sw104,sw155]
  | 21 => [sw0,sw1,sw11,sw2,sw9,sw26,sw104,sw115]
  | 22 => [sw0,sw1,sw229,sw2,sw9,sw26,sw104]
  | 23 => [sw0,sw1,sw2,sw224,sw9,sw26,sw104]
  | 24 => [sw0,sw1,sw2,sw9,sw26,sw30,sw104]
  | 25 => [sw0,sw1,sw2,sw9,sw26,sw104,sw231]
  | 26 => [sw23,sw0,sw1,sw2,sw9,sw7,sw26,sw104]
  | 27 => [sw23,sw0,sw1,sw2,sw9,sw26,sw140,sw104]
  | 28 => [sw23,sw0,sw51,sw1,sw2,sw9,sw26,sw104]
  | 29 => [sw23,sw0,sw1,sw2,sw9,sw4,sw26,sw104]
  | 30 => [sw23,sw0,sw1,sw2,sw9,sw26,sw113,sw104]
  | 31 => [sw23,sw0,sw1,sw2,sw9,sw26,sw104,sw186]
  | 32 => [sw23,sw0,sw1,sw2,sw9,sw26,sw83,sw104]
  | 33 => [sw23,sw0,sw1,sw2,sw9,sw26,sw104,sw137]
  | 34 => [sw23,sw0,sw1,sw2,sw9,sw26,sw104,sw115]
  | 35 => [sw0,sw1,sw2,sw41,sw9,sw4,sw26,sw104]
  | 36 => [sw0,sw1,sw2,sw41,sw9,sw26,sw113,sw104]
  | 37 => [sw0,sw1,sw2,sw41,sw9,sw26,sw104,sw186]
  | 38 => [sw0,sw1,sw258,sw2,sw9,sw7,sw26,sw104]
  | 39 => [sw0,sw1,sw2,sw9,sw100,sw26,sw104]
  | 40 => [sw0,sw1,sw2,sw9,sw26,sw259,sw104]
  | 41 => [sw0,sw1,sw2,sw9,sw26,sw104,sw260]
  | 42 => [sw0,sw1,sw2,sw41,sw9,sw26,sw83,sw104]
  | 43 => [sw0,sw1,sw2,sw41,sw9,sw26,sw104,sw137]
  | 44 => [sw0,sw1,sw2,sw41,sw9,sw26,sw104,sw115]
  | 45 => [sw0,sw1,sw2,sw3,sw9,sw26,sw140,sw104]
  | 46 => [sw0,sw1,sw2,sw9,sw140,sw113,sw104]
  | 47 => [sw0,sw1,sw2,sw9,sw26,sw140,sw104,sw186]
  | 48 => [sw0,sw1,sw80,sw2,sw9,sw26,sw140,sw104]
  | 49 => [sw0,sw1,sw2,sw9,sw5,sw26,sw140,sw104]
  | 50 => [sw0,sw1,sw191,sw2,sw9,sw26,sw140,sw104]
  | 51 => [sw0,sw1,sw2,sw9,sw26,sw140,sw104,sw155]
  | 52 => [sw0,sw1,sw2,sw9,sw26,sw104,sw188]
  | 53 => [sw0,sw1,sw2,sw3,sw9,sw26,sw104,sw193]
  | 54 => [sw0,sw1,sw2,sw9,sw26,sw113,sw104,sw193]
  | 55 => [sw0,sw1,sw80,sw2,sw9,sw26,sw104,sw193]
  | 56 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104,sw193]
  | 57 => [sw0,sw1,sw2,sw9,sw26,sw82,sw104,sw193]
  | 58 => [sw0,sw1,sw243,sw2,sw9,sw26,sw104]
  | 59 => [sw0,sw1,sw2,sw261,sw9,sw26,sw104]
  | 60 => [sw0,sw1,sw2,sw9,sw26,sw244,sw104]
  | 61 => [sw0,sw1,sw2,sw9,sw26,sw104,sw262]
  | 62 => [sw0,sw15,sw1,sw2,sw9,sw26,sw83,sw104]
  | 63 => [sw0,sw15,sw1,sw2,sw9,sw26,sw104,sw137]
  | _ => []
noncomputable def s28_st10_1 : Nat → List Nat
  | 0 => [sw0,sw15,sw1,sw2,sw9,sw26,sw104,sw115]
  | 1 => [sw72,sw0,sw1,sw2,sw3,sw9,sw26,sw104]
  | 2 => [sw72,sw0,sw1,sw2,sw9,sw26,sw104]
  | 3 => [sw0,sw1,sw67,sw2,sw9,sw4,sw26,sw104]
  | 4 => [sw0,sw1,sw2,sw9,sw263,sw26,sw104]
  | 5 => [sw0,sw1,sw2,sw9,sw26,sw264,sw104]
  | 6 => [sw0,sw1,sw2,sw9,sw26,sw104,sw265]
  | 7 => [sw0,sw1,sw2,sw3,sw9,sw26,sw83,sw104]
  | 8 => [sw0,sw1,sw2,sw3,sw9,sw26,sw104,sw137]
  | 9 => [sw0,sw1,sw2,sw3,sw9,sw26,sw104,sw115]
  | 10 => [sw112,sw0,sw1,sw2,sw9,sw26,sw113,sw104]
  | 11 => [sw112,sw0,sw1,sw2,sw9,sw26,sw104]
  | 12 => [sw0,sw1,sw80,sw2,sw9,sw26,sw113,sw104]
  | 13 => [sw0,sw1,sw2,sw9,sw5,sw26,sw113,sw104]
  | 14 => [sw0,sw1,sw203,sw2,sw9,sw26,sw113,sw104]
  | 15 => [sw0,sw1,sw2,sw9,sw26,sw113,sw104,sw155]
  | 16 => [sw0,sw1,sw2,sw9,sw113,sw104,sw115]
  | 17 => [sw0,sw1,sw2,sw9,sw26,sw104,sw205]
  | 18 => [sw211,sw0,sw1,sw2,sw9,sw26,sw104]
  | 19 => [sw0,sw1,sw80,sw2,sw9,sw26,sw104,sw186]
  | 20 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104,sw186]
  | 21 => [sw0,sw1,sw2,sw9,sw26,sw82,sw104,sw186]
  | 22 => [sw0,sw1,sw2,sw266,sw9,sw26,sw104]
  | 23 => [sw0,sw1,sw2,sw242,sw9,sw26,sw104]
  | 24 => [sw0,sw1,sw2,sw9,sw26,sw75,sw104]
  | 25 => [sw0,sw1,sw2,sw9,sw26,sw104,sw120]
  | 26 => [sw0,sw1,sw2,sw9,sw26,sw120]
  | 27 => [sw0,sw1,sw80,sw5,sw26,sw104]
  | 28 => [sw0,sw1,sw80,sw2,sw9,sw26,sw104,sw115]
  | 29 => [sw40,sw0,sw1,sw2,sw9,sw5,sw26,sw104]
  | 30 => [sw40,sw0,sw1,sw2,sw9,sw26,sw104]
  | 31 => [sw0,sw86,sw1,sw2,sw9,sw5,sw26,sw104]
  | 32 => [sw0,sw1,sw2,sw9,sw26,sw90,sw104]
  | 33 => [sw0,sw1,sw2,sw9,sw26,sw104,sw227]
  | 34 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104,sw115]
  | 35 => [sw245,sw0,sw1,sw2,sw9,sw26,sw104]
  | 36 => [sw0,sw1,sw2,sw9,sw26,sw82,sw104,sw137]
  | 37 => [sw0,sw1,sw2,sw9,sw26,sw104,sw228]
  | 38 => [sw209,sw0,sw1,sw2,sw9,sw26,sw104,sw155]
  | 39 => [sw209,sw0,sw1,sw2,sw9,sw26,sw104]
  | 40 => [sw0,sw218,sw1,sw2,sw9,sw26,sw104,sw155]
  | 41 => [sw0,sw1,sw2,sw9,sw26,sw155,sw137]
  | 42 => [sw0,sw1,sw220,sw2,sw9,sw26,sw104,sw137]
  | 43 => [sw0,sw1,sw2,sw9,sw26,sw155,sw115]
  | 44 => [sw217,sw0,sw1,sw2,sw9,sw26,sw104]
  | _ => []
noncomputable def s28_st10 (i : Nat) : List Nat :=
  match i / 64 with
  | 0 => s28_st10_0 (i % 64)
  | 1 => s28_st10_1 (i % 64)
  | _ => []
noncomputable def s28_h10_0 : Nat → List (List Nat)
  | 0 => [[0],[1,2],[1,2],[1,3],[1,3],[1,3],[0],[0],[0],[0],[0],[],[2],[2],[2],[2,4],[2,5],[2,6],[7,10000],[16,17],[7,17]]
  | 1 => [[0,11],[1,3],[1,3],[1,3],[1,3],[1,3],[0],[0],[0],[0],[0],[10064,10128],[7,47,10192],[10256,51,27,2],[16,10320],[7,47,10193],[10257,4,27,54],[16,10321],[],[7,16,27,10384],[16,27,56]]
  | 2 => [[0,10448],[1,3],[1,3],[1,3],[1,3],[0],[0],[0],[0],[10512,10576],[10640,10704],[16,10768],[10641,10705],[16,10769],[16,10832]]
  | 3 => [[0],[1,3],[1,3],[1,3],[1,3],[1,3],[0],[0],[0],[0],[0],[10896,10960],[71,11024],[16,56],[16,2],[71,11025],[16,56],[16,54],[16],[16,56],[]]
  | 4 => [[],[],[0],[0],[0,11,10448],[0],[],[1,3],[1,3],[1],[1],[3],[3],[3],[3],[11088,11152],[11],[16],[11],[16],[11]]
  | 5 => [[],[],[18,0,4,25,73,11216],[18,25,2],[18,4,21,54],[18,14,25,10064,10512],[18,17,25,10896],[19,11088],[18,1,19,3],[18,19],[21,19],[22,19],[22,19],[18,0,23],[18],[18,21],[18,25],[18,25],[],[],[18,7,26,11280],[18,16,73,15,11344],[73,74,11408],[18,26],[18,73],[21,29],[21,74],[26,11472]]
  | 6 => [[],[],[9,36,2],[9,4,36,54],[9,0,36,2],[9,14,36,10128,10576],[9,17,12,10960],[36,11152],[9,31],[9],[9,1,3],[9,38],[9,12],[30,31],[30,9],[30,36],[30,36],[12,36],[73,74,11408],[],[39,31],[12,31],[],[39,9],[12],[39,9,11536],[12,16,15],[12,11600]]
  | 7 => [[],[],[26,31,2],[31,14,69,10001],[7,47,69,10192],[26,0,31,69,2],[31,17,43,11024],[11],[26,11],[48,11],[7,11],[26,1,11],[43,11],[26,23],[31,23],[7,23],[26,0,23],[31,23],[26,31],[7,47],[],[26,31],[7,47],[26,74,31,11536],[43,59],[],[7,47],[26,16,31,15]]
  | 8 => [[],[],[15,2],[15,76],[15,10320,10768],[15,56],[15,0,2],[15,16],[16],[16],[16],[15],[15,1],[15],[15],[15],[15],[15],[73,31],[52,31],[15,16],[],[52,59],[15],[15,74],[15],[15,7],[]]
  | 9 => [[],[],[15,17],[15,76],[7,15,27,10384],[15],[15,0,56],[11],[16],[16],[7,11],[15,16],[15,1],[15],[15],[7,15],[15],[15],[11472,11600],[7,47],[15],[15,73],[7,47],[15],[15,74],[7],[],[]]
  | 10 => [[],[1,3],[],[],[1,11665],[1,11],[1,16],[1],[],[1,3],[1],[1],[1],[],[3],[3],[3,11],[3],[3,26],[3,78],[3,11],[3,16],[19,79],[11],[16],[11],[16],[11]]
  | 11 => [[],[11],[11],[11],[11,23,11728],[11],[11],[11],[11],[11,5],[11],[11792,11856],[11],[23],[90,11920],[11],[23],[90,11921],[],[11,11984],[23]]
  | 12 => [[3],[3],[],[3],[3],[3],[3],[3],[],[3],[3],[3,11],[3],[],[],[19,79,12049],[11],[19,16,79,12112],[3],[3,12176],[3,11],[3,98,12240],[19,79],[11],[19,79],[11],[98,12304],[11]]
  | 13 => [[3],[2],[],[3],[3],[3],[2],[],[3],[3],[3],[],[2],[2],[2],[2,4],[2,5],[2,6],[11],[17],[11]]
  | 14 => [[3],[3],[3],[3],[],[3],[3],[3],[3],[],[3],[12368,12432],[11],[3,51],[111,12496],[11],[3,4],[111,12497],[],[11],[3,6]]
  | 15 => [[3],[3],[],[3],[3],[3],[3],[],[3],[3],[3,11],[],[16,80],[16,80],[11],[3,12240],[3,12241],[3,11],[12560,12624],[11],[11]]
  | 16 => [[3],[3],[3],[3],[3],[],[3],[3],[3],[3],[],[12688,12752],[11],[16,15],[3,51],[11],[16,15],[3,4],[11],[3,5],[]]
  | 17 => [[19,11088],[],[19,1,3,79],[19],[61],[20],[113,19],[],[19,0,23,79],[19],[19,24],[19,24,11792],[19,24],[19,79,3],[19,79],[61,97],[20,14,12368],[113,12560,115,19,12688],[],[],[19,11,20,12816],[19,16,79,12880,12944],[79,97,13008],[19,20],[19,79],[20,85],[61,97],[20,13072]]
  | 18 => [[36,11152],[],[79,37],[97,37],[13136,1,37],[37],[95,37],[],[36,86],[36,86],[36,86],[36,86,11856],[36,86],[79,37,2],[97,37,54],[13200,13264,13328,13392,37,2],[37,14,12432],[95,12624,17,37,12752],[79,97,13008],[],[37,94],[79,94],[],[37,104],[95,104],[37,94,13456],[95,16,13520],[37,13584]]
  | 19 => [[11],[],[11],[11],[11],[11],[11],[],[20,23],[23],[11],[20,0,23],[23],[11,26],[11,14],[11],[11,26,121],[11,17],[20,94],[11],[],[20,94],[11],[20,97,94,13456],[95,13648],[],[11],[20,16,94,13712]]
  | 20 => [[15,16],[],[16,92],[16,92],[16,92],[16],[16,15,3],[],[15,91],[15,91],[15,91,11920],[15],[15,0,23],[79,91,2],[12305,112,91,76],[92,52,12496],[16,80],[13776,13840,13904,13968,15,3],[79,94],[79,94],[16,79],[],[92,13649],[16,15,14032],[14097,97,15,13520],[16,15,14160],[92,15,13712],[]]
  | 21 => [[11],[],[11],[11],[11],[11],[11],[],[15,23],[15,23],[11,23,11984],[15],[15,0,23],[11,121],[11,14],[11],[11,6],[11,45,93],[13072,13584],[11],[16,15,14160],[44,79,15,13712],[11],[16,15,14161],[44,97,15,13713],[11],[],[]]
  | 22 => [[1,3],[1,3],[1,3],[1,3],[1,3],[1,3],[],[3,51],[3,23],[3,23],[3,23],[23,51],[23,4],[23],[16,23],[51],[23],[16,51],[23],[16,14224],[16,23]]
  | 23 => [[1,11664],[1,2],[1,2],[1,4],[1,14288],[1,16],[2],[2,0],[4],[14,14352],[16,17],[],[2,4],[2],[2],[2,4],[2,5],[2,6],[4],[4],[14,17]]
  | 24 => [[1,11],[1,11],[1,11],[1,11],[1,11],[1,11],[26,51],[14417,14481],[11,27,14544],[26,0,27,23],[16,14608],[26,51],[11,51],[26,51],[16,51],[11,27,14672],[26,4,27,54],[16,14736],[],[11,27,14800],[16,27,56]]
  | 25 => [[1,16],[1,16],[1,16],[1,16],[1,15],[1,15,3],[15,17],[15,14865],[15,14928],[15,56],[15,0,23],[51],[51],[16],[16,2],[121,14993],[16,56],[16,54],[16,56],[16,56],[]]
  | 26 => [[],[1,3],[],[1,54],[],[1,11],[1,16],[1],[1],[1],[],[1],[1],[3],[3],[3],[3],[3],[19,9],[3,26],[11],[12,16],[],[11],[12],[3,11],[3,16],[11]]
  | 27 => [[],[1,3],[],[1,14289],[1,11],[],[1,16],[1],[1],[1],[1],[],[1],[3],[3],[3],[3],[3],[19,121],[11],[3,26],[16],[11],[3,78],[16],[],[11],[3,16]]
  | 28 => [[],[3,135,15057],[3],[],[18,4,78],[18,14,135,14417],[18,76,135,15],[3],[3],[3],[3],[3],[3],[],[3,2],[],[3,15120],[3,15184],[3],[3],[3],[3],[18,78],[18,135],[18,135],[78],[78],[137,15248]]
  | 29 => [[],[3,24,139,23],[],[9,4,139,54],[9,1,139,23],[9,14,24,14481],[9,76,12,14865],[3],[3],[9],[9,1,3],[9,3],[9,3],[3,24],[3],[],[3,24],[3,24],[24,9],[24,26,139],[24],[12,125],[],[24,9],[12],[24,11,15312],[12,16,15376],[12,15440]]
  | 30 => [[],[3,24,121,23],[],[24,14,121,14353],[11,24,121,14544],[24,1,121,23],[24,90,57,14928],[3,11],[3],[57,3],[11,3],[57,1,3],[57],[3,24],[3,24],[3],[],[3,24],[24,121],[11,24],[24,26,121],[24,59],[11,57],[15504,78,24,15312],[57,59],[],[11,57,15568],[57,16,15632]]
  | 31 => [[],[3,16,23],[],[16,76],[16,14608],[16,56],[16,15,23],[3],[3],[16],[16],[16],[16],[3,17],[3,24],[3,24],[3],[],[24,17],[24],[16],[24,26,2],[24,59],[16],[143,78,24,15376],[16],[24,11,15632],[]]
  | 32 => [[],[9,8,121,23],[],[9,4,121,54],[9,5,26,121,14672],[9,1,14,121,27,54],[9,76,12,14993],[9,11],[11],[9],[9,11],[9,1,3],[9,11],[26,121],[78,9],[11,57],[144,3,9,15312],[12,59],[26,9],[11,26],[26,9,2],[12,59],[11,78],[],[12],[],[11,57],[12,16,15696]]
  | 33 => [[],[9,15,16,14224],[],[9,4,16,54],[9,14,16,14736],[9,6,12,16,56],[9,1,16,15,54],[9,16],[16],[9],[9,16],[9,12],[9,1,16],[33,17],[78,9],[105,59],[12,16],[15760,3,9,15376],[33,9],[33,17],[12,16,128],[33,26,2],[78,9],[12,16],[],[12,16,15824],[59,11,15696],[]]
  | 34 => [[],[16,23],[],[16,76],[11,16,27,14800],[16,56],[16,15,56],[16],[11],[16],[11],[16],[16],[26,17],[15248,15440],[11,57,15568],[16],[140,3,33,15632],[26,17],[11,17],[16,121],[26,17],[11,57],[16,15824],[140,78,33,15696],[11],[],[]]
  | 35 => [[3],[3],[],[3],[3],[3],[3],[3],[3],[3],[],[3],[3],[],[61,145],[61,51,145],[139,145],[139,145],[3,4],[3,15888,15952],[3,14],[3,76],[],[61,148],[61,148],[61,11,146,16016],[61,16,146,16080],[146,16144]]
  | 36 => [[3],[3],[],[3],[3],[3],[3],[3],[3],[3],[3],[],[3],[],[121,130],[11],[121,130],[121,130],[3,14],[3,5],[3,16208,16272],[3,90],[11],[131,151,146,16016],[132,16336],[],[11,16400],[131,16,146,16464]]
  | 37 => [[3],[3],[],[3],[3],[3],[3],[3],[3],[3],[3],[3],[],[],[17],[17],[16,17],[17],[3,152],[3,23],[3,6],[3,143,153],[146,16528],[16,17],[43,151,146,16080],[16,17],[43,11,146,16464],[]]
  | 38 => [[3],[3],[3],[3],[],[3],[3],[3],[3],[3],[3],[3],[3],[],[19,4,54],[],[11],[19,16,76],[19,54],[3],[11],[19,76],[],[11],[54],[3,11],[3,76],[11]]
  | 39 => [[3],[2],[3],[],[3],[3],[2],[3],[2,0],[3],[3],[2],[],[2],[2],[],[11],[17],[2,5],[2,6],[11]]
  | 40 => [[3],[2],[3],[3],[],[3],[2],[3],[3],[2,0],[3],[2],[2],[],[2],[11],[2,4],[17],[],[11],[2,6]]
  | 41 => [[3],[2],[3],[3],[3],[],[2],[3],[3],[3],[2,0],[2],[2],[2],[],[11],[16,15],[2,4],[11],[2,5],[]]
  | 42 => [[11],[11],[],[11],[11],[11],[11],[121,13],[11,8],[13,148],[11],[13,3,148,16016],[149,16528],[],[13],[11],[13,51,2],[121,13],[11,4],[11],[11,14],[11,76],[11],[],[13,148],[],[11],[13,16,148,16592]]
  | 43 => [[16,101],[16],[],[16,101],[16,101],[16],[16,101],[17],[17,15],[122,148],[108,16336],[16,17],[122,3,148,16080],[],[17],[17],[16,17],[17],[17,4],[17,14],[16,17],[17,16656,16720],[108,148],[16,17],[],[16,17,16784],[108,148,16592],[]]
  | 44 => [[11],[11],[],[11],[11],[11],[11],[17],[11,15],[138,16144],[11,16400],[16,17],[44,3,156,16464],[],[17],[11],[16,17],[17],[11,14],[11,5],[11,6],[11,45,93],[11],[16,17,16784],[44,151,156,16592],[11],[],[]]
  | 45 => [[3],[3],[3],[3],[3],[],[3],[3],[],[3],[3],[3],[3],[],[19,159],[19,23],[3,51],[19,159],[19,14,23],[19,5,23],[3,23,16848],[19,16,23],[23],[3,161],[160,16912],[],[23],[3,17]]
  | 46 => [[3],[3],[3],[],[3],[3],[3],[3],[3],[],[3],[16976,17040],[3],[17104,23],[166,17168],[3],[17105,23],[166,17169],[3,0],[3],[166,23]]
  | 47 => [[3],[3],[3],[3],[],[3],[3],[3],[3],[3],[3],[3],[],[17232,17296],[23],[3,168],[16,28],[23,121],[23],[3,152],[16,28],[23,14],[],[16,23],[23],[3,6],[3,23,153],[]]
  | 48 => [[19],[14,3],[19],[14],[14],[],[169,19],[14,23],[19],[14],[14,16976],[19,25,12368],[19,17232],[],[],[14,17360],[14,3],[14,17424,17488],[14,121,17552],[14],[19,26,2],[19,121],[14],[14],[14],[],[14],[169,19,17616]]
  | 49 => [[38],[121,37],[14,37],[17680,1,37],[14,170],[],[160,37],[38,159],[14,171],[38,159,23],[14,170,17040],[38,36,12432],[38,17296],[14,121,17552],[],[14,121],[121,37,2],[121,159],[],[14],[14,37,54],[14,171],[14,159,27],[17744,17808,17872,17936,37,2],[160,16,18000],[],[14,170],[160,37,18064]]
  | 50 => [[3],[3],[3],[3],[3],[],[3],[3],[3],[3],[3],[3],[3],[],[19,14,121,18129],[11],[],[19,16,121,18192],[19,121],[11],[3],[19,121],[11],[3,18256],[173,18320],[],[11],[3,173]]
  | 51 => [[16,92],[16,92],[16,92],[16],[],[16],[16,28,3],[121,159],[174,16913],[52,28,17168],[174,15,12496],[16,28],[174,28,23],[121,159],[52,28],[121,28,2],[16,121],[],[52,28],[18321,112,28,76],[16,28,18384],[18449,14,28,18000],[],[16,28,175],[28,5,27],[16,28,15],[28,18512,18576,18640,3,2],[]]
  | 52 => [[3],[3],[3],[3],[3],[],[3],[3],[3],[3],[3],[17616,18064],[11],[16,15],[3,51],[11],[16,15],[3,4],[11],[],[]]
  | 53 => [[3],[3],[3],[3],[3],[3],[],[3],[],[3],[3],[3],[3],[],[17],[17],[17],[3,17],[17,177],[17,11],[17],[3,17,16],[178,18704],[17],[3,161],[17],[3,23],[]]
  | 54 => [[3],[3],[3],[3],[3],[3],[],[3],[3],[3],[],[3],[3],[18768,18832],[11],[131,180,28,17],[57,15],[3,121],[11],[131,177,28,76],[57,15],[3,14],[],[11,15],[3,5],[28,6,15],[3,18896,16],[]]
  | 55 => [[19],[19,1,3],[19],[35,19],[20],[17,115],[],[19,3,18960],[19],[19,61],[19,18768],[17,33],[19,25,12688],[],[],[19,11,20,19024],[17,33,177,15,56],[19,4,16,177,3],[17,76,19088],[19,17],[17],[19,26,2],[20,76],[17,33],[35,4,19,54],[17,33],[20,14,17616],[]]
  | 56 => [[12,37],[12,17],[12],[12,1,3],[12,37],[12,17],[],[17],[38,12],[17,3],[37,18832],[12,17],[12,36,37,12752],[17,76,19088],[],[17],[12,17],[12,17],[],[37,12],[12],[12,4,54],[17,11],[12,6,15],[12,17,16],[12,17],[12,14,37,18064],[]]
  | 57 => [[11],[11],[11],[11],[11],[11],[],[17],[60,18705],[11],[17,3],[17],[11,69],[17],[11],[],[17],[11,17],[11],[17,177],[17],[11,14],[],[11],[11],[17],[11,17,16],[]]
  | 58 => [[0],[],[3,51],[3],[3],[3],[0],[0],[0],[0],[0],[3,51],[3,4],[3,5],[3,6],[51],[11],[51],[11],[153,19152],[11]]
  | 59 => [[0],[2],[2,1],[4],[14,3],[17],[0],[0],[0],[0],[0],[],[2,4],[2],[2],[2,4],[2,5],[2,6],[4],[4],[14,17]]
  | 60 => [[0],[26,3],[15121,3],[23,3],[26,1,3],[153,3],[0],[0],[0],[0],[0],[26,51],[23,51],[26,51],[26,51],[23,27,19216],[26,4,27,54],[153,19280],[],[23,27,19344],[26,6,27,56]]
  | 61 => [[0],[51],[15185,3],[121,3],[17,3],[56,1],[0],[0],[0],[0],[0],[51],[51],[17,51],[51],[121,19409],[17,15,56],[56,4],[17,15,56],[56,5],[]]
  | 62 => [[8,11],[8],[26,121],[133,105],[23,58],[181,19473,58,3],[125,149],[],[],[8,54],[8,27,19216],[8,27,54],[8,19409],[8],[8],[8],[8],[8],[26,105],[23,26],[26,58,2],[26,121],[23,121],[],[125],[],[23,58],[125,17,15]]
  | 63 => [[15,19152],[15],[33,17],[133,105],[105,162],[15],[15,19537],[],[],[15,54],[15,19280],[15,56],[15,0,54],[15],[15],[15],[15],[15,0],[33,17],[33,17],[15],[15,26],[105],[15,133],[],[15],[15,23],[]]
  | _ => []
noncomputable def s28_h10_1 : Nat → List (List Nat)
  | 0 => [[15,11],[15],[26,17],[15249,138],[23,58],[15,153],[15,19600],[],[],[15,76],[15,27,19344],[15,56],[15,0,56],[15],[15],[15],[15],[15],[26,17],[23,17],[15],[15,26],[23,58],[15],[15,133],[15],[],[]]
  | 1 => [[],[3,18,23],[2],[],[18,161,19664,19729],[18,23],[17],[3],[2],[2],[48,3],[23],[17],[2],[],[3,23],[3,23],[3,17],[],[2],[2],[2],[2,19792],[2,23],[2,16],[23],[17],[17]]
  | 2 => [[],[1,23],[1,0],[1,54],[1,19856],[1,16],[1],[1],[1],[1],[1],[3,2],[3,23],[3,23],[3,16],[73,2],[23,2],[16],[23,19920],[16],[16]]
  | 3 => [[21,23],[21,139,3],[24,139],[21,54],[21,19793,23],[23],[76],[21,0,4],[21,23],[21],[],[21,23],[21,23],[],[21,4,0],[],[21,14,23],[21,76],[21,54],[23],[23],[24,76],[],[21,23],[21,54],[21,23],[21,76],[23]]
  | 4 => [[23],[2],[54],[2,1],[23],[17],[2],[23],[],[23],[17],[2],[],[2],[2],[],[23],[17],[2,5],[2,6],[17]]
  | 5 => [[23],[2],[15313,16017],[23],[2,1],[17],[2],[23],[23],[],[17],[2],[2],[],[2],[23],[2,4],[17],[],[17],[2,6]]
  | 6 => [[15,23],[2],[15377,16081],[23],[17],[2,1],[2],[15,23],[15,23],[15],[],[2],[2],[2],[],[23],[17],[2,4],[17],[2,5],[]]
  | 7 => [[8,23],[121,13],[23,19920],[13,183],[13,23],[13,19985,183,3],[184,18704],[8],[],[8,23],[8,23],[8,23],[8,23],[],[13],[13],[13,51,2],[121,13],[13,4,23],[13,5,23],[13,23,14],[23,76],[13,23],[],[13,183],[],[13,23],[13,17,183,20048]]
  | 8 => [[15,102],[17],[17,16],[122,183],[129,16912],[17],[122,20113,15,3],[15],[],[15,102],[15,102],[15],[15,0,23],[],[17],[17],[17],[17],[17,4],[17,14],[17],[17,20176,20240],[122,183],[17],[],[17,20304],[122,23,15,20048],[]]
  | 9 => [[15,23],[17],[17,16],[15441,16145],[23],[17],[83,20368,15,3],[15],[],[15,23],[15,23],[15],[15,0,23],[],[17],[17],[17],[17],[17,14],[17,5],[17],[17,45,93],[23],[17,20304],[83,161,15,20048],[17],[],[]]
  | 10 => [[],[3,23],[42,121,20432,20496],[42,14,20433,20497],[7,23,20560,0],[],[42,90,57,20624],[3,11,23],[57,3],[57,3],[7,3],[3],[57],[3,23],[3,23],[3],[],[3,23],[20688,20752],[7,23],[23,20816],[57,59],[7,23],[23,20817],[57,59],[],[7,23,20880],[23,16]]
  | 11 => [[],[1,5],[1,2],[1,54],[1,0],[1,16],[1,23,11728],[1],[1],[1],[1],[3,23],[3,23],[3,23],[3,16],[20944,21008],[7,47],[16],[7,47],[16],[7,16]]
  | 12 => [[25,24,11792],[14,3],[24,121],[14],[14,16976],[20688,20944,24,12368],[189,18768],[14,23],[24],[14],[14],[],[25,24],[],[],[14,21072],[14,23],[14,21136,21200],[14,121,21264],[14],[24,26,2],[24,121],[14],[14],[14],[],[14,21328],[189,24,21392]]
  | 13 => [[36,86,11856],[121,130],[14,141],[21456,21520,130,3],[14,170,17040],[20752,21008,86,12432],[132,18832],[36,86],[14,86],[36,21584,0,86],[14,36],[],[36,86],[14,121,21264],[],[14,121],[121,86,2],[121,130],[],[14],[14,86,54],[14,141],[14,170],[21648,21712,21776,21840,86,2],[132,90,21904],[],[14,170,21968],[132,86,22032]]
  | 14 => [[23],[24,121,3],[24,121],[15505,131],[23,17104],[23,20816],[192,131],[23],[23],[23],[23],[],[23],[],[24,14,121,22097],[23],[],[24,90,121,22160],[24,121],[23],[23],[24,121],[23],[23,22224],[192,22288],[],[23,22352],[23,192]]
  | 15 => [[15,91,11920],[59,130],[59,16337],[52,28,17168],[59,16,12496],[59],[59,22416,3],[15,91],[15,91],[15],[],[15],[15,0,23],[121,130],[52,28],[121,28,2],[90,121],[],[52,28],[22289,112,28,76],[90,15,22480],[22545,14,15,21904],[],[28,175,15,22608],[28,5,27],[28,6,15],[28,22672,22736,22800,23,2],[]]
  | 16 => [[15,23,11984],[15568,16400],[15569,16401],[20880,23],[90,188],[93,15,3],[15,23],[15,23],[],[15],[15,0,93],[21328,21968],[22352,23],[90,15,22608],[93,15],[22353,23],[90,15,22609],[93,15],[90,188],[27,0,6],[]]
  | 17 => [[15,23],[15632,16464],[15633,16465],[23],[56],[23,1],[15,23],[15,23],[15,23],[15],[],[21392,22032],[23],[56],[23,51],[23],[56],[23,4],[23],[],[]]
  | 18 => [[],[1,6],[1,2],[1,54],[1,22864],[1,0],[1,23],[1],[1],[1],[1],[3,23],[3,23],[3,23],[3,16],[22928,22992],[23,23056],[16],[23,23057],[16],[16]]
  | 19 => [[25,24],[24,16,152,3],[24,17],[72,76],[24,17232],[17,33],[167,22928,24,12688],[24,0,23],[24],[25,24],[24],[17],[],[],[],[24,23,23120],[17,33,152,15,56],[24,4,143,152,15,23],[17,76,23184],[24],[17],[24,26,2],[24,76],[17,33],[72,4,54],[17,33],[24,14,21392],[]]
  | 20 => [[36,86],[17],[76],[17,16],[88,17296],[17],[43,22992,40,12752],[17],[36,76],[17,0],[36,86],[17],[],[17,76,23184],[],[17],[17],[17],[],[76],[17],[43,4,40,54],[17,23],[17],[17,143,153],[17],[43,14,40,22032],[]]
  | 21 => [[23],[17],[59,16529],[23],[17,16],[17],[23,23056],[17],[23],[23],[17,0],[17],[],[17],[17],[],[17],[17],[23],[17,152],[17],[23,14],[],[17],[23],[17],[17,23,121],[]]
  | 22 => [[3],[3],[],[3],[3],[3],[3],[3],[3],[3],[3],[3,51],[4],[11],[51],[3,4],[3,5],[3,6],[4],[4],[11]]
  | 23 => [[23],[51],[23,1],[4],[14,23],[199,18960],[23],[],[4],[14,23],[23],[23,51],[4],[14,23],[51],[4],[14,23],[23,6],[4],[4],[14,23]]
  | 24 => [[11280,12816],[26,51],[4],[14,17360],[14,3],[116,19024],[26,51],[4],[14,21072],[14,23],[116,23120],[4],[14],[14,2],[26,51],[4],[4],[4],[],[14],[14,56]]
  | 25 => [[15,12880],[51],[4],[14,17424],[17,115,56],[56,1],[15,17],[4],[14,21136],[15,115,56],[15,0,23],[4],[14,17],[17,51],[51],[4],[4],[4],[14,15,56],[14,15,56],[]]
  | 26 => [[11344,12944],[51],[4],[14,17488],[23248,56],[51],[4],[14,21200],[23312,56],[4],[14,51],[51],[4],[4],[14,56]]
  | 27 => [[11408,13008],[4],[23376,2],[14,17552],[17,19088],[4],[23440,2],[14,21264],[17,23184],[],[4],[4],[14,2],[17],[14,23504]]
  | 28 => [[11472,13072],[14,11],[26,17],[14],[14],[17,115],[84,23568,33,17616],[14,23],[26,17],[14],[14,21328],[17,33],[84,25,33,21392],[],[],[14],[14,15,56],[14,15,56],[14,17,23504],[14],[17,121],[26,17],[14],[14],[14],[14],[],[]]
  | 29 => [[],[9,36,23632,23696],[2],[9,4,51],[],[9,14,23760,23824],[9,17],[9,13136],[2],[9],[2],[9,17680],[9,17],[2],[54],[2,23888],[172,21456],[12,17],[2,54,23376],[],[2],[2],[],[54],[12],[2,172],[2,16],[12,17]]
  | 30 => [[],[1,23],[1,2],[1,51],[1,23952],[1,16],[1],[1],[1],[1],[1],[77,2],[78,54],[172,21520],[16],[77,2],[77,2],[16],[78,54],[16],[16]]
  | 31 => [[30,36,24016],[30,36],[2],[54],[2,23888],[191,38],[17],[],[2],[30,4,36,51],[],[30,14,36,24080],[17],[2],[30,36,54],[2],[30,36,21584],[17],[2,54,23440],[],[2],[2],[],[54],[17],[2,191],[2,17],[17]]
  | 32 => [[11536,13456],[2],[14,54],[14,27],[2,1],[17],[2],[14,54],[14,27],[2,0],[17],[2],[2],[],[2],[14],[],[14,17],[],[14,17],[2,6]]
  | 33 => [[15,13520],[2],[54],[202,18000],[17],[2,1,24144],[2],[15,54],[15,21904],[15],[2,0],[2],[2],[2],[],[54],[17],[],[17,56],[2,5],[]]
  | 34 => [[11600,13584],[17],[14,76],[17,16],[14,170],[17],[83,24208,40,18064],[17],[14,76],[17,15],[14,170,21968],[17],[83,36,40,22032],[14,17,23504],[],[14,17],[17],[17],[],[14],[14,17,76],[14,40,54],[14,17],[17,56],[17,45,93],[14],[],[]]
  | 35 => [[],[1,23],[1,2],[1,54],[1,51],[1,16],[1],[1],[1],[1],[1],[26,2],[19472,19984],[11,121],[16],[26,2],[11,2],[16],[11,121],[16],[11,16]]
  | 36 => [[59,13648],[17],[14,105],[14,28],[17,16],[17],[59,24273,11],[17],[14,105],[14,28],[17,15],[17],[122,69,28,23],[14,17],[14,17],[],[17],[17],[14],[14,17],[14],[],[],[14,17,203],[14,28,27],[17,56],[17,24336,121],[]]
  | 37 => [[15,13712],[2],[15697,16593],[52,27],[17],[2,1],[2],[15,20049],[15,27],[15],[2,0],[2],[2],[2],[],[52,27],[17,56],[2,4],[17],[],[]]
  | 38 => [[],[15,16,24400],[2],[16,76],[16,24464],[16],[],[15,16],[2],[16],[16],[16],[2],[2],[15,125],[15,59],[15],[2,24528],[2],[2],[2],[],[176,59],[16,56],[2,24592],[16,56],[2,176],[]]
  | 39 => [[],[1,23],[1,2],[1,54],[1,24656],[1,16],[1],[1,2],[1],[1],[1],[204,2],[19536,20112],[176,22416],[16],[204,2],[176,2],[16],[176,24272],[16],[16,24720]]
  | 40 => [[15,24784],[15],[2],[15761,125],[196,174],[15],[2,24528],[],[2],[15,76],[15,24848],[15],[],[2],[15],[15],[15],[2],[2],[2],[2],[],[196,125],[15],[2,24912],[15],[2,196],[]]
  | 41 => [[15,14032],[128,17],[112,76],[205,18384],[56],[56],[15,17],[15,76],[15,22480],[15],[15],[112,17],[128,17],[],[56,51],[112,76],[56,4],[],[56],[56],[15,51,4]]
  | 42 => [[15,14096],[33,16,128,24976],[33,17],[54],[105,18448],[17,15],[54,24593],[15,128,25040],[15,17],[15,54],[15,22544],[15],[15,24913,54],[],[33,4,54],[33,14,105,25104],[17,15,56],[],[33,17,54],[33,17],[17,56],[15,17],[54],[17,54],[],[17,15,56],[54,26],[]]
  | 43 => [[15,14160],[121,17],[15825,16785],[52,175],[56,24720],[56],[15,17],[15,20305],[15,175,22608],[15],[15],[121,17],[52,17],[],[56,51],[52,175],[56],[56],[52,56],[],[15,51,5]]
  | 44 => [[],[1,23],[1,2],[1,54],[1,6],[1,5],[1],[1],[1],[1,93],[1],[19600,20368],[19601,20369],[11,93],[16],[23568,24208],[11,93],[16],[11,93],[16],[11,16]]
  | _ => []
noncomputable def s28_h10 (i : Nat) : List (List Nat) :=
  match i / 64 with
  | 0 => s28_h10_0 (i % 64)
  | 1 => s28_h10_1 (i % 64)
  | _ => []
noncomputable def s28_chk10 (j : Nat) : Bool := stOKF false s28_T s28_t 9 237 s28_st9 (s28_st10 j) (s28_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C10_0 : ∀ j, 0 ≤ j → j < 32 → s28_chk10 j = true := span_ok (by decide +kernel : span s28_chk10 32 0 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C10_1 : ∀ j, 32 ≤ j → j < 64 → s28_chk10 j = true := span_ok (by decide +kernel : span s28_chk10 32 32 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C10_2 : ∀ j, 64 ≤ j → j < 96 → s28_chk10 j = true := span_ok (by decide +kernel : span s28_chk10 32 64 = true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C10_3 : ∀ j, 96 ≤ j → j < 109 → s28_chk10 j = true := span_ok (by decide +kernel : span s28_chk10 13 96 = true)
private theorem s28_C10 : ∀ j, 0 ≤ j → j < 109 → s28_chk10 j = true := (range_split s28_C10_0 (range_split s28_C10_1 (range_split s28_C10_2 s28_C10_3)))
theorem s28_I10 : LevelNF false s28_T 10 109 s28_st10 := levelStepF s28_B s28_W s28_I9 s28_C10
noncomputable def s28_st11 : Nat → List Nat
  | 0 => [sw18,sw0,sw1,sw2,sw9,sw26,sw104]
  | 1 => [sw0,sw1,sw11,sw2,sw9,sw26,sw104]
  | 2 => [sw23,sw0,sw1,sw2,sw9,sw26,sw104]
  | 3 => [sw0,sw1,sw2,sw41,sw9,sw26,sw104]
  | 4 => [sw0,sw1,sw2,sw9,sw26,sw140,sw104]
  | 5 => [sw0,sw1,sw2,sw9,sw26,sw104,sw193]
  | 6 => [sw0,sw15,sw1,sw2,sw9,sw26,sw104]
  | 7 => [sw0,sw1,sw2,sw3,sw9,sw26,sw104]
  | 8 => [sw0,sw1,sw2,sw9,sw26,sw113,sw104]
  | 9 => [sw0,sw1,sw2,sw9,sw26,sw104,sw186]
  | 10 => [sw0,sw1,sw80,sw2,sw9,sw26,sw104]
  | 11 => [sw0,sw1,sw2,sw9,sw5,sw26,sw104]
  | 12 => [sw0,sw1,sw2,sw9,sw26,sw82,sw104]
  | 13 => [sw0,sw1,sw2,sw9,sw26,sw104,sw155]
  | 14 => [sw0,sw1,sw2,sw9,sw26,sw104,sw115]
  | _ => []
noncomputable def s28_h11 : Nat → List (List Nat)
  | 0 => [[],[],[0,10000],[0,10001],[0,10064,10128],[0,10192],[0,10256],[1,3],[1,3],[1,3],[1,3],[0],[0],[0],[0],[10320,10384],[47,10448],[16,10512],[47,10449],[16,10513],[16,10576]]
  | 1 => [[0,10256],[],[10640,3],[10641,3],[11],[80,3],[],[0,23],[0,23],[0,23,10704],[0,23],[10768,51,3,10832],[10769,4,3,10833],[11,5,10896],[80,10960,6,3,11024],[11088,11152],[11,11216],[80,11280],[11,11217],[80,11281],[11,11344]]
  | 2 => [[],[1,0,51,11408],[],[1,4,51,11473],[1,5,51,11536],[1,6,16,11600],[1,10640],[51],[1,11664],[1,11728],[1,16],[51],[11792,11856],[121,11920],[16,11984],[51],[51],[16,51],[121,12048],[16,12112],[16,12176]]
  | 3 => [[3],[51],[],[11665,3],[11],[17,3],[3,2],[3,0,10832],[3,12240],[3,12304],[3,12368],[],[51,2],[11,2],[17],[12433,4,2,12496],[11,5,12560],[17,6,12624],[11,12688],[17,12752],[11,12816]]
  | 4 => [[3],[11728,3],[11729,3],[5],[],[158,3],[3,12880],[3,12881],[3,5,12944],[3,0,10896],[3,13008],[13072,13136],[5],[13200,51,3,12560],[158,13264],[5],[13201,4,3,12561],[158,13265],[],[5],[158,3,13328]]
  | 5 => [[3],[16,3],[16,3],[11],[6],[],[3,13392],[3,13393],[3,13456],[3,6],[3,0,11024],[13520,13584],[11,13648],[6],[16,51,3,12624],[11,13649],[6],[16,4,3,12625],[6],[11,5,13328],[]]
  | 6 => [[0,13712],[0],[51],[11793,3],[121,3],[153,3],[],[],[0,13777],[0,13840],[0,13904],[0],[0],[0],[0],[51],[51],[51],[121,13968],[153,14032],[121,14096]]
  | 7 => [[0,23],[51,2],[14160,14224,2,10832],[11857,12241],[23,12880],[17,13392],[0],[],[0,23],[0,23],[0,23],[],[51,2],[23,2],[17],[14289,4,2,14352],[23,5,14416],[17,6,14480],[23,14544],[17,14608],[17,14672]]
  | 8 => [[0,23,10704],[11920,12304],[11921,12305],[5,12944],[14736,14800,23,10896],[188,13456],[0,23],[0,23],[0],[],[0,23],[14864,14928],[5],[14992,51,23,14416],[188,15056],[5],[14993,4,23,14417],[188,15057],[],[5,15120],[188,23,15184]]
  | 9 => [[0,23],[11984,12368],[11985,12369],[23,13008],[6],[153,15248,23,11024],[0,23],[0,23],[0,23],[0],[],[15312,15376],[23,15440],[6],[153,51,23,14480],[23,15441],[6],[153,4,23,14481],[6],[23,5,15184],[]]
  | 10 => [[10320,11088],[4,15504],[51],[4],[14,13072],[115,13520],[4,15568],[51],[4],[14,14864],[115,15312],[],[],[4,15632],[4,15696,15760],[4,51,15824],[14,51],[51],[4],[4],[14,15888]]
  | 11 => [[10384,11152],[51,2],[4,54],[15952,16016,2,12496],[170,13136],[17,13584],[51,2],[4,54],[16080,0,2,14352],[170,14928],[17,15376],[4,51,15824],[],[51,2],[17],[],[4,54],[4,54],[170,2,16144],[17,6,16208],[17,16272]]
  | 12 => [[10448,11216],[51,2],[12049,12689],[5],[121,16336,2,12560],[17,13648],[51,2],[13969,14545],[5],[121,0,2,14416],[17,15440],[51,2],[5],[],[17],[5],[121,4,2,16144],[17,16400],[],[5],[17,6,16464]]
  | 13 => [[10512,11280],[51,2],[12113,12753],[175,13264],[6],[16528,16592,2,12624],[51,2],[14033,14609],[175,15056],[6],[16656,0,2,14480],[51,2],[51,2],[6],[],[175,16401],[6,16720],[16785,4,2,16208],[6,16848],[175,2,16464],[]]
  | 14 => [[10576,11344],[12176,12816],[12177,12817],[5],[6],[93,16912,56,13328],[14096,14672],[14097,14673],[5,15120],[6],[93,0,56,15184],[15888,16272],[5],[6,16848],[93,51,56,16464],[5],[6,16849],[93,4,56,16465],[5],[],[]]
  | _ => []
noncomputable def s28_chk11 (j : Nat) : Bool := stOKF false s28_T s28_t 10 109 s28_st10 (s28_st11 j) (s28_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C11 : ∀ j, 0 ≤ j → j < 15 → s28_chk11 j = true := span_ok (by decide +kernel : span s28_chk11 15 0 = true)
theorem s28_I11 : LevelNF false s28_T 11 15 s28_st11 := levelStepF s28_B s28_W s28_I10 s28_C11
noncomputable def s28_st12 : Nat → List Nat
  | 0 => [sw0,sw1,sw2,sw9,sw26,sw104]
  | _ => []
noncomputable def s28_h12 : Nat → List (List Nat)
  | 0 => [[10000,10064],[10128,10192],[10129,10193],[5,10256],[6,10320],[10384,10448],[10385,10449],[5,10512],[6,10576],[10640,10704],[5,10768],[6,10832],[5,10769],[6,10833],[5,10896]]
  | _ => []
noncomputable def s28_chk12 (j : Nat) : Bool := stOKF false s28_T s28_t 11 15 s28_st11 (s28_st12 j) (s28_h12 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C12 : ∀ j, 0 ≤ j → j < 1 → s28_chk12 j = true := span_ok (by decide +kernel : span s28_chk12 1 0 = true)
theorem s28_I12 : LevelNF false s28_T 12 1 s28_st12 := levelStepF s28_B s28_W s28_I11 s28_C12
theorem s28_L : LowN false s28_R s28_T 13 := lowSearchF s28_B s28_I12 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 12 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (18368756714659965056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 13 := s28_L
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79862__k13_aux

theorem PEqualNP.Outside.V_meta_79862__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714659965056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368756714659965056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79862__k13_aux.upper, PEqualNP.Outside.V_meta_79862__k13_aux.lower⟩
