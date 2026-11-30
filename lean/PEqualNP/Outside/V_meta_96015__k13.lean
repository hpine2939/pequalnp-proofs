import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96015__k13_aux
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
  TL [mk128 0xffaaffaaffa0ffa0 0xffaaffaaff00ff00,mk128 0xfafafafafaf0faf0 0xf0f0f0f0f0f0f0f0,dup64 0xfafafaf0faf0faf0,mk128 0xffaaffaaffaaff00 0,dup64 0xf8f8f8f8f8f8f8f8,dup64 0xfff8fff8fff8fff8,dup64 0xf8f80000f8f80000,mk128 0xf8f8f8f8f8f8f8f8 0])) (TN (
  TL [mk128 0xff33ffffff33ffff 0,dup64 0xccc0ccccccc0cccc,dup64 0xfff0fff0fff0fff0,mk128 0xfff0fffffff0ffff 0,dup64 0x8888000088880000,dup64 0xa0a00000a0a0000,dup64 0xf5f50000f5f50000,dup64 0xfafaf0f0fafaf0f0]) (
  TL [mk128 0xcc88cc88cc88cc88 0xcc00cc00cc00cc00,mk128 0xffaaffaaffaaffaa 0xff00ff00ff00ff00,mk128 0xffaa0000ffaa0000 0xff000000ff000000,mk128 0xa8a8a8a8a8a8a8a8 0,mk128 0xaa88aa88aa88aa88 0,mk128 0xeeeeaaaaeeeeaaaa 0xcccc0000cccc0000,mk128 0xaaaa8888aaaa8888 0,mk128 0xaaa0aaa0aaa0aaa0 0]))) (TN (TN (
  TL [dup64 0xcccc0000cccc,dup64 0xe0e0e0e0e0e0e0e,dup64 0xee00ee00ee00ee00,dup64 0xff22ff22ff22ff22,dup64 0x2222222222222222,dup64 0xff44ff44ff44ff44,dup64 0x44004400440044,dup64 0xffccffccffccffcc]) (
  TL [dup64 0xcc880000cc880000,mk128 0xcc88cc88cc88cc88 0,dup64 0xffaacc88ffaacc88,dup64 0xffaaffaacc88cc88,dup64 0xffaaf0a0ffaaf0a0,dup64 0xffaaffaaf0a0f0a0,dup64 0xfffaf0f0fffaf0f0,mk128 0xffaa0000ffaa0000 0])) (TN (
  TL [mk128 0xffffffffffaa0000 0,mk128 0xccc8ccc8ccc8ccc8 0xc0c0c0c0c0c0c0c0,mk128 0xf0e0f0e0f0e0f0e0 0xc0c0c0c0c0c0c0c0,mk128 0xfffffffff0a0f0a0 0xffffffff00000000,mk128 0xffffffaa00000000 0xffff000000000000,mk128 0xffff0000ffaa0000 0xffff000000000000,mk128 0xffaaffaaffaa0000 0,dup64 0xfffff0f0fffff0f0]) (
  TL [dup64 0xffccffc0ffccffc0,mk128 0xfff0fff0fff0fff0 0xf0f0f0f0f0f0f0f0,mk128 0xfffffff0fffffff0 0xff00ff00ff00ff00,dup64 0xaaa0aaa0aa00aa00,dup64 0xffaaffaaffa0ffa0,dup64 0xffff0000f0f00000,dup64 0xffffff00fff0ff00,mk128 0xfff00000fff00000 0xff000000ff000000])))) (TN (TN (TN (
  TL [dup64 0xfcfcfcfcfcfcfcfc,dup64 0xaa00aa00aa00aa,dup64 0xaaaa0000aaaa0000,dup64 0xffffaaaaffffaaaa,dup64 0xaaaa0000aaaa,dup64 0xff000000ff0000,dup64 0xffffffff00000000,dup64 0xff88ff88ff88ff88]) (
  TL [dup64 0xfafa0000fafa0000,mk128 0xfafafafafafafafa 0,mk128 0xfafa0000fafa0000 0,dup64 0xfffff0f0f0f0f0f0,dup64 0xc8c0c8c0c8c0c8c0,dup64 0xf0f00000f0f00000,dup64 0xf0f0f0f000000000,dup64 0xfffffffff0f0f0f0])) (TN (
  TL [dup64 0xffffffffc8c0c8c0,mk128 0xfefcfefcfefcfefc 0,dup64 0xfaf0c8c0faf0c8c0,dup64 0xffffcccc00000000,mk128 0xffffccccffffcccc 0,dup64 0xaaaaaaaaaaa0aaa0,mk128 0xfffffffffaf0faf0 0xffffffff00000000,mk128 0xffffffffffff0000 0]) (
  TL [mk128 0xeeeeaaaaeeeeaaaa 0,dup64 0xa8a8a0a0a8a8a0a0,dup64 0xfffcfff0fffcfff0,mk128 0xfcfcf0f0fcfcf0f0 0,dup64 0xaa88aa00aa88aa00,mk128 0xffccff00ffccff00 0,mk128 0xfcfcf0f0fcfcf0f0 0xf0f0f0f0f0f0f0f0,mk128 0xffccff00ffccff00 0xff00ff00ff00ff00]))) (TN (TN (
  TL [dup64 0x5544554455445544,dup64 0xaaeeaaeeaaeeaaee,dup64 0xbbaabbaabbaabbaa,dup64 0x88aa88aa88aa88aa,dup64 0xf3f0f3f0f3f0f3f0,dup64 0xffff3300ffff3300,dup64 0xccff0000ccff0000,dup64 0xeeeeaaaaeeeeaaaa]) (
  TL [dup64 0xfcfcf0f0fcfcf0f0,mk128 0xcccc0000cccc0000 0,dup64 0xaaaa000088880000,dup64 0xffff0000cccc0000,dup64 0xaaa00000aaa00000,mk128 0xfffff0f0fffff0f0 0,dup64 0xaaaa0000a0a00000,mk128 0xfafaf0f0fafaf0f0 0xaaaa0000aaaa0000])) (TN (
  TL [dup64 0xffaaffaaff00ff00,dup64 0xffeaffeaffc0ffc0,mk128 0xffccffccffccffcc 0xff00ff00ff00ff00,mk128 0xfffafffafff0fff0 0xffaaffaaff00ff00,mk128 0xffffff00ffffff00 0xff00ff00ff00ff00,dup64 0xeaeaeaeac0c0c0c0,dup64 0xeeeaeeeaccc0ccc0,mk128 0xfffafffafff0fff0 0xaaaaaaaa00000000]) (
  TL [dup64 0xffffffffaa00aa00,dup64 0xa0a00000a0a00000,dup64 0xffffffffaaaa0000,dup64 0xffff0000aaaa0000,mk128 0xeeeeeeeeeeeeeeee 0xcccccccccccccccc,mk128 0xffffaaaaffffaaaa 0xffff0000ffff0000,dup64 0xeaeaeaeaeaeaeaea,dup64 0xfcf0fcf0fcf0fcf0]))))) (TN (TN (TN (TN (
  TL [dup64 0x2a2a2a2a2a2a2a2a,dup64 0xffffaa00ffffaa00,dup64 0x3f3f00003f3f0000,dup64 0xfcfc0000fcfc0000,dup64 0xfcfc0000fcfc,dup64 0xfff0ff00fff0ff00,dup64 0xf0f0f000f0f0f0,dup64 0xaaaaaa00aaaaaa00]) (
  TL [mk128 0xf8f8f8f8f8f8f8f8 0xf0f0f0f0f0f0f0f0,mk128 0x8888888888888888 0,dup64 0xaaaaaaaa88888888,dup64 0x8880888088808880,dup64 0xccc0ccc0ccc0ccc0,dup64 0x8888808088888080,dup64 0xccccc0c0ccccc0c0,dup64 0x8888880088888800])) (TN (
  TL [dup64 0xaaaaaaaa00000000,dup64 0xaaaaaaaa,dup64 0xffffffffff00ff00,dup64 0xff00ff00000000,dup64 0xaaaaaaaaaa00aa00,mk128 0xffffaaaaffffaa00 0,mk128 0xfff8fff8fff8fff8 0,dup64 0xff88ff00ff88ff00]) (
  TL [dup64 0xffc0c0c0ffc0c0c0,dup64 0xffa8ffa8ffa8ffa8,dup64 0xfffcff00fffcff00,mk128 0xfcfc0000fcfc0000 0,mk128 0xfffcfffcfffcfffc 0xff00ff00ff00ff00,mk128 0xff00ff00ff00ff00 0,mk128 0xfefefefefefefefe 0xaaaaaaaaaaaaaaaa,mk128 0xfc00fc00fc00fc00 0]))) (TN (TN (
  TL [dup64 0x5500550055005500,dup64 0xcc00cc00cc00cc00,dup64 0xff000000ff000000,dup64 0x88cc88cc88cc88cc,dup64 0x4444cccc4444cccc,dup64 0xffaaff00ffaaff00,dup64 0xcccc8888cccc8888,dup64 0xcccc4444cccc4444]) (
  TL [mk128 0xffaaffaa00000000 0,mk128 0xffffffffffaaffaa 0xffffffff00000000,dup64 0xffaaffaaffaa0000,dup64 0xe0e0c0c0e0e0c0c0,mk128 0xeeeecccceeeecccc 0,dup64 0xc8c8c0c0c8c8c0c0,dup64 0xfffafff0fffafff0,mk128 0xfafaf0f0fafaf0f0 0])) (TN (
  TL [dup64 0xffffaaaa00000000,mk128 0xffffaaaaffffaaaa 0,dup64 0xffffaaaac0c08080,dup64 0xffc0eac0ffc0eac0,dup64 0xffffeaeac0c0c0c0,mk128 0xffffeaeaffffeaea 0xc0c0c0c0c0c0c0c0,mk128 0xfcfca8a8fcfca8a8 0,mk128 0xfcfcf8f8fcfcf8f8 0]) (
  TL [mk128 0xccc0ccc0ccc0ccc0 0xc0c0c0c0c0c0c0c0,mk128 0xfff00000fff00000 0xf0f00000f0f00000,dup64 0xaaaaa0a0a0a0a0a0,dup64 0xaaaaaa00aa00aa00,dup64 0xcccccc00cc00cc00,dup64 0xffaaffaaffaaff00,mk128 0xff00aa00ff00aa00 0xaa00aa00aa00aa00,mk128 0xaaaaa0a0aaaaa0a0 0xa0a0a0a0a0a0a0a0])))) (TN (TN (TN (
  TL [dup64 0x6666666666666666,dup64 0x55aa55aa55aa55aa,dup64 0xffaa0000ffaa0000,dup64 0xff330000ff330000,dup64 0xfff0f0f0fff0f0f0,dup64 0xff000000ff00,dup64 0x5555aaaa5555aaaa,dup64 0xaaaaccccaaaacccc]) (
  TL [dup64 0xfffffffffaf0faf0,dup64 0xffff000000000000,dup64 0xffffffffffff0000,mk128 0xffffffff00000000 0,dup64 0xeeccaa00eeccaa00,mk128 0xeecceecceecceecc 0xaa00aa00aa00aa00,mk128 0xfff0fff0fff0fff0 0,dup64 0xfaf0aa00faf0aa00])) (TN (
  TL [dup64 0xffaac080ffaac080,dup64 0xffaaffaac080c080,dup64 0xffeac0c0ffeac0c0,dup64 0xffeaffeac0c0c0c0,mk128 0xffeaffeaffeaffea 0xc0c0c0c0c0c0c0c0,mk128 0xfca8fca8fca8fca8 0,mk128 0xfcf8fcf8fcf8fcf8 0,dup64 0xf0f0c0c0f0f0c0c0]) (
  TL [mk128 0xee00ee00ee00ee00 0xaa00aa00aa00aa00,mk128 0xeeee0000eeee0000 0xaaaa0000aaaa0000,mk128 0xa8a8a8a8a8a8a8a8 0xa0a0a0a0a0a0a0a0,mk128 0xfffcfffcfffcfffc 0xfff0fff0fff0fff0,mk128 0xfcfc0000fcfc0000 0xf0f00000f0f00000,mk128 0xaa88aa88aa88aa88 0xaa00aa00aa00aa00,mk128 0xffcc0000ffcc0000 0xff000000ff000000,mk128 0xffffccccffffcccc 0xffff0000ffff0000]))) (TN (TN (
  TL [dup64 0x8888aaaa8888aaaa,dup64 0xff33ff00ff33ff00,dup64 0xffaaaaaaffaaaaaa,dup64 0xaaaaaa00aaaaaa,dup64 0xcccccc00cccccc,dup64 0x5555550055555500,dup64 0xcccccc00cccccc00,dup64 0xaaaaffaaaaaaffaa]) (
  TL [dup64 0xfffafffafff0fff0,dup64 0xcc88cc88cc00cc00,dup64 0xeeeeeeeecccccccc,dup64 0xc8c8c8c8c0c0c0c0,dup64 0xffeeffeeffccffcc,dup64 0xf0a0f0a0f000f000,dup64 0xffaa0000ff000000,mk128 0xffaaffaaff00ff00 0])) (TN (
  TL [dup64 0xffea0000ffea0000,dup64 0xffeaffea00000000,mk128 0xffeaffeaffeaffea 0,dup64 0xffaaffaaff80ff80,mk128 0xffa8ffa8ffa8ffa8 0,mk128 0xfe00fe00fe00fe00 0xaa00aa00aa00aa00,mk128 0xfefe0000fefe0000 0xaaaa0000aaaa0000,mk128 0xfefefefe00000000 0xaaaaaaaa00000000]) (
  TL [dup64 0xffffffffff000000,dup64 0xfff0fff0f0f0f0f0,mk128 0xffffffffff00ff00 0xffffffff00000000,mk128 0xffffaaaaffffaaaa 0xaaaaaaaaaaaaaaaa,mk128 0xffffccccffffcccc 0xcccccccccccccccc,mk128 0xff000000ff000000 0,dup64 0xffffffffaaaaaaaa,dup64 0xf000f000f000f000])))))) (TN (TN (TN (TN (TN (
  TL [dup64 0xee00ee00ee00ee,dup64 0xeeee0000eeee0000,dup64 0xeeee0000eeee,dup64 0xff50ff50ff50ff50,dup64 0xaa22aa22aa22aa22,dup64 0xffff00ccffff00cc,dup64 0xafaf0000afaf0000,dup64 0xffc0ffc0ffc0ffc0]) (
  TL [dup64 0xff880000ff880000,mk128 0xff88ff88ff88ff88 0,dup64 0xf8f8f0f0f8f8f0f0,mk128 0x8888000088880000 0,mk128 0xffffffffffffffff 0x8888000088880000,dup64 0xffff888800000000,mk128 0xffff8888ffff8888 0,mk128 0xffff8888ffff8888 0xffff0000ffff0000])) (TN (
  TL [dup64 0xf0f00000f0f0000,dup64 0xcc000000cc0000,dup64 0xfff00000fff00000,dup64 0xf0000000f0000,dup64 0xa0a0aaaaa0a0aaaa,dup64 0xff0fff00ff0fff00,dup64 0xcc00cccccc00cccc,dup64 0xf0fff0f0f0fff0f0]) (
  TL [mk128 0xaaaaa0a0aaaaa0a0 0,mk128 0xaaaaaa00aaaaaa00 0,mk128 0xffffff00ffffff00 0,dup64 0xaa80aa80aa80aa80,dup64 0xffc00000ffc00000,dup64 0xffeaffeaffeaffea,dup64 0xffffffc0ffffffc0,dup64 0xaaaaaaaa80808080]))) (TN (TN (
  TL [dup64 0xffffccccffffcccc,dup64 0xeecceecceecceecc,dup64 0xfaf0faf0faf0faf0,dup64 0x55ff000055ff0000,dup64 0xffaaffaaffaaffaa,dup64 0xcc88cc88cc88cc88,dup64 0xffaa0000ffaa,dup64 0xcc44cc44cc44cc44]) (
  TL [dup64 0xffeeccccffeecccc,dup64 0xf0a00000f0a00000,dup64 0xffaa000000000000,dup64 0xffffffffffaa0000,mk128 0xfffafffafffafffa 0xf0f0f0f0f0f0f0f0,mk128 0xffeeffeeffeeffee 0xcccccccccccccccc,mk128 0xf0a0f0a0f0a0f0a0 0,mk128 0xffffffaaffffffaa 0xffff0000ffff0000])) (TN (
  TL [dup64 0xffff0000ff000000,mk128 0xffff0000ffff0000 0,mk128 0xffaaff00ffaaff00 0xff00ff00ff00ff00,mk128 0xaaaa0000aaaa0000 0,mk128 0xeeeecccceeeecccc 0xaaaa0000aaaa0000,dup64 0xfafaf0f0faf0f0f0,dup64 0xffffaaaaffffaa00,dup64 0xffc0aa80ffc0aa80]) (
  TL [mk128 0xfff0f0f0fff0f0f0 0xff000000ff000000,dup64 0xccc0c0c0ccc0c0c0,dup64 0xfafafaf0fafafaf0,dup64 0xfcfcfcf0fcfcfcf0,mk128 0xfffffff0fffffff0 0xf0f0f0f0f0f0f0f0,dup64 0x8888888888008800,dup64 0xfafafafafaf0faf0,mk128 0xaaaaaaaaaa00aa00 0])))) (TN (TN (TN (
  TL [dup64 0x44cc44cc44cc44cc,dup64 0xc8c8c8c8c8c8c8c8,dup64 0xc0c0c0c0c0c0c0c0,dup64 0xff0cff0cff0cff0c,dup64 0xc0ccc0ccc0ccc0cc,dup64 0x4444444444444444,dup64 0xeeeecccceeeecccc,dup64 0xff00aa00ff00aa00]) (
  TL [mk128 0xf0f0f0f0f0f0f0f0 0,dup64 0xfaf00000faf00000,mk128 0xfaf0faf0faf0faf0 0,dup64 0xfefcfefcfefcfefc,dup64 0xcccccccc00000000,dup64 0xffffffffcccccccc,dup64 0xfffffaf0fffffaf0,dup64 0xfaf0faf000000000])) (TN (
  TL [mk128 0xfff0fff0fff0fff0 0xff00ff00ff00ff00,dup64 0xeac0eac0eac0eac0,mk128 0xfefcfefcfefcfefc 0xaa00aa00aa00aa00,dup64 0xfaf0eac0faf0eac0,mk128 0xffffeeccffffeecc 0xaa00aa00aa00aa00,mk128 0xaaaaaaaaa0a0a0a0 0xaaaaaaaa00000000,dup64 0xffaaffaa00000000,mk128 0xffaaffaaffaaffaa 0]) (
  TL [dup64 0xccc00000ccc00000,mk128 0xffccff00ffccff00 0xcccc0000cccc0000,dup64 0xffaaff88ffaaff88,mk128 0xffffffccffffffcc 0xff00ff00ff00ff00,mk128 0xffffeeeeffffeeee 0xaaaaaaaaaaaaaaaa,mk128 0xff00cc00ff00cc00 0,dup64 0xffaaffaaff88ff88,dup64 0xffffff00ffccff00]))) (TN (TN (
  TL [dup64 0x2222aaaa2222aaaa,dup64 0xffccff00ffccff00,dup64 0xaaaa8888aaaa8888,dup64 0x5555444455554444,dup64 0xf0f0c0c0f0f0c0c,dup64 0xaaaaeeeeaaaaeeee,dup64 0xaaaa2222aaaa2222,dup64 0xbbbbaaaabbbbaaaa]) (
  TL [dup64 0xaaaa0000aa000000,mk128 0xfffff0f0fffff0f0 0xf0f0f0f0f0f0f0f0,dup64 0xfcfca8a8fcfca8a8,dup64 0xfcfcf8f8fcfcf8f8,mk128 0xcccc8888cccc8888 0,mk128 0xfffffafafffffafa 0xf0f0f0f0f0f0f0f0,mk128 0xffffeeeeffffeeee 0xcccccccccccccccc,mk128 0xf0f0a0a0f0f0a0a0 0])) (TN (
  TL [dup64 0xaaa0aa00aaa0aa00,mk128 0xaaa0aaa0aaa0aaa0 0xaa00aa00aa00aa00,mk128 0xaaaaaa00aaaaaa00 0xaa00aa00aa00aa00,mk128 0xccc8ccc8ccc8ccc8 0xccc0ccc0ccc0ccc0,mk128 0xaaaaaaaaaaaaaaaa 0,mk128 0xcccccccccccccccc 0,dup64 0xffffaa80ffffaa80,dup64 0xccc8ccc8ccc8ccc8]) (
  TL [dup64 0xffffffffcc00cc00,dup64 0xcc000000cc000000,mk128 0xeeeeeeeeeeeeeeee 0xaaaaaaaaaaaaaaaa,mk128 0xcc00cc00cc00cc00 0,dup64 0xfffff000fffff000,dup64 0xfffffffff000f000,dup64 0xfffffff0fffffff0,dup64 0xfff0fff000000000]))))) (TN (TN (TN (TN (
  TL [dup64 0xff00aa00ff00aa,dup64 0x8888888888888888,dup64 0xeeeeeeeeeeeeeeee,dup64 0xf000f000f000f0,dup64 0xa0a0a0a0a0a0a0a0,dup64 0xfafafafafafafafa,dup64 0xcc00cc00cc00cc,dup64 0xaa00aa00aa00aa00]) (
  TL [dup64 0xffff888888888888,mk128 0xffff8888ffff8888 0x8888888888888888,mk128 0xeeee0000eeee0000 0,mk128 0xffffeeeeffffeeee 0xffff0000ffff0000,dup64 0xffa00000ffa00000,dup64 0xaaaaaaaaa0a0a0a0,dup64 0xc8c80000c8c80000,mk128 0xc8c8c8c8c8c8c8c8 0])) (TN (
  TL [mk128 0xff88ff88ff88ff88 0xff00ff00ff00ff00,mk128 0xeeeeeeeeeeeeeeee 0,mk128 0xffffeeee00000000 0xffff000000000000,dup64 0xffffc0c0ffffc0c0,dup64 0xffffffffc0c0c0c0,mk128 0xfcfcfcfcfcfcfcfc 0,mk128 0xfffffffff0f0f0f0 0xffffffff00000000,dup64 0xffffc8c0ffffc8c0]) (
  TL [mk128 0xfffffcfcfffffcfc 0xffff0000ffff0000,dup64 0xfcfcfc00fcfcfc00,dup64 0xfcf00000fcf00000,mk128 0xfcf0fcf0fcf0fcf0 0,dup64 0xffffcc00cc00cc00,mk128 0xffffcc00ffffcc00 0xcc00cc00cc00cc00,mk128 0xffcc0000ffcc0000 0,dup64 0xee00aa00ee00aa00]))) (TN (TN (
  TL [dup64 0x5555000055550000,dup64 0xcccc0000cccc0000,dup64 0x8888cccc8888cccc,dup64 0xff55ff00ff55ff00,dup64 0xffffff00ffffff00,dup64 0xeeaaeeaaeeaaeeaa,dup64 0x22aa22aa22aa22aa,dup64 0xaa88aa88aa88aa88]) (
  TL [dup64 0xcc88cc00cc88cc00,mk128 0xffaaff00ffaaff00 0,mk128 0xeeeecccceeeecccc 0xcccccccccccccccc,mk128 0xfafaf0f0fafaf0f0 0xf0f0f0f0f0f0f0f0,dup64 0xeaeac0c0eaeac0c0,dup64 0xa8a80000a8a80000,dup64 0xaa880000aa880000,dup64 0xffcc0000ffcc0000])) (TN (
  TL [mk128 0xffffaaaaf0f0a0a0 0xffffaaaa00000000,mk128 0xccccc8c8ccccc8c8 0xc0c0c0c0c0c0c0c0,mk128 0xf0f0e0e0f0f0e0e0 0xc0c0c0c0c0c0c0c0,mk128 0xfffffffff0f0a0a0 0xffffffff00000000,dup64 0xccc8ccc8ccc0ccc0,dup64 0xfffa0000fff00000,mk128 0xfffafffafff0fff0 0,dup64 0xfafafafaf0f0f0f0]) (
  TL [mk128 0xccccc0c0ccccc0c0 0xc0c0c0c0c0c0c0c0,mk128 0xfff0f0f0fff0f0f0 0xf0f0f0f0f0f0f0f0,mk128 0xcccccc00cccccc00 0xcc00cc00cc00cc00,dup64 0x8888888800000000,dup64 0xe0e0e0e0e0e0e0e0,dup64 0xeeeeeeee00000000,dup64 0xffa0ffa0ffa0ffa0,dup64 0xfafafafa00000000])))) (TN (TN (TN (
  TL [dup64 0xaaaaff00aaaaff00,dup64 0xccccaaaaccccaaaa,dup64 0x3333000033330000,dup64 0xee00aa00ee00aa,dup64 0x3333ff003333ff00,dup64 0x444444cc444444cc,dup64 0x88008800880088,dup64 0x7777000077770000]) (
  TL [dup64 0xfaf0faf0aa00aa00,dup64 0xfff0fff0ff00ff00,mk128 0xfaf0faf0faf0faf0 0xaa00aa00aa00aa00,dup64 0xffffaa00aa00aa00,dup64 0xaaaaaaaaaaaa0000,mk128 0xffffaa00ffffaa00 0xaa00aa00aa00aa00,dup64 0xfca8fca8fca8fca8,dup64 0xfcf8fcf8fcf8fcf8])) (TN (
  TL [mk128 0xffaacc88ffaacc88 0,mk128 0xfffafffaffaaffaa 0xf0f0f0f000000000,mk128 0xffaaffaaf0a0f0a0 0xffaaffaa00000000,dup64 0xffffff00ff00ff00,dup64 0xf0e0c0c0f0e0c0c0,dup64 0xffeecccc00000000,mk128 0xffeeccccffeecccc 0,dup64 0xffaaff00ff00ff00]) (
  TL [mk128 0xaaaa8888aaaa8888 0xaaaa0000aaaa0000,mk128 0xccc0ccc0ccc0ccc0 0,mk128 0xccccc0c0ccccc0c0 0,mk128 0xffccccccffcccccc 0xff000000ff000000,mk128 0xcccccc00cccccc00 0,dup64 0xfffffff0fff0fff0,mk128 0xfffffff0fffffff0 0xfff0fff0fff0fff0,dup64 0xffaaffa0ffaaffa0]))) (TN (TN (
  TL [dup64 0xaaaa00aaaaaa00aa,dup64 0xcccc00cccccc00cc,dup64 0x3300330033003300,mk128 0x7777ffff7777ffff 0,dup64 0xa0a0a0a0a0a0a0a,dup64 0xc4c4ccccc4c4cccc,mk128 0xffffffffffffffff 0,mk128 0xf5f5fffff5f5ffff 0]) (
  TL [mk128 0xfafafafafafafafa 0xf0f0f0f0f0f0f0f0,dup64 0xa8a8a8a8a8a8a8a8,mk128 0xffccffccffccffcc 0,mk128 0xfcfcfcfcfcfcfcfc 0xf0f0f0f0f0f0f0f0,mk128 0xfafafafaf0f0f0f0 0xaaaaaaaa00000000,mk128 0xc8c8c8c8c8c8c8c8 0xc0c0c0c0c0c0c0c0,mk128 0xfffafffafffafffa 0xfff0fff0fff0fff0,mk128 0xfafa0000fafa0000 0xf0f00000f0f00000])) (TN (
  TL [mk128 0xfffffcfc00000000 0xffff000000000000,mk128 0xffaaff88ffaaff88 0,mk128 0xff00ee00ff00ee00 0xaa00aa00aa00aa00,mk128 0xfff00000fff00000 0,mk128 0xfff0f0f0fff0f0f0 0,dup64 0xaaaaa0a0aaaaa0a0,dup64 0xffaa0000ffa00000,mk128 0xffaaffaaffa0ffa0 0]) (
  TL [dup64 0xff00ff0000000000]))))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s2_T : Nat := dup64 0xeee0eac0eee0eac0
def s2_R : List Nat := [0, 1, 2, 3, 4]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 0, SliceN true s2_R s2_T (s2_zAt i) := by omega
noncomputable def s2_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
noncomputable def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s2_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | 2 => [1,2,0,1]
  | 3 => [0,1,2,0,1,0]
  | _ => []
noncomputable def s2_t : FTabs := ⟨0, s2_cutAt, [(6,64),(9,512),(21,2097152),(7,128),(26,67108864),(14,16384),(11,2048),(13,8192),(25,33554432),(22,4194304)], 0, s2_kwAt, 4, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s2_st3 (_ : Nat) : List Nat := []
theorem s2_I3 : LevelNF true s2_T 3 0 s2_st3 := by intro j hj; omega
noncomputable def s2_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0x5004003002001,0),(0x4003002001006,0),(0x8004003002007,0),(0x8003002001009,0),(0x400300a002001,0),(0x400300200100b,0),(0x800c003002001,0),(0x800400300200d,0)]) (
  TL [(0x8016003002001,0),(0x8004002001017,0),(0x8004003002018,0),(0x8003002001019,0)])) (
  TL [(0xe004003002001,0),(0x400300200f001,0),(0x8010003002001,0),(0x8004003002011,0),(0x12004003002001,0),(0x4003002001013,0),(0x4014003002001,0),(0x4003002001015,0)])
noncomputable def s2_st4 (i : Nat) : List Nat := getW swAt (s2_stT4.get (0,0) i)
noncomputable def s2_hT4 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[]])) (
  TL [[],[],[],[],[],[],[],[]])
noncomputable def s2_h4 (i : Nat) : List Nat := s2_hT4.get [] i
noncomputable def s2_chk4 (j : Nat) : Bool := stOKF true s2_T s2_t 3 0 s2_st3 (s2_st4 j) (s2_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s2_C4 : sp s2_chk4 20 0 := span_ok (by decide +kernel)
theorem s2_I4 : LevelNF true s2_T 4 20 s2_st4 := levelStepF s2_B s2_W s2_I3 s2_C4
noncomputable def s2_stT5 : BTree (Nat × Nat) := TN (
  TL [(0x400300200101a,8),(0x400301b002001,8),(0x400300200101c,8),(0x400300200101d,8),(0x401e003002001,8),(0x400300200101f,8),(0x4003002001020,8),(0x4021003002001,8)]) (
  TL [(0x4003002001022,8),(0x4003002001023,8),(0x8004003002001,36),(0x4003002001025,8),(0x4003002001026,8)])
noncomputable def s2_st5 (i : Nat) : List Nat := getW swAt (s2_stT5.get (0,0) i)
noncomputable def s2_hT5 : BTree (List Nat) := TN (
  TL [[0,0x271f01009c4a04],[0,0x272cc2409c9909,0x272ac2809ca10a,0x273ac2c09cc90b],[],[],[],[0,0x274b00009d2200,0x276101009d4a04],[0,0x276d00409d9a01,0x276f00809d9202,0x277d01009dca04],[0,0x278ac3409e090d]]) (
  TL [[],[0,0x27a100409e5a01],[0,0x27ab03409ea10d],[],[]])
noncomputable def s2_h5 (i : Nat) : List Nat := s2_hT5.get [] i
noncomputable def s2_chk5 (j : Nat) : Bool := stOKF true s2_T s2_t 4 20 s2_st4 (s2_st5 j) (s2_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s2_C5 : sp s2_chk5 13 0 := span_ok (by decide +kernel)
theorem s2_I5 : LevelNF true s2_T 5 13 s2_st5 := levelStepF s2_B s2_W s2_I4 s2_C5
noncomputable def s2_stT6 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s2_st6 (i : Nat) : List Nat := getW swAt (s2_stT6.get (0,0) i)
noncomputable def s2_hT6 : BTree (List Nat) := 
  TL [[0,0x271a50009c4840,0x2728d0009c9a40,0x273250409ca841,0x2740d0409cf241,0x274c50809d0842,0x2758d0809d4a42,0x276250c09d6843,0x2778d0c09daa43,0x274a51009d1044,0x2756d1009d5244,0x273451409cb045,0x273ed1409cea45,0x276451809d7046,0x2776d1809db246,0x271e51c09c5847,0x2724d1c09c8a47,0x276652009d7848,0x2774d2009dba48,0x276852409d8049,0x2772d2409dc249]]
noncomputable def s2_h6 (i : Nat) : List Nat := s2_hT6.get [] i
noncomputable def s2_chk6 (j : Nat) : Bool := stOKF true s2_T s2_t 5 13 s2_st5 (s2_st6 j) (s2_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s2_C6 : sp s2_chk6 1 0 := span_ok (by decide +kernel)
theorem s2_I6 : LevelNF true s2_T 6 1 s2_st6 := levelStepF s2_B s2_W s2_I5 s2_C6
theorem s2_L : LowN true s2_R s2_T 7 := lowSearchF s2_B s2_I6 (by omega) (by decide +kernel)

def s1_T : Nat := dup64 0xfefefeaafeeefaaa
def s1_R : List Nat := [0, 1, 2, 3, 4, 5]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,10,42)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (dup64 0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s1_B s2_B s2_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,7,[1,2,3,4,5])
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
noncomputable def s1_t : FTabs := ⟨1, s1_cutAt, [(12,4096),(18,262144),(1,2),(42,0x40000000000),(52,0x10000000000000),(14,16384),(22,4194304),(26,67108864),(28,0x10000000),(3,8),(5,32),(9,512),(17,131072),(33,0x200000000),(44,0x100000000000),(50,0x4000000000000)], 0, s1_kwAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st6 (_ : Nat) : List Nat := []
theorem s1_I6 : LevelNF true s1_T 6 0 s1_st6 := by intro j hj; omega
noncomputable def s1_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,39)]
noncomputable def s1_st7 (i : Nat) : List Nat := getW swAt (s1_stT7.get (0,0) i)
noncomputable def s1_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s1_h7 (i : Nat) : List Nat := s1_hT7.get [] i
noncomputable def s1_chk7 (j : Nat) : Bool := stOKF true s1_T s1_t 6 0 s1_st6 (s1_st7 j) (s1_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C7 : sp s1_chk7 1 0 := span_ok (by decide +kernel)
theorem s1_I7 : LevelNF true s1_T 7 1 s1_st7 := levelStepF s1_B s1_W s1_I6 s1_C7
theorem s1_L : LowN true s1_R s1_T 8 := lowSearchF s1_B s1_I7 (by omega) (by decide +kernel)

def s31_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s31_R : List Nat := [0, 1, 2, 3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 0, SliceN true s31_R s31_T (s31_zAt i) := by omega
noncomputable def s31_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
noncomputable def s31_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s31_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
noncomputable def s31_t : FTabs := ⟨0, s31_cutAt, [(3,8),(5,32),(14,16384),(9,512),(7,128),(11,2048),(13,8192)], 0, s31_kwAt, 6, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s31_st2 (_ : Nat) : List Nat := []
theorem s31_I2 : LevelNF true s31_T 2 0 s31_st2 := by intro j hj; omega
noncomputable def s31_stT3 : BTree (Nat × Nat) := 
  TL [(0x28003002001,0),(0x4003001029,0),(0x400302a001,0),(0x3002001009,0),(0x402102b001,0),(0x2c003002001,0),(0x400302d001,0)]
noncomputable def s31_st3 (i : Nat) : List Nat := getW swAt (s31_stT3.get (0,0) i)
noncomputable def s31_hT3 : BTree (List Nat) := 
  TL [[],[],[],[],[],[],[]]
noncomputable def s31_h3 (i : Nat) : List Nat := s31_hT3.get [] i
noncomputable def s31_chk3 (j : Nat) : Bool := stOKF true s31_T s31_t 2 0 s31_st2 (s31_st3 j) (s31_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s31_C3 : sp s31_chk3 7 0 := span_ok (by decide +kernel)
theorem s31_I3 : LevelNF true s31_T 3 7 s31_st3 := levelStepF s31_B s31_W s31_I2 s31_C3
noncomputable def s31_stT4 : BTree (Nat × Nat) := 
  TL [(0x400300200101a,0),(0x400301b002001,0),(0x4003002001022,0),(0x400300200102e,0),(0x400300202b001,0),(0x4021003002001,0),(0x400300200101f,0)]
noncomputable def s31_st4 (i : Nat) : List Nat := getW swAt (s31_stT4.get (0,0) i)
noncomputable def s31_hT4 : BTree (List Nat) := 
  TL [[0,0x272700809c5202,0x272900c09c4a03],[0,0x2738c1c09cb907,0x2736c2009cc108],[],[],[0,10291719],[0,10291460],[0,0x276300809d4202]]
noncomputable def s31_h4 (i : Nat) : List Nat := s31_hT4.get [] i
noncomputable def s31_chk4 (j : Nat) : Bool := stOKF true s31_T s31_t 3 7 s31_st3 (s31_st4 j) (s31_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s31_C4 : sp s31_chk4 7 0 := span_ok (by decide +kernel)
theorem s31_I4 : LevelNF true s31_T 4 7 s31_st4 := levelStepF s31_B s31_W s31_I3 s31_C4
noncomputable def s31_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s31_st5 (i : Nat) : List Nat := getW swAt (s31_stT5.get (0,0) i)
noncomputable def s31_hT5 : BTree (List Nat) := 
  TL [[0,0x271e50009c4840,0x2736d0009cca40,0x272250409c5841,0x273ad0409cb241,0x272450809c6042,0x273cd0809caa42,0x274e50c09d0843,0x2762d0c09d7243,0x275051009d1044,0x2764d1009d6a44,0x275651409d2845,0x2760d1409d7a45]]
noncomputable def s31_h5 (i : Nat) : List Nat := s31_hT5.get [] i
noncomputable def s31_chk5 (j : Nat) : Bool := stOKF true s31_T s31_t 4 7 s31_st4 (s31_st5 j) (s31_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s31_C5 : sp s31_chk5 1 0 := span_ok (by decide +kernel)
theorem s31_I5 : LevelNF true s31_T 5 1 s31_st5 := levelStepF s31_B s31_W s31_I4 s31_C5
theorem s31_L : LowN true s31_R s31_T 6 := lowSearchF s31_B s31_I5 (by omega) (by decide +kernel)

def s29_T : Nat := dup64 0xeaa8c888eaa8c888
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN true s29_R s29_T (dup64 0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s29_B s31_B s31_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 1, SliceN true s29_R s29_T (s29_zAt i) := by
  intro i hi; interval_cases i
  · exact s29_S0
noncomputable def s29_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s29_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s29_cT.get (0,[]) i
noncomputable def s29_cutAt (i : Nat) : CutV := mkCutF true s29_zAt (s29_cAt i)
noncomputable def s29_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s29_permAt (_ : Nat) : List Nat := []
noncomputable def s29_t : FTabs := ⟨1, s29_cutAt, [(3,8),(14,16384),(21,2097152),(25,33554432),(7,128),(11,2048),(19,524288)], 0, s29_kwAt, 0, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s29_st5 (_ : Nat) : List Nat := []
theorem s29_I5 : LevelNF true s29_T 5 0 s29_st5 := by intro j hj; omega
noncomputable def s29_stT6 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s29_st6 (i : Nat) : List Nat := getW swAt (s29_stT6.get (0,0) i)
noncomputable def s29_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s29_h6 (i : Nat) : List Nat := s29_hT6.get [] i
noncomputable def s29_chk6 (j : Nat) : Bool := stOKF true s29_T s29_t 5 0 s29_st5 (s29_st6 j) (s29_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C6 : sp s29_chk6 1 0 := span_ok (by decide +kernel)
theorem s29_I6 : LevelNF true s29_T 6 1 s29_st6 := levelStepF s29_B s29_W s29_I5 s29_C6
theorem s29_L : LowN true s29_R s29_T 7 := lowSearchF s29_B s29_I6 (by omega) (by decide +kernel)

def s28_T : Nat := dup64 0xfeeeeeeafaeaeaea
def s28_R : List Nat := [0, 1, 2, 3, 4, 5]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,20,28),(4,12,28),(5,10,42)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (dup64 0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s28_B s29_B s29_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,7,[1,2,3,4,5])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 1, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
noncomputable def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
noncomputable def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s28_permAt (_ : Nat) : List Nat := []
noncomputable def s28_t : FTabs := ⟨1, s28_cutAt, [(6,64),(28,0x10000000),(1,2),(42,0x40000000000),(50,0x4000000000000),(14,16384),(22,4194304),(38,0x4000000000),(3,8),(5,32),(9,512),(17,131072),(33,0x200000000)], 0, s28_kwAt, 0, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s28_st6 (_ : Nat) : List Nat := []
theorem s28_I6 : LevelNF true s28_T 6 0 s28_st6 := by intro j hj; omega
noncomputable def s28_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,39)]
noncomputable def s28_st7 (i : Nat) : List Nat := getW swAt (s28_stT7.get (0,0) i)
noncomputable def s28_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s28_h7 (i : Nat) : List Nat := s28_hT7.get [] i
noncomputable def s28_chk7 (j : Nat) : Bool := stOKF true s28_T s28_t 6 0 s28_st6 (s28_st7 j) (s28_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7 : sp s28_chk7 1 0 := span_ok (by decide +kernel)
theorem s28_I7 : LevelNF true s28_T 7 1 s28_st7 := levelStepF s28_B s28_W s28_I6 s28_C7
theorem s28_L : LowN true s28_R s28_T 8 := lowSearchF s28_B s28_I7 (by omega) (by decide +kernel)

def s45_T : Nat := dup64 0xeeeaeaeaeee0eac0
def s45_R : List Nat := [0, 1, 2, 3, 4, 5]
def s45_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,1,33)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_S0 : SliceN true s45_R s45_T (dup64 0xffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s45_B s2_B s2_L (by decide +kernel)
def s45_zAt : Nat → SliceD
  | 0 => (dup64 0xffffffff,7,[0,1,2,3,4])
  | _ => (0,0,[])
theorem s45_Y : ∀ i < 1, SliceN true s45_R s45_T (s45_zAt i) := by
  intro i hi; interval_cases i
  · exact s45_S0
noncomputable def s45_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s45_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s45_cT.get (0,[]) i
noncomputable def s45_cutAt (i : Nat) : CutV := mkCutF true s45_zAt (s45_cAt i)
noncomputable def s45_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s45_permAt (_ : Nat) : List Nat := []
noncomputable def s45_t : FTabs := ⟨1, s45_cutAt, [(6,64),(9,512),(21,2097152),(33,0x200000000),(26,67108864),(7,128),(11,2048),(13,8192),(14,16384),(38,0x4000000000),(58,0x400000000000000),(22,4194304),(25,33554432),(35,0x800000000),(37,0x2000000000),(49,0x2000000000000)], 0, s45_kwAt, 0, s45_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s45_W : FTabsP true s45_R s45_T s45_t :=
  ⟨cutsGoodF s45_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s45_T (s45_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s45_T (s45_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s45_st6 (_ : Nat) : List Nat := []
theorem s45_I6 : LevelNF true s45_T 6 0 s45_st6 := by intro j hj; omega
noncomputable def s45_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,39)]
noncomputable def s45_st7 (i : Nat) : List Nat := getW swAt (s45_stT7.get (0,0) i)
noncomputable def s45_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s45_h7 (i : Nat) : List Nat := s45_hT7.get [] i
noncomputable def s45_chk7 (j : Nat) : Bool := stOKF true s45_T s45_t 6 0 s45_st6 (s45_st7 j) (s45_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s45_C7 : sp s45_chk7 1 0 := span_ok (by decide +kernel)
theorem s45_I7 : LevelNF true s45_T 7 1 s45_st7 := levelStepF s45_B s45_W s45_I6 s45_C7
theorem s45_L : LowN true s45_R s45_T 8 := lowSearchF s45_B s45_I7 (by omega) (by decide +kernel)

def s33_T : Nat := dup64 0xfeeefaeafeeefaea
def s33_R : List Nat := [0, 1, 2, 3, 4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 0, SliceN true s33_R s33_T (s33_zAt i) := by omega
noncomputable def s33_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s33_permAt (_ : Nat) : List Nat := []
noncomputable def s33_t : FTabs := ⟨0, s33_cutAt, [(6,64),(1,2),(12,4096),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s33_kwAt, 0, s33_permAt⟩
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
  TL [(0x8004003002001,0)]
noncomputable def s33_st4 (i : Nat) : List Nat := getW swAt (s33_stT4.get (0,0) i)
noncomputable def s33_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s33_h4 (i : Nat) : List Nat := s33_hT4.get [] i
noncomputable def s33_chk4 (j : Nat) : Bool := stOKF true s33_T s33_t 3 0 s33_st3 (s33_st4 j) (s33_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s33_C4 : sp s33_chk4 1 0 := span_ok (by decide +kernel)
theorem s33_I4 : LevelNF true s33_T 4 1 s33_st4 := levelStepF s33_B s33_W s33_I3 s33_C4
theorem s33_L : LowN true s33_R s33_T 5 := lowSearchF s33_B s33_I4 (by omega) (by decide +kernel)

def s43_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s43_R : List Nat := [0, 1, 2, 3, 4]
def s43_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
def s43_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s43_Y : ∀ i < 0, SliceN true s43_R s43_T (s43_zAt i) := by omega
noncomputable def s43_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s43_cutAt (i : Nat) : CutV := mkCutF true s43_zAt (s43_cAt i)
noncomputable def s43_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s43_permAt (_ : Nat) : List Nat := []
noncomputable def s43_t : FTabs := ⟨0, s43_cutAt, [(6,64),(13,8192),(19,524288),(7,128)], 0, s43_kwAt, 0, s43_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s43_W : FTabsP true s43_R s43_T s43_t :=
  ⟨cutsGoodF s43_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s43_T (s43_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s43_T (s43_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s43_st3 (_ : Nat) : List Nat := []
theorem s43_I3 : LevelNF true s43_T 3 0 s43_st3 := by intro j hj; omega
noncomputable def s43_stT4 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s43_st4 (i : Nat) : List Nat := getW swAt (s43_stT4.get (0,0) i)
noncomputable def s43_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s43_h4 (i : Nat) : List Nat := s43_hT4.get [] i
noncomputable def s43_chk4 (j : Nat) : Bool := stOKF true s43_T s43_t 3 0 s43_st3 (s43_st4 j) (s43_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s43_C4 : sp s43_chk4 1 0 := span_ok (by decide +kernel)
theorem s43_I4 : LevelNF true s43_T 4 1 s43_st4 := levelStepF s43_B s43_W s43_I3 s43_C4
theorem s43_L : LowN true s43_R s43_T 5 := lowSearchF s43_B s43_I4 (by omega) (by decide +kernel)

def s50_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s50_R : List Nat := [0, 1, 2, 3, 4]
def s50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_S0 : SliceN true s50_R s50_T (dup64 0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s50_B s31_B s31_L (by decide +kernel)
def s50_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | _ => (0,0,[])
theorem s50_Y : ∀ i < 1, SliceN true s50_R s50_T (s50_zAt i) := by
  intro i hi; interval_cases i
  · exact s50_S0
noncomputable def s50_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s50_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s50_cT.get (0,[]) i
noncomputable def s50_cutAt (i : Nat) : CutV := mkCutF true s50_zAt (s50_cAt i)
noncomputable def s50_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s50_permAt (_ : Nat) : List Nat := []
noncomputable def s50_t : FTabs := ⟨1, s50_cutAt, [(3,8),(6,64),(9,512),(17,131072),(26,67108864),(13,8192),(14,16384),(22,4194304),(21,2097152)], 0, s50_kwAt, 0, s50_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s50_W : FTabsP true s50_R s50_T s50_t :=
  ⟨cutsGoodF s50_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s50_T (s50_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s50_T (s50_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s50_st5 (_ : Nat) : List Nat := []
theorem s50_I5 : LevelNF true s50_T 5 0 s50_st5 := by intro j hj; omega
noncomputable def s50_stT6 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s50_st6 (i : Nat) : List Nat := getW swAt (s50_stT6.get (0,0) i)
noncomputable def s50_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s50_h6 (i : Nat) : List Nat := s50_hT6.get [] i
noncomputable def s50_chk6 (j : Nat) : Bool := stOKF true s50_T s50_t 5 0 s50_st5 (s50_st6 j) (s50_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s50_C6 : sp s50_chk6 1 0 := span_ok (by decide +kernel)
theorem s50_I6 : LevelNF true s50_T 6 1 s50_st6 := levelStepF s50_B s50_W s50_I5 s50_C6
theorem s50_L : LowN true s50_R s50_T 7 := lowSearchF s50_B s50_I6 (by omega) (by decide +kernel)

def s30_T : Nat := dup64 0xeac8eac8eac8eac8
def s30_R : List Nat := [0, 1, 2, 3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 0, SliceN true s30_R s30_T (s30_zAt i) := by omega
noncomputable def s30_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s30_permAt (_ : Nat) : List Nat := []
noncomputable def s30_t : FTabs := ⟨0, s30_cutAt, [(3,8),(6,64),(9,512)], 0, s30_kwAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st2 (_ : Nat) : List Nat := []
theorem s30_I2 : LevelNF true s30_T 2 0 s30_st2 := by intro j hj; omega
noncomputable def s30_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s30_st3 (i : Nat) : List Nat := getW swAt (s30_stT3.get (0,0) i)
noncomputable def s30_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s30_h3 (i : Nat) : List Nat := s30_hT3.get [] i
noncomputable def s30_chk3 (j : Nat) : Bool := stOKF true s30_T s30_t 2 0 s30_st2 (s30_st3 j) (s30_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C3 : sp s30_chk3 1 0 := span_ok (by decide +kernel)
theorem s30_I3 : LevelNF true s30_T 3 1 s30_st3 := levelStepF s30_B s30_W s30_I2 s30_C3
theorem s30_L : LowN true s30_R s30_T 4 := lowSearchF s30_B s30_I3 (by omega) (by decide +kernel)

def s47_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s47_R : List Nat := [0, 1, 2, 3, 4]
def s47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_S0 : SliceN true s47_R s47_T (dup64 0xf0f0f0f0f0f0f0f,4,[0, 3, 1, 4]) := mkSlice (w:=0) s47_B s30_B s30_L (by decide +kernel)
def s47_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,4,[0,3,1,4])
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
noncomputable def s47_t : FTabs := ⟨1, s47_cutAt, [(5,32),(6,64),(9,512),(17,131072),(10,1024)], 0, s47_kwAt, 0, s47_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s47_W : FTabsP true s47_R s47_T s47_t :=
  ⟨cutsGoodF s47_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s47_T (s47_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s47_T (s47_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s47_st3 (_ : Nat) : List Nat := []
theorem s47_I3 : LevelNF true s47_T 3 0 s47_st3 := by intro j hj; omega
noncomputable def s47_stT4 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s47_st4 (i : Nat) : List Nat := getW swAt (s47_stT4.get (0,0) i)
noncomputable def s47_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s47_h4 (i : Nat) : List Nat := s47_hT4.get [] i
noncomputable def s47_chk4 (j : Nat) : Bool := stOKF true s47_T s47_t 3 0 s47_st3 (s47_st4 j) (s47_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s47_C4 : sp s47_chk4 1 0 := span_ok (by decide +kernel)
theorem s47_I4 : LevelNF true s47_T 4 1 s47_st4 := levelStepF s47_B s47_W s47_I3 s47_C4
theorem s47_L : LowN true s47_R s47_T 5 := lowSearchF s47_B s47_I4 (by omega) (by decide +kernel)

def s41_T : Nat := dup64 0xeac8eac0eac8eac0
def s41_R : List Nat := [0, 1, 2, 3, 4]
def s41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
def s41_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s41_Y : ∀ i < 0, SliceN true s41_R s41_T (s41_zAt i) := by omega
noncomputable def s41_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s41_cutAt (i : Nat) : CutV := mkCutF true s41_zAt (s41_cAt i)
noncomputable def s41_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s41_permAt (_ : Nat) : List Nat := []
noncomputable def s41_t : FTabs := ⟨0, s41_cutAt, [(6,64),(9,512),(19,524288),(7,128)], 0, s41_kwAt, 0, s41_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s41_W : FTabsP true s41_R s41_T s41_t :=
  ⟨cutsGoodF s41_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s41_T (s41_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s41_T (s41_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s41_st3 (_ : Nat) : List Nat := []
theorem s41_I3 : LevelNF true s41_T 3 0 s41_st3 := by intro j hj; omega
noncomputable def s41_stT4 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s41_st4 (i : Nat) : List Nat := getW swAt (s41_stT4.get (0,0) i)
noncomputable def s41_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s41_h4 (i : Nat) : List Nat := s41_hT4.get [] i
noncomputable def s41_chk4 (j : Nat) : Bool := stOKF true s41_T s41_t 3 0 s41_st3 (s41_st4 j) (s41_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s41_C4 : sp s41_chk4 1 0 := span_ok (by decide +kernel)
theorem s41_I4 : LevelNF true s41_T 4 1 s41_st4 := levelStepF s41_B s41_W s41_I3 s41_C4
theorem s41_L : LowN true s41_R s41_T 5 := lowSearchF s41_B s41_I4 (by omega) (by decide +kernel)

def s52_T : Nat := dup64 0xeeeaeac8eee0eac0
def s52_R : List Nat := [0, 1, 2, 3, 4, 5]
def s52_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_S0 : SliceN true s52_R s52_T (dup64 0xcccccccccccccccc,5,[2, 0, 3, 4, 5]) := mkSlice (w:=2) s52_B s33_B s33_L (by decide +kernel)
theorem s52_S1 : SliceN true s52_R s52_T (dup64 0xf0f0f0f0f0f0f0f,7,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s52_B s29_B s29_L (by decide +kernel)
theorem s52_S2 : SliceN true s52_R s52_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s52_B s43_B s43_L (by decide +kernel)
theorem s52_S3 : SliceN true s52_R s52_T (dup64 0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s52_B s50_B s50_L (by decide +kernel)
theorem s52_S4 : SliceN true s52_R s52_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s52_B s47_B s47_L (by decide +kernel)
theorem s52_S5 : SliceN true s52_R s52_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s52_B s41_B s41_L (by decide +kernel)
theorem s52_S6 : SliceN true s52_R s52_T (dup64 0xffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s52_B s2_B s2_L (by decide +kernel)
theorem s52_S7 : SliceN true s52_R s52_T (dup64 0xffff00000000,4,[0, 1, 2, 3]) := mkSlice (w:=32) s52_B s30_B s30_L (by decide +kernel)
theorem s52_S8 : SliceN true s52_R s52_T (dup64 0xc0c0c0c0c0c0c0c,4,[0, 3, 4, 5]) := mkSlice (w:=2) s52_B s30_B s30_L (by decide +kernel)
theorem s52_S9 : SliceN true s52_R s52_T (dup64 0xf0f0f0f00000000,6,[0, 1, 3, 4]) := mkSlice (w:=32) s52_B s31_B s31_L (by decide +kernel)
theorem s52_S10 : SliceN true s52_R s52_T (dup64 0xff00ff00000000,4,[0, 1, 2, 4]) := mkSlice (w:=32) s52_B s30_B s30_L (by decide +kernel)
theorem s52_S11 : SliceN true s52_R s52_T (dup64 0xf0f00000f0f0000,4,[0, 3, 1, 5]) := mkSlice (w:=16) s52_B s30_B s30_L (by decide +kernel)
theorem s52_S12 : SliceN true s52_R s52_T (dup64 0xff000000ff0000,4,[0, 2, 1, 5]) := mkSlice (w:=16) s52_B s30_B s30_L (by decide +kernel)
def s52_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,5,[2,0,3,4,5])
  | 1 => (dup64 0xf0f0f0f0f0f0f0f,7,[0,3,1,4,5])
  | 2 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4,5])
  | 3 => (dup64 0xffffffff00000000,7,[0,1,2,3,4])
  | 4 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | 5 => (dup64 0xffff0000ffff,5,[0,1,2,3,5])
  | 6 => (dup64 0xffffffff,7,[0,1,2,3,4])
  | 7 => (dup64 0xffff00000000,4,[0,1,2,3])
  | 8 => (dup64 0xc0c0c0c0c0c0c0c,4,[0,3,4,5])
  | 9 => (dup64 0xf0f0f0f00000000,6,[0,1,3,4])
  | 10 => (dup64 0xff00ff00000000,4,[0,1,2,4])
  | 11 => (dup64 0xf0f00000f0f0000,4,[0,3,1,5])
  | 12 => (dup64 0xff000000ff0000,4,[0,2,1,5])
  | _ => (0,0,[])
theorem s52_Y : ∀ i < 13, SliceN true s52_R s52_T (s52_zAt i) := by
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
noncomputable def s52_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[(3,0,2)]),(1,[(0,0,2)]),(2,[]),(3,[(0,0,1),(1,5,3)]),(4,[]),(5,[]),(6,[(0,0,1),(1,5,4)])]) (
  TL [(3,[]),(6,[(0,1,3)]),(1,[(3,1,2)]),(1,[(0,1,2)]),(6,[(1,1,3)]),(3,[(1,1,3)]),(6,[(2,1,3),(1,5,0)]),(6,[(2,1,3),(3,5,0)])])) (TN (
  TL [(6,[(0,0,3),(3,5,1)]),(1,[(0,0,1)]),(6,[(0,0,3),(1,5,2)]),(6,[(0,0,3),(1,5,4)]),(11,[]),(6,[(0,0,3),(3,5,4)]),(6,[(0,0,3)]),(12,[])]) (
  TL [(6,[(1,3,4),(2,5,0)]),(6,[(1,3,4)]),(3,[(1,3,4)]),(6,[(2,3,4)]),(6,[(3,3,4)])]))) (TN (TN (
  TL [(6,[(1,0,1),(2,5,2)]),(9,[(1,0,1)]),(6,[(1,0,1),(0,5,3)]),(10,[]),(3,[(1,0,1),(2,5,3)]),(6,[(1,0,1),(2,5,3)]),(6,[(1,0,1),(0,5,4)]),(6,[(1,0,1),(2,5,4)])]) (
  TL [(6,[(3,1,3)]),(6,[(0,1,4),(1,5,0)]),(6,[(0,1,4),(3,5,0)]),(6,[(0,1,4)]),(1,[(0,2,3)]),(6,[(1,1,4)]),(3,[(1,1,4)]),(6,[(1,1,4),(2,5,2)])])) (
  TL [(1,[(3,0,1)]),(6,[(3,0,3)]),(6,[(0,0,4),(1,5,1)]),(6,[(0,0,4),(3,5,1)]),(1,[(0,0,3)]),(6,[(0,0,4)]),(6,[(1,0,4)]),(3,[(1,0,4)])]))) (TN (TN (TN (
  TL [(3,[(0,0,1),(1,5,4)]),(6,[(0,0,1),(3,5,4)]),(7,[]),(6,[(0,0,1)]),(3,[(0,0,1)]),(8,[]),(6,[(1,0,1)]),(3,[(1,0,1)])]) (
  TL [(6,[(2,1,3),(1,5,4)]),(3,[(2,1,3),(1,5,4)]),(6,[(2,1,3),(3,5,4)]),(6,[(2,1,3)]),(3,[(2,1,3)]),(6,[(3,1,3),(1,5,2)]),(6,[(3,1,3),(1,5,4)]),(6,[(3,1,3),(3,5,4)])])) (
  TL [(6,[(1,0,3)]),(3,[(1,0,3)]),(1,[(1,0,1)]),(6,[(1,0,3),(0,5,4)]),(6,[(1,0,3),(2,5,4)]),(3,[(1,0,3),(2,5,4)]),(6,[(2,0,3)]),(3,[(2,0,3)])])) (TN (TN (
  TL [(3,[(1,0,1),(2,5,4)]),(6,[(2,0,1)]),(3,[(2,0,1)]),(3,[(3,0,1)]),(6,[(3,0,1)]),(1,[]),(1,[(2,0,1)]),(6,[(0,0,3),(1,5,1)])]) (
  TL [(9,[(1,1,3)]),(6,[(2,1,4)]),(3,[(2,1,4)]),(6,[(3,1,4)]),(6,[(0,3,4)]),(1,[(0,1,3)]),(6,[(0,3,4),(1,5,2)]),(6,[(1,3,4),(0,5,0)])])) (
  TL [(6,[(1,0,4),(0,5,3)]),(6,[(1,0,4),(2,5,3)]),(3,[(1,0,4),(2,5,3)]),(6,[(2,0,4)]),(3,[(2,0,4)]),(1,[(3,0,3)]),(6,[(3,0,4)]),(6,[])])))
noncomputable def s52_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s52_cT.get (0,[]) i
noncomputable def s52_cutAt (i : Nat) : CutV := mkCutF true s52_zAt (s52_cAt i)
noncomputable def s52_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s52_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s52_t : FTabs := ⟨101, s52_cutAt, [(6,64),(9,512),(21,2097152),(35,0x800000000),(7,128),(26,67108864),(11,2048),(14,16384),(49,0x2000000000000),(25,33554432),(22,4194304),(13,8192),(41,0x20000000000),(38,0x4000000000),(58,0x400000000000000),(51,0x8000000000000),(46,0x400000000000),(54,0x40000000000000),(23,8388608),(43,0x80000000000),(53,0x20000000000000),(57,0x200000000000000),(27,0x8000000)], 0, s52_kwAt, 1, s52_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s52_W : FTabsP true s52_R s52_T s52_t :=
  ⟨cutsGoodF s52_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s52_T (s52_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s52_T (s52_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s52_st3 (_ : Nat) : List Nat := []
theorem s52_I3 : LevelNF true s52_T 3 0 s52_st3 := by intro j hj; omega
noncomputable def s52_stT4 : BTree (Nat × Nat) := 
  TL [(0x2703000302f001,0)]
noncomputable def s52_st4 (i : Nat) : List Nat := getW swAt (s52_stT4.get (0,0) i)
noncomputable def s52_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s52_h4 (i : Nat) : List Nat := s52_hT4.get [] i
noncomputable def s52_chk4 (j : Nat) : Bool := stOKF true s52_T s52_t 3 0 s52_st3 (s52_st4 j) (s52_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C4 : sp s52_chk4 1 0 := span_ok (by decide +kernel)
theorem s52_I4 : LevelNF true s52_T 4 1 s52_st4 := levelStepF s52_B s52_W s52_I3 s52_C4
noncomputable def s52_stT5 : BTree (Nat × Nat) := TN (TN (
  TL [(0x500400300102e,39),(0x500400301b001,39),(0x8004003001031,39),(0xe00400301b001,39),(0xe00400300102e,39),(0x8003002001032,39),(0x33003002001020,39),(0x34003002001020,39)]) (
  TL [(0x4003002039001,39),(0x400300203a001,39),(0x3000300200103b,39),(0x800300200103c,39),(0x400300200103d,39),(0x800400300103e,39)])) (
  TL [(0x33003002001022,39),(0x34003002001022,39),(0x8035002001022,39),(0x2400400302f001,39),(0x400302f001036,39),(0x4003002001037,39),(0x30003002001023,39),(0x4003002038001,39)])
noncomputable def s52_st5 (i : Nat) : List Nat := getW swAt (s52_stT5.get (0,0) i)
noncomputable def s52_hT5 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[],[],[],[],[]])) (
  TL [[],[],[],[0,10242316],[],[],[0,10242561],[]])
noncomputable def s52_h5 (i : Nat) : List Nat := s52_hT5.get [] i
noncomputable def s52_chk5 (j : Nat) : Bool := stOKF true s52_T s52_t 4 1 s52_st4 (s52_st5 j) (s52_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C5 : sp s52_chk5 22 0 := span_ok (by decide +kernel)
theorem s52_I5 : LevelNF true s52_T 5 22 s52_st5 := levelStepF s52_B s52_W s52_I4 s52_C5
noncomputable def s52_stT6 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x400300101a02e,159752),(0x28004003002001,159752),(0x400300200103f,159752),(0x400300200101a,159749),(0x5004003002001,39),(0x300200101a040,159748),(0x4003002001040,39),(0x400301b00101a,159752)]) (
  TL [(0x400300200105f,159752),(0x4003002001060,159752),(0x4003002001061,159752),(0x4003002062001,159752),(0x400300200100d,159752),(0x400300200101f,159758),(0xe004003002001,39),(0x400300200101f,159796)])) (TN (
  TL [(0x4d003002001022,159752),(0x400300204e001,159752),(0x33004003002001,159821),(0x33004003002001,39),(0x400300200104f,159821),(0x400300200104f,39),(0x4003002050001,159752),(0x3002001051022,159752)]) (
  TL [(0x4003002001076,159752),(0x4003002077001,159752),(0x4003002078001,159752),(0x4003002001079,159752),(0x400300207a001,159752)]))) (TN (TN (
  TL [(0x44004003002001,159752),(0x400300102e045,159752),(0x46004003002001,159752),(0x4003002001047,159752),(0x4800400300102e,159752),(0x400300102e01f,159752),(0x800400300102e,159817),(0x400300102e041,159752)]) (
  TL [(0x6a004003002001,159752),(0x400300205a001,159837),(0x400300200106b,159752),(0x400300200106c,159752),(0x800400200106d,39),(0x400300206e001,159752),(0x400300200106f,159752),(0x4003002070001,159752)])) (
  TL [(0x56004003002001,159752),(0x4003002001023,159780),(0x3002001023041,159748),(0x3002001023036,159748),(0x400300200103b,159780),(0x4003002057001,159752),(0x8030003002001,39),(0x8003002001019,39)]))) (TN (TN (TN (
  TL [(0x400301b00101f,159752),(0x400301b001041,159752),(0x8004002001042,39),(0x8003043002001,39),(0x4003002001009,159752),(0x8003002001009,39),(0x400300a002001,39),(0x400300200100b,39)]) (
  TL [(0x34004003002001,39),(0x4003002063001,159752),(0x4003002001064,159752),(0x8004065002001,39),(0x66004003002001,39),(0x4003067002001,39),(0x4003068002001,159752),(0x4003002001069,159752)])) (
  TL [(0x3002052001022,159752),(0x300200101f022,159752),(0x53003002001022,159752),(0x3002001026022,159752),(0x4003002001054,159752),(0x800400302f001,39),(0x4003002001055,159752),(0x8004003001055,39)])) (TN (TN (
  TL [(0x800400304a001,39),(0x4003002001029,159752),(0x8004003001029,39),(0x800404b002001,39),(0x12004003002001,39),(0x400300200104c,39),(0x4d003002001020,159752),(0x300200102001f,159752)]) (
  TL [(0x4003002001071,159752),(0x72004003002001,159752),(0x300200103b036,159748),(0x73004003002001,159752),(0x4003002001074,159752),(0x4003002001075,159752),(0x8035004002001,39),(0x4003002001018,159752)])) (
  TL [(0x4003002058001,159752),(0x3002001059025,159748),(0x300205a001025,159748),(0x400300200105b,159752),(0x5c004003002001,159752),(0x4003002001059,159817),(0x4003002001059,159837),(0x400305e002001,159752)])))
noncomputable def s52_st6 (i : Nat) : List Nat := getW swAt (s52_stT6.get (0,0) i)
noncomputable def s52_hT6 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[1,10242569],[5],[28678],[7,10243073],[0x6009008,0x2712e0009c5180],[6],[45066],[0,0x271481009c5c01]]) (
  TL [[20488],[0x7006001],[32773],[0x5008001047],[294916],[7],[0x602802504a049,0x271ae0009c6180],[6]])) (TN (
  TL [[1,10258706],[],[0xb02c006,10259472],[45100,0x2722a0809c7882],[0x2e02d007],[0x2802502e02d],[32773],[0,10252800]]) (
  TL [[0x61008005],[],[83918854],[20488],[6]]))) (TN (TN (
  TL [[24583],[0,10246656],[32773],[0x8005007006],[],[4,10250756],[],[7]]) (
  TL [[],[0,10284041],[0x5008006001],[32773],[0x2805905800e],[83918849],[7],[20488]])) (
  TL [[28683],[0,0x272d01009ca201,10270994],[1,10273280],[0,0x272a81c09cca00],[0,0x273644809cd404],[6],[0x25039014006004,0x2736e1c09cb883],[0x2503b03a028]]))) (TN (TN (TN (
  TL [[4,10248708],[7],[0xe012011],[0xe001014013004],[0x16015005008],[0xe015016],[0xe00700101700b],[0xe019018]]) (
  TL [[45131,0x2724a0809c8082],[20488],[20488],[0x400e01404e],[0x401404f00e],[0x400e05000b],[0x5008001004052,10281740],[83]])) (
  TL [[],[1,10261513],[0,10263055],[6],[28678],[0xe03300700100b,0x272aa3009ca183],[],[45108]])) (TN (TN (
  TL [[0x400101402000e],[],[67190817],[67190819],[0x6025004014024],[67153958],[0,0x271e44809c7403],[1,10257412]]) (
  TL [[7],[28683],[0,10283520],[0x5008007004],[20488],[7],[0xb05f028007004,10263169],[0x60004001,10286081]])) (
  TL [[],[0,10269184],[0,10277377],[7],[32773],[0,10273796],[0,10275844],[0x5008006007001]])))
noncomputable def s52_h6 (i : Nat) : List Nat := s52_hT6.get [] i
noncomputable def s52_chk6 (j : Nat) : Bool := stOKF true s52_T s52_t 5 22 s52_st5 (s52_st6 j) (s52_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C6_0 : sp s52_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C6_1 : sp s52_chk6 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C6_2 : sp s52_chk6 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C6_3 : sp s52_chk6 5 96 := span_ok (by decide +kernel)
private theorem s52_C6 : sp s52_chk6 101 0 := (range_split s52_C6_0 (range_split s52_C6_1 (range_split s52_C6_2 s52_C6_3)))
theorem s52_I6 : LevelNF true s52_T 6 101 s52_st6 := levelStepF s52_B s52_W s52_I5 s52_C6
noncomputable def s52_stT7 : BTree (Nat × Nat) := TN (TN (
  TL [(0x400300200101a,159752),(0x400301b002001,159752),(0x4003002001045,159752),(0x400300200102e,159752),(0x4003002001020,159752),(0x4d004003002001,159752),(0x4003002001022,159752),(0x4003002001051,159752)]) (
  TL [(0x400300205a001,159752),(0x8004003002001,159817),(0x4003002001041,159752),(0x400300200103b,159752),(0x4053003002001,159752),(0x8004003002001,159837),(0x4003002001036,159752),(0x4003002001026,159752)])) (
  TL [(0x4003002001023,159752),(0x8004003002001,159780),(0x4003002001025,159752),(0x4003002001059,159752),(0x4003002052001,159752),(0x48004003002001,159752),(0x400300200101f,159752),(0x400300200107b,159752)])
noncomputable def s52_st7 (i : Nat) : List Nat := getW swAt (s52_stT7.get (0,0) i)
noncomputable def s52_hT7 : BTree (List Nat) := TN (TN (
  TL [[0x100d00c003002001,0x5008006007004,0x271470c09c4b81,0x271861009c5ac3,0x271ce1009c6a04,0x272061809c7c04,10242950],[0x101000f00200e001,0x100c008006007004,53253,0x2722b2009c8080,0x2726c2c09c92c9,0x272ab3009ca10c,0x272e43409cb30c,10273549],[0x100301b01a00e001,0x8005007006004,0x2734e1809cc9c3],[0x100300200101d01c,0x8006007004,0x273670c09c4b81,0x271221809ce2c3,0x273a73009cd286,0x273e73409cf2cc,10289869],[0x100101f014022004,0x100d005007006002,0x2802700c008,0x2744f0409d0a01,0x274880809d1c01,0x274d01009d2a04,0x2750a3009d3988],[0x100200100402a029,0x600701f02b,0x2752a0809d3882,0x2738a2009d5088,0x275624809d4bcf,0x275aa4809d6112,10318610],[0x100100403002f01f,0x6007029002,0x275ef0409c58c1,0x275262009d4983,0x276223009d8388,0x276634809d928c,10331090],[0x1001029014031004,0x100d005007006002,0x3200c008,0x2760a2009dabc1]]) (
  TL [[0x100100600b054007,0x8005004055002,0x27b0a0009eb980,0x27b272009e1a84,10408338],[0x105602800e006001,0x100c008004002057,53253,0x278ce0c09cfb80,0x27b8e1009ed884,10415117],[0x1007001025028006,0x105a008005004002,91,0x27bef0009ef1c0,0x2740e1809c9186,10344585],[0x105c00b00700e001,0x6008005004,0x27c2f0009f01c0,0x277a62409f11c3,10427026],[0x100b05d028007004,0x100d00505e002001,0x600c008,0x27caa0809f2182,0x27cca1c09d9a83,10435083],[0x1063062004025006,0x1008028007002001,5,0x27d021009e3b83,0x27b422009f4b84,10440841],[0x1001014025006004,0x100c00800d005002,100,0x27d8f0009f59c0,0x277822409f6bc1,10427277],[0x100400600b007028,0x8005002001065,10330760]])) (
  TL [[0x103600600b035007,0x8005004002001,0x276ef0409db201,0x277270c09dc401,0x2776a3409dd189,10347154],[0x1037007025028006,0x1008004002001038,0xd00500c,0x277ae2009dd083,0x277e44009df089,10355728],[0x1001007028025006,0x103c008005004002,61,0x2784e2409e0bc1,10360973],[0x100603f03e00b007,0x100d005004002001,49160,0x278a70c09e23c1,0x278c63409e1289,10369426],[0x1043001014042004,0x1005007006044002,0xc00800d,0x2792a0009e4180,10324611],[0x100404604500e001,0x1008006007043002,5,0x279420c09ceb80,10378115],[0x104d04c001043004,0x5008006007002,0x279870009c58c0,0x279af0009ce2c0,0x279e81009e7184,0x27a301009e8384,0x273ce1809c8986,0x2764a2009d4088],[0x100600200400e001,0x100c00800d005007,82001,0x27a6f0009e91c0,0x27aa81009ea202,10400772]])
noncomputable def s52_h7 (i : Nat) : List Nat := s52_hT7.get [] i
noncomputable def s52_chk7 (j : Nat) : Bool := stOKF true s52_T s52_t 6 101 s52_st6 (s52_st7 j) (s52_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C7 : sp s52_chk7 24 0 := span_ok (by decide +kernel)
theorem s52_I7 : LevelNF true s52_T 7 24 s52_st7 := levelStepF s52_B s52_W s52_I6 s52_C7
noncomputable def s52_stT8 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,39)]
noncomputable def s52_st8 (i : Nat) : List Nat := getW swAt (s52_stT8.get (0,0) i)
noncomputable def s52_hT8 : BTree (List Nat) := 
  TL [[0x104000d00c01e002,65,0x271450009c4840,0x2718d0009c5a40,0x271c50809c6842,0x2720d0809c7a42,0x272450c09c8843,0x2728d0c09c9a43,0x272c51809ca846,0x2730d1809cba46,0x273451c09cc847,0x2738d1c09cda47,0x273c53009ce84c,0x2740d3009cfa4c]]
noncomputable def s52_h8 (i : Nat) : List Nat := s52_hT8.get [] i
noncomputable def s52_chk8 (j : Nat) : Bool := stOKF true s52_T s52_t 7 24 s52_st7 (s52_st8 j) (s52_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s52_C8 : sp s52_chk8 1 0 := span_ok (by decide +kernel)
theorem s52_I8 : LevelNF true s52_T 8 1 s52_st8 := levelStepF s52_B s52_W s52_I7 s52_C8
theorem s52_L : LowN true s52_R s52_T 9 := lowSearchF s52_B s52_I8 (by omega) (by decide +kernel)

def s44_T : Nat := dup64 0xeac8eac0eac0eac0
def s44_R : List Nat := [0, 1, 2, 3, 4, 5]
def s44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,35,51),(5,19,51)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_S0 : SliceN true s44_R s44_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s44_B s41_B s41_L (by decide +kernel)
def s44_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | _ => (0,0,[])
theorem s44_Y : ∀ i < 1, SliceN true s44_R s44_T (s44_zAt i) := by
  intro i hi; interval_cases i
  · exact s44_S0
noncomputable def s44_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s44_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s44_cT.get (0,[]) i
noncomputable def s44_cutAt (i : Nat) : CutV := mkCutF true s44_zAt (s44_cAt i)
noncomputable def s44_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s44_permAt (_ : Nat) : List Nat := []
noncomputable def s44_t : FTabs := ⟨1, s44_cutAt, [(6,64),(9,512),(51,0x8000000000000),(7,128),(22,4194304),(25,33554432),(38,0x4000000000),(41,0x20000000000)], 0, s44_kwAt, 0, s44_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s44_W : FTabsP true s44_R s44_T s44_t :=
  ⟨cutsGoodF s44_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s44_T (s44_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s44_T (s44_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s44_st4 (_ : Nat) : List Nat := []
theorem s44_I4 : LevelNF true s44_T 4 0 s44_st4 := by intro j hj; omega
noncomputable def s44_stT5 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,39)]
noncomputable def s44_st5 (i : Nat) : List Nat := getW swAt (s44_stT5.get (0,0) i)
noncomputable def s44_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s44_h5 (i : Nat) : List Nat := s44_hT5.get [] i
noncomputable def s44_chk5 (j : Nat) : Bool := stOKF true s44_T s44_t 4 0 s44_st4 (s44_st5 j) (s44_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s44_C5 : sp s44_chk5 1 0 := span_ok (by decide +kernel)
theorem s44_I5 : LevelNF true s44_T 5 1 s44_st5 := levelStepF s44_B s44_W s44_I4 s44_C5
theorem s44_L : LowN true s44_R s44_T 6 := lowSearchF s44_B s44_I5 (by omega) (by decide +kernel)

def s34_T : Nat := dup64 0xfeeeeeeafeeeeeea
def s34_R : List Nat := [0, 1, 2, 3, 4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_S0 : SliceN true s34_R s34_T (dup64 0x5555555555555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) s34_B s31_B s31_L (by decide +kernel)
def s34_zAt : Nat → SliceD
  | 0 => (dup64 0x5555555555555555,6,[1,2,3,4])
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
noncomputable def s34_t : FTabs := ⟨1, s34_cutAt, [(6,64),(28,0x10000000),(1,2),(10,1024),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s34_kwAt, 0, s34_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s34_W : FTabsP true s34_R s34_T s34_t :=
  ⟨cutsGoodF s34_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s34_T (s34_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s34_T (s34_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s34_st5 (_ : Nat) : List Nat := []
theorem s34_I5 : LevelNF true s34_T 5 0 s34_st5 := by intro j hj; omega
noncomputable def s34_stT6 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s34_st6 (i : Nat) : List Nat := getW swAt (s34_stT6.get (0,0) i)
noncomputable def s34_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s34_h6 (i : Nat) : List Nat := s34_hT6.get [] i
noncomputable def s34_chk6 (j : Nat) : Bool := stOKF true s34_T s34_t 5 0 s34_st5 (s34_st6 j) (s34_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s34_C6 : sp s34_chk6 1 0 := span_ok (by decide +kernel)
theorem s34_I6 : LevelNF true s34_T 6 1 s34_st6 := levelStepF s34_B s34_W s34_I5 s34_C6
theorem s34_L : LowN true s34_R s34_T 7 := lowSearchF s34_B s34_I6 (by omega) (by decide +kernel)

def s49_T : Nat := dup64 0xeeeaeac8eaeaeac0
def s49_R : List Nat := [0, 1, 2, 3, 4, 5]
def s49_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17),(5,3,35)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_S0 : SliceN true s49_R s49_T (dup64 0xcccccccccccccccc,7,[2, 0, 3, 4, 5]) := mkSlice (w:=2) s49_B s34_B s34_L (by decide +kernel)
def s49_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,7,[2,0,3,4,5])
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
noncomputable def s49_t : FTabs := ⟨1, s49_cutAt, [(6,64),(9,512),(17,131072),(35,0x800000000),(58,0x400000000000000),(7,128),(11,2048),(13,8192),(14,16384),(22,4194304),(19,524288),(21,2097152),(38,0x4000000000),(41,0x20000000000),(49,0x2000000000000)], 0, s49_kwAt, 0, s49_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s49_W : FTabsP true s49_R s49_T s49_t :=
  ⟨cutsGoodF s49_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s49_T (s49_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s49_T (s49_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s49_st6 (_ : Nat) : List Nat := []
theorem s49_I6 : LevelNF true s49_T 6 0 s49_st6 := by intro j hj; omega
noncomputable def s49_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,39)]
noncomputable def s49_st7 (i : Nat) : List Nat := getW swAt (s49_stT7.get (0,0) i)
noncomputable def s49_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s49_h7 (i : Nat) : List Nat := s49_hT7.get [] i
noncomputable def s49_chk7 (j : Nat) : Bool := stOKF true s49_T s49_t 6 0 s49_st6 (s49_st7 j) (s49_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s49_C7 : sp s49_chk7 1 0 := span_ok (by decide +kernel)
theorem s49_I7 : LevelNF true s49_T 7 1 s49_st7 := levelStepF s49_B s49_W s49_I6 s49_C7
theorem s49_L : LowN true s49_R s49_T 8 := lowSearchF s49_B s49_I7 (by omega) (by decide +kernel)

def s48_T : Nat := dup64 0xeee0eac0eac0eac0
def s48_R : List Nat := [0, 1, 2, 3, 4, 5]
def s48_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,37,53),(5,21,53)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_S0 : SliceN true s48_R s48_T (dup64 0xffff0000ffff0000,7,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s48_B s2_B s2_L (by decide +kernel)
def s48_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,7,[0,1,2,3,5])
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
noncomputable def s48_t : FTabs := ⟨1, s48_cutAt, [(6,64),(9,512),(53,0x20000000000000),(58,0x400000000000000),(7,128),(22,4194304),(25,33554432),(38,0x4000000000),(41,0x20000000000),(11,2048),(13,8192),(14,16384)], 0, s48_kwAt, 0, s48_permAt⟩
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
  TL [(0x8004003002001,39)]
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

def s36_T : Nat := dup64 0xeaaac888eaaac888
def s36_R : List Nat := [0, 1, 2, 3, 4]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_S0 : SliceN true s36_R s36_T (dup64 0xf0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) s36_B s30_B s30_L (by decide +kernel)
def s36_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 1, SliceN true s36_R s36_T (s36_zAt i) := by
  intro i hi; interval_cases i
  · exact s36_S0
noncomputable def s36_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s36_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s36_cT.get (0,[]) i
noncomputable def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
noncomputable def s36_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s36_permAt (_ : Nat) : List Nat := []
noncomputable def s36_t : FTabs := ⟨1, s36_cutAt, [(3,8),(14,16384),(17,131072),(7,128),(11,2048)], 0, s36_kwAt, 0, s36_permAt⟩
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
  TL [[1]]
noncomputable def s36_h4 (i : Nat) : List Nat := s36_hT4.get [] i
noncomputable def s36_chk4 (j : Nat) : Bool := stOKF true s36_T s36_t 3 0 s36_st3 (s36_st4 j) (s36_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s36_C4 : sp s36_chk4 1 0 := span_ok (by decide +kernel)
theorem s36_I4 : LevelNF true s36_T 4 1 s36_st4 := levelStepF s36_B s36_W s36_I3 s36_C4
theorem s36_L : LowN true s36_R s36_T 5 := lowSearchF s36_B s36_I4 (by omega) (by decide +kernel)

def s37_T : Nat := dup64 0xeaa8a8a8eaa8a8a8
def s37_R : List Nat := [0, 1, 2, 3, 4]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_S0 : SliceN true s37_R s37_T (dup64 0xff00ff00ff00ff00,6,[0, 1, 2, 4]) := mkSlice (w:=8) s37_B s31_B s31_L (by decide +kernel)
def s37_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,6,[0,1,2,4])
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
noncomputable def s37_t : FTabs := ⟨1, s37_cutAt, [(3,8),(5,32),(30,0x40000000),(25,33554432),(11,2048),(19,524288),(13,8192),(21,2097152)], 0, s37_kwAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st5 (_ : Nat) : List Nat := []
theorem s37_I5 : LevelNF true s37_T 5 0 s37_st5 := by intro j hj; omega
noncomputable def s37_stT6 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,0)]
noncomputable def s37_st6 (i : Nat) : List Nat := getW swAt (s37_stT6.get (0,0) i)
noncomputable def s37_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s37_h6 (i : Nat) : List Nat := s37_hT6.get [] i
noncomputable def s37_chk6 (j : Nat) : Bool := stOKF true s37_T s37_t 5 0 s37_st5 (s37_st6 j) (s37_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s37_C6 : sp s37_chk6 1 0 := span_ok (by decide +kernel)
theorem s37_I6 : LevelNF true s37_T 6 1 s37_st6 := levelStepF s37_B s37_W s37_I5 s37_C6
theorem s37_L : LowN true s37_R s37_T 7 := lowSearchF s37_B s37_I6 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xeeeaeac8eee0eac0 0xeaeaeac0eac0eac0
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,33,49),(5,17,49),(6,21,85)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0xaaaaaaaaaaaaaaaa,8,[3, 1, 4, 5, 2, 6]) := mkSlice (w:=1) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (dup64 0xcccccccccccccccc,8,[2, 0, 3, 4, 6, 5]) := mkSlice (w:=2) s0_B s28_B s28_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (dup64 0xc0c0c0c0c0c0c0c,7,[0, 3, 4, 6, 5]) := mkSlice (w:=2) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (dup64 0xaa00aa00aa00aa,7,[1, 4, 5, 2, 6]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (dup64 0xffff0000ffff0000,8,[0, 1, 2, 3, 6, 5]) := mkSlice (w:=16) s0_B s45_B s45_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (dup64 0xcccc0000cccc0000,5,[2, 0, 3, 6, 5]) := mkSlice (w:=18) s0_B s33_B s33_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (mk128 0xffffffffffffffff 0,9,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=64) s0_B s52_B s52_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (dup64 0xffff0000ffff,6,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=0) s0_B s44_B s44_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (dup64 0xffffffff00000000,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=32) s0_B s49_B s49_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (dup64 0xffffffff,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=0) s0_B s48_B s48_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (mk128 0xffff0000ffff 0,5,[0, 1, 2, 3, 5]) := mkSlice (w:=64) s0_B s41_B s41_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (dup64 0xffff00000000,5,[0, 1, 2, 3, 6]) := mkSlice (w:=32) s0_B s41_B s41_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (dup64 0xcccccccc00000000,7,[2, 0, 3, 4, 6]) := mkSlice (w:=34) s0_B s34_B s34_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (dup64 0xf0f00000f0f0000,5,[0, 3, 1, 6, 5]) := mkSlice (w:=16) s0_B s36_B s36_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (mk128 0xf0f0f0f0f0f0f0f 0,7,[0, 3, 1, 4, 5]) := mkSlice (w:=64) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (dup64 0xf0f0f0f00000000,7,[0, 3, 4, 1, 6]) := mkSlice (w:=32) s0_B s37_B s37_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (dup64 0xffff0000,7,[0, 1, 2, 3, 6]) := mkSlice (w:=16) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (dup64 0xc0c0c0c00000000,6,[0, 3, 4, 6]) := mkSlice (w:=34) s0_B s31_B s31_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (mk128 0xffffffff 0,7,[0, 1, 2, 3, 4]) := mkSlice (w:=64) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (mk128 0xffffffff00000000 0,7,[0, 1, 2, 3, 4]) := mkSlice (w:=96) s0_B s50_B s50_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (dup64 0xc0c00000c0c0000,4,[0, 3, 6, 5]) := mkSlice (w:=18) s0_B s30_B s30_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (mk128 0xf0f00000f0f0000 0,4,[0, 3, 1, 5]) := mkSlice (w:=80) s0_B s30_B s30_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (dup64 0xff000000ff0000,5,[0, 2, 1, 5, 6]) := mkSlice (w:=16) s0_B s41_B s41_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (mk128 0xff000000ff0000 0,4,[0, 2, 1, 5]) := mkSlice (w:=80) s0_B s30_B s30_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,8,[3,1,4,5,2,6])
  | 1 => (dup64 0xcccccccccccccccc,8,[2,0,3,4,6,5])
  | 2 => (dup64 0xc0c0c0c0c0c0c0c,7,[0,3,4,6,5])
  | 3 => (dup64 0xaa00aa00aa00aa,7,[1,4,5,2,6])
  | 4 => (dup64 0xffff0000ffff0000,8,[0,1,2,3,6,5])
  | 5 => (dup64 0xcccc0000cccc0000,5,[2,0,3,6,5])
  | 6 => (mk128 0xffffffffffffffff 0,9,[0,1,2,3,4,5])
  | 7 => (dup64 0xffff0000ffff,6,[0,1,2,3,5,6])
  | 8 => (dup64 0xffffffff00000000,8,[0,1,2,3,4,6])
  | 9 => (dup64 0xffffffff,8,[0,1,2,3,4,6])
  | 10 => (mk128 0xffff0000ffff 0,5,[0,1,2,3,5])
  | 11 => (dup64 0xffff00000000,5,[0,1,2,3,6])
  | 12 => (dup64 0xcccccccc00000000,7,[2,0,3,4,6])
  | 13 => (dup64 0xf0f00000f0f0000,5,[0,3,1,6,5])
  | 14 => (mk128 0xf0f0f0f0f0f0f0f 0,7,[0,3,1,4,5])
  | 15 => (dup64 0xf0f0f0f00000000,7,[0,3,4,1,6])
  | 16 => (dup64 0xffff0000,7,[0,1,2,3,6])
  | 17 => (dup64 0xc0c0c0c00000000,6,[0,3,4,6])
  | 18 => (mk128 0xffffffff 0,7,[0,1,2,3,4])
  | 19 => (mk128 0xffffffff00000000 0,7,[0,1,2,3,4])
  | 20 => (dup64 0xc0c00000c0c0000,4,[0,3,6,5])
  | 21 => (mk128 0xf0f00000f0f0000 0,4,[0,3,1,5])
  | 22 => (dup64 0xff000000ff0000,5,[0,2,1,5,6])
  | 23 => (mk128 0xff000000ff0000 0,4,[0,2,1,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 24, SliceN true s0_R s0_T (s0_zAt i) := by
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
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(2,1,2)]),(6,[(0,0,1)])]) (
  TL [(0,[(0,2,4)]),(3,[(0,1,3)]),(15,[]),(3,[(2,0,1)]),(6,[(0,0,4),(3,6,1)]),(3,[(1,1,3)]),(6,[(0,0,4)]),(16,[])])) (TN (
  TL [(11,[]),(3,[(0,0,1),(3,5,4)]),(2,[(3,0,2)]),(3,[(3,0,1)]),(12,[]),(13,[]),(0,[(1,2,4)]),(14,[])]) (
  TL [(20,[]),(6,[(0,1,4),(3,6,0)]),(6,[(0,1,4)]),(6,[(0,1,4),(1,6,3)]),(4,[(1,2,3)]),(14,[(3,1,3)]),(2,[(3,1,2),(3,5,3)]),(21,[])]))) (TN (TN (
  TL [(4,[(0,0,1)]),(7,[]),(2,[(0,0,2)]),(3,[(0,0,1)]),(8,[]),(9,[]),(10,[]),(0,[(0,1,2),(3,6,5)])]) (
  TL [(17,[]),(18,[]),(19,[]),(6,[]),(6,[(2,1,3)]),(4,[(2,1,3)]),(2,[(3,1,2)]),(2,[(0,1,2)])])) (TN (
  TL [(4,[(2,0,2)]),(0,[(2,2,4),(3,6,1)]),(3,[(2,1,3),(3,5,0)]),(3,[(2,1,3)]),(0,[(2,2,4),(3,6,5)]),(14,[(0,0,3)]),(2,[(0,0,2),(3,5,3)]),(3,[(2,1,3),(3,5,4)])]) (
  TL [(22,[]),(23,[]),(6,[(3,3,4)])])))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s0_t : FTabs := ⟨59, s0_cutAt, [(6,64),(9,512),(49,0x2000000000000),(85,mk128 2097152 0),(90,mk128 67108864 0),(99,mk128 0x800000000 0),(53,0x20000000000000),(13,8192),(25,33554432),(14,16384),(22,4194304),(7,128),(51,0x8000000000000),(41,0x20000000000),(70,mk128 64 0),(73,mk128 512 0),(38,0x4000000000),(11,2048),(23,8388608),(27,0x8000000),(29,0x20000000),(30,0x40000000),(45,0x200000000000),(122,mk128 0x400000000000000 0),(77,mk128 8192 0),(46,0x400000000000),(78,mk128 16384 0),(39,0x8000000000),(89,mk128 33554432 0),(54,0x40000000000000),(113,mk128 0x2000000000000 0),(43,0x80000000000),(86,mk128 4194304 0),(115,mk128 0x8000000000000 0)], 0, s0_kwAt, 1, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s0_st6 (_ : Nat) : List Nat := []
theorem s0_I6 : LevelNF true s0_T 6 0 s0_st6 := by intro j hj; omega
noncomputable def s0_stT7 : BTree (Nat × Nat) := TN (
  TL [(0x300200101a07c,0x27008004),(0x400300200107c,159752),(0x400307e00107d,0x7f027008),(0x8000300200107d,0x27008004),(0x800400307e001,520231),(0x4080003002001,159752),(0x400300200101f,0x27008081),(0x81004003002001,159752)]) (
  TL [(0x83004003082001,0x7f027008),(0x83004003002001,0x27008084),(0x8004003082001,520231),(0x84004003002001,159752)])
noncomputable def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stT7.get (0,0) i)
noncomputable def s0_hT7 : BTree (List Nat) := TN (
  TL [[],[0x12011010],[],[],[0x1b01101a],[0x2001101f01e01d],[],[69650]]) (
  TL [[],[],[69659],[0x11037036020]])
noncomputable def s0_h7 (i : Nat) : List Nat := s0_hT7.get [] i
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 0 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C7 : sp s0_chk7 12 0 := span_ok (by decide +kernel)
theorem s0_I7 : LevelNF true s0_T 7 12 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_stT8 : BTree (Nat × Nat) := TN (TN (
  TL [(0x300200101a085,0x7f027008004),(0x4003002001085,0x7f027008),(0x300200101a040,0x7f027008004),(0x4003002001040,0x7f027008),(0x300200107d086,0x7f027008004),(0x4003002001086,0x7f027008),(0x8700300200107d,0x7f027008004),(0x4087003002001,0x7f027008)]) (
  TL [(0x400300200101f,0x7f027008034),(0x34004003002001,0x7f027008),(0x4003002001069,0x7f027008),(0x6a004003002001,0x7f027008),(0x300205a001026,0x7f027004),(0x8b004003002001,0x7f027008083),(0x8b004003002001,0x7f027008),(0x400300200108c,0x7f027008083)])) (TN (
  TL [(0x3002001023055,0x7f027008004),(0x4003002001055,0x7f027008),(0x88003002001023,0x7f027008004),(0x4088003002001,0x7f027008),(0x300205a001023,0x7f027004),(0x3002001023089,0x7f027004),(0x300200101f08a,0x7f027008004),(0x400300200108a,0x7f027008)]) (
  TL [(0x400300200108c,0x7f027008),(0x400300200108d,0x7f027008),(0x8e004003002001,0x7f027008),(0x3002001089026,0x7f027004),(0x400300208f001,0x7f027008),(0x4090003002001,0x7f027008)]))
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := TN (TN (
  TL [[0x1009008007006005,10,10243079],[0x100300700600c00a,0x100800e00d00400b,15,10245126],[0x900a005],[0x100100201400900a,0x100e00d004013003,0x1100f008],[0x1018017003016005,40985,0x271901c09c5c02],[0x100201601c00b00a,0x100f00800e00d004,17,0x271d01809c6c01],[0x1900a005],[0x101900100301300a,0x1004002021011022,0xf00800e00d]]) (
  TL [[0x2e00a005],[0x102e00200401400a,0x103000300100f011,0x800e00d],[0x100903100100c006,0x100d002004003005,0x3200800e],[0x100503100200c006,0x100d00e00400a003,52],[0x100500200400a00c,0xf00602f],[0xa035005],[0x100400303002200a,0x100e00d002001011,61448],[0x1018005016026003,217098,0x272501c09c8c01]])) (TN (
  TL [[0x500100200a],[0x100700a00102400b,0x100e002004003005,0xf01102500d],[0x100500300a],[0x100a00101700b026,0x100e003004011005,122893],[0x100a00200100500c,0xf00400b006],[0x100b00101c00300a,0x1100f004005],[0x102e02d006024005,10,10255367],[0x100302400100c00a,0x100800e00d00602f,15,10257414]]) (
  TL [[0x100200102f01c00a,0x100800e00d016026,69647,0x272901809c9c01],[0x100103100a01c016,0x100e003004005002,0x3800800d],[0x100a00303101601c,0x3800d00e004005],[0x100500300401c00a,0x1100f02f],[0x100300202f00a024,0x103900d00e004005,237576],[0x100502f00300a026,0x3600d00e004]]))
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 12 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8 : sp s0_chk8 30 0 := span_ok (by decide +kernel)
theorem s0_I8 : LevelNF true s0_T 8 30 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := TN (
  TL [(0x400300200101a,0x7f027008),(0x400300200107d,0x7f027008),(0x4003002001023,0x7f027008),(0x4003002001091,520200),(0x4003002001092,520200),(0x400300200101f,0x7f027008),(0x400300205a001,0x7f027008),(0x83004003002001,0x7f027008)]) (
  TL [(0x4003002001089,0x7f027008),(0x4003002001026,0x7f027008),(0x8004003002001,520339),(0x4003002001094,520200)])
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := TN (
  TL [[0x1008004003002001,36885,0x271431009c4844,0x2718f1009c5b44],[0x1023018004001003,25,0x271c31009c6844,0x2720f1009c7b44],[0x100a00b004005001,0x100e003028011027,0x1e00f00d,0x2722d0409c50c1,0x272650809c93c1,0x271cb0809ca1c2,0x272ce4c09ca88f],[0x102802300e004001,0x2901500d02a],[0x102301500400d001,43],[0x102d015003002004,46,0x273031009cb844,0x2734f1009ccb44],[0x100600a005003002,0x100102803301500c,0xf01100d00e004,0x2736a0009c5080,0x273872409ca884,0x273ae5809cc2c9],[0x35023018004003,0x273e35809cf056,0x2742f5809d0356]]) (
  TL [[0x101601800a005003,0x100102802301c011,0xd00e004,0x2744f0009c70c0,0x2742b0c09d19c3,0x2748e5809cb08a],[0x103b02f00a005004,0x101100e003039028,0x3600f00d,0x274af0409cc0c1,0x2742b0809d31c2,0x2748e4c09ce88f],[0x2b02301500d004],[0x102a02802300e004,0x2901500d]])
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 30 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9 : sp s0_chk9 12 0 := span_ok (by decide +kernel)
theorem s0_I9 : LevelNF true s0_T 9 12 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,520231)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[0x100500d00e004003,0x1800802c002001,0x271490409c4840,0x271821009c5843,0x271c91c09c6a84,0x272052c09c7848,0x2724d3c09c8b4c,0x2728e4009c9990]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 12 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10 : sp s0_chk10 1 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s82_T : Nat := dup64 0xeaa8c888eaa8c888
def s82_R : List Nat := [0, 1, 2, 3, 4]
def s82_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s82_B : baseOK s82_T s82_R s82_E = true := by decide +kernel
theorem s82_L : LowN false s82_R s82_T 7 := lower_down s29_L

def s55_T : Nat := dup64 0xeee0eac0eee0eac0
def s55_R : List Nat := [0, 1, 2, 3, 4]
def s55_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s55_B : baseOK s55_T s55_R s55_E = true := by decide +kernel
theorem s55_L : LowN false s55_R s55_T 7 := lower_down s2_L

def s84_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s84_R : List Nat := [0, 1, 2, 3]
def s84_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s84_B : baseOK s84_T s84_R s84_E = true := by decide +kernel
theorem s84_L : LowN false s84_R s84_T 6 := lower_down s31_L

def s98_T : Nat := dup64 0xeeeaeaeaeee0eac0
def s98_R : List Nat := [0, 1, 2, 3, 4, 5]
def s98_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,1,33)]
theorem s98_B : baseOK s98_T s98_R s98_E = true := by decide +kernel
theorem s98_L : LowN false s98_R s98_T 8 := lower_down s45_L

def s97_T : Nat := dup64 0xeac8eac0eac0eac0
def s97_R : List Nat := [0, 1, 2, 3, 4, 5]
def s97_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,35,51),(5,19,51)]
theorem s97_B : baseOK s97_T s97_R s97_E = true := by decide +kernel
theorem s97_L : LowN false s97_R s97_T 6 := lower_down s44_L

def s94_T : Nat := dup64 0xeac8eac0eac8eac0
def s94_R : List Nat := [0, 1, 2, 3, 4]
def s94_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s94_B : baseOK s94_T s94_R s94_E = true := by decide +kernel
theorem s94_L : LowN false s94_R s94_T 5 := lower_down s41_L

def s81_T : Nat := dup64 0xfeeeeeeafaeaeaea
def s81_R : List Nat := [0, 1, 2, 3, 4, 5]
def s81_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,20,28),(4,12,28),(5,10,42)]
theorem s81_B : baseOK s81_T s81_R s81_E = true := by decide +kernel
theorem s81_L : LowN false s81_R s81_T 8 := lower_down s28_L

def s54_T : Nat := dup64 0xfefefeaafeeefaaa
def s54_R : List Nat := [0, 1, 2, 3, 4, 5]
def s54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,10,42)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_L : LowN false s54_R s54_T 8 := lower_down s1_L

def s101_T : Nat := dup64 0xeee0eac0eac0eac0
def s101_R : List Nat := [0, 1, 2, 3, 4, 5]
def s101_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,37,53),(5,21,53)]
theorem s101_B : baseOK s101_T s101_R s101_E = true := by decide +kernel
theorem s101_L : LowN false s101_R s101_T 8 := lower_down s48_L

def s87_T : Nat := dup64 0xfeeeeeeafeeeeeea
def s87_R : List Nat := [0, 1, 2, 3, 4]
def s87_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s87_B : baseOK s87_T s87_R s87_E = true := by decide +kernel
theorem s87_L : LowN false s87_R s87_T 7 := lower_down s34_L

def s105_T : Nat := dup64 0xeeeaeac8eee0eac0
def s105_R : List Nat := [0, 1, 2, 3, 4, 5]
def s105_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s105_B : baseOK s105_T s105_R s105_E = true := by decide +kernel
theorem s105_L : LowN false s105_R s105_T 9 := lower_down s52_L

def s89_T : Nat := dup64 0xeaaac888eaaac888
def s89_R : List Nat := [0, 1, 2, 3, 4]
def s89_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s89_B : baseOK s89_T s89_R s89_E = true := by decide +kernel
theorem s89_L : LowN false s89_R s89_T 5 := lower_down s36_L

def s100_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s100_R : List Nat := [0, 1, 2, 3, 4]
def s100_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s100_B : baseOK s100_T s100_R s100_E = true := by decide +kernel
theorem s100_L : LowN false s100_R s100_T 5 := lower_down s47_L

def s40_T : Nat := dup64 0xeac8e0c0eac0c0c0
def s40_R : List Nat := [0, 1, 2, 3, 4, 5]
def s40_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,17,25),(4,9,25),(5,13,45)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_S0 : SliceN true s40_R s40_T (dup64 0xaaaaaaaaaaaaaaaa,7,[1, 3, 4, 2, 5]) := mkSlice (w:=1) s40_B s2_B s2_L (by decide +kernel)
def s40_zAt : Nat → SliceD
  | 0 => (dup64 0xaaaaaaaaaaaaaaaa,7,[1,3,4,2,5])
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
noncomputable def s40_t : FTabs := ⟨1, s40_cutAt, [(25,33554432),(6,64),(45,0x200000000000),(51,0x8000000000000),(7,128),(14,16384),(22,4194304),(27,0x8000000),(29,0x20000000),(38,0x4000000000)], 0, s40_kwAt, 0, s40_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_W : FTabsP true s40_R s40_T s40_t :=
  ⟨cutsGoodF s40_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s40_T (s40_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s40_T (s40_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s40_st6 (_ : Nat) : List Nat := []
theorem s40_I6 : LevelNF true s40_T 6 0 s40_st6 := by intro j hj; omega
noncomputable def s40_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,39)]
noncomputable def s40_st7 (i : Nat) : List Nat := getW swAt (s40_stT7.get (0,0) i)
noncomputable def s40_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s40_h7 (i : Nat) : List Nat := s40_hT7.get [] i
noncomputable def s40_chk7 (j : Nat) : Bool := stOKF true s40_T s40_t 6 0 s40_st6 (s40_st7 j) (s40_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s40_C7 : sp s40_chk7 1 0 := span_ok (by decide +kernel)
theorem s40_I7 : LevelNF true s40_T 7 1 s40_st7 := levelStepF s40_B s40_W s40_I6 s40_C7
theorem s40_L : LowN true s40_R s40_T 8 := lowSearchF s40_B s40_I7 (by omega) (by decide +kernel)

def s93_T : Nat := dup64 0xeac8e0c0eac0c0c0
def s93_R : List Nat := [0, 1, 2, 3, 4, 5]
def s93_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,17,25),(4,9,25),(5,13,45)]
theorem s93_B : baseOK s93_T s93_R s93_E = true := by decide +kernel
theorem s93_L : LowN false s93_R s93_T 8 := lower_down s40_L

def s83_T : Nat := dup64 0xeac8eac8eac8eac8
def s83_R : List Nat := [0, 1, 2, 3]
def s83_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s83_B : baseOK s83_T s83_R s83_E = true := by decide +kernel
theorem s83_L : LowN false s83_R s83_T 4 := lower_down s30_L

def s103_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s103_R : List Nat := [0, 1, 2, 3, 4]
def s103_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s103_B : baseOK s103_T s103_R s103_E = true := by decide +kernel
theorem s103_L : LowN false s103_R s103_T 7 := lower_down s50_L

def s86_T : Nat := dup64 0xfeeefaeafeeefaea
def s86_R : List Nat := [0, 1, 2, 3, 4]
def s86_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s86_B : baseOK s86_T s86_R s86_E = true := by decide +kernel
theorem s86_L : LowN false s86_R s86_T 5 := lower_down s33_L

def s35_T : Nat := dup64 0xeaa8a8a8c8888888
def s35_R : List Nat := [0, 1, 2, 3, 4, 5]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,26,30),(3,22,30),(4,14,30),(5,5,37)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_S0 : SliceN true s35_R s35_T (dup64 0xff00ff00ff00ff00,7,[0, 1, 2, 4, 5]) := mkSlice (w:=8) s35_B s29_B s29_L (by decide +kernel)
def s35_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,7,[0,1,2,4,5])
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
noncomputable def s35_t : FTabs := ⟨1, s35_cutAt, [(30,0x40000000),(3,8),(37,0x2000000000),(57,0x200000000000000),(7,128),(11,2048),(19,524288),(35,0x800000000),(45,0x200000000000),(53,0x20000000000000)], 0, s35_kwAt, 0, s35_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_W : FTabsP true s35_R s35_T s35_t :=
  ⟨cutsGoodF s35_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s35_T (s35_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s35_T (s35_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s35_st6 (_ : Nat) : List Nat := []
theorem s35_I6 : LevelNF true s35_T 6 0 s35_st6 := by intro j hj; omega
noncomputable def s35_stT7 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,39)]
noncomputable def s35_st7 (i : Nat) : List Nat := getW swAt (s35_stT7.get (0,0) i)
noncomputable def s35_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s35_h7 (i : Nat) : List Nat := s35_hT7.get [] i
noncomputable def s35_chk7 (j : Nat) : Bool := stOKF true s35_T s35_t 6 0 s35_st6 (s35_st7 j) (s35_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s35_C7 : sp s35_chk7 1 0 := span_ok (by decide +kernel)
theorem s35_I7 : LevelNF true s35_T 7 1 s35_st7 := levelStepF s35_B s35_W s35_I6 s35_C7
theorem s35_L : LowN true s35_R s35_T 8 := lowSearchF s35_B s35_I7 (by omega) (by decide +kernel)

def s88_T : Nat := dup64 0xeaa8a8a8c8888888
def s88_R : List Nat := [0, 1, 2, 3, 4, 5]
def s88_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,26,30),(3,22,30),(4,14,30),(5,5,37)]
theorem s88_B : baseOK s88_T s88_R s88_E = true := by decide +kernel
theorem s88_L : LowN false s88_R s88_T 8 := lower_down s35_L

def s90_T : Nat := dup64 0xeaa8a8a8eaa8a8a8
def s90_R : List Nat := [0, 1, 2, 3, 4]
def s90_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
theorem s90_B : baseOK s90_T s90_R s90_E = true := by decide +kernel
theorem s90_L : LowN false s90_R s90_T 7 := lower_down s37_L

def s53_T : Nat := mk128 0xeeeaeac8eee0eac0 0xeaeaeac0eac0eac0
def s53_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s53_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,33,49),(5,17,49),(6,21,85)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_S0 : SliceN false s53_R s53_T (dup64 0xc0c0c0c0c0c0c0c,7,[0, 3, 4, 6, 5]) := mkSlice (w:=2) s53_B s82_B s82_L (by decide +kernel)
theorem s53_S1 : SliceN false s53_R s53_T (dup64 0xaa00aa00aa00aa,7,[1, 4, 5, 2, 6]) := mkSlice (w:=1) s53_B s55_B s55_L (by decide +kernel)
theorem s53_S2 : SliceN false s53_R s53_T (dup64 0xc0c0c0c00000000,6,[0, 3, 4, 6]) := mkSlice (w:=34) s53_B s84_B s84_L (by decide +kernel)
theorem s53_S3 : SliceN false s53_R s53_T (dup64 0xffff0000ffff0000,8,[0, 1, 2, 3, 6, 5]) := mkSlice (w:=16) s53_B s98_B s98_L (by decide +kernel)
theorem s53_S4 : SliceN false s53_R s53_T (mk128 0xffffffff 0,7,[0, 1, 2, 3, 4]) := mkSlice (w:=64) s53_B s55_B s55_L (by decide +kernel)
theorem s53_S5 : SliceN false s53_R s53_T (dup64 0xffff0000ffff,6,[0, 1, 2, 3, 5, 6]) := mkSlice (w:=0) s53_B s97_B s97_L (by decide +kernel)
theorem s53_S6 : SliceN false s53_R s53_T (dup64 0xffff00000000,5,[0, 1, 2, 3, 6]) := mkSlice (w:=32) s53_B s94_B s94_L (by decide +kernel)
theorem s53_S7 : SliceN false s53_R s53_T (dup64 0xcccccccccccccccc,8,[2, 0, 3, 4, 6, 5]) := mkSlice (w:=2) s53_B s81_B s81_L (by decide +kernel)
theorem s53_S8 : SliceN false s53_R s53_T (dup64 0xaaaaaaaaaaaaaaaa,8,[3, 1, 4, 5, 2, 6]) := mkSlice (w:=1) s53_B s54_B s54_L (by decide +kernel)
theorem s53_S9 : SliceN false s53_R s53_T (mk128 0xf0f0f0f0f0f0f0f 0,7,[0, 3, 1, 4, 5]) := mkSlice (w:=64) s53_B s82_B s82_L (by decide +kernel)
theorem s53_S10 : SliceN false s53_R s53_T (dup64 0xffffffff,8,[0, 1, 2, 3, 4, 6]) := mkSlice (w:=0) s53_B s101_B s101_L (by decide +kernel)
theorem s53_S11 : SliceN false s53_R s53_T (dup64 0xcccccccc00000000,7,[2, 0, 3, 4, 6]) := mkSlice (w:=34) s53_B s87_B s87_L (by decide +kernel)
theorem s53_S12 : SliceN false s53_R s53_T (mk128 0xffffffffffffffff 0,9,[0, 1, 2, 3, 4, 5]) := mkSlice (w:=64) s53_B s105_B s105_L (by decide +kernel)
theorem s53_S13 : SliceN false s53_R s53_T (dup64 0xffff0000,7,[0, 1, 2, 3, 6]) := mkSlice (w:=16) s53_B s55_B s55_L (by decide +kernel)
theorem s53_S14 : SliceN false s53_R s53_T (mk128 0xffff0000ffff 0,5,[0, 1, 2, 3, 5]) := mkSlice (w:=64) s53_B s94_B s94_L (by decide +kernel)
theorem s53_S15 : SliceN false s53_R s53_T (dup64 0xf0f00000f0f0000,5,[0, 3, 1, 6, 5]) := mkSlice (w:=16) s53_B s89_B s89_L (by decide +kernel)
theorem s53_S16 : SliceN false s53_R s53_T (dup64 0xff000000ff0000,5,[0, 2, 1, 5, 6]) := mkSlice (w:=16) s53_B s94_B s94_L (by decide +kernel)
theorem s53_S17 : SliceN false s53_R s53_T (mk128 0xffff0000ffff0000 0,5,[0, 1, 2, 3, 5]) := mkSlice (w:=80) s53_B s100_B s100_L (by decide +kernel)
theorem s53_S18 : SliceN false s53_R s53_T (dup64 0xff00ff00ff00ff,8,[0, 1, 2, 4, 5, 6]) := mkSlice (w:=0) s53_B s93_B s93_L (by decide +kernel)
theorem s53_S19 : SliceN false s53_R s53_T (mk128 0xff000000ff0000 0,4,[0, 2, 1, 5]) := mkSlice (w:=80) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S20 : SliceN false s53_R s53_T (mk128 0xff00ff00000000 0,4,[0, 1, 2, 4]) := mkSlice (w:=96) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S21 : SliceN false s53_R s53_T (mk128 0xffffffff00000000 0,7,[0, 1, 2, 3, 4]) := mkSlice (w:=96) s53_B s103_B s103_L (by decide +kernel)
theorem s53_S22 : SliceN false s53_R s53_T (dup64 0xcccc0000cccc0000,5,[2, 0, 3, 6, 5]) := mkSlice (w:=18) s53_B s86_B s86_L (by decide +kernel)
theorem s53_S23 : SliceN false s53_R s53_T (dup64 0xf0f0f0f0f0f0f0f,8,[0, 3, 4, 1, 6, 5]) := mkSlice (w:=0) s53_B s88_B s88_L (by decide +kernel)
theorem s53_S24 : SliceN false s53_R s53_T (mk128 0xf0f0f0f00000000 0,6,[0, 1, 3, 4]) := mkSlice (w:=96) s53_B s84_B s84_L (by decide +kernel)
theorem s53_S25 : SliceN false s53_R s53_T (dup64 0xc0c00000c0c0000,4,[0, 3, 6, 5]) := mkSlice (w:=18) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S26 : SliceN false s53_R s53_T (mk128 0xf0f00000f0f0000 0,4,[0, 3, 1, 5]) := mkSlice (w:=80) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S27 : SliceN false s53_R s53_T (mk128 0xffff00000000 0,4,[0, 1, 2, 3]) := mkSlice (w:=96) s53_B s83_B s83_L (by decide +kernel)
theorem s53_S28 : SliceN false s53_R s53_T (dup64 0xf0f0f0f00000000,7,[0, 3, 4, 1, 6]) := mkSlice (w:=32) s53_B s90_B s90_L (by decide +kernel)
theorem s53_S29 : SliceN false s53_R s53_T (mk128 0xcccccccccccccccc 0,5,[2, 0, 3, 4, 5]) := mkSlice (w:=66) s53_B s86_B s86_L (by decide +kernel)
theorem s53_S30 : SliceN false s53_R s53_T (mk128 0xc0c0c0c0c0c0c0c 0,4,[0, 3, 4, 5]) := mkSlice (w:=66) s53_B s83_B s83_L (by decide +kernel)
def s53_zAt : Nat → SliceD
  | 0 => (dup64 0xc0c0c0c0c0c0c0c,7,[0,3,4,6,5])
  | 1 => (dup64 0xaa00aa00aa00aa,7,[1,4,5,2,6])
  | 2 => (dup64 0xc0c0c0c00000000,6,[0,3,4,6])
  | 3 => (dup64 0xffff0000ffff0000,8,[0,1,2,3,6,5])
  | 4 => (mk128 0xffffffff 0,7,[0,1,2,3,4])
  | 5 => (dup64 0xffff0000ffff,6,[0,1,2,3,5,6])
  | 6 => (dup64 0xffff00000000,5,[0,1,2,3,6])
  | 7 => (dup64 0xcccccccccccccccc,8,[2,0,3,4,6,5])
  | 8 => (dup64 0xaaaaaaaaaaaaaaaa,8,[3,1,4,5,2,6])
  | 9 => (mk128 0xf0f0f0f0f0f0f0f 0,7,[0,3,1,4,5])
  | 10 => (dup64 0xffffffff,8,[0,1,2,3,4,6])
  | 11 => (dup64 0xcccccccc00000000,7,[2,0,3,4,6])
  | 12 => (mk128 0xffffffffffffffff 0,9,[0,1,2,3,4,5])
  | 13 => (dup64 0xffff0000,7,[0,1,2,3,6])
  | 14 => (mk128 0xffff0000ffff 0,5,[0,1,2,3,5])
  | 15 => (dup64 0xf0f00000f0f0000,5,[0,3,1,6,5])
  | 16 => (dup64 0xff000000ff0000,5,[0,2,1,5,6])
  | 17 => (mk128 0xffff0000ffff0000 0,5,[0,1,2,3,5])
  | 18 => (dup64 0xff00ff00ff00ff,8,[0,1,2,4,5,6])
  | 19 => (mk128 0xff000000ff0000 0,4,[0,2,1,5])
  | 20 => (mk128 0xff00ff00000000 0,4,[0,1,2,4])
  | 21 => (mk128 0xffffffff00000000 0,7,[0,1,2,3,4])
  | 22 => (dup64 0xcccc0000cccc0000,5,[2,0,3,6,5])
  | 23 => (dup64 0xf0f0f0f0f0f0f0f,8,[0,3,4,1,6,5])
  | 24 => (mk128 0xf0f0f0f00000000 0,6,[0,1,3,4])
  | 25 => (dup64 0xc0c00000c0c0000,4,[0,3,6,5])
  | 26 => (mk128 0xf0f00000f0f0000 0,4,[0,3,1,5])
  | 27 => (mk128 0xffff00000000 0,4,[0,1,2,3])
  | 28 => (dup64 0xf0f0f0f00000000,7,[0,3,4,1,6])
  | 29 => (mk128 0xcccccccccccccccc 0,5,[2,0,3,4,5])
  | 30 => (mk128 0xc0c0c0c0c0c0c0c 0,4,[0,3,4,5])
  | _ => (0,0,[])
theorem s53_Y : ∀ i < 31, SliceN false s53_R s53_T (s53_zAt i) := by
  intro i hi; interval_cases i
  · exact s53_S0
  · exact s53_S1
  · exact s53_S2
  · exact s53_S3
  · exact s53_S4
  · exact s53_S5
  · exact s53_S6
  · exact s53_S7
  · exact s53_S8
  · exact s53_S9
  · exact s53_S10
  · exact s53_S11
  · exact s53_S12
  · exact s53_S13
  · exact s53_S14
  · exact s53_S15
  · exact s53_S16
  · exact s53_S17
  · exact s53_S18
  · exact s53_S19
  · exact s53_S20
  · exact s53_S21
  · exact s53_S22
  · exact s53_S23
  · exact s53_S24
  · exact s53_S25
  · exact s53_S26
  · exact s53_S27
  · exact s53_S28
  · exact s53_S29
  · exact s53_S30
noncomputable def s53_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (TN (
  TL [(0,[]),(1,[(1,0,3)]),(2,[]),(3,[(0,0,1)]),(4,[]),(5,[]),(1,[(1,0,3),(0,5,4)]),(0,[(0,0,2)])]) (
  TL [(13,[(1,1,2)]),(4,[(1,1,2)]),(4,[(1,0,3)]),(12,[(1,0,3),(0,6,1)]),(0,[(1,0,1),(0,5,2)]),(1,[(1,0,1),(0,5,2)]),(11,[(1,1,2),(0,5,3)]),(11,[(1,1,2),(0,5,4)])])) (TN (
  TL [(4,[(1,0,1)]),(1,[(1,1,4),(0,5,2)]),(1,[(0,1,3)]),(23,[(0,1,2)]),(9,[(0,0,3)]),(1,[(1,2,3)]),(10,[(0,0,2)]),(13,[(0,0,2)])]) (
  TL [(4,[(1,0,2)]),(4,[(1,1,3)]),(4,[(0,1,4)]),(13,[(1,2,4)]),(13,[(1,3,4),(0,5,0)]),(4,[(1,3,4),(0,5,0)]),(1,[(1,0,4)]),(1,[(0,1,4),(1,5,0)])]))) (TN (TN (
  TL [(11,[(0,1,4),(1,5,2)]),(11,[(0,1,4),(1,5,3)]),(13,[]),(1,[(1,0,2)]),(3,[(0,0,4)]),(3,[(0,1,4)]),(1,[(0,0,3)]),(0,[(0,0,1)])]) (
  TL [(1,[(0,0,4),(1,5,1)]),(10,[(1,2,3)]),(28,[(1,0,2),(0,5,1)]),(24,[(1,0,3)]),(12,[(1,0,4)]),(12,[(1,0,4),(0,6,3)]),(13,[(0,1,4)]),(12,[(1,0,4),(0,6,1)])])) (TN (
  TL [(1,[(1,0,1),(0,5,4)]),(4,[(0,0,3),(1,5,2)]),(1,[(1,1,2)]),(1,[(1,1,2),(0,5,4)]),(13,[(0,0,3),(1,5,2)]),(28,[(0,0,1),(1,5,2)]),(12,[(0,0,3),(1,6,4)]),(12,[])]) (
  TL [(9,[(0,2,3)]),(2,[(0,2,3)]),(12,[(0,1,4),(1,3,4)]),(12,[(1,1,4),(0,6,0)]),(13,[(1,3,4)]),(21,[(1,3,4)]),(4,[(1,0,1),(0,5,3)]),(4,[(1,0,1),(0,5,4)])])))) (TN (TN (TN (
  TL [(10,[(0,0,1)]),(11,[(1,1,2)]),(12,[(0,0,1),(1,6,3)]),(1,[(0,0,1)]),(1,[(0,0,4)]),(0,[(1,0,1),(0,5,3)]),(12,[(0,0,1)]),(13,[(0,0,1)])]) (
  TL [(13,[(1,0,3),(0,5,4)]),(1,[(0,2,4)]),(8,[(1,3,5)]),(8,[(1,3,5),(0,6,2)]),(12,[(0,0,4)]),(13,[(1,0,2)]),(24,[(0,0,3)]),(11,[(0,1,3),(1,5,2)])])) (TN (
  TL [(8,[(0,2,3)]),(1,[(0,1,2)]),(10,[(1,0,2)]),(1,[(0,1,2),(1,5,3)]),(12,[(0,0,3),(1,6,1)]),(1,[(0,0,3),(1,5,1)]),(1,[(0,0,3),(1,5,2)]),(12,[(0,0,3),(1,6,2)])]) (
  TL [(9,[(0,1,3)]),(12,[(0,3,4)]),(12,[(0,3,4),(1,6,2)]),(11,[(1,2,3)]),(11,[(1,2,4)]),(0,[(0,1,3)]),(2,[(0,1,3)]),(9,[(0,1,2)])]))) (TN (TN (
  TL [(13,[(0,0,1),(1,5,4)]),(20,[]),(21,[(0,0,1)]),(9,[]),(8,[(0,2,5)]),(7,[(0,3,4)]),(11,[(0,3,4)]),(12,[(1,0,1),(0,6,3)])]) (
  TL [(13,[(1,2,3)]),(10,[(0,1,2),(1,6,3)]),(13,[(0,1,2)]),(4,[(0,1,2)]),(13,[(0,1,3)]),(13,[(0,1,2),(1,5,3)]),(13,[(1,1,2),(0,5,4)]),(13,[(1,1,3)])])) (TN (
  TL [(4,[(0,0,3),(1,5,4)]),(13,[(0,0,3),(1,5,4)]),(28,[(1,0,1),(0,5,2)]),(28,[(1,0,1)]),(9,[(1,0,1)]),(24,[(1,0,2)]),(3,[(1,0,3)]),(12,[(1,0,3)])]) (
  TL [(4,[(1,0,4),(0,5,3)]),(13,[(1,0,4)]),(4,[(1,0,4)])]))))) (TN (TN (TN (TN (
  TL [(6,[]),(7,[(0,1,4)]),(8,[(0,1,5)]),(0,[(0,0,3)]),(2,[(0,0,3)]),(9,[(0,0,2)]),(1,[]),(0,[(1,0,1)])]) (
  TL [(1,[(0,2,3)]),(8,[(1,4,5)]),(8,[(1,4,5),(0,6,1)]),(1,[(1,3,4),(0,5,0)]),(8,[(1,1,5)]),(8,[(1,1,5),(0,6,4)]),(2,[(1,0,1),(0,4,3)]),(1,[(1,3,4)])])) (TN (
  TL [(21,[]),(24,[]),(25,[]),(26,[]),(3,[(1,0,2)]),(8,[(1,2,4)]),(1,[(1,1,3)]),(27,[])]) (
  TL [(12,[(1,1,3)]),(12,[(0,1,4),(1,6,0)]),(1,[(0,0,1),(1,5,4)]),(12,[(1,3,4),(0,6,0)]),(12,[(1,3,4)]),(28,[(0,1,2)]),(28,[(1,1,2)]),(0,[(0,1,2)])]))) (TN (TN (
  TL [(2,[(0,0,1)]),(3,[(1,2,3)]),(3,[(1,2,3),(0,6,1)]),(17,[]),(18,[(0,3,4)]),(2,[(1,0,2)]),(19,[]),(4,[(0,0,1),(1,5,4)])]) (
  TL [(2,[(1,0,1)]),(1,[(1,2,3),(0,5,0)]),(10,[(1,2,3),(0,6,1)]),(1,[(1,2,3),(0,5,1)]),(1,[(1,2,3),(0,5,4)]),(4,[(1,2,3)]),(4,[(0,1,3)]),(10,[(1,2,3),(0,6,0)])])) (TN (
  TL [(12,[(0,0,3)]),(29,[]),(12,[(0,1,4)]),(10,[(0,0,3)]),(12,[(1,1,4)]),(13,[(0,0,3)]),(30,[]),(4,[(0,0,3)])]) (
  TL [(2,[(1,1,3)]),(28,[(0,1,2),(1,1,2)]),(24,[(1,2,3)]),(11,[(0,2,3)]),(2,[(0,1,2)]),(24,[(0,2,3)]),(1,[(0,2,4),(1,5,3)]),(13,[(1,0,4),(0,5,3)])])))) (TN (TN (TN (
  TL [(2,[(0,0,2)]),(14,[]),(15,[]),(16,[]),(4,[(0,0,1)]),(3,[]),(1,[(0,0,2)]),(12,[(0,0,1),(1,4,6)])]) (
  TL [(2,[(0,0,2),(1,4,1)]),(24,[(0,0,3),(1,4,2)]),(12,[(0,0,4),(1,6,3)]),(12,[(0,0,4),(1,6,1)]),(8,[(0,2,5),(1,6,1)]),(13,[(0,0,4)]),(4,[(0,0,4)]),(8,[(0,1,5),(1,6,2)])])) (TN (
  TL [(9,[(0,0,1)]),(10,[(0,0,3),(1,6,2)]),(18,[(0,2,4)]),(1,[(0,3,4)]),(1,[(0,3,4),(1,5,2)]),(24,[(0,0,2)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,5,3)])]) (
  TL [(12,[(0,1,3)]),(2,[(1,1,2)]),(12,[(1,3,4),(0,6,1)]),(12,[(1,1,3),(0,6,0)]),(12,[(0,1,4),(1,6,3)]),(13,[(1,0,1)]),(13,[(1,0,1),(0,5,3)]),(13,[(1,0,1),(0,5,4)])]))) (TN (TN (
  TL [(0,[(0,2,3)]),(1,[(0,1,4)]),(12,[(1,0,1),(0,6,4)]),(12,[(1,0,1)]),(22,[]),(8,[(1,2,5)]),(1,[(1,1,4)]),(11,[(1,3,4)])]) (
  TL [(13,[(0,2,3)]),(13,[(1,2,3),(0,5,0)]),(13,[(1,2,3),(0,5,1)]),(13,[(1,2,3),(0,5,4)]),(13,[(0,2,4),(1,5,3)]),(13,[(0,2,4)]),(13,[(0,3,4)]),(4,[(1,3,4)])])) (
  TL [(9,[(1,0,1),(0,5,2)]),(12,[(1,0,3),(0,6,4)]),(9,[(1,0,1),(0,5,3)]),(10,[(0,1,2)]),(8,[(0,1,4),(1,6,5)]),(3,[(1,0,3),(0,6,4)]),(7,[(1,1,2),(0,6,3)]),(13,[(1,0,3)])]))))
noncomputable def s53_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s53_cT.get (0,[]) i
noncomputable def s53_cutAt (i : Nat) : CutV := mkCutF false s53_zAt (s53_cAt i)
noncomputable def s53_kwT : BTree KwD := TN (TN (TN (
  TL [(49,74,48,9,33,90),(9,114,8,49,1,90),(85,26,84,9,21,90),(85,35,83,6,21,99),(85,10,84,9,83,6),(85,26,81,6,21,90),(90,5,88,6,82,9),(85,26,92,9,21,90)]) (
  TL [(9,82,24,49,33,90),(9,82,88,49,33,90),(85,35,83,6,69,49),(90,37,88,6,74,49),(85,26,84,9,81,6),(9,114,88,49,1,90),(85,74,81,6,69,90),(85,35,81,6,101,49)])) (
  TL [(49,74,48,9,35,90),(85,10,92,9,81,6),(9,114,8,99,1,90),(90,33,82,9,74,49),(90,21,82,9,26,85),(85,74,81,6,21,90),(99,21,67,49,35,85),(9,114,8,99,3,90)])) (TN (
  TL [(9,114,12,49,5,90),(9,114,24,49,17,90),(49,106,48,99,33,90),(85,58,84,49,21,90),(9,114,74,49,67,90),(85,50,84,49,81,6),(99,21,97,6,67,49),(49,106,56,99,33,90)]) (
  TL [(9,114,8,49,33,90),(9,114,8,99,33,90),(90,21,88,6,26,85),(9,82,88,99,33,90),(49,74,84,9,33,90),(85,74,84,9,83,6),(85,74,84,9,69,90),(9,83,8,99,33,90)]))
noncomputable def s53_kwAt (i : Nat) : KwD := s53_kwT.get (0,0,0,0,0,0) i
def s53_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s53_t : FTabs := ⟨243, s53_cutAt, [(6,64),(9,512),(49,0x2000000000000),(90,mk128 67108864 0),(85,mk128 2097152 0),(99,mk128 0x800000000 0)], 40, s53_kwAt, 1, s53_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s53_W : FTabsP false s53_R s53_T s53_t :=
  ⟨cutsGoodF s53_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s53_T (s53_kwAt j)) 40 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s53_T (s53_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s53_st5 (_ : Nat) : List Nat := []
theorem s53_I5 : LevelNF false s53_T 5 0 s53_st5 := by intro j hj; omega
noncomputable def s53_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002095023,150)]
noncomputable def s53_st6 (i : Nat) : List Nat := getW swAt (s53_stT6.get (0,0) i)
noncomputable def s53_hT6 : BTree (List Nat) := 
  TL [[]]
noncomputable def s53_h6 (i : Nat) : List Nat := s53_hT6.get [] i
noncomputable def s53_chk6 (j : Nat) : Bool := stOKF false s53_T s53_t 5 0 s53_st5 (s53_st6 j) (s53_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C6 : sp s53_chk6 1 0 := span_ok (by decide +kernel)
theorem s53_I6 : LevelNF false s53_T 6 1 s53_st6 := levelStepF s53_B s53_W s53_I5 s53_C6
noncomputable def s53_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x97004003002001,159752),(0x8098003002001,520339),(0x8099003002001,520339),(0x400309a002001,634888),(0x801004b002001,520231),(0x9c00404b002001,520231),(0x800404b002001,520349),(0x409e04b002001,159752)]) (
  TL [(0x40030020910ea,520200),(0x40030020910eb,520200),(0x80040030ec001,520231),(0x30020ee0ed095,32772),(0x40030020ed018,159946),(0x40030020ed095,32970),(0xef010003002001,520231),(0x80100030f0001,520231)])) (
  TL [(0xb0004003002001,806920),(0xb0004003002001,159942),(0x80b0003002001,159932),(0xc7004003002001,159752),(0x5600300205a001,520339),(0xc8056003002001,520339),(0xc9056003002001,520339),(0xca056003002001,520339)])) (TN (TN (
  TL [(0xb0004003002001,159900),(0x33004003002001,520349),(0xb2004003002001,520200),(0xb0004003002001,643080),(0xb3004003002001,520231),(0xb4004003002001,520200),(0xb5004003002001,159752),(0x40b6003002001,159752)]) (
  TL [(0x8004103002001,520231),(0x104004003002001,159752)])) (
  TL [(0x8030003002001,520351),(0x8004003002001,520409),(0x8004003002001,651474),(0x80040030da001,520231),(0x80040db002001,159954),(0x8004003002001,901330),(0x80040030da001,159954),(0x80040030dd001,520231)]))) (TN (TN (TN (
  TL [(0x800404b002001,520359),(0x800404b002001,688167),(0x12010003002001,520231),(0x12004003002001,520349),(0x409e003002001,159762),(0x120a9003002001,520231),(0x12004003002001,520351),(0x80830aa002001,520231)]) (
  TL [(0x409e003002001,1019912),(0xfa004003002001,159752),(0x80fb003002001,159909),(0x40030020ee001,0x270080fc),(0x40030020ee001,0x270080fd),(0x30020ee001095,0x80ca004),(0x5d08b003002001,520339),(0xbc08b003002001,520231)])) (
  TL [(0x4003002095023,520393),(0x4003002095023,520399),(0x4003002095023,520394),(0x80d0003002001,520231),(0x8010003002001,520401),(0x8010003002001,159954),(0x8030003002001,520349),(0x8004003002001,520403)])) (TN (
  TL [(0xb0004003002001,671752),(0xba004003002001,159752),(0x33004003002001,520351),(0xbb004003002001,520200),(0xb0004003002001,651272),(0xbc033003002001,520231),(0x33004003002001,688167),(0x330040bd002001,520231)]) (
  TL [(0x409e003002001,32993),(0x6a0e1003002001,520200),(0xe30e1003002001,520200),(0xe10040030020a6,520200),(0xe10040030dd001,520200),(0xe1004003002001,520414),(0xe1004003002001,32991),(0x160e1003002001,520200)])))) (TN (TN (TN (TN (
  TL [(0x800404b002001,520351),(0xa000404b002001,520231),(0x800404b002001,520353),(0x40a204b002001,159752),(0x80040a3002001,520231),(0x800404b002001,520356),(0x800404b002001,159909),(0x800404b0020a6,520231)]) (
  TL [(0xf1010003002001,520231),(0xf2010003002001,520200),(0xf3010003002001,159752),(0xf4004003002001,520200),(0xf5004003002001,159752),(0xf609e003002001,159752),(0xf709e003002001,159748),(0xf809e003002001,32772)])) (
  TL [(0x80cb003002001,520339),(0x40030020950cc,520200),(0x30cd002001091,0x7f008004),(0x300205a095023,520196),(0x40030cd002001,159946),(0x4003002095023,520392),(0x80040ce002001,520231),(0x80040ce002001,520339)])) (TN (
  TL [(0x409e003002001,159795),(0x409e003002001,32943),(0x40b7003002001,159752),(0x330040b8002001,520231),(0xb00040b8002001,159752),(0x33004003002001,520356),(0x33004003002001,159909),(0xb9004003002001,159752)]) (
  TL [(0xde004003002001,520231),(0xdf004003002001,159752),(0x100e0002001091,520200),(0x40030dd001091,520200),(0x4003002001091,520414),(0x4003002001091,32991),(0x100e1003002001,520200),(0xe2004003002001,520200)]))) (TN (TN (TN (
  TL [(0x40ab003002001,159752),(0x80040ac002001,520231),(0x8004003002001,159917),(0x40030020ae020,520200),(0x10033003002001,520231),(0x100af003002001,520200),(0x100b0003002001,159752),(0xb1004003002001,520231)]) (
  TL [(0x40030020950fe,520200),(0xff004003002001,520231),(0x100004003002001,159752),(0x101004003002001,520200),(0x40ce002001095,520200),(0xc0003002001095,520200),(0x4003002001095,614408),(0x4102002001095,520200)])) (
  TL [(0x8004003002001,643282),(0x80d4003002001,520231),(0x8004003002001,520405),(0x8004003002001,159958),(0x40d7003002001,159752),(0x3009e003002001,159752),(0x409e003002001,856072),(0x40d8003002001,159752)])) (TN (
  TL [(0x33004003002001,520382),(0x33004003002001,159935),(0xc0033003002001,520231),(0x33004003002001,790567),(0x80040030c2001,520231),(0xb00040c3002001,159752),(0xb0004003002001,802824),(0xb00040030c2001,159752)]) (
  TL [(0xe4004003002001,520200),(0x80e1003002001,520421),(0x830040e6002001,520200),(0xe2010003002001,520200),(0x400202b091007,520200),(0x40030e7002001,520200),(0xe8004003002001,520200),(0x40030020910e9,520200)]))))
noncomputable def s53_st7 (i : Nat) : List Nat := getW swAt (s53_stT7.get (0,0) i)
noncomputable def s53_hT7 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[7],[5],[5,4102291],[0x4203d041],[167975],[352284],[168023],[7]]) (
  TL [[376873],[0xc60c500303a,0xfaa23803ed981,4118927],[140,4102291],[0xd002003,0xfa232803ea181,4104398],[0x3a018004002,0xfa671c03e98c6,0xfb464003ea08d],[0x3a04a002,0xfe021403f9184,4104333],[0x6601b0b6],[692263]])) (
  TL [[516162],[0x88094076],[536658,0xfc423c03ec18e],[100],[0x99002009],[0x9a099002],[0x99052002009],[0x109a03a002050009,5,4133002]])) (TN (TN (
  TL [[90198],[36951],[73731],[87],[471126],[356355],[0x7601607d,4098248],[7]]) (
  TL [[84],[100]])) (
  TL [[0x4b03205d01b],[0x5d02e00301b],[0xa404b01b05d],[0x4b02f08b02c],[0x2f03d08e01b],[0xa404b01b05d],[0x4b02f08b02c],[0xab0a90aa]]))) (TN (TN (TN (
  TL [[0x3205d029],[114788],[0x6601b027],[0x3201b057],[7],[0x6604b05c01b],[0x3204b05d01b],[0x29059027,0xfb833c03ed98c]]) (
  TL [[249986,4102547],[97],[114785],[0x30d10bc001],[0x30d10bc001],[450563,0xfcc43003e890b],[0xea043002009],[0x1a0ea0060090b1,4151427]])) (
  TL [[0x19003002009],[0x6300206e,0xfd435003ea08d,10242324],[0x3a050097009002,0xfac22803f6189,4141198],[0xa301b027],[3,4098448],[0xa401b027],[0x3201b057],[356355]])) (TN (
  TL [[548995],[483459],[0x905008507305d],[0x74003012],[380950],[0x1a006080052009],[36964],[471136]]) (
  TL [[0xb7003007],[33574932],[0x18005015,4102292],[0x10090ba012046003,50],[766122,0xfa634803e9988],[172,0xfa674003e9886],[770221,0xfc074803e9886,4102355],[0x2005074043003,4102288]])))) (TN (TN (TN (TN (
  TL [[0x2903205d028],[352284],[168023],[7],[393244],[114778],[114785],[286761,4110482]]) (
  TL [[471079],[475139],[483367],[12375,4102608],[7],[7],[7],[28675]])) (
  TL [[84213769,4098186],[0x50009003,4098190],[50339845,4141339],[0x9019003002,4104582],[0x506f00406a,0xfcc64c03f3085],[0x9700201906e003,4108679],[36948],[84]])) (TN (
  TL [[7],[28675],[7],[471136],[90208],[548992],[97],[97]]) (
  TL [[0x90730ac],[0xae0ad076],[0x4a0b2003,4102595],[700586,4102593],[172,4102283],[712877,0xfa622c03f69c4],[0x18074005027003],[0xb6003057,4102344]]))) (TN (TN (TN (
  TL [[7],[393244],[0x4c06101c],[204841,4129160],[471079],[475139],[483367],[86]]) (
  TL [[0x97002003],[0x90730ac],[708726,4112532],[0x7400305d012,0xfc024803ef9d0,4128915],[0x9019054,0xfbe32803ef8c7],[0x9099052005070,0xfae70803e98c1],[0x6e0a4018064,0xfd232809c4909],[0xd0ef04a,0xfac32403e98c4,4108436]])) (
  TL [[110679],[0xa301b027],[356355],[0x2c01b02f07d],[7],[7],[28675],[7]])) (TN (
  TL [[548992],[97],[0x1a006080052009],[36964],[0x8c01608b079,4126867],[0x7608e016],[380950],[0x8f01608c08b,0xfbe34803e8988]]) (
  TL [[0xbd0a900305d074,0xfc024c03f0092],[0x20050c003a,0xfaa23c03ea88a,4106385],[356355,4102339],[745475,0xfa632003ea082],[0x5e027002003029],[0xa9003057,4102342],[50815069,0xfda24803f688a,4155539],[0x290ba003043]]))))
noncomputable def s53_h7 (i : Nat) : List Nat := s53_hT7.get [] i
noncomputable def s53_chk7 (j : Nat) : Bool := stOKF false s53_T s53_t 6 1 s53_st6 (s53_st7 j) (s53_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C7_0 : sp s53_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C7_1 : sp s53_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C7_2 : sp s53_chk7 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C7_3 : sp s53_chk7 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C7_4 : sp s53_chk7 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C7_5 : sp s53_chk7 2 160 := span_ok (by decide +kernel)
private theorem s53_C7 : sp s53_chk7 162 0 := (range_split s53_C7_0 (range_split s53_C7_1 (range_split s53_C7_2 (range_split s53_C7_3 (range_split s53_C7_4 s53_C7_5)))))
theorem s53_I7 : LevelNF false s53_T 7 162 s53_st7 := levelStepF s53_B s53_W s53_I6 s53_C7
noncomputable def s53_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (TN (TN (
  TL [(0x105003002001091,0x7f008004),(0x83004105002001,0x7f027008),(0x106004003002001,0x7f027008),(0x4107003002001,0x7f027008),(0x4108003002001,0x7f027008),(0x83028003002001,0x7f027008),(0x109004003002001,0x7f027008),(0x10a004003002001,0x7f027008)]) (
  TL [(0x40030020011d3,0x7f027008),(0x40030020011d4,0x7f027008),(0x40030021d5001,0x7f027008),(0x1d6004003002001,0x7f027008),(0xca00400315b001,0x7f027008),(0xca1d7003002001,0x7f027008),(0x40030020011d8,0x7f027008),(0x40030021d9001,0x7f027008)])) (
  TL [(0x4021003002001,0x7f0d1008),(0x4021003002001,0x270d2008),(0x416c003002001,0x7f027008),(0x400300216d001,0x7f027008),(0x300030020ee001,0x7f027008),(0x40030020ee001,0x270d2008),(0x8004003002001,0x7f09f024),(0x30003129002001,0x7f027008)])) (TN (
  TL [(0x400300205a001,0x7f027033),(0x400300205a001,0x270080b0),(0x4d0040b8002001,0x7f027008),(0x33004003002001,0x7f027049),(0x143004003002001,0x7f027008),(0xb0004003002001,0x27049008),(0x4d004003002001,0x7f0a4008),(0x4d004003002001,0x270a5008)]) (
  TL [(0x9e194003002001,0x27008004),(0x409e003002001,0x27199008),(0x5309e003002001,0x27008004),(0x409e003002001,0x2705d008),(0x419a003002001,0x7f027008),(0x419b003002001,0x7f027008),(0x419c003002001,0x7f027008),(0x8004003002001,0x7f02719d)]))) (TN (TN (
  TL [(0x412a003002001,0x7f027008),(0x412b003002001,0x7f027008),(0x404b002125001,0x7f027008),(0x412c04b002001,0x7f027008),(0x404b00205a001,0x7f027008),(0x800404b002001,0x7f027049),(0x404b00212d001,0x7f027008),(0x800404b002001,0x7f12e027)]) (
  TL [(0x4003002001091,0x7f008137),(0x4003002001091,0x7f008016),(0x417d003002001,520200),(0x4003002001091,0x7f0080a9),(0x4003002001091,0x7f16a008),(0x4003002001091,0x7f0e5008),(0x40030020010ed,0x7f027110),(0x400300217e001,0x7f027008)])) (TN (
  TL [(0x4158003002001,0x7f027008),(0x4088003002001,0x7f093008),(0x56003002001023,0x7f093008),(0x4003002159001,0x7f027008),(0x400300205a001,0x7f027056),(0x56004003002001,0x7f0270c8),(0x8056003002001,0x7f093027),(0x8056003002001,520339)]) (
  TL [(0x40030020ee001,0x27166008),(0x1bc004003002001,0x7f027008),(0x40030020ee001,0x7f027008035),(0x30020ee001018,0x7f027008004),(0x40030021bd001,0x7f027008),(0x40030020ee001,0x2705d0ca),(0x40030020ee001,0x2718b008),(0x30020ee001095,0x7f008004)])))) (TN (TN (TN (
  TL [(0x8004003002001,0x7f02711a),(0xca003043002001,0x7f027008),(0x400311b002001,0x7f027008),(0x400300a002001,0x7f0270ca),(0x300a11b002001,0x7f027004),(0x400309a002001,0x270080ca),(0x309a11b002001,0x27008004),(0x400309a002001,0x2711c008)]) (
  TL [(0x40030020ee001,0x7f0080e1),(0x4003176002001,0x7f0080e1),(0xe1004003002001,0x7f008171),(0x4003126002001,0x7f0080e1),(0x4003129002001,0x7f0080e1),(0x177004003002001,0x7f0080e1),(0x178004003002001,0x7f0080e1),(0xe1004003002001,0x7f0080ca)])) (TN (
  TL [(0x33004003002001,0x7f0270ca),(0x4003002141001,0x7f027033),(0x33004003002001,0x7f027149),(0x400314a002001,0x7f027033),(0x33004003002001,0x7f027147),(0x14b004003002001,0x7f027033),(0x33004003002001,0x7f14c027),(0x148004003002001,0x7f027033)]) (
  TL [(0x1aa004003002001,0x7f027008),(0x1ab004003002001,0x7f027008),(0x4196003002001,0x270a5008),(0x8004003002001,0x7f0271ac),(0x4003002001187,0x270a5008),(0x8004003002001,0x271ad0a5),(0x41ae003002001,0x270a5008),(0x8004003002001,0x271ac0a5)]))) (TN (TN (
  TL [(0x4003002001020,0x270a5008),(0x4003136002001,0x7f027008),(0x3002115001020,0x7f027008),(0x8b003002001020,0x7f027008),(0x137003002001020,0x7f027008),(0x4138003002001,0x7f027008),(0x16003002001020,0x7f027008),(0x4139003002001,0x7f027008)]) (
  TL [(0x40030020ed018,0x7f027008),(0x40030020010ed,0x2705d0ca),(0x40030020010ed,0x2718b008),(0x40030020ed095,520200),(0x40030020010ed,0x930080ca),(0x40030020010ed,0x2716a008),(0x400300200118c,0x7f027008),(0x10053003002001,0x7f027008)])) (TN (
  TL [(0x3002162001023,0x7f027004),(0x300205a001023,0x7f093004),(0x4003002001163,0x7f027008),(0x4003002001023,0x7f027164),(0x40030cd002001,0x7f027008),(0x30020ee001023,0x270ca004),(0x4003002001165,0x7f027008),(0x4003002001023,0x7f02708b)]) (
  TL [(0x8004003002001,0x7f1280bc),(0x8004003002001,0x7f0271c7),(0x40030020010ea,0x7f027008),(0x80a9003002001,0x7f02705d),(0x1c8004003002001,0x7f027008),(0x40030020010ae,520200),(0x4053003002001,0x7f09f008),(0x8004003002001,0x7f09f05d)]))))) (TN (TN (TN (TN (
  TL [(0x400300200101a,0x7f027110),(0x4111003002001,0x7f027008),(0x99004003002001,0x7f027008),(0x4003002001112,0x7f027110),(0x3002001091112,0x7f008004),(0x4003002001112,0x7f093008),(0x4003002001112,0x270080ca),(0x4003002001085,0x7f027008)]) (
  TL [(0x4003002172001,0x7f027008),(0xe1004003002001,0x7f12e008),(0xe1004003002001,0x7f128008),(0x4003002091007,0x7f027008),(0x4003173002001,0x7f0080e1),(0x40e0003002001,0x7f0080e1),(0xe000202b001091,0x7f008004),(0x3002174001091,0x7f008004)])) (TN (
  TL [(0x4003126002001,0x270080b0),(0x33004003002001,0x7f0270c8),(0x145004003002001,0x7f027008),(0xb0004003002001,0x270c8008),(0x4003127002001,0x7f027033),(0x4003127002001,0x270080b0),(0x33004003002001,0x7f128027),(0x146004003002001,0x7f027008)]) (
  TL [(0x40030020011a2,0x7f027008),(0x1a3004003002001,0x7f027008),(0x41a4003002001,0x7f027008),(0x4161003002001,0x7f02705d),(0x40030020011a5,0x7f027008),(0x8306a003002001,0x7f027008),(0x6a004003002001,0x7f093008),(0x1a6004003002001,0x7f027008)]))) (TN (TN (
  TL [(0xca00404b002001,0x7f027008),(0x800404b002001,0x7f027134),(0x400300202b001,0x7f027012),(0x4021003002001,0x7f027012),(0x40030020ee001,0x7f027012),(0x4003129002001,0x7f027012),(0x40030aa002001,0x7f027008),(0x10003002001020,0x7f027008)]) (
  TL [(0x400315b0010ed,0x7f027008),(0x4003002001184,0x7f027008),(0x9e0030020010ed,0x27008004),(0x4003002001185,0x7f027008),(0x40030020010ed,0x2700817b),(0x4003186002001,0x7f027008),(0x30021620010ed,0x27008004),(0x4003002001187,0x7f027008)])) (TN (
  TL [(0x40030020010cc,0x7f093008),(0x205a001091023,0x7f004003),(0x20ee001091023,0x7f008004003),(0x3002001091023,0x7f0ca004),(0x20ee0010ed023,0x27008004003),(0x30020010ed023,0x270ca004),(0x400315d002001,0x7f027008),(0x10003002001023,0x7f027008)]) (
  TL [(0x8004003002001,0x7f0271be),(0x8083004002001,0x7f02716a),(0x8083003002001,0x7f0270e5),(0x8004003002001,0x7f0271bf),(0x40030020010e9,0x7f027008),(0x8b004003002001,0x7f027008),(0x1c0004003002001,0x7f027008),(0x40030020010fe,0x7f093008)])))) (TN (TN (TN (
  TL [(0x1e0030020ee001,0x270080ca004),(0x4121003002001,0x7f0270c8),(0x4088003002001,0x7f027008),(0x4123003002001,0x7f027008),(0x4121003002001,0x7f0270ca),(0x4122003002001,0x270080ca),(0x800401e002001,0x7f027124),(0xca00400304a001,0x7f027008)]) (
  TL [(0x300200109117a,0x7f008004),(0x14003002001091,0x7f008004),(0x9e003002001091,0x7f008004),(0x9e003002001091,32772),(0x4003002001091,0x7f008160),(0x4003002001091,0x7f00817b),(0x161003002001091,0x7f008004),(0x4003002001091,0x7f00806a)])) (TN (
  TL [(0x148004003002001,0x270080b0),(0xb0004003002001,0x27150008),(0x151004003002001,0x270080b0),(0xb0004003002001,0x152027008),(0xb0004003002001,0x27008132),(0xb0004003002001,0x133027008),(0x804d003002001,0x7f0270bc),(0x153004003002001,0x7f027008)]) (
  TL [(0x417c003002001,0x270080ca),(0x40030020011b6,0x7f027008),(0x830e3003002001,0x7f027008),(0xe3004003002001,0x7f093008),(0x1b7004003002001,0x7f027008),(0xe3004003002001,0x270080ca),(0x4003002162001,0x7f0271b8),(0x30020ee0011b9,0x7f027008004)]))) (TN (TN (
  TL [(0x8004003002001,0x7f02713e),(0x1004d003002001,0x7f027008),(0x4d004003002001,0x7f02709c),(0x4d004003002001,0x7f09d008),(0x400304e02b001,0x7f027008),(0x400300202b001,0x7f027033),(0x400300202b001,0x7f0080af),(0x400300202b001,0x270080b0)]) (
  TL [(0x8004003002001,0x7f09d05d),(0x400202b001007,0x7f027008),(0x8b00400202b001,0x7f027008),(0x191004003002001,0x7f027008),(0x3500400202b001,0x7f027008),(0x192004003002001,0x7f027008),(0x193004003002001,0x7f027008),(0x4194003002001,0x7f027008)])) (TN (
  TL [(0x4003002001023,0x7f0270c9),(0x4003002001169,0x7f093008),(0x4003002095023,0x7f093008),(0x4003002095023,520200),(0x4003002001023,0x7f0930c9),(0x4003002001023,0x7f0930ca),(0x4003002001023,0x7f02716a),(0x8010003002001,0x7f027024)]) (
  TL [(0xca004003002001,0x7f09305d),(0x8004003002001,0x7f0930bc),(0x8004003002001,0x7f09318b),(0x16a004003002001,0x7f02705d),(0x8004003002001,0x7f0271cd),(0x4003002001095,0x7f008132),(0x4003002001095,0x7f0080c9),(0x30020010951ce,0x7f008004)])))))) (TN (TN (TN (TN (TN (TN (
  TL [(0x410b003002001,0x7f027008),(0x98004003002001,0x7f027008),(0x400300200110c,0x7f027008),(0x4003002001085,0x10d027008),(0x3002001091085,0x7f008004),(0x4003002001085,0x7f093008),(0x400300200101a,0x7f10e008),(0x400300200101a,0x2710f008)]) (
  TL [(0xca1da004002001,0x7f027008),(0x40030020010eb,0x7f027008),(0x40030021db001,0x7f027008)])) (
  TL [(0x4003129002001,0x270d2008),(0x8004003002001,0x7f02716e),(0x400300216d001,0x270d2008),(0x8004003002001,0x2716f0d2),(0x4003170002001,0x270d2008),(0x8004003002001,0x2716e0d2),(0x830040e0002001,0x7f027008),(0x171004003002001,0x7f027008)])) (TN (
  TL [(0x400300212d001,0x7f027033),(0x400300212d001,0x270080b0),(0x33004003002001,0x7f12e027),(0x144004003002001,0x7f027008),(0xb0004003002001,0x12e027008),(0x40030020ee001,0x7f027033),(0x40030020ee001,0x270080b0),(0x4003126002001,0x7f027033)]) (
  TL [(0x8003002052001,0x7f0270bc),(0x8004003002001,0x7f02719e),(0x160004003002001,0x7f02705d),(0x6a004003002001,0x7f027008),(0x19f004003002001,0x7f027008),(0x17b004003002001,0x270080ca),(0x31a000205a001,0x7f027008),(0x31a100205a001,0x27008004)]))) (TN (TN (
  TL [(0x404b0020ee001,0x7f027008),(0x404b12a002001,0x7f027008),(0x800404b002001,0x7f02712f),(0x404b130002001,0x7f027008),(0x800404b002001,0x7f131027),(0x404b12b002001,0x7f027008),(0x13200404b002001,0x7f027008),(0x800404b002001,0x7f133027)]) (
  TL [(0x83004179002001,0x7f027008),(0x17f004003002001,0x7f027008),(0x4180003002001,0x7f027008),(0x4179003002001,0x270080ca),(0x4003002181001,0x7f027008),(0x40030020ee001,0x27008182),(0x183004003002001,0x7f027008),(0x182004003002001,0x270080ca)])) (TN (
  TL [(0x15a004003002001,0x7f027008),(0x56004003002001,0x7f0270ca),(0x400315b001023,0x7f027008),(0x400315b0010cc,0x7f027008),(0x415c003002001,0x7f027008),(0xcb004003002001,0x7f027008),(0x30020010910cc,0x7f008004),(0x30020ee0010cc,0x27008004)]) (
  TL [(0x40030020ee001,0x930080ca),(0x40030020ee001,0x270e5008),(0x8083003002001,0x7f09305d),(0x8b004003002001,0x7f02705d),(0x8b004003002001,0x7f093008),(0xfc004003002001,0x7f027008),(0x8b004003002001,0x7f027132),(0x8083003002001,0x7f0270bc)])))) (TN (TN (TN (
  TL [(0x11d004003002001,0x7f027008),(0x300200111e091,0x7f008004),(0x400300211f001,0x7f027008),(0x4003002120001,0x7f027008),(0x400305a02a001,0x7f027008),(0x40030ee02a001,0x7f027008),(0x12100300205a001,0x7f027004),(0x1220030020ee001,0x27008004)]) (
  TL [(0x179003002001091,0x7f008004),(0x20ee0010ed091,0x8004003),(0x30020010ed091,0x80ca004),(0x30e6002001091,0x7f008004),(0x40030e6002001,520200),(0x4003002001091,0x7f008010),(0x10003002001091,520200),(0x400202b001091,0x7f008083)])) (TN (
  TL [(0x33004003002001,0x7f027134),(0x14d004003002001,0x7f027008),(0xb0004003002001,0x270080ca),(0xb0004003002001,0x27134008),(0x4003002142001,0x270080b0),(0xb0004003002001,0x2700814e),(0x400314f002001,0x270080b0),(0xb0004003002001,0x2700814d)]) (
  TL [(0x1af004003002001,0x7f027008),(0x8004003002001,0x7f0271b0),(0x40030020ee001,0x7f027110),(0x31b10020ee001,0x7f027008),(0x31b20020ee001,0x7f027004),(0x40030020011b3,0x7f027008),(0x1b4004003002001,0x7f027008),(0x41b5003002001,0x7f027008)]))) (TN (TN (
  TL [(0x13a003002001020,0x7f027008),(0x400300211e020,0x7f027008),(0x413b003002001,0x7f027008),(0xa9003002001020,0x7f027008),(0x4003002001020,0x7f09f008),(0x8004003002001,0x7f02713c),(0x400300213d020,0x7f027008),(0x4003002001020,0xa8027008)]) (
  TL [(0x8010003002001,0x7f02705d),(0x18d004003002001,0x7f027008),(0x1000300200118c,0x7f027008),(0x18e010003002001,0x7f027008),(0x1018d003002001,0x7f027008),(0x8010003002001,0x7f02718f),(0x4003002001190,520200),(0x4053003002001,0x7f09d008)])) (TN (
  TL [(0x3002117001023,0x7f027004),(0x4003002001023,0x7f0930c8),(0x4003002001023,0x7f027166),(0x4003002001167,0x7f027008),(0x4168003002001,0x7f027008),(0x4003002001023,0x7f09f008),(0x4003002001169,0x7f027008),(0x4003002095023,0x7f027008)]) (
  TL [(0x1c9004003002001,0x7f027008),(0x40030021ca001,0x7f027008),(0xfd004003002001,0x7f027008),(0x41cb003002001,0x7f027008),(0x4003002001018,0x7f0270ca),(0x41cc003002001,0x7f027008),(0x4003002077001,0x7f093008),(0xc9004003002001,0x7f09305d)]))))) (TN (TN (TN (TN (
  TL [(0x3002001113091,0x7f008004),(0x4003002001114,0x7f027008),(0x400311500101a,0x7f027008),(0x4003002001116,0x7f027008),(0x400311700101a,0x7f027008),(0x4003002001118,0x7f027008),(0x400300201801a,0x7f027008),(0x8004003002001,0x7f027119)]) (
  TL [(0x40e0002001091,0x7f008083),(0x4003002001091,0x7f008171),(0x3002172001091,0x7f008004),(0x400300202b001,0x7f0080e1),(0x4021003002001,0x7f0080e1),(0x4003002172001,0x7f0080e1),(0xe1004003002001,0x7f008175),(0x400300205a001,0x7f0080e1)])) (TN (
  TL [(0xb0004003002001,0x128027008),(0x4d004003002001,0x7f09f008),(0x4003129002001,0x7f027033),(0x4003129002001,0x270080b0),(0x147004003002001,0x7f027008),(0x148004003002001,0x7f027008),(0x33004003002001,0x7f027132),(0x33004003002001,0x7f133027)]) (
  TL [(0x41a7003002001,0x7f027008),(0x1a8004003002001,0x7f027008),(0x4003002162001,0x7f02705d),(0x4003002162001,0x7f093008),(0x40030021a9001,0x7f027008),(0x300205a001018,0x7f027004),(0x400300205a001,0x7f09305d),(0x300205a001095,0x7f008004)]))) (TN (TN (
  TL [(0x4003002001020,0x7f02709c),(0x4003002001020,0x7f09d008),(0x8300202b001020,0x7f027008),(0x9e003002001020,0x27008004),(0x4003135002001,0x7f027008),(0x400300206b020,0x7f027008),(0x40b8002001020,0x7f027008),(0x4003002001020,0x7f0a4008)]) (
  TL [(0x40030020010ed,0x270a5008),(0x17c0030020010ed,0x27008004),(0x30020ee0010ed,0x93008004),(0x4003002001188,0x7f027008),(0x40030020010ed,0x27008137),(0x4003002001189,0x7f027008),(0x40030020010ed,0x27166008),(0x400300200118a,0x7f027008)])) (TN (
  TL [(0x4003002001023,0x7f09d008),(0x400300200115e,0x7f027008),(0x14003002001023,0x7f027004),(0x9e003002001023,0x27008004),(0x400300200115f,0x7f027008),(0x4003002023060,0x7f027008),(0x4003002001023,0x7f027160),(0x161003002001023,0x7f027004)]) (
  TL [(0x1c1004003002001,0x7f027008),(0x4003002001095,0x7f0c8008),(0x81c2004002001,0x7f0270c8),(0x8004003002001,0x7f0271c3),(0x40030020011c4,0x7f027008),(0x1c5004003002001,0x7f027008),(0x400300200111e,0x7f008132),(0x4053003002001,0x7f0271c6)])))) (TN (TN (TN (
  TL [(0x404b00202b001,0x7f027008),(0x402104b002001,0x7f027008),(0x4003002125001,0x7f027008),(0x404b126002001,0x7f027008),(0x800404b002001,0x7f0270c8),(0x404b127002001,0x7f027008),(0x800404b002001,0x7f128027),(0x404b129002001,0x7f027008)]) (
  TL [(0x3002162001091,0x7f008004),(0x17c003002001091,0x7f008004),(0x4003002001091,0x7f0080e3),(0x30020ee001091,0x80ca004),(0x4003002091007,0x7f008083),(0x4003002091007,520200),(0x3002115001091,0x7f008004),(0x4003002001091,0x7f00808b)])) (TN (
  TL [(0x4d004003002001,0xa8027008),(0x4154002001023,0x7f027008),(0x3155002001023,0x27008004),(0x88003002001091,0x7f008004),(0x4003002156001,0x7f027008),(0x83004088002001,0x7f027008),(0x8004088002001,0x7f128027),(0x157004003002001,0x7f027008)]) (
  TL [(0x40030020ee001,0x271b80ca),(0x40030021ba001,0x7f027008),(0x40030ee115001,0x7f027008),(0x40030020ee001,0x7f02700808b),(0x40030020ee001,0x27008137),(0x40030020ee001,0x270080ca083),(0x40030021bb001,0x7f027008),(0x40030ee117001,0x7f027008)]))) (TN (TN (
  TL [(0x413f003002001,0x7f027008),(0x409e003002001,0x2700804d),(0x4021003002001,0x7f027033),(0x4021003002001,0x7f0080af),(0x4021003002001,0x270080b0),(0x4140003002001,0x7f027008),(0x4003002141001,0x7f027008),(0x4003002142001,0x7f027008)]) (
  TL [(0x4014003002001,0x7f02705d),(0x195004003002001,0x7f027008),(0x19609e003002001,0x27008004),(0x409e003002001,0x270080ca),(0x9e003002001184,0x27008004),(0x19709e003002001,0x27008004),(0x9e198003002001,0x27008004),(0x409e003002001,0x27008195)])) (TN (
  TL [(0x8004003002001,0x7f09d024),(0x400305702b001,0x7f027008),(0x3000300202b001,0x7f027008),(0x400300202b001,0x7f0d1008),(0x400300202b001,0x270d2008),(0x416b003002001,0x7f027008),(0x409e003002001,0x27024008),(0x30021003002001,0x7f027008)]) (
  TL [(0x1cf003002001095,0x7f008004),(0x3002001095169,0x7f008004),(0x4003002001095,0x7f0cf008),(0x30020010951d0,0x7f008004),(0x4003002001095,0x7f0080ca),(0x8004003002001,0x7f0930e5),(0x40030021d1001,0x7f027008),(0x1d2004003002001,0x7f027008)]))))))
noncomputable def s53_st8 (i : Nat) : List Nat := getW swAt (s53_stT8.get (0,0) i)
noncomputable def s53_hT8 : BTree (List Nat) := TN (TN (TN (TN (TN (TN (TN (
  TL [[83898370,0xfaa36003e9817],[4098],[0x1005004006001002,3,0x271246003e8818],[0x1002008005001006,36867,0xfa274803e9885],[0x100b00a00700c001,0x1003005004006002,13,0xfa274803ea885,4100250],[0xf002010001,4098249],[0x1005001002014006,12297,4102542],[0x100a001002015013,0x100500400601600b,3,0xfaa26803e898e]]) (
  TL [[0x1006002047001019,618501,4112835],[0x100200107006c052,20486,0xfa800403e88c1,0xfae70803ea182,0xfd66480a14a02,4151700],[0x10d40050010af002,12506,4098176],[0x1074001003063012,118,0x285446003ea018],[0x100901a001036006,50565277,0xfa421803eb885,0xfb464c03e8992],[0x104c0f002f03502c,0x1c0f1002,0xfbc23003ea089],[0x1005006002045001,0x97025003,0xfa270c03e8801,4104331],[0x10010e10e2002039,0x2c026003005006,0xfa420403e8880,0xfce21403f1884,0xfa272403e9086,0xfb465803f39d2]])) (
  TL [[0x8200503d02e002,10434837],[0x1803d002,0x27ca45003e90d4],[0x1003005004001002,61,0x27d045403e90d5],[0x100a02600200b015,0x104c003005006001,0xa704b03d,4100552],[0x100201b02601500b,0x104b03d04c032018,166,4116936],[0x101b00100501500b,0x104c0a4018026002,3,4100552],[0x103200105d02e01b,76,0x27d446409f4913,10443034],[0x104b03d00205c01b,204824,10439184]])) (TN (
  TL [[0x1001009002014006,26,4112840],[0x76083002016014,0xfa832803ec1c8,4098506],[0x1077001012010060,479256,0x276a46009da116],[0x100207308507705f,128,0x276c46409da10f,0x276e46803f00da],[0x101205f002010001,128,0xfa236003ea018,10338584],[0x8300205f016,0xfa225c09da910,0x277246c09dc117],[0x1012001086010080,536695,0x277246009db116],[0x1077001012010061,24,0xfa235c09db916,10338583]]) (
  TL [[0x1001039036007037,61,0xfa420c03e8882,0xfaa21803f1885,0xfaa75803e89d3,4106649],[0x10340b704000103d,7,0x283246c03f2805],[0x306a0d0001007],[0x10d40010b700703d,12418,0xfaa24c03ea005,4098196],[0x100408103d002001,0xd4003005,0xfa205403e8882],[0x1005001043002006,0x90030d0],[0x10d70020010d605c,0xd8005004006],[0x10da02d0010520af,0x40020030050d4]]))) (TN (TN (
  TL [[0x1043005002001006,36867,4098183],[0x105800200105c059,0x5e005004006,0xfa223003e8808],[0x2905805a002027,0x271a82403ec989,0xfb202803ea0ca,0xfb202c09c920a,0xfa833009c9a0b,0xfb234403ec80c,0xfa235403e88d3],[0x28029002,0xfb235403ea013,10264853],[0x2f02905a002014,0xfb272003ea0c8,4104396],[0x2f02900205f01c,0x272a43c03ec80f,0x272e46809cb119],[0x1c00202905a01f],[0x32002029024,0xfa805c03ec810]]) (
  TL [[0x10020ae00304a05c,5,0x280e81003ef9c4,0xfde24403ea08f,4126745],[0x504a0b1003043,0xfa63280a00203,10502410],[0xbe05d005003,0xfda53c03eb804,0xfae0400a009cf],[0x10bd0ae00505c003,74,0x280281003ef9c4,0x281242803ed8ca,4126745],[0x104a0020030050c4,24,0xfae22803ef9c3,0xfae23003ea00b,0xfbe74803f3810,4102551],[0x100200300503a0c0,24,0xfaa32c0a01203,0xfa62400a0510b,0xfbe64803ea891,4102548],[0x101c01b022025020,0xa109e018,0xfa270c03e89c2,0xfa265c03e8891],[0x100600200100d00c,0x108c00b003005004,14,0xfa272403e9885,0xfa433c03e898a,0xfa426803e89d2]])) (TN (
  TL [[0x1006002025045001,0x97003005,0xfa202003ea885,0xfa274803e888c],[0x100300900204f019,151],[0x2050098009,0xfac64c03ec1c2],[0x1006004001002014,12293,0xfa203003e89c8],[0x9002014,0xfa833003ec1c8,10381847],[0x8000100404f002,0x279c85003eb08a,4126938],[0x5000f002080009],[0x108005009900900f,84508674,0x279a22003ea007,0xfac52c03f100a,0xfa804009e718c,0x279e34803ef811,10387667]]) (
  TL [[0x10040340a7026001,0x300504a00e018,0xfc621003e9080,0xfa672403e8885,4098455],[0x106a002005001015,50348038,4100250],[0xd102a06a,0xfa842c03f7209,0x283a48003fa911],[0xa701506a,0xfa241c03e8901,0xfb443803e9908,0xfcc48803ea112],[0x10060dd0010a7002,0xdb003005,0xfa221803e8880,0xfa265c03e89c8],[0x104c0180260040a7,5,0xfcc21403e9880,0xfa672403ed1c8,4106648],[0x104c0180a7004001,50352333,0xfa221403e8880,0xfa272403e89c8,4098456],[0x1002005049015003,110,0xfa860403eb081,0x281843003f50cb,0x283c26c03ea0d0]])))) (TN (TN (TN (
  TL [[0x100502000200102c,0x3100303002f004,0xfaa21403eb883,0xfa423003e9086],[0x100203603703502f,114689],[0x103a001035002006,0x100503903600901a,3],[0x103a035002001006,0x103900503600901a,3],[0x103a001035002006,0x303903600901a],[0x103903703a005035,0x2001004036],[0x103903603a037035,0x3d002001],[0x103e00100203c03d,262207,10248475]]) (
  TL [[0x1002074003005015,0xa70a9076018,0xfaa02403f01c8,0xfaa02809fda09,0xfaa26c03ea0cb],[0x1003089005002074,0xb9018012],[0x760b10a9046,0x27f841003e98c4,0xfa602803e9887,0xfa635c09fe90a,0x27fc46403e9819,0xfc036803e981a,10483994],[0x1002012003043074,98309,0xfa673c0a0020e,4102297],[0x10a901200305c074,0xbe005018002,0x280283c03f01cf,4128922],[0x2074005023052,0xfa622803e9809,0xfa663c03e998e,0xfa836003e9890,0xfaa36c03ea8da],[0x10bf002074005092,24,0xfc063803ea809,0xfa835c03f0091,0xfaa26c03ea8d9],[0x100207401200503a,35,0xfaa23003ea08a,0xfaa74c03ef98f,0xfa82580a01213,0xfaa25c03ea996,4106392]])) (TN (
  TL [[0x101a035009002006,84406330,0xfbe63c03f108c],[0x1a009002014006,4112840],[0x100207308507f05f,128,0x278246409e010f,0x278446803f00da],[0x107f009043002006,106611],[0x108000208504f04e,9,0xfbe06803eb00a],[0x105101a009002006,0x5208007f,0x278684803ec18e],[0x1002073087063009,80,10363163],[0x101a035002009006,520250,0xfbe63803f108c]]) (
  TL [[0x103d004002001014,0xdd003005],[0x101200205f010001,128,0xfa236003ea018,10539288],[0x10180d600106101c,3],[0x106a0e500100502c,0x300401c02f04c,4169732],[0x106100d02500c00a,0x9e01c001,4098499],[0x101c00106a06102c,0x1806d02f,10541332],[0x10180d600106101c,3],[0x100104c0e506a02c,0x301802f01c,4169733]]))) (TN (TN (
  TL [[0x102c00402800101c,0x61003018,0x274681409cba02],[0x105500506f001015,0x300400606a,4122778],[0x28002001029027,0xfa834403ea0cf,4118741],[8259,0xfa823803ee08d,0xfb836403ef8d8],[0x205e05905c,0xfb624403ea08e,4126934],[0x1006002001043028,0x29059003005],[0x100200e029028043,89],[0x106c029002001028,0x5900500400605b]]) (
  TL [[0x100400200f0250cc,98309,0xfa672003e98c7,0xfb424403ed08f,10512666],[0x102501800400203a,5,0xfa670803e98c1,0xfa823c0a0690b,4116883],[0x501800400203a,0xfa270803e88c1,0xfa265003e8890],[0x104a00f04900200d,208899,0xfe011003e8841,0xfa201803f8944,0x27a432403e8849,0xfbe13403ef949,0x281c2500a0608e],[0x102304a00204903a,24,0x281c43003e98c1,4104335],[0x504a08a002,0xfae22803ef9c3,0xfa424003eb88c,0xfb465803ef9d2],[0x1006002001028027,0x59029005004,4104196],[0x100e003044001027,206,4102550]])) (TN (
  TL [[0x1a009006002,0xfa822c03ea1c4,0xfbe73803ea08c],[0x19003014002009,0x27a842c09e6a04],[0x1004005008001006,0x9018003002,4102595],[0x1023008006002001,9,4104643],[0x100506f00100206a,0xa10a0004,0xfa421809e9885,0xfa406803f4997,10397978],[0x4501801e005,0x27aa80403f1801,0xfac21c03f11c4,0xfc673803f308c,0xfcc66803eb1cf],[0x1003005002001006,36931,4098189],[0x9043006002,4143245]]) (
  TL [[0x10090010d40050cf,3,0xfd621003ec182,4151429],[0x10e60030d40b10cf,0x40320a20010ac,4126724],[0x100205c001029028,0x59005004006,10504459],[0x10cf0bd00104b01b,76,0xfbe24803ef884],[0x10d0044001002006,0x300500901a,0xfbe21403ef882,4127123],[0x5d049003,0x284870c03fa143,0x274832003eb804,0xfbe54803eb809],[0x100104405d032009,83898576],[0x100104c0cf04b01b,50,0xfbe21403ef804]]))))) (TN (TN (TN (TN (
  TL [[0x2001c01b018004,0xfa270c03e89c2,4098455],[0x100400600200d00c,12293,0xfa273803e9885,0xfa426803e89d2],[0x1004006021001015,0x13003005,0xfa263803e898d,0xfa626809c5a14],[0x2201801c01b,0xfa270c03e89c2,0xfa265c03e988b,0xfa426803e9099],[0x1018002005015003,29,0xfa601403e99c3,4102299],[0x101800900200300d,86051,0x271680c03e8803,0xfa626803e8984],[0x1d005004,0xfa670c03e91c2,0xfa401403e9004,0xfa623003eb08b,0xfa666003e9997],[0x1002008001005014,0x9006003]]) (
  TL [[0x10120050a900101f,0x40060020030af],[0x1003012002074024,84029464],[0x1003005002046012,0x23009018001],[0x5e0020b000f029],[0x1074003002024012,0x180a9005023],[0x1002018005003046,35,0xfa602003e9887],[0x100501807c04a003,179,0xfa673c03e99c4,0xfa675809f9a0f],[0x100207c0b40b3003,170,0xfa673c03e99c4,4102614]])) (TN (
  TL [[0x76002043016,4098511],[0x100200100404e04f,128,0xfbe06803eb00a],[0x100400100204f04e,50352247,0xfbe06003e9889],[0x108300201604f04e,118,0xfbe05c03eb00b],[0x108907f080002073,0x7a01a006,4104655],[0x107e089083002016,118,0x277483c03e89cf],[0x1002087073046009,327686],[0x1001003046002012,0x76004006005,4110489]]) (
  TL [[0x1006002008004001,0x19003005,0xfa201803e89c3,4104331],[0x30050da001004,0xfa621403ea003,4098072],[0x1006026002039001,0x103d0e10e2003005,183,0xfbe21003e8882,0xfa421803ea885,0xfaa65803e89d2],[0xda03d004081002,0xfaa35403ef884],[0x1002001004005014,12294,0xfa201803eb9c2,0xfb664803ea186],[0x1400104b,0xfa621403ed882],[0x10020090da003014,5,4098072],[0x10060260dd001002,12293,0xfa821403e8883,0xfa263803e8886,4098452]]))) (TN (TN (
  TL [[0x105a00202803a02f,0x6501c062029,0xfb223003ea089,4110350],[0x101c02800203205a,101],[0x101800400202701b,0x6604c06702c032,0x273882c09cda09],[0x3201803d002,0x273a45403ed0d5],[0x101800201b026015,0x6704b03d04c032,4116936],[0x104b03d00205c01b,204824,0x273e84009cf20e],[0x1001029059028027,0x5004006002,0x274084803ed98f],[0x100301b028001027,0x5902900200e,0x273681009c6a02,4104406]]) (
  TL [[0x100100d0c800c00a,0x9c03d006,0xfae22c03e89c3,4100250],[0x100200100700c00a,0xd003005004006,0xfae22c03e89c3,4100250],[0x100100200d00c00a,84135943,0xfa231403e89c4,0xfa435c03f208c],[0x101300200c00100a,0x1015003005004006,13,0xfa426803e8984],[0x1005003015002001,53260,0xfa436403e88c5],[0x100400500100203d,0xcb04b0030ca,0xfbe21403ef884,4127127],[2,0xfa871003e91c1,0xfa823003ea08b,0xfa866403e91ce,4104602],[0x100106102500c00a,0x109e003005006002,13,4098499]])) (TN (
  TL [[0x100209703a003009,80,0x27a442c09e8a03,4098193],[0x23003014002,0xfa835403ef9d3],[0,0x27a680803e9902,0xfa846003f2107,4141347],[0x102309f00500203a,217112,0xfcc25403ea094,4110743],[8341,0xfa846003e9202],[0x101800501e00203a,53,0xfae72403eb0c8,0xfae65c03ea094],[0x1019045002056008,0x3005001004,0xfac73803ef885,4127186],[0x27001045019008,0xfac70c03e88c3,0xfac25803eb08b]]) (
  TL [[0x10a20020540030cf,0xae0040da,4110468],[0x3900202f,0xfbe21403ef883,0xfce22803ef886],[0x3a00104c,0xfbe21403ed884,4098188],[0x302f004005,0xfa621403ea004,4098058],[0x1002029001028043,0x59003005006,10502411],[0x1005043001002006,0x300902a044],[0x100200400500104f,3,0xfa236003e8889],[0x9700304f002019,10553611]])))) (TN (TN (TN (
  TL [[84201473,0xfa444003e910a,0xfaa47003e891b],[0x100800104e004002,0x4501904f],[0x104e00400204f001,0x1045003005009008,25],[0x101a045035006001,0x900300503a002,4098188],[0x100501a035002006,0x3a045009,4106380],[0x103403500503a002,303108,0xfa422803e9088],[0x54053003],[0x103903603703a02f,0x1c002001]]) (
  TL [[12290,0xfae01803ea005],[0x2005003081,0xfa802403e99c4,0xfa675803ea08b,4106264],[0x1007005002082003,74,0xfae22403ea9c4,0xfaa75803f200c,0xfaa06c03ea817],[0xb7082007003,0xfa651003ea943,0xfc802009fc9c4,0xfaa54803ea00a,4106259],[0x20b8003005014,4104410],[0x10020050c2003015,24,0xfaa26c03ea0d9],[0x2003005081,0xfa802403e99c4,0xfa675803ef88b,4106456],[0x20030050b8014,0xfa664809fd203,0xfa836803e9993]])) (TN (
  TL [[0x108300201603a035,0x9107e076,0xfc422803ea089,0xfbe63c03ef98e,4133083],[0x100203f01603e07e,131,0x279246c03e888b],[0x107e092016002083,145,4098446],[0x1078093088002076,22,0x279446803f101a],[0x2052016051083,0xfb064403ec18f,0xfc465809e5a13,4133015],[0x2076016088063,0x279846003ed818],[0x5006083080052,0xfb064003e9888,0x279645409df112],[0x1001003002012063,483444,0x279846003ea018]]) (
  TL [[0x103903404a001005,12292,0xfa221003e9082,0xfdc21803f1885,0xfa265803e99d2,4116887],[0x101300200100e015,0xa003005004006,0xfac01003eb9c2,0xfb864803eb0ca,4108442],[0x1500106f,0xfa621403ee082,0xfa226003e88c9,4102298],[0x10e9002005003015,98313,4102298],[0x10090dd001002006,12293,0xfa463803e9885,4102547],[0xc200406a02c005,0xfac21403eb083,0xfa663403e9886,0xfa665003e998e,4102549],[0x106f0a70a006a026,0x4b03d04c01c,0xfa421803f9884,4106647],[0x502006a00a,0xfcc48803f9912]]))) (TN (TN (
  TL [[0x100500100203a02c,0x100301c07102f04c,466948,0xfbc23003e908a],[0x75001074010027,0x274a44c03eb0d3,0x274e45409d3114],[0x1018077001010056,117,0x275246009d4116],[0x1009001012010057,117,0x275645c09d5116,10314008],[0x12079002027010],[0x101a006002027073,503930,0xfac72809d2a09,0x275482c09d6a0a],[0x100307c005027074,0x76018002,0x275c82809d3209],[0x7e076002027016,0xfa272809d3a09,0x275282c09d7a0a,0xfa233c09d620c]]) (
  TL [[0x100104c0cf04b01b,50,0xfa621403ea004],[0x1001002059028027,167939,0x280a42c03e88c4],[0x30010ce0d1044,0xfa220c03ee082,0xfa621403f3884,4102547],[0x1006044002001027,0xd10ce005],[0x101a0020d1044027,50335955],[0x1005004006001002,3,0x282a46003e8818],[0x10020d403d004001,12293,0xfa621403ea003,4098072],[0x100901a001002006,0x3005039036,0xfa421803ea885,0xfaa65803e89d2]])) (TN (
  TL [[0x1009019002003006,0x1a023052],[0x1002005019003009,327762,10404354],[0x50002019003009,0x27b246403ea18a],[0x105001900f002009,450563,0xfbe50803ea140,0xfa801809e90c5,0x27b462403f5947,0x27a823403eb04a,0x27ac64003f500e,10410196],[0x1019052002003009,80,0x27b242c09e7a03],[0x109700500203a009,80,0x27b642c09e8203,4141201],[0x1e097002045,0xfae22c03ef9c3,0xfc623c03eb88c,4127186],[0x4c00102702e01b,0x27b844c03e9813,0x27bc46809ee919]]) (
  TL [[0x10eb0e600202f03a,0x18005009,0xfaa23003ea089],[0x10030d40cf052005,33591341],[0x100500200303a02f,98534,0xfa223003e880a],[0x40c402c02f002,0xfb421803ef884,4116617],[0x10c400400502c002,16789551,0xfa221803e8884,4098058],[0x1009005052049003,2],[0x1009023049052003,2,10406155],[0x3300201f003,0xfac31803ea005,0xfa834003e98cb,4098257]])))))) (TN (TN (TN (TN (TN (TN (
  TL [[0x1001006002009008,0x19003005,0xfa273803e9885,0xfa205403e89d2],[0x1002006009001014,12293,0xfa263803e898d,0xfa206009c5214],[0x9003005002001,0xfa270c03e89c2,4102283],[83922950,0xfa270c03e89c2,4102283],[0x2014003005,0xfa601803e99c3],[0x1002019003014009,5,10244611],[0x101100500401c01b,12317,0xfa670c03e91c2,4102551],[0x1c01b018004,0xfa670c03e91c2,0xfa822803e9005,4102552]]) (
  TL [[0x103a00200902f006,26,4106380],[0x100500600200103a,0xcc0c5025003,0xfb660403e8801,0x281442c03eb9c2,0xfb664803ed891],[0x10050060dd001002,155651,0xfa621403e8880,0xfa265c03e89c8]])) (
  TL [[0x104b03d00205c01b,671768,10443281],[0x102f00200508a02c,50348059,0x27d842803e900a],[0x100201b02601500b,0x104b03d04c0a4018,167,4100552],[0x100201b03d08d02c,98351,10447120],[0x104b03d00205c01b,671768,10449425],[0x100201b02f08a02c,24,0x27de42c03e900b],[0x1002001005046003,663576],[0x10760a9003074046,162,0x27e042403e98c9,0x27e245803e9816,0x27e446003e9818]])) (TN (
  TL [[0x100207308008701f,106502],[0x100201608808301f,126],[0x1006002073024009,80],[0x1012024002010001,0x76004006],[33644580,0xfa806803e8818],[0x100207307a01500b,0x8507b009080006,0xfac72803f01c8,4133018],[0x101600500101500b,0x107507608307e002,3,0xfa832c03e89c8,4133081],[0x107f009043002006,106611]]) (
  TL [[0x10060da0af02d052,212],[0x100200503a02c001,0x400302f0db,4098188],[0x3d004002014,4104408],[0x103d04b004001014,0xdd003005002],[0x10dd039001002006,0x300501a009,0xfa421803ea085,4104595],[0x1039004037005001,50766025,0xfa221003e9083,0xfaa21803eb885,0xfaa65003e8993],[0x10320df04b002014,47,4104396],[0x3d0e000204b014,4100104]]))) (TN (TN (
  TL [[0x105a01c002029015,40,0xfb272003ea0c8,0xfb233403ea0ca,0xfb226803ec895],[0x2905a002043,0xfa222003ea007,4110353],[0x2f05a00204f01c,4108298],[0x101c02805b00205a,360495],[0x32002046029,0xfae25809cc105,4110359],[0x5805a00202805c,0xfa222003ea087,0xfae03c03ec88c,0x273284003eb810],[0x100202802d05205a,401455,0xfae64003eb98e],[0x2f00202906301c,0x273446c03eb810]]) (
  TL [[0xd04a00c001090,0xfa226003e8887,4102298],[0x1006076002090005,12292,0x281642403e8809,4102298],[0x1005002045006001,36867,0xfa274803e9885],[0x402c00504a,0xfa621803eb885,0xfa673803e9088,0xfa665c03e99d2],[0x101300e001015002,0x100b003005004006,121,0xfa626803e89c8],[0x1075005001002015,3,0xfa832c03e89c8,4133081],[0x101a00103a002006,50352137,0xfa663803f108c],[0x8300400200503a,0xfa822803e9889,0xfbe63c03e998e]])) (TN (
  TL [[0x109b00102500203a,0x9107e003005006,0xfa223003e8809,4098446],[0x100901e09b00203a,524293,0xfc423003ea08a,0x27a085003ef98f],[0x101a003001008006,0x909d09c,0xfae22c03ef9c3],[0x901a003001006,0xfa270c03e89c2,0xfa223403eb88b,4098193],[0x1001006002009045,0x97003005,0xfa202003e9885,0xfa274803e89ce],[0x100600909b00103a,50352130,0xfa223003e8809,0xfa263803e898d,10390036],[0x9f00200503a003,0xfae60803e98c2,0xfc825403e99c3],[0x45003001,0xfa200803e8801,0xfc823003e89c4,0xfa266803e89ce]]) (
  TL [[0x3702304a003,0xfa221003e9880,0x283c21803f3085,0xfaa02c03e99c9,0xfaa65c03e8996],[0x300504c06a001,0xfaa21803ed885,0xfa264803e89c8,4098456],[0x10030da00f0cf002,0x180eb0b1,0x283e44803e9812],[0xb1009002043,0xfa622403e9887,0xfbe3600a0fa14],[0x10ce003002043009,5,10549779],[0x100901a001002006,50352337,0xfbe21403ef882,0x283823003ef886,4127123],[0x10030ce0090b1006,26,0xfa604c03ee082,10551827],[0x10ae0010520a20cf,20698,0xfa604803f5884,10551570]])))) (TN (TN (TN (
  TL [[0x1005001002043006,50368580],[0x1033047002046003,299080],[0x1004005014006001,0x9003002008],[0x100200c00a00b001,0x1003005004006015,13,0xfa426803e898a],[0x3004001002014,4100305],[0x100300e00b002001,86021,0xfa426803e90cf],[0x1001008014006002,9],[0x100b00500c001002,0xd003015,0xfa235c03e90cb]]) (
  TL [[0x10c1003005002090,74,0xfa605c03e980e,4102299],[0x4a005002015003,0xfc874c03f20cc,4104405],[0x3501800200503a,0xfa672403e98c8,0xfae65c03ea094],[0x107c05704a0b3003,2,0xfa674c03e99c4,4102614],[0xb305704a003,0xfa653003ea004,0xfa603409fc1cc,10492367],[0xb600504a003027,0xfa660c03e9982,0xfa601009fba03,0xfa606409fc204],[0xb60b204a003,0xfa650c09f9982,0xfac0200a021c3,0xfa604803eb009],[0x204a027003,0x280680403e9801,0xfa632803e9984,0xfa63640a0290a]])) (TN (
  TL [[0x1006073002080050,36890],[0x101600200507508a,0x3004006076,0x278a42403e8809,4126874],[0x108301600503a035,0x76004002,0xfa822803ea889,0xfbe63c03ef98e],[0x9016002076083],[0x107e00201501600b,0x88076083,0xfa832c03e89c8,0xfc436403e88cd],[0x108808d078002016,131,0xfbe06409e310f],[0x7607e00205c016,10369553],[0x107601600208a090,0x8307e078,0x279042803e880a,0xfa836403ef8d7]]) (
  TL [[0x1012010024002001,0x76004006],[0x10b80e604b004001,0x30020cf03d,4104196],[0x101b0a70a0026020,0x4b04c02201801c,0xfa272003e8886,0xfa265c03e89c9],[0x100203806f00b015,0x320e701c,0xfba26803ea0ca],[0x100603b01506f00b,0x90e800206a,4100245],[0x100400600200100c,0xd00a003005,0xfae22c03e89c3,4100250],[0x10040060e906a005,4099,0xfa621403eb803,4102298],[0x1005039002001006,0x1a009003,0xfa421803ea085,0xfa865803e89d2]]))) (TN (TN (
  TL [[0x101805902905b028,0x6e00206c],[0x46032029,0xfb826403f0189],[0x1029058002001028,0x500400605c],[0x101b05902905c028,2,0xfbe35809cf204],[0x1009001029032028,0x5d00501b,0x273e81009c8a02,10297611],[0x100206c00105202d,0x4003005070,0xfb863403e888a,0xfb864003eb98f],[0x2906300301c],[0x100400902900301c,0x6403302c005,10277378]]) (
  TL [[0x10b604c00104b01b,51060943,0xfa624803eb004],[0x1009005001002006,3,0xfa621403ea082,4102547],[0x1059029028,0x271a80803eb182,0xfac01003e88c4,0xfac22c0a07a04,4104406],[0x75001074010027,0xfac3580a08109,0x282445c0a08916,10524952],[0x10440010d00270ce,856242,0xfa820c03e8882,0xfa621403eb084,4102550],[0x10010b604c04b01b,51060943,0xfa624803eb004],[0x57049003,0x282870c03e9943,0xfa802403e9804,4102482],[0x1044001032057009,57347]])) (TN (
  TL [[0x19018023002008,0xfac22003eb1c4,0xfc635403ea0d1],[0x9704f003002019,0x279c80c03eb003,10400011],[0x18097023002045,0xfae23003ef9c3,0xfc624403ea08f],[0x1019048005001006,36866,4112835],[0x1005004002008001,0x19045003,0xfa674803e9885],[0x5d005001009008,0xfae22c03ef9c3],[0x1002019001005006,0x1a052009,10402306],[0x1004002019003009,0x5000f06e]]) (
  TL [[0x10020d004400105c,0xce005006],[0x10010050d0002027,0xbb02b0ed006,0xfea34403ea0cc],[0x10bc0020d100105c,0xee005006,0x283a23003ea089],[0x100500200100404f,12438,0xfa235403e8888],[0x100502c0cc00203a,98339,0x281a43003ea8c7,0xfcc24403ea08f,4127123],[0x103d081002004001,0xda003005,0xfa205403e8882],[0xd40da002003014,4098060],[0x102d0020e60cf052,0x90030d4]]))))) (TN (TN (TN (TN (
  TL [[0x1d018002024003],[0x1028002001005027,0x29004006,0xfa201803e8984],[0x102b002003027,4098246],[0x1004002008001005,0x19018003,0xfa201803e89c3],[0x1018002003004,0xfa431803e99c3,4108426],[0x1004002001005014,3,0xfa201803e89c2],[0xf002018001004,0xfa631803e99c2,0xfaa36803e988f],[0x100301102e002001,118788,4102547]]) (
  TL [[0x10a2005002046003,98378,0xfa623403e98ca,4102287],[0x10030760a20a9046,174,0xfa623403e980a,0x27e843c03e980f,0x27ea46403e9819,0x27ec46803e981a],[0x10050af01f002003,181,0xfa634803e99ce],[0x1018002003027074,0xb3076005023,0xfa672809fba09,0xfa633c09fc20a,4102611],[0x81012002,0xfa605003e9813,0x27f245403ea8d5],[0xb500500207401f,0xfa602c03e99c8,0xfa633403ea80c,4102361],[0x10120740a9003024,184,0xfaa06803e9819],[0x1005002074003014,143384,0xfa602403e99c8,0xfa602809fd209,4104396]])) (TN (
  TL [[0x2088016076046,0xfb026403e8818,4112410],[0x100900101205d010,117,0x277845c09dd916,10348824],[0x100208507f07305c,6,0x277684003ea1cf],[0x7607e05c002016,10349073],[0x100400500204f04e,12421,0xfaa36003e9809],[0x101a001035002006,0x300500903a,0xfbe63803f108c],[0x105101a009002006,0x5208007f,0x277c84c03ec18f],[0x1002073087063009,80,10352923]]) (
  TL [[0x1005001006039002,0xe10e2003,0xfbe21003e8882,0xfa421803ef885,0xfa274803ef9ce,4116886],[0x10050020060db001,905219,0xfa621403ea003,0xfa263803e898d,4098452],[0xe30a7002,0xfa821803ea084,0xfa865c03ed1c8],[0x500e2003002009,0xfa821803ea085,0xfa865803e89c9],[0x1003005001002006,9,0xfa621403ea083,4102550],[0x23018002014,0xfb433003e98c8,0xfa834403ef9ce],[0xd40090da002014,4104396],[0x33002009003014,0x27a842c03ea001,0xfa834403ef8cc]]))) (TN (TN (
  TL [[0x101800402800101c,0x5600e003,10252802],[0x1009001029028032,0x5700e01b,0x273881009c7a02],[0x2001059028027,0xfb835809d0201],[0x103d06a028001007,3,0x274280c09c8202,10283525],[0x103d004005001014,307203,4100305],[0x2806e00101c],[0x101800402800101c,0x6000e003,10293762],[0x100400502800101c,442371,10269186]]) (
  TL [[0x100500200d00c00a,0x9e02501c001,4098499],[0x100500300c002001,53300,0xfa231403e89c4,0xfa435c03f208c],[0x1500200d003,0x281843003e88c5,4104400],[0x100600205900105c,0x5e005004,0xfa224403e8801],[0xbc03404a00205c,0xfa223c03e88c1,4126937],[0x1005006002045001,0x9709e003,0xfa270c03e8801,4098193],[0x109e018004034002,84189221,0xfbe70c03e90c1,0xfa424003eb88a],[0x102500600200103a,0xcc003005,0xfa270803e8801,4098193]])) (TN (
  TL [[0x5700e001008009,0xfa822c03ea1c3],[0x1002008004005001,0x9006003,0xfa822c03e89c3],[0x9008001006002,0xfa822c03ea1c4],[0x6a001019007008,0xfa871003e88c3,0xfc625c03ea08c],[0x1004005014001006,0x9003002008],[0xf002004001008,0xfbc36803ea184],[0x1008001006014002,9],[0x19002008,0xfbe22c03ec1c4,4126936]]) (
  TL [[0x103d04b0b8004001,50352346,0xfa206003ea003],[0x101804a06e04f003,2,0xfa801403eb182,0x284242c09eb10a],[33878044,4124810],[0x10e500400502c002,50524161,0xfa202803ed884,4098188],[0x1002089028029001,0x6c059005004006],[0x76001003046012,0x284445803ec016,0x284646003ec018,4112537],[0x33049047003,0xfb832403ec1c3,4151702],[0x10230ac0ce032006,36867]])))) (TN (TN (TN (
  TL [[0x101c002059028027,0x300105802f029,0x271c82809c6a09,0xfa234c09c7a0b],[0x28029002,0xfb235403ea013,10256661],[0x1001029005028027,67133442,0xfa203003e898a,4098257],[0x2f029043002028],[0x2f05a00204f01c,4108298],[0x101c05b05a002028,0x2905802f],[0x1005028002046029,50,0xfae05c03eb896],[0x101c02905c002028,88,10258960]]) (
  TL [[0xc30030050020a7,0xfa621c03ea1c4,0xfa822c03ea1c7,0xfbe73803ea08c,4102607],[0x100500208204a003,24,0xfae22403f01c4,0xfa675803f208c,0xfdc26c03ea0d7],[0x30020050150c2,0xfa664809fda03,0xfa606403e9993,4102299],[0x4a0180a7003005,0xfa621c03ea9c4,0xfcc23003f208b,0xfa673c03f71ce,4106649],[0x290b000300f,0xfa662803e9988,0xfa603c03e988d,0xfb606803e9819],[0x10ba0b000202900f,12382,0xfa610403eb940,0xfae01403eb804,0x280a22c03e9947,0xfb603803e980d,4110356],[0x20ab005003027,0x280c80403e9801,0xfa604003e9983,0xfaa35403ea0d1],[0x50020030b1043,0xfa603c03e988d,4126746]])) (TN (
  TL [[0x1005009003012064,118,0x279846009df916],[0x1045019060008,0xfa822c03ea1c3],[0x106a019061008,0xfa871003e88c2,0xfc625003ea08c],[0x109600300500204f,24,0xfaa36003e980e],[0x1004019005001008,50356226,0xfa272403e9885,0xfa234403e880c,4098514],[0x900800104f,4098183],[0x8019096009],[0x100100200400504f,3,0xfa236003e8889]]) (
  TL [[0x101c01b0a702606a,84197400,0xfcc21403e9080,4106648],[0x10060d60010d7002,0xd8005004,0xfa820c03e8880,0xfa221803ea085],[0x2b0010d8003,0xfb620c03e8881,0xfa221803ea885,0xfaa26803e89ce],[0xd102a06a006,10543392],[0xbc0d603404a001,0xfb620c03e8880,0xfde21803e8884,0x283836403e89c9],[0x3402a001,0xfa682c03e9a0a,0xfa286c03ea911,10543390],[0x10390010a7026002,0xe10e2003005006,0xfa821003e8880,0xfa272403e9086],[0x10040a7003026001,0xe103d005,0xfc621003e9081,0xfa673803e9086]]))) (TN (TN (
  TL [[0x1005004006001002,3,0x276045403e8815],[0x12001010007,0x276044c03e8893,0x276246403ea0d9,10326298],[0x908000607f002,0x276245403f00d5],[0x82081005012002,10326293],[0x83016002,0x276044c03e88d3,4104212],[0x1005004006001002,3,0x276645403e8815],[0x1004005006002014,0x9003001,4102600],[0x100a01501600b002,0x1005004006013001,0x84079003,0xfaa26803e89c8]]) (
  TL [[0xd403d004081002,0xfaa35403ea084],[0x10d500500700106a,50348038,0xfaa21403f9803,4106394],[0x303d034001007],[0x1034036005007037,16385,0xfa221003e9082,0xfaa21803f1885,0xfa265803ea9d2,4106647],[0x100100d00c00a007,61,0xfa231403e89c4,0xfa435c03f208c],[0x82034001007,0xfa435c0a0b116,0x28304600a0b917],[0x303d0d6001007],[0x10d503400100706a,50864189,0xfaa21803f9804,0xfa436403ea8d4]])) (TN (
  TL [[0x103200105702e01b,76,0x27c046409ef913,10422554],[0x2e04c00202701b],[0x101800400202701b,0xa304c0a602c032,0x27be82c09f1209],[0x107c00500202701b,0x4c004003,0x27c682c09eea09],[0x10040a400202701b,0x4c01802c,0x27c882c09ef209,10422796],[0x1003005004001002,61,0x27ca45403e90d5],[16965639,0x27ca45003e9094,0x27ce46c09f3117],[0x3201803d002,0x27cc45403ed0d5]]) (
  TL [[0x6e00204604a003,0xfd632c03eb8c5,0xfbe35c03eb1d4],[0x1049033002019003,36946,0xfa860c03ea002,0x284a80c03ef9c3,0x284c81003ea004,0xfa632003ea006,0xfa633003eb9c9,0xfee36c03f80d1],[0x101800302e06306e,2,0xfe233009ed10a,0xff036c03ea010,10565915],[0x104a00300d049092,450562,0xfac60c03eb002,0xfa83140a14203,0xfac34003e98cb,4108443],[0x100300904a04903a,33779717,0xff061003ea084,0xfac21803fb885,0x27b642c09e910a,0xfa823c0a0710c,10547345],[0x100200500303a02f,0x230090eb0e6,0xfa223003e880a],[0x10010d70020d6027,0xd8005004006],[0x10d1002001043006,0x300501a009]]))))))
noncomputable def s53_h8 (i : Nat) : List Nat := s53_hT8.get [] i
noncomputable def s53_chk8 (j : Nat) : Bool := stOKF false s53_T s53_t 7 162 s53_st7 (s53_st8 j) (s53_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_0 : sp s53_chk8 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_1 : sp s53_chk8 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_2 : sp s53_chk8 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_3 : sp s53_chk8 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_4 : sp s53_chk8 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_5 : sp s53_chk8 32 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_6 : sp s53_chk8 32 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_7 : sp s53_chk8 32 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_8 : sp s53_chk8 32 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_9 : sp s53_chk8 32 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_10 : sp s53_chk8 32 320 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_11 : sp s53_chk8 32 352 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_12 : sp s53_chk8 32 384 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_13 : sp s53_chk8 32 416 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_14 : sp s53_chk8 32 448 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_15 : sp s53_chk8 32 480 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C8_16 : sp s53_chk8 11 512 := span_ok (by decide +kernel)
private theorem s53_C8 : sp s53_chk8 523 0 := (range_split s53_C8_0 (range_split s53_C8_1 (range_split s53_C8_2 (range_split s53_C8_3 (range_split s53_C8_4 (range_split s53_C8_5 (range_split s53_C8_6 (range_split s53_C8_7 (range_split s53_C8_8 (range_split s53_C8_9 (range_split s53_C8_10 (range_split s53_C8_11 (range_split s53_C8_12 (range_split s53_C8_13 (range_split s53_C8_14 (range_split s53_C8_15 s53_C8_16))))))))))))))))
theorem s53_I8 : LevelNF false s53_T 8 523 s53_st8 := levelStepF s53_B s53_W s53_I7 s53_C8
noncomputable def s53_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (TN (
  TL [(0x10500300200101a,0x7f027008004),(0x4105003002001,0x7f027008),(0x400300200101a,0x7f027008028),(0x28004003002001,0x7f027008),(0x300200101a085,0x7f027008004),(0x4003002001085,0x7f027008),(0x400300200101a,0x7f027005008),(0x300200101a1dc,0x7f027008004)]) (
  TL [(0x8004003002001,0x7f027166),(0x13a004003002001,0x7f027008),(0x400300200111e,0x7f027008),(0x4053003002001,0x7f128027008),(0x132004003002001,0x7f128008),(0x1c6004003002001,0x7f027008),(0xa9004003002001,0x7f027008),(0x8004003002001,520351)])) (
  TL [(0x4003002001091,0x7f027008083),(0x4003002001091,0x7f128008),(0x4003002001091,0x7f093008),(0x3173002001091,0x7f008004),(0xe0003002001091,0x7f008004),(0x4003002001091,0x7f0080e1),(0xe1004003002001,520200),(0x30020010ed091,0x7f008004)])) (TN (
  TL [(0x4003002001020,0x7f0270080ca),(0x4003002001020,0x7f027134008),(0x400300202b001,0x7f02700804d),(0x4021003002001,0x7f02700804d),(0x400300204e001,0x7f027008),(0x400300205a001,0x7f02700804d),(0x4d004003002001,0x7f027049008),(0x400300212d001,0x7f02700804d)]) (
  TL [(0x48004003002001,0x7f0270080ca),(0x300205a001085,0x7f027008004),(0x306800205a001,0x7f027008004),(0x16100300205a001,0x7f027008004),(0x4161003002001,0x7f027008),(0x300205a1ea001,0x7f027008004),(0x400300205a001,0x7f02700806a),(0x6a004003002001,0x7f027008)]))) (TN (TN (TN (
  TL [(0x300200102301d,0x7f027008004),(0x300200109101d,0x7f008004),(0x400300200101d,0x7f02705d008),(0x400300202a001,0x7f027008),(0x1e00300205a001,0x7f027008004),(0x1e0030020ee001,0x7f027008004),(0x401e003002001,0x7f0270c8008),(0x4121003002001,0x7f027008)]) (
  TL [(0x40030020010cc,0x7f0270080ca),(0xca004003002001,0x7f0271f4008),(0x4003002162001,0x7f0270080ca),(0xca004003002001,0x7f0271f5008),(0xca004003002001,0x7f02716a008),(0x8004003002001,0x7f02716a),(0x41f6003002001,0x7f0270080ca),(0xca004003002001,0x7f0270e5008)])) (
  TL [(0x40030020010ed,0x7f0270c8008),(0x40030020010ed,0x7f02705d008),(0x40030020010ed,0x7f093008),(0x40030020010ed,0x270080ca),(0x80040031e7002,520231),(0x10004003002001,0x7f027008),(0x8010003002001,520231),(0x9c004003002001,520231)])) (TN (
  TL [(0x30020010230cc,0x7f027008004),(0x40030020010cc,0x7f027008),(0x3002001091023,0x7f008004),(0x30020010ed023,0x7f027008004),(0x300202b001023,0x7f027008004),(0x21003002001023,0x7f027008004),(0x4003002001023,0x7f027008048),(0x300205a001023,0x7f027008004)]) (
  TL [(0xe3004003002001,0x7f027008),(0x30020ee162001,0x7f027008004),(0x40030020ee001,0x7f0271b8008),(0x40030020ee001,0x7f027008083),(0x40030020ee001,0x7f0270c8008),(0x530030020ee001,0x7f027008004),(0x40030020ee001,0x7f02705d008),(0x40030020ee001,0x7f093008)])))) (TN (TN (TN (TN (
  TL [(0x400300200101a,0x7f027008083),(0x400300200101a,0x7f0270c8008),(0x400300200101a,0x7f02705d008),(0x400300200101a,0x7f093008),(0x400300200101a,0x7f027008132),(0x400300200101a,0x7f0270080ca),(0x400300200101a,0x7f027134008),(0x80041dd002001,520231)]) (
  TL [(0xca004003002001,0x7f02705d),(0x8004003002001,0x7f02718b),(0x1f2004003002001,0x7f027008),(0x4003002001095,0x7f027008),(0x132004003002001,0x7f093008),(0xc9004003002001,0x7f027008),(0x4003002001095,0x7f093008),(0x4003002001095,520200)])) (
  TL [(0x4003002001091,0x7f0080ca),(0x1e4004003002001,0x7f027008),(0x30020010ed112,0x7f027008004),(0x31e50020010ed,0x7f027008004),(0x1790030020010ed,0x7f027008004),(0x4179003002001,0x7f027008),(0x40030020010ed,0x7f027008182),(0x182004003002001,0x7f027008)])) (TN (
  TL [(0x33004003002001,520231),(0xaf004003002001,520200),(0xb0004003002001,0x7f027008),(0xb0004003002001,159752),(0x4d004003002001,0x7f027008132),(0x4d004003002001,0x7f133027008),(0x4d004003002001,0x7f0270080ca),(0x4d004003002001,0x7f027134008)]) (
  TL [(0x400300205a001,0x7f0270080ca),(0x400300200106b,0x7f027008),(0x80040b8002001,520231),(0x4196003002001,0x7f027049008),(0x8004003002001,520356),(0x8004003002001,0x7f0270a5),(0x8004003002001,159909),(0x4003002001113,0x7f027008)]))) (TN (TN (
  TL [(0x8004003002001,520673),(0x300202b001020,0x7f027008004),(0x21003002001020,0x7f027008004),(0x300205a001020,0x7f027008004),(0x4003002001020,0x7f027049008),(0x300212d001020,0x7f027008004),(0x4003002001020,0x7f12e027008),(0x30020ee001020,0x7f027008004)]) (
  TL [(0x53021003002001,0x7f027008004),(0x4021003002001,0x7f02705d008),(0x196021003002001,0x7f027008004),(0x4021003002001,0x7f0270080ca),(0x41e8003002001,0x7f027008),(0x8004003002001,520681),(0x300205a052001,0x7f027008004),(0x30020ee052001,0x7f027008004)])) (TN (
  TL [(0x4003002001023,0x7f093027008),(0x4003002001023,0x7f093008),(0x4003002001023,0x7f0270080ca),(0x4003002001023,0x7f0270ca),(0x400300202b001,0x7f027024008),(0x4021003002001,0x7f027024008),(0x4003002057001,0x7f027008),(0x40030020ee001,0x7f027024008)]) (
  TL [(0x83004003002001,0x7f02705d008),(0x83004003002001,0x7f093008),(0x8b004003002001,0x7f027008083),(0x8b004003002001,0x7f027008),(0x83004003002001,0x7f0271ef008),(0x1f0004003002001,0x7f027008083),(0x137004003002001,0x7f027008083),(0x137004003002001,0x7f027008)]))))) (TN (TN (TN (TN (TN (
  TL [(0x300200101a112,0x7f027008004),(0x4003002001112,0x7f027008),(0x300200102301a,0x7f027008004),(0x300200109101a,0x7f027008004),(0x300200109101a,0x7f008004),(0x30020010ed01a,0x7f027008004),(0x300205a00101a,0x7f027008004),(0x30020ee00101a,0x7f027008004)]) (
  TL [(0x53003129002001,0x7f027008004),(0x4003129002001,0x7f02705d008),(0x35004003002001,0x7f027008),(0x8004003002001,520689),(0x4053003002001,0x7f0270080ca),(0x4003002001018,0x7f027008),(0x4003002077001,0x7f027008),(0x8004003002001,0x7f09305d)])) (
  TL [(0x300202b001091,0x7f008004),(0x21003002001091,0x7f008004),(0x4003002001091,0x7f008048),(0x300205a001091,0x7f008004),(0x30020ee001091,0x7f008004),(0x4003002001091,0x7f008083),(0x3126002001091,0x7f008004),(0x3129002001091,0x7f008004)])) (TN (
  TL [(0x4d004003002001,0x7f12e027008),(0x40030020ee001,0x7f02700804d),(0x4003126002001,0x7f02700804d),(0x4d004003002001,0x7f0270c8008),(0x4003127002001,0x7f02700804d),(0x4d004003002001,0x7f128027008),(0x4003129002001,0x7f02700804d),(0x33004003002001,0x7f027008)]) (
  TL [(0x300205a162001,0x7f027008004),(0x4003002162001,0x7f027008),(0x30020ee05a001,0x7f027008004),(0x400300205a001,0x7f027008083),(0x5300300205a001,0x7f027008004),(0x400300205a001,0x7f02705d),(0x400300205a001,0x7f093008),(0x19600300205a001,0x7f027008004)]))) (TN (TN (TN (
  TL [(0x41e0003002001,520200),(0x4122003002001,0x7f027008),(0x401e003002001,0x7f027008132),(0x401e003002001,0x7f0270080ca),(0x800400304a001,520231),(0x404b003002001,0x7f027008),(0x800404b002001,520231),(0x12004003002001,520231)]) (
  TL [(0x8004003002001,0x7f0270e5)])) (
  TL [(0x8004003002001,520349),(0x8300400202b001,0x7f027008),(0x5300300202b001,0x7f027008004),(0x400300202b001,0x7f02705d008),(0x400300200117a,0x7f027008),(0x4014003002001,0x7f027008),(0x409e003002001,0x7f027008),(0x409e003002001,159752)])) (TN (
  TL [(0x300205a001023,0x7f027004),(0x4003002001023,0x7f12e027008),(0x30020ee001023,0x7f027008004),(0x4003002001023,0x7f027008083),(0x3126002001023,0x7f027008004),(0x4003002001023,0x7f0270c8),(0x4003002001023,0x7f128027008),(0x3129002001023,0x7f027008004)]) (
  TL [(0x40030020ee001,0x270080ca),(0x1ed004003002001,520231),(0x8004003002001,520686),(0x4003002001007,0x7f027008083),(0x4003002001007,0x7f027008),(0x4003002115001,0x7f027008083),(0x4003002115001,0x7f027008),(0x83004003002001,0x7f0270c8008)])))) (TN (TN (TN (TN (
  TL [(0x8003043002001,520231),(0x400300a002001,0x7f027008),(0x400300a002001,520231),(0x40031de002001,520200),(0x400309a002001,0x7f027008),(0x400309a002001,159752),(0x400301b002001,0x7f0270080ca),(0x1df004003002001,0x7f027008)]) (
  TL [(0xc9004003002001,0x7f093008),(0xca004003002001,0x7f093008),(0x1c2004003002001,0x7f027008),(0x8004003002001,520691),(0x8004003002001,0x7f027124),(0x8004003002001,0x7f0270bc),(0x400300200113d,0x7f027008),(0x8004003002001,688167)])) (
  TL [(0x30020010ed0cc,0x7f027008004),(0x40030020010ed,0x7f0271e6008),(0x210030020010ed,0x7f027008004),(0x40030020010ed,0x7f027008048),(0x300205a0010ed,0x7f027008004),(0x40030020010ed,0x7f027049008),(0x30020ee0010ed,0x27008004),(0x40030020010ed,0x7f027008083)])) (TN (
  TL [(0x3002001023085,0x7f027008004),(0x302f002001023,0x7f027008004),(0x30020010231e2,0x7f027008004),(0x88003002001023,0x7f027008004),(0x4088003002001,0x7f027008),(0x4003002001023,0x7f027008056),(0x56004003002001,0x7f027008),(0x4003002001023,0x7f1e3027008)]) (
  TL [(0x4053003002001,0x7f12e027008),(0x164004003002001,0x7f027008),(0x30020ee001112,0x7f027008004),(0x31eb0020ee001,0x7f027008004),(0x17c0030020ee001,0x7f027008004),(0x417c003002001,0x7f027008),(0x30020ee1ec001,0x7f027008004),(0x40030020ee001,0x7f0270080e3)]))) (TN (TN (
  TL [(0x83003002001020,0x7f027008),(0x3126002001020,0x7f027008004),(0x4003002001020,0x7f0270c8008),(0x3127002001020,0x7f027008004),(0x4003002001020,0x7f128027008),(0x3129002001020,0x7f027008004),(0x4003002001020,0x7f027008132),(0x4003002001020,0x7f133027008)]) (
  TL [(0x4003002052001,0x7f0270c8008),(0x4003002052001,0x7f027008132),(0x4003002052001,0x7f0270080ca),(0x4003002052001,0x7f027134008),(0x4003002001060,0x7f027008),(0x48004003002001,0x7f02705d008),(0x160004003002001,0x7f027008),(0x17b004003002001,0x7f027008)])) (TN (
  TL [(0x4003129002001,0x7f027024008),(0x8030003002001,520231),(0x8004003002001,520401),(0x8004003002001,0x7f0270d2),(0x8004003002001,159954),(0x40e0003002001,0x7f027008),(0xe1004003002001,0x7f027008),(0x4003002001091,0x7f12e008)]) (
  TL [(0x83004003002001,0x7f027008132),(0x83004003002001,0x7f0270080ca),(0x16004003002001,0x7f027008),(0x53003126002001,0x7f027008004),(0x40030020010fe,0x7f027008),(0x4003002117001,0x7f027008),(0x8004003002001,0x7f0930c8),(0x4196003002001,0x7f0270c8008)])))))
noncomputable def s53_st9 (i : Nat) : List Nat := getW swAt (s53_stT9.get (0,0) i)
noncomputable def s53_hT9 : BTree (List Nat) := TN (TN (TN (TN (TN (TN (
  TL [[0x4002003001,0xfa231403e89c4,0xfa201c03e91c5,0xfa275803e988d,0xfa236c03e89da,4098077],[0x1005004003002001,14,0x271221403ea004,0x271473803e8846,0x271674803e8952,0x271834c03e8853,0xfa205403e9153,0xfa655809c68d5,4100122],[0x101101000100200f,3,0xfa231403e89c2,0xfa201803e99c5,0xfa265403e8807,0xfa607803e8996,4098080],[0x100501201000200f,50348051,0xfa203003e980a,0xfa253809c718d,0xfa653c09c598e,0x271e35803e9816,0xfa206003e8817,0xfa606409c80d8,0xfa206c03ea81a],[0x1017003011002001,0x9018004014008,0xfa271003e89c3,0xfa272803e8807,0xfa203803e89cb,0xfa267c03e9893],[0x1009004014008006,0x100200100501801a,3,0x272270803e8942,0x272470c03e8943,0x272861809c98c6,0x272a22c03e8847,0xfa204403e884c,0x272c65c03e8952],[0x101b002001018004,0x1100f01c,0xfa670c03e91c2,0xfa822c03e9007,0x272e48403e999c,0x273048803e90e2],[0x1004002001011003,0x1d01801f00e,0xfa272c03e89c4]]) (
  TL [[0x102301e01803400e,0x100100202c03902f,303108,0xfbe50803e9040,0xfa41100a39883,0x29ce2180a73084,0x2a8e22803e900a,0x2ac864c0aa488c],[0x105b023005003001,8329,0xfa800c09f8882,11217027],[0x1005004049046003,208968,0x2acc70c03f5943,0x28e831003eb804,0x27e432409d9085,0x276422c03eb80a,11221145],[0x10ce023032046009,0x10ec002003005001,6,11223327],[0x18009005003,0xfb050803ee042,0x2ad26480ab3885],[0x1018002049006003,35,0xfb050803ee042,0xfae50c0a3a083,0x2ad464803e9952,11223187],[0x405c034003001,0xfb610c09fa082,0xfbe0100ab5883,0xfbe54c0a66085,0xfbe0580ab61d3,11233494],[0x34003001,0x284450809fa842,0x291e50c0a3b043,0x2ade13c0ab7084,11239759]])) (
  TL [[0x104a00f0020a2003,0xb102a005001,0xfa67100a4ba02,0xfa632c0a4c204,10805515],[0x2046023005003,0x276422c0a4d9c3],[0x2300f002005003],[0x2024023005003,0x27422200a4e9c4],[0x1002023046003005,24,0xfa611c0a4f1c4,0x276422403eb809,0xfa60380a4f88d,0xfa654c0a5008e,0xfa65580a509d3,10818006],[0x100302300200f005,24,0x293c7080a4e9c1,0xfa603c03e980d,0xfa604c0a5188f,10817939],[0x2300500200f,0x294a5180a52046,0x294e5200a53048,0x29521280a54049,0x29565300a5504c,0x295a1380a5604d,0x295e14c0a57052,10846292],[0x109e04a00200f005,98307,0x273a32003eb848,0xfae52403f2148,0xfae02c0a589c9,0xfc85480a2b8cb,0x296425403ef854,10852507]])) (TN (
  TL [[0x100500600203a02f,0x100901e00e036028,0x1c07002906c049,0xfae70809e0201,0x27f281009eca02,0xfbc25003ea091,0xdc28c03ef995],[0x100500200306c032,0x101c03301802805e,110,10408450],[0x1001075002027010,0x74078077012,0x27f683009fd20a,0x27fa44409fe20d,0x27fc47803ec0de,0x280048009ff91f],[0x1012010002,0xfa805c0a00916,0x280446403f00d9,0x280647803ea0de,0xfa23800a0211f,10496288],[0x101200501000200f,0x84003004,0x280c72003e8948,0x280e32803e980a,0xfa203003e880b,0x27fa3340a040cc,0xfa204403e980f,0xfa606403e9953,0xfa206c03ea81a],[0x1002010001006014,0x23018075012080,0x280e42c03ec1c9,0xfa624403ea0ce,0xfbe3800a0491e,10506528],[0x100200101205f010,98423,0x28184680a05912,0xfc23740a0691b,0x281e4840a0711d,0x282048803f00e2],[0x101000508001201f,0x83001002,0x28244800a0891e]]) (
  TL [[0x10c9002039037036,0x100400100e035006,0x3d009005,0xfa221003ef083,0xfaa21803f4085,0xfa265803ee887,0x2a2a46803ea997,11055389],[0x100300100901a006,82027,0xfa671003e91c3,0xfa474003e988d,0xfa667803e89d1],[0x100203d02e001014,0x2301801e0de,0x2a2e45803ea0ce,0x2a3046403e90d9],[0x1400300103d,0xfa420c03e9080,0xfa621803ef885,0xfa403803e980b,4100125],[0x10e103d002003001,5,0x2a3220803e9042,0xfb050c03ee043,0x28d021003ef804,0xfa41180a5f885,0x2a3474803e9812,0x2a3635403e9015,0x2a3865803e9816,0xfa406803ef818],[0x100200901a014006,12289,0xfa674003e99ca],[0x101e04b01400103d,0x1a0030180b8,0xfa801003e8880,0xfa621803ea085,0xfa667003ea0ce,4100320],[0x10010b804b03d014,0x100401e0020dd0d4,20483,0xfa800c03e8840,0xfa80100a8e883,0xfa21180a60085,0xfa253403e880c,0x2a346380a8f18d,0xfa20600a8f994,0xfaa0680a900d8]]))) (TN (TN (TN (
  TL [[0x100600100f002008,0x101a00900404501e,25],[0x104a04700f002003,0x48005018,10326464],[0x100100400200f01b,0x104801803d04c04b,50622508],[0x100400300f002001,57349,0x276632803e884a,0xfa203003e914a,0x276a33c09da0cc,0xfa406809db0d1],[0x1002006003001014,143374,0xfa833809d990a,0x276e46c09da910,4100317],[0x100200301500100b,0x3400504d,0x276842803e888a,0x276c44003ea0cc,0x277047403ea8db,10340514],[0x103404d00300104e,0x201801c04f,0x277645c09dd116],[0x100900800200f006,0x104d00101900501a,327683,0x276e22809d9888,0xfa653403ea80c,0x277463c09dd98d,0x277a36809de0d5]]) (
  TL [[0x100503601a009006,53,0xfa47080ac6a01,0xfae23403ef9c3,0xfa264403e908e,0xfa465803e9094,0xfb466c03e899a],[0x10050f202f03502c,0x1e0f300200e04c,0xfa423003ea08a,0x2b1c45c03fb08e],[0x100503501a009006,54,0xfaa21803ea184,0xfa472403e9087,0xfa425003ea9ca,0xfaa66803e9196,4106651],[0x100503702f03602c,0x100900403400e001,30,0xfc621003e8883,0xfaa21803e9085,4100231],[0x100e00504a02f02c,0x1e009004,0xfae21003e9083,0xfae21803e9085,0xfa402803e9087,0xfa423803e900c],[0x104a02c02f00e034,0x1e005002039001,0xfbe50803e9040,0x28fe20c03eb803,0x2b1e21003e9044,0x29dc2180a66885,0xfa402803e9009,0x2ab47340ac808a,0x2ab864c0abe192],[0x101a03a00902f006,0x49005036002035,0xfbe63c03ea88e,11307535],[0x10c002f04c00502c,0xe500900400e01e,0xfbe21003e8883,0xfaa21803ef805,0xfaa02803ef887,0xfaa23803e908c]])) (
  TL [[0x101801c001034025,0x104a00200c09e003,0xd00504f,0xfbe70c03e9001,0x29cc41403e8885,0xfae03003eb88b,0xfa425003e9012,10959138],[0x103d0cd00f002025,0x100c00a09e01801b,53253,0xfa670803e98c1,0x29d041403e8885,0xfb42440a7490c,0xfb425003e8892,0x29d64880a75120],[0x104a00f04900200d,0x33023003005,0x273c30403e8801,0x28b231003e8844,0x29d842c03ef944,0x29c624403ef84f,10971290],[0x103504903a034005,0x401e00f025,0x273e30403e9001,0x29a870803e9142,0x29b070c03ef943,0xfa401403e9004,0xfa412803e9047,0x28bc22c03eb80b,0xfa45340a5988c,0xfa403c03ee94e,0xfa40400a6f88f,0xfa454c03ef952,0xfbe5580a77193,0x29da6600a75197],[0x100e00300200f001,52],[0x1002027034003001,4,0x27f460809f0082,0x29de20c03eb003,0x296c21403eb004,0xfa654c0a780d3,0xfa60580a789d3,10981590],[0x34003001,0x29e85080a79842,0x290050c0a30043,0x29ea13c0a5b884,10989903],[0x2303401e003001,0x27f650809f0842]])) (TN (
  TL [[0x100200801a009006,217237,0xfae70c0a29a02,0xfa472403ef9c4,0xfbe72c03eb9ca,0xfc626403eb893,4110747],[0x102504503a009006,0x101a09e035001095,0x50003005002,0xfa250409c98c1,0xfa25080a2a181,0xfa250c0a2a9c2,0xfa211c0a2b1c3,0xfa25340a2b88b,0x28b024403e894e,0x28b265c03e8952],[0x100301800202300f,651269,0x272a30803ea002,0x288870c03eb803,0x28ae31803eb806,0x28b425003f2812,0xfae0600a2d855,10674395],[0x100800609500f002,0x101e00d00500c00a,36888,0xfae70c03e88c2,0xfae72803eb0c9,0xfbe25c03eb80c,0xfae66c0a2e899,0x28bc48803eb822],[0x1006045019027008,0x101e00400f001002,0x9501a009,0x28be80403ef981,0xfca23403ec1c4,0x28c084403eb1d1,0xfce7680a30a13],[0x1001019006002008,98318,0xfa87100a31103,0xfa802803e88c7,0x28c646c03ea08d,0x28c847403f18dd,4135138],[0x100100600f002008,0x1806a019,0xfa231c0a32904,0x28ce4780a3310b,0xfd038803eb8e0],[0x100200901a001006,0x802301400301e,0xfa670c09d0101,0xfbe74003ea1c4,4104657]]) (
  TL [[0x10010c206f06a015,0x10040020050c90d5,3,0xfac00c03e8840,0xfac0100a9d083,0xfa60280a61885,0x2a7663403e894d,0xfa653c0a9b98e,0x2a7865003e9953,0x2a7a35803e9816,11137178],[0x100501500100b039,0x10090a702606a003,0x3706b0360e1,0xfa420403e8880,0xfc621403ea181,0xfa421c03ea886,0xfa272c03e91ca,0xfa834403e91d0,0x2a7e84803ea9d1,0xfaa67c03ea99e,4100258],[0x100504000106a026,0x101801c01b0a700b,0x1504b03d04c,0x2a8021403e9080,0x2a7e42c03e9087,0xfaa67003ea89a,11143456],[0x1015034002003001,0x2602a06f00b,0xfb620c03e8880,0xfde21803ed884,0xfa272803e8887,0xfa202c0a9da0a,0x2a6e82c0aa110b,0xfa234403ef8cc,0x2a883780aa1911,0x2a8a48003e8820,11153570],[0x104e034003026001,0x1500401c0a700b,0xfc621003e9080,0xfa421c03f1885,0xfa403003e99ca,0x2a904480aa390c,11159842],[0x10440050d0001015,0x101801e00600206a,0xd20030d1009,0x2a9482803f71c9,0x2a9665403ea80c,4106402],[0x10150020cd0a7026,0x104c01801b00b001,0x300504b03d,0x2a9821403e9880,0xfb472403ed087,0xfaa02c03e99ca,0xfa22300a9190b,0xfaa2440aa690c,0xfaa67003e8892,0x2a9e4880aa7120],[0x5023049015003,0x273c20003e8840,0x2aa021403f5044,0xfa25240a71886,0xfaa0280a9e1c9,0xfaa5580a920ca,11176090]])))) (TN (TN (TN (TN (
  TL [[0x2a00200f003001,0x271480803e8982,0x271c80c03e8803,0x274441003e8804,0xfa231409c5a04,0xfa234403e8807,0xfa607809d1911,4098080],[0x101801c003001004,2,0xfa221403e99c3,0xfa401c09d2105,0xfa803003eb08b,0xfa408809d2912],[0x101b00100200f004,0x301102c018,0xfa221403e99c2,0xfa631c09d3105,0xfa624409d390c,0xfaa38003e8892,4098274],[0x502300f002003,0x272c31003e8844,0xfa201803e9944,0xfaa06809cf0c6],[0x102d00201d011003,0xe001018006,0xfa461003e99c3,0xfa666809d4204],[0x100e017002004006,0x101100100900502f,0x1801d003,0xfaa70c03e91c2,0x272641003e8884,0x275281003e9004,0x273e41c03e9007,0xfae23003e888b,0xfa423803ea88d,0xfa425003e9011,0xfa266803e9196,0xfaa67003ea99b],[0x1002033018011003,0x4001017032,4098499],[0x100e00300f002001,52]]) (
  TL [[0x101e04c02f023018,0x502c00203a0cd,0xfb410c03ea840,0x29d42180aba884,0xfaa52003ea947,0x2a4622403ea809,0xfbe5340aa708c,0x2af26500abe18e],[0x10cd02f02301e018,0x2c00100203a04c,0xfa211003e8840,0x29d62180a74084,0xfa252003e8947,0x2a9a22803e880a,0xfa25340aa788c,0x2af66500abe98f],[0x2300f005002003],[0x404900f002003,0x28ee31003ea004,0x2afc2640a3c0ca],[0x102d018009005003,8274,0x2af46480abf085],[0x102d049023006003,0x1a002018052,0x28f22100a3b883],[0x2304900f002003,0x28f431003ea004,0x2afe2640a3d8ca],[0x4900f002003,0x2b025080ac0041,0x2b065100ac1044,0x28f83240ac2045,0x2a501340a760ca,0x2ac45400aa804e,11282516]])) (
  TL [[0x103504a02303a005,12290,0xfaa11c0a581c3,0x28ae22803eb80a,0x29662300a2e08b,0xfaa53803ea94d,0x298223c03ea80f,0xfbe5480a62091,0x299a64c03eb953,0x299c65803ea956],[0x4900600f002003],[0x102500201500d00c,0x1700b01d00a005,0xfa271003e89c3,0x299e81403e8805,0xfa272c03e89ca,0xfa473003e88cc,0xfa226403eb893,0xfa428803e899f],[0x100500d0c700c00a,0x103403c03d001002,15,0xfa231403e89c4,0xfa405c03f208d,4100258],[0x100200509003404a,0xf00d02500c,0xfa271003e8801,0xfa471403e88c5,0xfa204003eb88d,0xfa275803e8894,0xfa236c03e89da,4100258],[0x100d09004a00c034,67166209,0xfae01003e8840,0xfa20200a58885,0xfa40280a68088,0xfa25480a689ce,0xfa214c0a691d2,0xfa454c0a698d3,0x29a826803e9956],[0x108307500500f002,0xd07800c076,0xfa270803e8801,0xfbe71403e88c5,0xfa225003e8811,0xfbe07803e8996,4126882],[0x108307607500200f,67113080,0xfa202403e8947,0xfbe1280a6a889,0x29ac23003f094a,0x29a463803e894e,0xfbe05803ef94f,0x29b02680a6b8d6]])) (TN (
  TL [[0x7a00200f,0x280651809ff046,0x28565200a15048,0x28265240a08849,0x28581300a0b04a,0x283a1340a1694c,0x28461380a0f94d,0x285e5480a17052,0x28621500a18053],[0x2300200f005,0x280851809ff846],[0x107807607500200f,67113091,0xfa202403e8947,0xfbe1280a04089,0x282e23003f094a,0x286463803e894e,0x284824403ef94f,0x284c35803ef816,0x286826c0a1989a],[8207,0x280a5180a00046,0x286c5200a1a848,0x281c5240a05049,0x282a5280a0904a,0x28705300a1b84c,0x28385340a0c84d,0x28425380a0f04e,0x28745480a1c852,0x287854c0a1d853,0x287c5500a1e854],[0x1052010003080051,0x75006002083005,0xfb064403e988a,0x287e85803ec193,0x287a4740a1391b],[0x1010003076012063,83922946,0x28804700a1411a,0x288248c0a1f11d],[0x100607801003a035,0x101200500200e080,487555,0xfa822c03ea88a,0xfbe64403f108e,0x285246c0a1311a,10590493],[0x1010003002076080,327826,0x286246803e888a,10592541]]) (
  TL [[0x101a001005009006,0x101e06b023014035,16387,0xfa472403e9087,0xfa425003ea9ca,0xfaa66803e9196],[0x102305f01e003001,933893,0x2a5470c03ea143,0x29c031803eb806,0xfae03009f30c9],[0x2303401e003001,0x281650809f3842],[0x10d600200105f01c,0x100500301803400e,47,11098402],[0x1e005003001,0x281e50809f4042],[0x100202f01e003001,0x2302c06d,0xfa211003f0142,0x29c22180a70084,0x2a562540a96193],[0x2301e003001,0x282050809f4842,0x2a5c5100a96844,0x2a605400a97850],[0x1004049024003001,0x1d018005,0x2a6270c03e9943,0x28d631003e9804,0xfa802809d0885,10291339]]))) (TN (TN (
  TL [[0x4900f002003],[0x1029002001028027,0x102f01c00e00301b,364649,0x278280c09efa01,0x27c084409eda05,0x27c484c09f0a12,10426906],[0x100303d028001002,0x2903400e,0x27b881409e1202,0xfb637403ea01b,10428701],[0x103d002001006014,0x106b01a00301e004,0x2f02906c028,0xfb270c09f2a01,0xfb874009e6a03,0xfb866803ea0d4],[0x105f00202800101c,0x106d02c003018004,192553,0x27cc43009e7202,0x27d048409f3917,10438946],[0x100206c00502901f,0x1c028018001003,10385923],[0x1002005001028024,0x32003023018009,0xfa807c09e8202],[0x1029005001028015,0x101c00302606a002,364652,0xfb270c09f5201,0x27ba81409e8a03,0xfa834803ed9d0,0xfbc28803ed99a]]) (
  TL [[0x10040060d0001002,0xe003009018,0x2a1646403ea8d9],[0x101800108100203d,57556,0xfa801403ea002,0x2a1a45c0a80916,0x2a1846403ea8d9,0xfa238803ea8e0],[0x1032005034001002,50581718,0x2a0646403ea017],[0x1006002037034036,0x100500402f001035,9,0xfa221003e9082,0xfaa21803f1885,0x2a0045803e9087,0xfa26680a82119,4106651],[0x100400300200f001,5,0x2a1c34c03e9813,0x2a1e35403e8815,4126746],[0x4900f002003],[0x101e006002003014,0x2f01a004001,4104404],[0x1005002003001015,114726,0xfaa28803ea0d2]])) (TN (
  TL [[0x100f002003019009,0x50023008006005,0x28ee4180a27a03,0x28f247c0a3c10d],[0x105001900200900f,84029443,0xfbe50809cb0c1,0x289660c0a251c2,0x28f43140a28203,0x28f632c0a2c8c6,0x28d423c0a3e10b,0x28e464c03f5011,0x28fc3680a3e8d9],[0x100501a01e009006,0x1008023095036002,4,0xfbe70c03eb9c2,0xfc625003eb88e,0xfbe66803eb996],[0x103a023095009006,0x100f01a005045035,2,0xfae50803f1941,0x28a470c03ef943,0x28b822c03eb847,0xfc65340a2f08c,0x28d223c03f414e,0x28dc24403f194f,0xfae54c03ef952,0xfbe5580a3f993,10744215],[0x100100202e02701b,0xa502c01800404c,0x29028340a4020a,0x290646c0a41112,0x290a4880a42121],[0x1803d00102e002,0xfb43640a43117,0x291046c0a43919,0xfa43880a44921,10768674],[0x102301e01800200f,0x40a800503d02e,0xfa40300a459c8,0x29043340a460cc,4100113],[0x100102602e01500b,0x100504c01800201b,165,0xfa423003ed1c9,0xfa42480a4610c,0x291c4880a4691b]]) (
  TL [[0x10b102a00100200f,0x10030a201804c04b,14,0xfa602803e9888,0xfa223003e988b,0xfa60680aa9a18,0xfbe0740aaa11a,0xfa238803ef8e0],[0x2304a00200f003,0xfa60580aa99d3,11184342],[0x100f0d0043001002,0x90b102a0030a2,0xfa220c03ee082,0xfbe21403ef804,0xfa622003e9886,0xfa602c03e980a,0xfa666003e9997,0xfbe08003ef81d,4102369],[0x104401a009043006,0x10050010b10d002a,0x5000300200f,0x27d820803e9840,0x28e02100a37883,0xfbe0180a64085,0x2a4a2240a7d887,0xfa65340aa204c,0xfa654803e994e,0x2aaa6500aaa193,0x2aae3640aab0d8],[0x102a00104b0b104f,0xe0030a2018,0xfae20c03ee082,0xfa622003ef805,0xfa223003e980a,0xfbe07403e9998,4098274],[0x10010020890a2003,0xb102a04a,0xfae21003ed882],[0x100100205c04a034,61654,0xfa220c03ed882,0xfbe21803ed884,0xfa202803e8887,0xfa223803e880b,0xfbe07803ef81b],[0x10d605c04a00e034,16385,0x27da20803e8840,0x29c820c03e8843,0x299221403ef804,0xfa20240a72886,0xfbe1280aa1089,0xfbe54c0aa288c,0x2aac35803ef816]]))))) (TN (TN (TN (TN (TN (
  TL [[0x1003011004002001,0x1700d01d01500c,0xfa271003e89c3,0x273281403e8805,0xfa272c03e89ca,0xfa473003e88cc,0xfa267c03e9893,4100258],[0x101d01700d01500c,0x1e00400e00b00a,0x273470803e8942,0x273670c03e8943,0x272631003e8844,0x273861003e9144,0x273a22c03eb00a,0xfa254803e900f,0xfa655803e9153,0x273e26809cf197],[0x101e00600100200f,0x101101a009018008,57347,0x274040003e8880,0xfa801403ea1c3,0xfa232403eb0c7,0xfa233803e99ca,0xfac66c03ea097,4110562],[0x101800f002011003,0xe00400101d],[0x101801100f003002,29,0x274270003e9940,0x271270c03e9943,0x272a31403e9805,0x273a31803e9846,0xfa605003e9949,0xfaa06c03ea815],[0x100c00100f002017,0x101100400d005025,3,0xfa231403e89c3,0xfa233003e89ca,0xfa428803e8899],[0x100f002006003001,67190814,0x274040403e8881,0xfa401c03e99c4,0xfa823003e8888,0xfa274403e988d,0xfa667803e9014],[0x1015002003017001,38,0xfa231403e89c4,0xfa223803ea88d,0xfa404803e89d1,4100258]]) (
  TL [[0x10d000100204405c,0x1009018004006005,3,0x2ade84c0ab8a10],[0x10040be00204b01b,0x105c01803d04c001,50352335,0xfbe74003ef805,0x2ae084c0ab6210],[0x10ce0b104400200f,0x10d30d102a0010d0,5,0xfa60240a7e887,0xfa60280ab9089,0xfa60580aa584c,0xfbe0600aaf0d6,0xfbe0680ab98d8],[0x4900f002003],[0x100500200902f006,0x103603a02303501a,67231817,0xfbe63c03ea88e],[0x101e02301800200f,0x40cc005001,0x274c30403ea001,0x2ae870803ef802,0x29d031803ef806,0x29d233009d38c7,0x2a4c23c03f280d,0xfbe0540aa6051,11249882],[0x104b01e023018014,0x40050010db03d,0x274c20003e8840,0xfa211803e8841,0x2a287240abb1c8,0x2a9a33003e880c,0xfa254803e8811,11254167],[0x10d40cf00202300f,0xe602f003,0x2aee2280a93889,0x2aa663403ea80c,0x2af23600abc0d7,0x2af63680abd0d9]])) (
  TL [[0x107c0b302704a003,0x502301800f002,0x296a8040a5a181,0xfa65100a4f983,0xfca02c0a521c4,0x296e83c0a5b1cf,10863062],[0x504a081002003,0x294a71003e9944,0xfa802c0a5c889,0x297435c03f200c,0x29784600a5d8d8,4106267],[0x10050b800f002003,194,0x297c3680a5e8d9,4106267],[0xc3018023014003,0xfa611c0a541c4,0xfa612009ca887,0xfbe0300a2d08b,0x297e73803e994e,0x298073c03e994f,0x298234403ea051,0xfa655803ea815],[0x10a700b015003005,303128,0xfaa11c0a549c4,0xfaa12009ce887,0x29642300a2d84b,0x298473803f214e,0x298673c03ea94f,0x298234003ea810,0xfde55803ea814,10887323],[0x10b10a200200f003,83984458,0x294260803e9942,0x294461003e9944,0x298c4280a628ca,0xfa603c0a5c08d,0xfa60400a6388f,0xfa606403f7811,0xfbe0680a640d9,0xfbe06c0a648da],[0x104a043018023003,20482,0x299474c0a561c4],[0x101800205c005003,190,0x295a7100a65a02,0x299874c03eb80b]])) (TN (
  TL [[0x1012001076010024,83922946,0x28284700a0991a,0xfa807c0a0a91d],[0x100101201501000b,0x1005075080077002,120,0xfa222c03f01c9,0xfa83300a0410b,0xfc437803e8891,0x282e4800a0b11e,4133026],[0x1075001002043010,0x23018006012,0x28324800a0c11e],[0x101007700104f04e,0x80018002,0xfac03003e988a,0x283646c0a0d11a,0x283847403ef8dd,4126754],[0x1001089080002010,0x74078077075,0x283c4800a0e91e],[0x1001010076012046,83922946,0x28404700a0f91a,0xfb02780a1091d,4112415],[0x107700100205c010,0x75005012,0xfbe3780a11213,0x28484800a1191e],[0x100100900200600f,0x100301a005080077,327802,0x280e22403ec007,0x281222803ea149,0xfc40300a0618a,0x284a63803eb14e,0x283463c0a0c08f,0x284c36003ef811,0x28507640a138d9,10569946]]) (
  TL [[0x100101401a009006,438275,0xfa821803ea181,0xfa472803e9087,0xfa474003e99cb,0xfa867803ea1d1],[0x106b026009039006,0x100103601a0a7002,0x50037003005,0xfa850009c9880,0xfa850803e9041,0x28d221003ea003,0x29be2180a60885,0x2a4272003e9148,0x2a4472403ea149,0xfbe54803ea00e,0x2a4865c0a91996],[0x100601406b003001,0x1e00406a01500b,0xfa420403e8880,0xfaa21803f1885,0xfa272c03e9087,0xfaa67803e99d1,4100258],[0x1014006002003001,16459,0xfb820c03e8880,0xfbe21403ef804,0xfa272803e9886,0xfa602c0a8f20a,0x2a3482c0a9290b,0xfa666c03ef80e,4126752],[0x1009001002014006,12314,0xfa665403e99c9],[0x101e04b023018014,929853,0xfa610403e9840,0xfb41180a93084,0xfa81300a8e1c8,0xfaa0440a918cc,0x2a4e65c03e9952],[0x1023050014009003,20482,0x28d421009cb080,0xfbe0180a94085,0x2a3e72403e9949,0x2a4e6580a920cc],[0x100e001002006014,0x100406b03200503d,12318,0x2a5282803ef9c9,4127125]]))) (TN (TN (TN (
  TL [[0x102300f003002005,24],[0x100d03400c00200f,0x400104a00e,0x276822003e8808,0x277023003e900a,0x277834c03e8853,0x277c26803e9153],[0x100505204a051003,0x100400602d053001,2,10353169],[0x100104a03a034035,0x200502f006,0xfa822c03e9089,0x277845809dc88e,0x277c46409de917],[0x5500300200f001,10354771],[0x100502902800200f,0x5e003004058001,0x278461c09e0887,0x278622003ec808,0xfb203003ec80a,0xfae53c09e20cf,0x278c34009e29cf,0x279034409e39d0,0x279234c03eb813,0xfae05403eb814,0xfae06409e50d5,4110362],[0x5800200f,0x279851809e5846,0x279c52009e6848,0x27a052409e7849,0x27a413009e884a,0x27a813409e994c,0x27ac13809ea94d,0x27b054809eb852,0x27b415009ec853],[0x102301e01800200f,103,0x27b851809ed846,0x27bc13809ee84a]]) (
  TL [[0x103a0c002c02f04c,0x10020050010e60cd,0x1e003004,0xfbe00c03e8840,0x2b2421003ed844,0xfa251c0a67085,0xfaa02403e8948,0x2b2622803e880a,0xfa25340aa908c,0x2ab863c0aad98d,11284884]])) (
  TL [[0x34003001,0x27f850809f1042,0x290250c0a30843,0x29f013c0a7b884,10996047],[0x1002034027003001,57359,0xfb610c09f1882,0xfce0100a7d083,0xfa654c0a5c085,0x29f635803e9816],[0x1006002001044027,0x101a00901801e004,0xe0030ce0d10d2,0x29e082c0a7e20a,0x29fa8540a7c20d],[0x100400204c0b301b,0x102c01800f04b001,0x307c0cf0270cd,0xfa672803f2805,0x29f28340a78a0a,4102613],[0x1005004003002001,14,0x29fc70c03e8943,0x28c431003e8844,0xfa201803e9144,0xfa80280a6d0c6,0xfa21300a5c88b,0xfa406803ea156],[0x101a03d003006001,20482,0xfa800c0a31082,0x29742140a31884,0x29fe74803e9046,0x2a026580a800d5,4104280],[0x106a002034003001,4,0x29b420803e8842,0xfc050c03ed843,0xfb451003f1844,0x29b62180a5d885,0x2a0474803e8812,0x2a0034c03e9013,0x2a0626003ea816,11018394],[12289,0x2a0c5080a82842,0x280450c09f2043,0x290e5100a32044,0x2a0e13c0a5e085,0x2a121400a8414f,0x2a161480a85150,11034962]])) (TN (
  TL [[0x101a014009008006,0x1900200100f023,0xfa851003ef943,0xfa80200a269c4,0xfbe0300a2d08b,0x28d073803ef94e,0x28d234403ea14f,0xfbe55803f1815,10703257],[0x1023006005009008,0x50002003001,0x28d641803ea1c3,0x28d847c03ea00d],[0x1006002015001008,0x100901800b003005,0x19095045,0x272640403e88c1,0x28da80403f1801,0xfc670c03e88c2,0xfc601c03f11c4,0xfac2200a2c107,0x28ba2380a2d88d,0xfac74403f19d0,0x28d244803f1812,0xfc666c03f1897,0xfc608803f519f,10711330],[0x100600800100200f,0x901800e0030a2,0xfbe00803e88c1,0xfa23100a23202,0xfac6100a37904,0x289081003e99c4,0xfce23c03e88c7,0xfbe24803eb091,0xfbe07803ef997,0xfbe0800a3811e,4126946],[0x1009002001008006,0x102301e00e00300f,26,0xfbe75803ec1c4],[0x101e01904f018008,0x202304e001045,0xfae50803eb001,0x289c70c03eb143,0xfac01c03eb806,0x28e223c03eb80c,0xfbe54803f1811,0x28e63680a39197],[0x1006005001019009,0x1004002008003023,80,0xfb070c0a23a02,0xfae0340a3a106],[0x104500100605c008,0x101e004003005002,102409,0x28ea80803ea182,0xfae23403ef9c4,0x28ec86003ef9d6]]) (
  TL [[0x1026036037034005,67231745,0x273e20003e9040,0xfa410403ee940,0xfbc10c09dc942,0xfa411003f1143,0xfec5100a2c084,0x28dc21403f1845,0xfa45200a62086,0xfaa0240a9c9c8,0xfa40280a9f1c9,0x2a8262c03e900b,0xfa403c03ea80e,0x2a8c54803e9010,0xfaa05803e9153,0xfaa05c0aa9196,0x2aa26600aa7197],[0x100400f003002001,122894],[0x100e00300f002001,52],[0x10a202a00100200f,0x29028003,0xfa231403e8801,0xfa633403e8807,0xfb623c0a6290d,0xfbe07803ed811,0xfb608003eb8df],[0x102900502800200f,0x5e059003004,0x274430403eb841,0x28de31003eb804,0xfae01803eb805,0x293832c0a720c6,0x29f42340a6310b,0xfb604403ef84f,0xfae06403eb953,4110362],[0x2027003001,0xfa220403e8880,0xfb621003ed883,0xfa603003e9886,0xfa235003e880e,0xfa208003e981e],[0x1005004027003001,216,0x274420003e8840,0x27d620c09d1881,0x298e21403eb004,0xfa602803e8846,0xfa20300a928ca,0x2a863440aa10cc,0xfaa06803e9956],[0x104f03400302a001,0xf00202f0b104e,0xfae20c03ee082,0xfbe01403ef884]])))) (TN (TN (TN (TN (
  TL [[0x3800300200f001,10309715],[0x100600300200f001,0x3b00501a,0x275836809d58d1],[0x3b00300200f001,10315854],[0xf002005003001],[0x100400300200f001,60,0x275633c03e900f,10317978],[0x300200f001,0x276053409d784d],[0x100603a036037035,0x102f03400e03903c,33558533,0x275644409d5110,0x275c45009d6112],[0x103400200300f001,16398,0x276235803ec016]]) (
  TL [[0x105202d049009003,0x33002023,0x28fa2100a3d083,0xfa65480abf885,0x2af064c0abd192],[0x104a02302f049009,0x100503a003002037,51,0x28b220c03ea840,0x2b0a2140a3f084,0x2a482240a76886,0x2b0c6480aa888c,11258259],[0x104a00e03400200f,67985409,0x2b0e22403e8809,0x2ac673c03ef84a,0x2b1035803ef816],[0x4900500f002003],[0x2023005003,0xfb810809df981,0xfae01003ec142,0xfa414c0ac4884,0x2ab264c03e9953],[0x102d0cf052023005,0x30010020d4,0x287e60803e9840,0x2b1421003ea004,0xfa60280a88888,0xfa65340ac588a,0xfa653c0aac18d,0x2ad26400aac98f,0x2af46640abd194],[0x2306304901e003,0x2b1870c03ea143,10467529],[0x2304901e003,0x288250809fc042]])) (
  TL [[0x100d00500200c03a,0x103500909e025045,149,0x29b280803e8802,0xfa271003e89c3,0xfa272803e8809,0xfae24c03e89cb,0xfa267c03e8899,4100258],[0x101b00200509e025,0x10a500c03e01801c,61503,0xfa470803e9001,0xfae22c03ef9c3,0xfa425003e9012,4127132],[0x100d00c00100200a,0x3400503d,0x29b440c03e8803,0xfa231403e89c4,0xfc823403e888a,0x29b647403e901b,4100258],[0x100100f00200c00a,0xc900503d00d,0x29b841003e8804,0xfa437803e88c5,0xfba2880a6e920],[0x1004001002006014,0x100d00500c003018,107,0x272640403e8881,0x29bc80403e9001,0xfa470c03e9002,0xfa222003ef9c4,0xfbe23403ef88c,0xfa274403e91d0,0x29be45003e9014,0xfb467803e9099,0xfa428803ef99f],[0x105f00d02500c00a,0x100203409e01c001,446469,0xfa221403f09c3,0xfae0300a70105,10946850],[0x100b00d01500c005,0x3400f00100a,0xfa200803e8801,0xfa251003e8943,0xfa21140a6b1c4,0xfa45140a2c0c5,0xfa212003e8847,0x29642300a2e84b,0x29c473803e894e,0xfa404003e894f,0xfa40500a6f8d0,0xfa455c03e8956,0x29c666803ed159],[0x102a00103400200f,0xd00500c04a,0xfa200803e8801,0xfa20100a68a02,0x29a48100a72104,0xfa204403e88c5,0xfbe07803e8894,0x29ca48003e8820,4126882]])) (TN (
  TL [[0x109500201a009006,81928,0xfa871003eb9c3,0xfa872c03e99ca,0xfac66c03ea093],[0x100100201905f008,0x2301800f00601e,0xfa401c03ea1c4,0x288445403ea08d,0x288646403f18d9,4135138],[0x101a002009008006,0x4300e003001,0xfbe72c03ef9c4,4110483],[0x100900201e04f008,0x1800604e019096,0xfb071003e98c1,0xfae23403eb807,0xfbe24803f1810,0xfae65c03ef9d6,0xfae06c03eb1da,0xfbe67c03eb81d,4110562],[0x100109601904f008,0x100f01e04e04504d,5,0xfae00803e9840,0x288821403eb804,0xfa602003eb806,0xfa60280a22888,0xfa653803f180c,0x288e7400a231ce,0x289074803e9952,0xfae05403e9813,0x289465c0a248d5,4110362],[0x100808000900200f,24,0xfbe00803ea001,0xfbe01c03ea1c6,0xfa824803ea011,0xfac65c03eb196,0xfbe0800a25a1c,4126946],[0x100300108000200f,634885,0xfa802403ec007,0xfa80280a26089,0xfa852c0a2688a,0xfb003803f100c,0xfb003c0a2418e,0xfb05400a2718f,0x289e75003ef811,0xfa855c0a28214,0x28a236003ef818,0x28a436803ef81a],[0x1002023003019009,0x100400600801e032,80,4104643]]) (
  TL [[0x1005023001024009,0x10060030440ce002,204804],[0x103d049003006001,0x23018002,0x28d620c03ea002,0x2a646480a36084],[0x102600100d00c015,0x100e01d00b003005,94218,0xfa271003e89c3,0x2a6681403e8805,0xfa223803ea88d,0xfa274403e89d0,0xfa267c03e9012,4100258],[0x106a00106f01500b,0x4100203c005,0x2a6845803ea0cc,0x2a6a45c03e90d7,4122786],[0x100b03406a003001,21,0xfa220c03e8880,0xfa221c03f2086,0xfa403003e880b,0xfa428803e901b],[0x106a002034003001,4,0x2a6c20803e8842,0xfc050c03ed843,0xfb451003f1844,0x29c42180a61085,0x2a6e74803e8812,0x2a7034c03e9013,0x2a7226803f7016],[0x10050260010d6015,0x10d80320af01c003,215,0xfa274003e89ca,0xfaa28803ea0d2],[0x101500100506f06a,0x30260c200b,0xfbc21003e8880,0xfa221c03ea886,0xfa267003ea80c,0xfaa28803e90de]]))) (TN (TN (
  TL [[0x100102902800200f,385113,0xfb603809f188d,0xfb803c09f588e,0xfb854c03ed811,0x27d835803ee016,0xfb606003ed817,0xfb806409f68d8,4126746],[0x1001029002043028,0x100e01801e004006,47,0x278880c09f7202,10451478],[0x100200400104f01c,0x106c03400e003018,47,0x278a80803eb9c2,0xfb865403eb012],[0x102900100205b028,0x101c06c005018059,430127,0x278c80c09f8202,10455574],[0x1046002005032029,0x28023018009001,0x27e443409e3a02,0xfb807c03ee09e],[0x100102900205c028,0x1c00501b059,0x279080c09f9a02,0x27e885809ef205,10463768],[0x100200500306c02d,0x1018004006028052,458799,0x27ae80803eb9c2,0xfb865409fb204,0xfb866003ee196],[0x100200502900301c,0x2f028004009063,0x27ee43409ec202,10469667]]) (
  TL [[0x100400300104f01c,0x2f00e04e002],[0x10020520af02d003,0x1004006051005,0x2a228680a8820b],[0x100500600203a02f,0x101e00e0350af001,0xb501c003049009,0x2a2482c03ef9c9,0xfaa25003ea091],[0x10af002092003032,0x101c001033005018,181],[0x100400300200f001,220,0x28ca31003ea004,0x29b831803eb046,0xfbc0680a330ca],[0x104b00100200f03d,0xb801801b,0x2a2846c0a8991a,0xfaa38003ea81d,4098274],[0x101a003014006001,83894333,0x28ce2100a32883,0xfa41180a5e885,0x2a2664c0a8a192,11053272],[0x106a0c9003015001,4,0x29b820c03e8843,0x297c21403eb804,0xfaa54c0a6e886,0x2a2a35803e9016,11055258]])) (TN (
  TL [[0x100100205c02e01b,0x4c005018,0x292046c0a47a13,10783010],[0x102301e01800200f,16550,0x29105180a41846,0x29201380a4684a],[0x401e00200f005,0x29125180a42046],[0x102301e01800200f,0x40a500104c,0xfa402803e9147,0x291c2300a4608a,0x29222440a4918f],[0x102301e01800200f,4,0x29145180a42846,0x29285240a49849,0x292c5340a4a84d],[0x18046023005003,0xfa65480a4b9ce,10797522],[0x107402300200f005,0x18001012,0x293222403e9809,0xfa65380a4d18b,0x29366400a4c18e],[0x2024023005003,0x274222c0a4d1c3]]) (
  TL [[0x10520020a204a003,4177,0xfae20c03ee082,0x2ab085803e9816,0x2ab286803e999a,0x2aae46c03e981b],[0x103a00100204a034,0x100604c02f039035,0x2a009005004,0xfae20c03ef882,0xfbe21403e8884,0xfbe21c03ef886,0xfbe22c03ea80a,0x2ab48440aa308e,0x2ab685803e8996,0xfbe06803ef997,0x2ab88680aab11a],[0x102a043034003001,4,0xfb610c09f7882,0xfbe0100aae883,0xfa60580a65085,11202774],[0x1044001043002006,0x100301a0d0023009,122894,11203088],[0x101904f01e018008,0x102304e005001045,4,0x274830403ea001,0x277670803eb942,0x2abe70c03ea143,0x29cc31803eb806,0xfae03003ea007,0xfbe54803f1811,11207063],[0x103d00201e003001,84807715,0x274820003e9040,0xfac00c09d2881,0xfa41180a38884,0x2ac272403e9809,0x2a8e33003e900c,0xfbc0600aa40d1],[0x104f04a01c023003,192514,0x2ac02100a39083,11210885],[0x100200400104f01c,0x100500301803404e,47,0x2ac683c03ef00c]])))))
noncomputable def s53_h9 (i : Nat) : List Nat := s53_hT9.get [] i
noncomputable def s53_chk9 (j : Nat) : Bool := stOKF false s53_T s53_t 8 523 s53_st8 (s53_st9 j) (s53_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_0 : sp s53_chk9 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_1 : sp s53_chk9 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_2 : sp s53_chk9 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_3 : sp s53_chk9 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_4 : sp s53_chk9 32 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_5 : sp s53_chk9 32 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_6 : sp s53_chk9 32 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_7 : sp s53_chk9 32 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_8 : sp s53_chk9 32 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C9_9 : sp s53_chk9 9 288 := span_ok (by decide +kernel)
private theorem s53_C9 : sp s53_chk9 297 0 := (range_split s53_C9_0 (range_split s53_C9_1 (range_split s53_C9_2 (range_split s53_C9_3 (range_split s53_C9_4 (range_split s53_C9_5 (range_split s53_C9_6 (range_split s53_C9_7 (range_split s53_C9_8 s53_C9_9)))))))))
theorem s53_I9 : LevelNF false s53_T 9 297 s53_st9 := levelStepF s53_B s53_W s53_I8 s53_C9
noncomputable def s53_stT10 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x400300200101a,0x7f027008),(0x400301b002001,0x7f027008),(0x400300200101d,0x7f027008),(0x401e003002001,0x7f027008),(0x4003002001020,0x7f027008),(0x4d004003002001,0x7f027008),(0x4003002001023,0x7f027008),(0x8004003002001,0x7f027024)]) (
  TL [(0x8004003002001,520339),(0x4196003002001,0x7f027008),(0x132004003002001,0x7f027008),(0x8004003002001,0x7f133027),(0xca004003002001,0x7f027008),(0x8004003002001,0x7f027134)])) (
  TL [(0x400300205a001,0x7f027008),(0x8004003002001,0x7f027049),(0x400300212d001,0x7f027008),(0x8004003002001,0x7f12e027),(0x40030020ee001,0x7f027008),(0x40031f8002001,0x7f027008),(0x83004003002001,0x7f027008),(0x4003126002001,0x7f027008)])) (TN (
  TL [(0x4003002001091,0x7f027008),(0x4003002001091,520200),(0x8004003002001,0x7f1f7027),(0x40030020010ed,0x7f027008),(0x400300202b001,0x7f027008),(0x4021003002001,0x7f027008),(0x4003002052001,0x7f027008),(0x48004003002001,0x7f027008)]) (
  TL [(0x8004003002001,0x7f0270c8),(0x4003127002001,0x7f027008),(0x8004003002001,0x7f128027),(0x4003129002001,0x7f027008),(0x4053003002001,0x7f027008),(0x8004003002001,0x7f02705d),(0x41f9003002001,0x7f027008),(0x8004003002001,0x7f093027)]))
noncomputable def s53_st10 (i : Nat) : List Nat := getW swAt (s53_stT10.get (0,0) i)
noncomputable def s53_hT10 : BTree (List Nat) := TN (TN (TN (
  TL [[0x101e01700300f001,5,0x271470809c4942,0x271870c09c5943,0x271c31009c6844,0x272011409c7944,0x272431809c8846,0x272812c09c984a,0x272c13009ca88b,0x273014409cb84f,0x273454c09cc952,0x273865c09cd956,0x273c16809ce859,10287195],[0x3c00200300f001,0x274243809d010d,0x274643c09d10cf,0x274a34409d2110,0x274e16809d3111],[0x101e03400f003001,57349,0x275212809d41c3,0x275655809d508b],[0x103400300200100f,303109,0x275a12809d6088,0x275e53c09d704c,0x276245009d80d3,0x276616409d90d5,10330202],[0x100500106900200f,0x6800301e,0x276c70809daa01,0x277081009dba02,0x277413409dca05,0x277813c09dd94d,0x277c14009de94f,0x278014409df950,0x278414c09e0992,0x278815009e1953,0x278c15409e2954,0x279056409e3859,0x279416c09e485a],[0x500107800200f,0x279851c09e5847,0x279c12809e6889,0x27a012c09e794a,0x27a413009e894b,0x27a853c09e984f,0x27ac54009ea850,0x27b035809eb851,0x27b445c09ec916,0x27b846009ed8d8,0x27bc56409ee859,0x27c016c09ef85a],[0x100101e09502300f,3,0x271c30409f0841,0x27c610809f1141,0x27ca70809f2142,0x27ce70c09f3143,0x27d211809f4145,0x272611c09f50c6,0x27d622c09d4848,0x27da13409f604c,0x27de53809f714d,0x27e223c09f804f,0x27e614409f9150,0x27ea14c09fa152,0x27ee55009fb193,0x27f255c09fc055,0x27f616809fd197,10477786],[0x102301e01800200f,0x50040010a5,0x27fc51c09fe847,0x280013009ff88a,0x280444c0a00851,0x28083680a01919,10496282]]) (
  TL [[0x4900f003,0x27f410c09ce040,0x29402100a4f844,0x28ae1200a15845,0x28f452c0a3804a,0x293053c0a4394c,0x294414c0a50852],[0x104903400500200f,0x301e068001,0x28b01280a1d947,0x29466340a2e14a,0x29488500a4414f],[0x100100f023003005,24,0x276650409ce840,0x27ba50809e3842,0x29025340a21048,0x291a6400a5298e,0x293a6500a53192],[0xf02304901e003,0x27bc50809e4042,0x295046c0a53885],[0x106804901e034005,0x2300100f,0x274e50009cf040,0x279210809da141,0x295210c09ef942,0x295450c09f5083,0x27f821009fd844,0x28582180a0c885,0x28861200a1e147,0x29561240a24948,0x29585240a29089,0x28e22300a2c84a,0x295a5380a4114d,0x295e1480a5718e,0x29626480a58152,0x293264c0a4a853,10817940],[0x104a049023003005,0x1e01800100f,0x279410809cf840,0x288812009f0142]])) (
  TL [[0x106b01e023003001,15,0x271c2000a25040,0x272e1040a25940,0x277810c09d6942,0x27e011009e7143,0x282821409f8884,0x28985200a12846,0x289c1240a269c8,0x28a07240a27949,0x28a43300a2884c,0x28a61440a1f84e,0x28aa1580a2a152,0x28ae65c0a2b196,0x28b21680a2c058],[0x102306d01e003001,15,0x279e50809de842,0x284c1180a2d084,0x28b81540a2d90f,0x28bc3680a2e919,10680602],[0x23001005003,0x27a050c09df043],[0xf023049003001,0x27a250809df842,0x281021009f9043,0x28c21480a30085,10686615],[0x100f068005003001,213022,0x27242000a31840,0x27301040a32140,0x278010c09d7142,0x27e611009e9143,0x282a2140a00144,0x28ca5200a13886,0x28ce1240a331c8,0x28d27240a34149,0x28a43280a3504a,0x28801380a3594a,0x28d85480a2984f,0x28dc1580a36953,0x28e065c0a37956,10717338],[0x101e00200300f001,0x3400e068005,0x28e68400a3920f],[0x101e03400300f001,303109,0x278220809cc840,0x28ea20c0a3a043,0x281211409fa044,0x28501180a0b085,0x28ec1240a19087,0x28a81280a3b889,0x28f053c0a3604c,0x28f46500a3c953,0x28f83580a3d856,0x28fc15c0a3e956,0x29003600a3f858,0x29041680a40859],[0x100f01e034003001,5,0x27a650c09e1043,0x282e21409fa844,0x29081580a419ce]])) (TN (
  TL [[0x101802300f003005,122881,0x280e70c0a031c2,0x281064009ca047,0x28146500a04952,10508695],[0x2300f005,0x281a5080a06141,0x281e70c0a07143,0x275411c09ca846,0x282012809f5849,0x282452c0a0884b,0x28281340a0994c,0x282c53c0a0a84e,0x28301440a0b850,10537044],[0x504900f002003,10539159],[0x106804903400500f,122881,0x27243040a0d841,0x283a5080a0e141,0x283e50c0a0f1c2,0x28421100a101c3,0x284451009f50c4,0x27d812809cb047,0x28465340a0808b,0x284a13c0a1214e,0x284e2440a1314f,0x285254c0a14152,0x285665c0a15156,10576026],[0x101e00f034003001,425989,0x277410c0a16a00,0x27da11009e5943,0x282221409fe944,0x285e8240a171c9,0x286282c0a1820a,0x28661580a191d2,10592598],[0xf034003001,0x277610c0a1a882,0x27dc11009e6143,0x282421409ff144,0x286c34c0a11846,0x28704540a1b8d5,0x28745580a1c856,0x28781680a1d858],[0x100500300200100f,123097,0x287c82c0a1e9c8,0x28801440a1f84f,0x28841640a20953,0x288816c0a2185a],[0xc900300f001,0x27de1100a22883,0x28481180a09885,0x288e3580a23153,0x28921680a240d8]]) (
  TL [[0x103400301801e001,83947555,0x275e50409cd040,0x27a850809e1842,0x290a21009fb083,0x28821200a14846,0x28da1300a4308a,0x290e6500a3c14d,0x29123680a44055],[0x100f023003005001,426014,0x27aa50c09e2043,10768846],[0xf023049001003,0x27ac50809e2842,0x281421009fb843,0x29181480a45885,0x291c25c0a46896],[0x1e00f034003001,0x27ae50c09e3043,0x280251009fc044,0x291e7380a0c085,0x29221580a48210,10785110],[0x10d201e02300200f,50352129,0x287251c0a19847,0x28c252c0a2a84a,0x29266340a3704c,0x29185400a4204f,0x29288500a48851,10791002],[0x10cd02301801e00f,50352129,0x275610409cd840,0x28541180a4b084,0x287451c0a1a047,0x28ac2240a23148,0x28de1300a4b88a,0x29241440a3c94d,0x29323600a4c194,10801370],[0x100100f003002005,0x1e018023,10803597],[0x502304900f003,0x281621009fc843,0x293a2580a4e085,10809495]]))
noncomputable def s53_h10 (i : Nat) : List Nat := s53_hT10.get [] i
noncomputable def s53_chk10 (j : Nat) : Bool := stOKF false s53_T s53_t 9 297 s53_st9 (s53_st10 j) (s53_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C10_0 : sp s53_chk10 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C10_1 : sp s53_chk10 6 32 := span_ok (by decide +kernel)
private theorem s53_C10 : sp s53_chk10 38 0 := (range_split s53_C10_0 s53_C10_1)
theorem s53_I10 : LevelNF false s53_T 10 38 s53_st10 := levelStepF s53_B s53_W s53_I9 s53_C10
noncomputable def s53_stT11 : BTree (Nat × Nat) := 
  TL [(0x8004003002001,520231)]
noncomputable def s53_st11 (i : Nat) : List Nat := getW swAt (s53_stT11.get (0,0) i)
noncomputable def s53_hT11 : BTree (List Nat) := 
  TL [[104,0x271450009c4840,0x271850409c5841,0x271c50809c6842,0x272050c09c7843,0x272421009c8844,0x272811409c9944,0x272c51809ca846,0x273051c09cb847,0x273452009cc848,0x273852409cd849,0x273c12c09ce84a,0x274013009cf94b,0x274413409d094c,0x274813809d194d,0x274c53c09d284f,0x275054009d3850,0x275414409d4990,0x275854809d5852,0x275c15009d6853]]
noncomputable def s53_h11 (i : Nat) : List Nat := s53_hT11.get [] i
noncomputable def s53_chk11 (j : Nat) : Bool := stOKF false s53_T s53_t 10 38 s53_st10 (s53_st11 j) (s53_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s53_C11 : sp s53_chk11 1 0 := span_ok (by decide +kernel)
theorem s53_I11 : LevelNF false s53_T 11 1 s53_st11 := levelStepF s53_B s53_W s53_I10 s53_C11
theorem s53_L : LowN false s53_R s53_T 12 := lowSearchF s53_B s53_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 11 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 1230913399410332991 1519143809990989119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 12 := s53_L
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

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩], 19⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_96015__k13_aux

theorem PEqualNP.Outside.V_meta_96015__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706344455822238389912411373853152575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706344455822238389912411373853152575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96015__k13_aux.upper, PEqualNP.Outside.V_meta_96015__k13_aux.lower⟩
