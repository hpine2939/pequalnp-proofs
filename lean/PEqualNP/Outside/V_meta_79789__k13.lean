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
def sepPair (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) : List (Nat × Nat × Nat) :=
  posRows.filterMap fun pm =>
    let m := sepFold u pm.2 (Nat.xor full T) rest
    bif Nat.beq m 0 then none else some (pm.1, pm.2, m)
def sepFast (u : Bool) (pm m a b z : Nat) (ka kb : Bool) : Bool :=
  let m0 := sepStep u pm m z
  bif Nat.beq m0 0 then false else
    let m1 := bif ka then sepStep u pm m0 a else m0
    bif Nat.beq m1 0 then false else
      let m2 := bif kb then sepStep u pm m1 b else m1
      !(Nat.beq m2 0)
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
    (hpos : posRows.all (posOK T) = true)
    (h : (sepPair u T posRows rest).any (fun r => sepFast u r.2.1 r.2.2 a b (nb o a b) ka kb) = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm, m⟩, hmem, hf⟩ := List.any_eq_true.mp h
  simp only [sepPair, List.mem_filterMap] at hmem
  obtain ⟨⟨p', pm'⟩, hp', hfm⟩ := hmem
  cases hm0 : Nat.beq (sepFold u pm' (Nat.xor full T) rest) 0
  · rw [hm0, Bool.cond_false] at hfm
    have heq := Option.some.inj hfm
    have hp_eq : p' = p := (Prod.mk.inj heq).1
    have hpm_eq1 : pm' = pm := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hm_eq : sepFold u pm' (Nat.xor full T) rest = m := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq; subst hpm_eq1; subst hm_eq
    have hp_ok := List.all_eq_true.mp hpos (p', pm') hp'
    simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp_ok
    obtain ⟨⟨hp1, hp2⟩, hpm_eq⟩ := hp_ok
    have hpm_sh := Nat.eq_of_beq_eq_true hpm_eq
    subst hpm_sh
    dsimp only [sepFast] at hf
    cases h0z : Nat.beq (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
    · rw [h0z, Bool.cond_false] at hf
      cases h1z : Nat.beq (bif ka then sepStep u (Nat.shiftLeft 1 p') (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
      · rw [h1z, Bool.cond_false] at hf
        let mBase := sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest
        let m0 := sepStep u (Nat.shiftLeft 1 p') mBase (nb o a b)
        let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p') m0 a else m0
        let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p') m1 b else m1
        have hnz : m2 ≠ 0 := by intro hz; change !(Nat.beq m2 0) = true at hf; rw [hz, Nat.beq_refl] at hf; exact Bool.noConfusion hf
        have hex : ∃ n, m2.testBit n = true := by
          by_contra hnone; apply hnz; apply Nat.eq_of_testBit_eq; intro n
          rw [Nat.zero_testBit]
          cases hb : m2.testBit n
          · rfl
          · exact False.elim (hnone ⟨n, hb⟩)
        obtain ⟨n, hn_bit⟩ := hex
        have hlt_m : m2 < 2 ^ 64 := by
          have hb0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 64 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 64 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 64 := by cases ka <;> [exact hb2; exact sepStep_le hb2]
          cases kb <;> [exact hb3; exact sepStep_le hb3]
        have hn128 : n < 64 := by
          by_contra hge
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hn_bit; exact Bool.noConfusion hn_bit
        have ⟨hm1, hb_ok⟩ : m1.testBit n = true ∧ (!kb || same u (p', n) b) = true := by
          cases kb
          · exact ⟨hn_bit, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hn_bit; exact ⟨h1, by simp [h2]⟩
        have ⟨hm0, ha_ok⟩ : m0.testBit n = true ∧ (!ka || same u (p', n) a) = true := by
          cases ka
          · exact ⟨hm1, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hm1; exact ⟨h1, by simp [h2]⟩
        obtain ⟨hmB, hz_ok⟩ := sepStep_bit hn128 hm0
        obtain ⟨hxt, hrest⟩ := sepFold_bit hn128 rest _ hmB
        rw [tb_xor, full_testBit, decide_eq_true hn128, Bool.true_xor, Bool.not_eq_true'] at hxt
        have hsepOK : sepOK T (p', n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn128, hp2, hxt]
        have hsepEv : sepEval u rest a b (nb o a b) ka kb (p', n) = true := by
          simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
        exact sep_sound hsepOK hsepEv
      · rw [h1z, Bool.cond_true] at hf; cases hf
    · rw [h0z, Bool.cond_true] at hf; cases hf
  · rw [hm0, Bool.cond_true] at hfm; cases hfm
abbrev PCutV := CutV × Nat × Bool × Bool × Nat × Nat
def prepCuts (u : Bool) (shCuts : List CutV) (rest : List Nat) (a b : Nat) : List PCutV :=
  shCuts.filterMap fun c =>
    bif rest.all (av u c.1 c.2.2.2) then
      some (c, sumc c.1 rest, av u c.1 c.2.2.2 a, av u c.1 c.2.2.2 b, cn c.1 a, cn c.1 b)
    else none
def pCutEval (u : Bool) (k z : Nat) (ka kb : Bool) (pc : PCutV) : Bool :=
  let c := pc.1
  let sr := pc.2.1
  let ava := pc.2.2.1
  let avb := pc.2.2.2.1
  let ca := pc.2.2.2.2.1
  let cb := pc.2.2.2.2.2
  (!ka || ava) && (!kb || avb) &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0))))
  else ava && avb &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0)))))
theorem pCutEval_sound {u k rest a b z ka kb} {shCuts : List CutV}
    (h : (prepCuts u shCuts rest a b).any (pCutEval u k z ka kb) = true) :
    ∃ c ∈ shCuts, cutEval u k rest a b z ka kb c = true := by
  obtain ⟨pc, hmem, hpe⟩ := List.any_eq_true.mp h
  simp only [prepCuts, List.mem_filterMap] at hmem
  obtain ⟨c, hc, hfm⟩ := hmem
  cases hall : rest.all (av u c.1 c.2.2.2)
  · rw [hall, Bool.cond_false] at hfm; cases hfm
  · rw [hall, Bool.cond_true] at hfm
    have heq := Option.some.inj hfm
    subst heq
    refine ⟨c, hc, ?_⟩
    unfold cutEval
    rw [hall, Bool.true_and]
    dsimp only [pCutEval] at hpe
    have hka : keepB u c.1 c.2.2.2 ka a = (!ka || av u c.1 c.2.2.2 a) := by cases ka <;> rfl
    have hkb : keepB u c.1 c.2.2.2 kb b = (!kb || av u c.1 c.2.2.2 b) := by cases kb <;> rfl
    have hca : keepC c.1 ka a = (bif ka then cn c.1 a else 0) := by cases ka <;> rfl
    have hcb : keepC c.1 kb b = (bif kb then cn c.1 b else 0) := by cases kb <;> rfl
    rw [hka, hkb, hca, hcb]
    exact hpe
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
def KWIndep (S : Finset Sig) (T : Sig) (P : Finset Sig) : Prop :=
  ∃ own : Sig → Row → Row → Prop,
    (∀ v p n, own v p n → v ∈ P ∧ bit p v = true ∧ bit n v = false) ∧
    (∀ v w p n, own v p n → own w p n → v = w) ∧
    (∀ v p n p' n', own v p n → own v p' n' → own v p n') ∧
    (∀ v ∈ P, ∀ p n, bit p T = true → bit n T = false →
      bit p v = true → bit n v = false →
      (∀ u ∈ S, u ≠ v → ¬(bit p u = true ∧ bit n u = false)) → own v p n)
def KWCover (m : Nat) (S : Finset Sig) (T : Sig) : Prop :=
  ∃ col : Sig → Fin m, ∀ c : Fin m, KWIndep S T (S.filter fun v => col v = c)
theorem kwIndep_singleton (S : Finset Sig) (T a : Sig) : KWIndep S T {a} := by
  refine ⟨fun v p n => v = a ∧ bit p a = true ∧ bit n a = false, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
  · intro v hv p n _ _ hp hn _; rw [Finset.mem_singleton.mp hv] at *; exact ⟨rfl, hp, hn⟩
private lemma mono_bin_no_sep {d : Nat} (d01 : d = 0 ∨ d = 1) {a b : Sig} {p n : Row}
    (ha : ¬(bit p a = true ∧ bit n a = false)) (hb : ¬(bit p b = true ∧ bit n b = false)) :
    ¬(bit p (bin d a b) = true ∧ bit n (bin d a b) = false) := by
  rw [bit_bin, bit_bin]
  rcases d01 with rfl | rfl <;>
    cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
private lemma kwIndep_drop {T a b : Sig} {U P : Finset Sig} {d : Nat} (d01 : d = 0 ∨ d = 1)
    (haP : a ∉ P) (hbP : b ∉ P)
    (h : KWIndep (insert (bin d a b) U) T P) :
    KWIndep (insert a (insert b U)) T P := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨own, hval, huniq, hrect, ?_⟩
  intro v hv p n hpT hnT hpv hnv honly
  apply hcov v hv p n hpT hnT hpv hnv
  intro u hu huv
  rcases Finset.mem_insert.mp hu with rfl | huU
  · apply mono_bin_no_sep d01
    · exact honly a (by simp) (fun h => haP (h ▸ hv))
    · exact honly b (by simp) (fun h => hbP (h ▸ hv))
  · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_subset {S P Q : Finset Sig} {T : Sig} (hQP : Q ⊆ P) (h : KWIndep S T P) : KWIndep S T Q := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨fun v p n => v ∈ Q ∧ own v p n, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨hvQ, ho⟩; exact ⟨hvQ, (hval v p n ho).2⟩
  · rintro v w p n ⟨_, ho1⟩ ⟨_, ho2⟩; exact huniq v w p n ho1 ho2
  · rintro v p n p' n' ⟨hvQ, ho1⟩ ⟨_, ho2⟩; exact ⟨hvQ, hrect v p n p' n' ho1 ho2⟩
  · intro v hvQ p n hpT hnT hpv hnv honly; exact ⟨hvQ, hcov v (hQP hvQ) p n hpT hnT hpv hnv honly⟩
private lemma kwIndep_fork2 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (haU : a ∉ U) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert a (insert b (P'.erase (bin d a b)))) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  have hPU : P'.erase (bin d a b) ⊆ U := by
    intro v hv; obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp hv
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  let pick : Row → Row → Sig := fun p n => if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)
  have pick_not : ∀ p n, pick p n ∉ P'.erase (bin d a b) := by
    intro p n hm; have := hPU hm; simp only [pick] at this
    split at this <;> split at this <;> contradiction
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ P'.erase (bin d a b) ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = pick p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), (hval' v p n ho).2⟩
    · obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨by simp only [pick]; split <;> split <;> simp, ?_⟩
      simp only [pick]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpz hnz ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, rfl⟩
    · exact huniq' v w p n ho1 ho2
    · exact absurd (huniq' v (bin d a b) p n ho1 ho2 ▸ hv) (Finset.notMem_erase (bin d a b) P')
    · exact absurd (huniq' (bin d a b) w p n ho1 ho2 ▸ hw) (Finset.notMem_erase (bin d a b) P')
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) (pick_not p' n')
    · exact absurd (e1 ▸ hw) (pick_not p n)
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, ?_⟩
      simp only [pick] at e1 e2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at e2 ⊢; exact e2
      · rw [if_neg hd0] at e1 ⊢; exact e1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hva | hv1
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => haU (h ▸ hu))
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, ?_⟩
      simp only [pick]; rcases d01 with rfl | rfl <;> simp [hpv, hnv]
    · rcases Finset.mem_insert.mp hv1 with hvb | hv2
      · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
          honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
        have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
        obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
        have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
        subst hwz
        have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
          (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
        refine Or.inr ⟨hoz, ?_⟩
        rw [bit_bin] at hpw hnw
        simp only [pick]
        rcases d01 with rfl | rfl <;>
          cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
      · refine Or.inl ⟨hv2, ?_⟩
        have hvU : v ∈ U := hPU hv2
        apply hcov' v (Finset.mem_of_mem_erase hv2) p n hpT hnT hpv hnv
        intro u hu huv
        rcases Finset.mem_insert.mp hu with rfl | huU
        · exact mono_bin_no_sep d01 (honly a (by simp) (fun h => haU (h ▸ hvU))) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
        · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_fork1 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert b ((P'.erase (bin d a b)).erase a)) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  let Q := (P'.erase (bin d a b)).erase a
  have hQU : Q ⊆ U := by
    intro v hv
    obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  have hbQ : b ∉ Q := fun hb => hbU (hQU hb)
  let pickB : Row → Row → Prop := fun p n => if d = 0 then bit n a = true else bit p a = false
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ Q ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = b ∧ pickB p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hpb⟩
    · exact ⟨Finset.mem_insert_of_mem hv, (hval' v p n ho).2⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp only [pickB] at hpb
      rcases d01 with h0 | h1
      · rw [h0] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
      · rw [h1] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hv' : v ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hv
      rw [huniq' v (bin d a b) p n ho1 ho2] at hv'; exact absurd hv' (Finset.notMem_erase (bin d a b) P')
    · have hw' : w ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hw
      rw [←huniq' (bin d a b) w p n ho1 ho2] at hw'; exact absurd hw' (Finset.notMem_erase (bin d a b) P')
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1, hpb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hpb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) hbQ
    · exact absurd (e1 ▸ hw) hbQ
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, e1, ?_⟩
      simp only [pickB] at hpb1 hpb2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at hpb2 ⊢; exact hpb2
      · rw [if_neg hd0] at hpb1 ⊢; exact hpb1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hvb | hvQ
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
      have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, rfl, ?_⟩
      rw [bit_bin] at hpw hnw
      simp only [pickB]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
    · refine Or.inl ⟨hvQ, ?_⟩
      have hvU : v ∈ U := hQU hvQ
      have hva : v ≠ a := (Finset.mem_erase.mp hvQ).1
      apply hcov' v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvQ)) p n hpT hnT hpv hnv
      intro u hu huv
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact mono_bin_no_sep d01 (honly a (by simp) hva.symm) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
      · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
theorem kwCover_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) :
    KWCover (k + 2 - S.card) S T := by
  classical
  induction run using Live.ind with
  | stop hp =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun c => ?_⟩
    have hc0 : c.val = 0 := by have := c.isLt; simp at this; omega
    have hfilt : ({T} : Finset Sig).filter (fun _ => (⟨0, by simp⟩ : Fin (0 + 2 - ({T} : Finset Sig).card)) = c) = {T} := by
      ext v; simp [Fin.ext_iff, hc0]
    rw [hfilt]; exact kwIndep_singleton {T} T T
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have d01 : d = 0 ∨ d = 1 := by rcases hd with h | ⟨h, _⟩; omega; exact Bool.noConfusion h
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have hsz : (insert (bin d a b) U).card ≤ k + 1 := live_size tail
    obtain ⟨col', hcol'⟩ := ih
    have hm'_eq : k + 2 - (insert (bin d a b) U).card = k + 1 - U.card := by omega
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have hS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
      have hcardS : (insert a (insert b U)).card = U.card := by rw [hS]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨k + 2 - (insert (bin d a b) U).card + 1, by omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card + 1
        · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
            constructor
            · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
              · dsimp at hv; omega
              · exact h2
              · dsimp at hv; have := (col' v).isLt; omega
            · rintro rfl; simp [hab.symm]
          rw [hfilt]; exact kwIndep_singleton _ T b
        · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
          let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
          let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcb hvcol.symm
            simp only [hva, hvb, ↓reduceIte] at hvcol
            exact ⟨Finset.mem_insert_of_mem (hS ▸ hvS), hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert b ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase a) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hva : v = a
              · subst hva; simp at hvcol; exact absurd hvcol.symm hca
              · by_cases hvb : v = b
                · exact Or.inl hvb
                · simp only [hva, hvb, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hva, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hva, hvz, hv', hvcol⟩)
              · exact ⟨Or.inr (Or.inl rfl), by simp [hab.symm, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
          rw [hfilt]
          exact kwIndep_fork1 d01 hab hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hva, hvb, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcomm : bin d a b = bin d b a := by rcases d01 with rfl | rfl <;> simp [bin, BitVec.and_comm, BitVec.or_comm]
      have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = b then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = a then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T b
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert a ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase b) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hvb : v = b
              · subst hvb; simp at hvcol; exact absurd hvcol.symm hcb
              · by_cases hva : v = a
                · exact Or.inl hva
                · simp only [hvb, hva, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hvb, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hvb, hvz, hv', hvcol⟩)
              · exact ⟨Or.inl rfl, by simp [hab, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hva : v ≠ a := fun h => haU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hvb, hva, hvcol]⟩
          rw [hfilt, Finset.insert_comm a b U]
          have hmem' : bin d b a ∈ (insert (bin d b a) U).filter (fun v => col' v = c') := by
            rw [←hcomm]; exact Finset.mem_filter.mpr ⟨by simp, hcz⟩
          have htail' : Live false T k (insert (bin d b a) U) := by rw [←hcomm]; exact tail
          have hcc' : KWIndep (insert (bin d b a) U) T ((insert (bin d b a) U).filter (fun v => col' v = c')) := by
            rw [←hcomm]; exact hcol' c'
          have h1 := kwIndep_fork1 d01 hab.symm haU (Finset.filter_subset _ _) hmem' htail' hcc'
          rw [←hcomm] at h1; exact h1
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hvb : v ≠ b := by rintro rfl; simp at hvcol; exact hcb hvcol.symm
            have hva : v ≠ a := by rintro rfl; simp [hab] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hvb, hva, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a ∨ v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, by have := c.isLt; omega⟩
      by_cases hcz : col' (bin d a b) = c'
      · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
        have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
            insert a (insert b (((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b))) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
          constructor
          · rintro ⟨hvS, hvcol⟩
            by_cases hva : v = a
            · exact Or.inl hva
            · by_cases hvb : v = b
              · exact Or.inr (Or.inl hvb)
              · simp only [hva, hvb, or_self, ↓reduceIte] at hvcol
                have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                exact Or.inr (Or.inr ⟨fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩)
          · rintro (rfl | rfl | ⟨hvz, hv', hvcol⟩)
            · exact ⟨Or.inl rfl, by simp [hczv]⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [hczv]⟩
            · have hvU : v ∈ U := hv'.resolve_left hvz
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
        rw [hfilt]
        exact kwIndep_fork2 d01 hab haU hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
      · let P := (insert a (insert b U)).filter (fun v => col v = c)
        have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, true_or, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, or_true, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hPU : P ⊆ U := by
          intro v hv; have hvS := (Finset.mem_filter.mp hv).1
          exact ((Finset.mem_insert.mp hvS).resolve_left (fun h => haP (h ▸ hv)) |> Finset.mem_insert.mp).resolve_left (fun h => hbP (h ▸ hv))
        have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
          intro v hv
          have hvU := hPU hv
          have hva : v ≠ a := fun h => haU (h ▸ hvU)
          have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
          have hvcol := (Finset.mem_filter.mp hv).2
          simp only [col, hva, hvb, or_self, ↓reduceIte, Fin.ext_iff] at hvcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvU, Fin.ext hvcol⟩
        exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
def kwEdgeF (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  bif only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
      only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b) then
    some (a, b)
  else none
private lemma only_in_live {l : List Nat} {T k p n a : Nat}
    (run : Live false (W T) k (l.map W).toFinset)
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), W a ∈ (l.map W).toFinset ∧
      bit ⟨p, hp⟩ (W a) = true ∧ bit ⟨n, hn⟩ (W a) = false ∧
      ∀ u ∈ (l.map W).toFinset, u ≠ W a → ¬(bit ⟨p, hp⟩ u = true ∧ bit ⟨n, hn⟩ u = false) := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  obtain ⟨v, hv, hpv, hnv⟩ := mono_row_difference run rfl (r := ⟨p, hp⟩) (s := ⟨n, hn⟩)
    (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hpv hnv
  have hxa : x = a := by
    rcases hl x hx with (h | h) | h
    · rw [h] at hpv; exact Bool.noConfusion hpv
    · rw [h] at hnv; exact Bool.noConfusion hnv
    · exact Nat.eq_of_beq_eq_true h
  subst hxa
  refine ⟨hp, hn, hv, by rw [bit_W]; exact hpv, by rw [bit_W]; exact hnv, ?_⟩
  intro u hu hne ⟨hpu, hnu⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [bit_W] at hpu hnu
  rcases hl y hy with (h | h) | h
  · rw [h] at hpu; exact Bool.noConfusion hpu
  · rw [h] at hnu; exact Bool.noConfusion hnu
  · exact hne (by rw [Nat.eq_of_beq_eq_true h])
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x ∈ l, x < 2^64)
    (run : Live false (W T) k (l.map W).toFinset)
    {col : Sig → Fin m} (hcol : ∀ c : Fin m, KWIndep (l.map W).toFinset (W T) ((l.map W).toFinset.filter fun v => col v = c))
    {q : KwD} (hT : kwOK T q = true) {a b : Nat} (he : kwEdgeF l q = some (a, b)) :
    col (W a) ≠ col (W b) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeF] at he
  cases hchk : (only l q.1 q.2.2.1 (findW l q.1 q.2.2.1) && only l q.2.2.2.1 q.2.1 (findW l q.1 q.2.2.1) &&
      only l q.1 q.2.2.2.2.1 (findW l q.1 q.2.2.2.2.1) && only l q.2.2.2.2.2 q.2.1 (findW l q.1 q.2.2.2.2.1) &&
      !(Nat.beq (findW l q.1 q.2.2.1) (findW l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findW l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findW l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hne⟩ := hchk
    obtain ⟨hp, hna, haM, hpa1, hna1, ho1⟩ := only_in_live run h1 t1 t5
    obtain ⟨hpa, hn, _, hpa2, hna2, ho2⟩ := only_in_live run h2 t2 t4
    obtain ⟨_, hnb, hbM, hpb1, hnb1, ho3⟩ := only_in_live run h3 t1 t6
    obtain ⟨hpb, _, _, hpb2, hnb2, ho4⟩ := only_in_live run h4 t3 t4
    intro hceq
    let c := col (W (findW l q.1 q.2.2.1))
    obtain ⟨own, _, huniq, hrect, hcov⟩ := hcol c
    have haP : W (findW l q.1 q.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨haM, rfl⟩
    have hbP : W (findW l q.1 q.2.2.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨hbM, hceq.symm⟩
    have oa1 := hcov _ haP ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t5) hpa1 hna1 ho1
    have oa2 := hcov _ haP ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t2) (by rw [bit_W]; exact t4) hpa2 hna2 ho2
    have oa := hrect _ _ _ _ _ oa1 oa2
    have ob1 := hcov _ hbP ⟨q.1, hp⟩ ⟨q.2.2.2.2.1, hnb⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t6) hpb1 hnb1 ho3
    have ob2 := hcov _ hbP ⟨q.2.2.2.2.2, hpb⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t3) (by rw [bit_W]; exact t4) hpb2 hnb2 ho4
    have ob := hrect _ _ _ _ _ ob1 ob2
    have hW := huniq _ _ _ _ oa ob
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2) with
  | some (a, b), some (b', c), some (c', a') =>
    Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
  | _, _, _ => false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^64)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwK3 kwAt l e0 e1 e2 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 2 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK3 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
    cases r1 : kwEdgeF l (kwAt e1) with
    | none => rw [r0, r1] at h; cases h
    | some p1 =>
      cases r2 : kwEdgeF l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h
        simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeF_diff lt run hcol h0 r0
        have d1 := kwEdgeF_diff lt run hcol h1 r1
        have d2 := kwEdgeF_diff lt run hcol h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        have c0 := (col (W p0.1)).isLt; have c1 := (col (W p0.2)).isLt; have c2 := (col (W p1.2)).isLt
        have n0 : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
        have n1 : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
        have n2 : (col (W p1.2)).val ≠ (col (W p0.1)).val := fun e => d2 (Fin.ext e)
        omega
def kwK4 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 e3 e4 e5 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2),
        kwEdgeF l (kwAt e3), kwEdgeF l (kwAt e4), kwEdgeF l (kwAt e5) with
  | some (a, b), some (a1, c), some (a2, d), some (b1, c1), some (b2, d1), some (c2, d2) =>
    Nat.beq a a1 && Nat.beq a a2 && Nat.beq b b1 && Nat.beq b b2 && Nat.beq c c1 && Nat.beq c c2 && Nat.beq d d1 && Nat.beq d d2
  | _, _, _, _, _, _ => false
theorem kwK4_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length + 1 = k) (lt : ∀ x ∈ l, x < 2^64)
    {e0 e1 e2 e3 e4 e5 : Nat}
    (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h3 : kwOK T (kwAt e3) = true) (h4 : kwOK T (kwAt e4) = true) (h5 : kwOK T (kwAt e5) = true)
    (h : kwK4 kwAt l e0 e1 e2 e3 e4 e5 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card + 1 = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 3 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK4 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
  cases r1 : kwEdgeF l (kwAt e1) with
  | none => rw [r0, r1] at h; cases h
  | some p1 =>
  cases r2 : kwEdgeF l (kwAt e2) with
  | none => rw [r0, r1, r2] at h; cases h
  | some p2 =>
  cases r3 : kwEdgeF l (kwAt e3) with
  | none => rw [r0, r1, r2, r3] at h; cases h
  | some p3 =>
  cases r4 : kwEdgeF l (kwAt e4) with
  | none => rw [r0, r1, r2, r3, r4] at h; cases h
  | some p4 =>
  cases r5 : kwEdgeF l (kwAt e5) with
  | none => rw [r0, r1, r2, r3, r4, r5] at h; cases h
  | some p5 =>
    rw [r0, r1, r2, r3, r4, r5] at h
    simp only [Bool.and_eq_true] at h
    have d0 := kwEdgeF_diff lt run hcol h0 r0
    have d1 := kwEdgeF_diff lt run hcol h1 r1
    have d2 := kwEdgeF_diff lt run hcol h2 r2
    have d3 := kwEdgeF_diff lt run hcol h3 r3
    have d4 := kwEdgeF_diff lt run hcol h4 r4
    have d5 := kwEdgeF_diff lt run hcol h5 r5
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1] at d1
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.2] at d2
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.1.1.2] at d3
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.2] at d4
    rw [←Nat.eq_of_beq_eq_true h.1.1.2, ←Nat.eq_of_beq_eq_true h.2] at d5
    have ca := (col (W p0.1)).isLt; have cb := (col (W p0.2)).isLt
    have cc := (col (W p1.2)).isLt; have cd := (col (W p2.2)).isLt
    have nab : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
    have nac : (col (W p0.1)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
    have nad : (col (W p0.1)).val ≠ (col (W p2.2)).val := fun e => d2 (Fin.ext e)
    have nbc : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d3 (Fin.ext e)
    have nbd : (col (W p0.2)).val ≠ (col (W p2.2)).val := fun e => d4 (Fin.ext e)
    have ncd : (col (W p1.2)).val ≠ (col (W p2.2)).val := fun e => d5 (Fin.ext e)
    omega
def KWOwnU (S : Finset Sig) (T : Sig) (pol : Sig → Bool) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = pol v ∧ bit n v = !(pol v)) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
def KWRoomsU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ pol owns, KWOwnU S T pol owns
def uPolA (d : Nat) (pz : Bool) : Bool := if d = 3 then !pz else pz
def uPolB (d : Nat) (pz : Bool) : Bool := if d = 2 then !pz else pz
def uPickA (d : Nat) (pz : Bool) (a : Sig) (p n : Row) : Prop :=
  if d = 0 then (if pz then bit n a = false else bit p a = false)
  else if d = 1 then (if pz then bit p a = true else bit n a = true)
  else if d = 2 then (if pz then bit n a = false else bit p a = false)
  else (if pz then bit n a = true else bit p a = true)
private lemma uPickA_valid {d : Nat} (hd : d < 4) (pz : Bool) (a b : Sig) (p n : Row)
    (hpz : bit p (bin d a b) = pz) (hnz : bit n (bin d a b) = !pz) :
    (uPickA d pz a p n → bit p a = uPolA d pz ∧ bit n a = !(uPolA d pz)) ∧
    (¬uPickA d pz a p n → bit p b = uPolB d pz ∧ bit n b = !(uPolB d pz)) := by
  rw [bit_bin] at hpz hnz
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
    simp [uPickA, uPolA, uPolB, pa, na, pb, nb'] at hpz hnz ⊢
private lemma uPickA_rect {d : Nat} (pz : Bool) (a : Sig) (p n p' n' : Row) :
    (uPickA d pz a p n → uPickA d pz a p' n' → uPickA d pz a p n') ∧
    (¬uPickA d pz a p n → ¬uPickA d pz a p' n' → ¬uPickA d pz a p n') := by
  unfold uPickA
  split_ifs <;> exact ⟨fun h1 h2 => by assumption, fun h1 h2 => by assumption⟩
theorem kwLeafU (T : Sig) : KWRoomsU {T} T := by
  refine ⟨fun _ => true, fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
theorem kwForkU {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U) (hz : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWRoomsU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol' v
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ U ∧ own' v p n) ∨
    (own' z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
  refine ⟨pol, own, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := htot' p n hp hn
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · exact ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
      · exact ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
    · exact ⟨v, Or.inl ⟨hvU, hv⟩⟩
  · intro v p n ho
    rcases ho with ⟨hvU, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
    · have hva : v ≠ a := fun h => ha (h ▸ hvU)
      have hvb : v ≠ b := fun h => hb (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [pol, hva, hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
      exact ⟨by simp, by simp [pol, hv.1, hv.2]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hpa
      exact ⟨by simp, by simp [pol, hab.symm, hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
    · exact huniq' v w p n ho1 ho2
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · rw [hv, hw]
    · exact absurd hpa1 hpa2
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · exact absurd hpa2 hpa1
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
    · exact Or.inl ⟨hvU, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hvU) ha
    · exact absurd (e2 ▸ hvU) hb
    · exact absurd (e1 ▸ hwU) ha
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
    · exact absurd (e1.symm.trans e2) hab
    · exact absurd (e1 ▸ hwU) hb
    · exact absurd (e1.symm.trans e2) hab.symm
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
theorem kwTightU {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (tight : S.card = k + 1) :
    KWRoomsU S T := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact kwLeafU T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    exact kwForkU hd4 hab ha hb fresh (ih tail eq)
def KWSplitU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ (A : Finset Sig) (g : Sig), A ⊆ S ∧ KWRoomsU A g ∧
    ∃ (pol0 : Sig → Bool) (own0 : Sig → Row → Row → Prop),
      (∀ v p n, own0 v p n → v ∈ S \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v)) ∧
      (∀ v w p n, own0 v p n → own0 w p n → v = w) ∧
      (∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n') ∧
      (∀ p n, bit p T = true → bit n T = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
private lemma kwSplitU_keep {T a b : Sig} {U : Finset Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (haU : a ∈ U) (hbU : b ∉ U) (hzU : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWSplitU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  have hS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU)
  refine ⟨{a}, a, by simp, kwLeafU a, fun v => if v = b then uPolB d pz else pol' v,
    fun v p n => (v ∈ U.erase a ∧ own' v p n) ∨ (own' z p n ∧ v = b ∧ ¬uPickA d pz a p n), ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hnb⟩
    · obtain ⟨hva, hvU⟩ := Finset.mem_erase.mp hv
      have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [hva]⟩, by simp [hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hnb
      exact ⟨Finset.mem_sdiff.mpr ⟨by simp, by simp [hab.symm]⟩, by simp [hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hvU : v ∈ U := Finset.mem_of_mem_erase hv; rw [huniq' v z p n ho1 ho2] at hvU; exact absurd hvU hzU
    · have hwU : w ∈ U := Finset.mem_of_mem_erase hw; rw [←huniq' z w p n ho1 ho2] at hwU; exact absurd hwU hzU
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl, hnb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hnb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ Finset.mem_of_mem_erase hv) hbU
    · exact absurd (Finset.mem_of_mem_erase hw) hbU
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, rfl, (uPickA_rect pz a p n p' n').2 hnb1 hnb2⟩
  · intro p n hpT hnT
    obtain ⟨v, hv⟩ := htot' p n hpT hnT
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · right; obtain ⟨_, hpz, hnz⟩ := hval' z p n hv
        have ha1 := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
        rw [ha1.1, ha1.2]; cases uPolA d pz <;> simp
      · left; exact ⟨b, Or.inr ⟨hv, rfl, hpa⟩⟩
    · by_cases hva : v = a
      · subst hva; right; obtain ⟨_, hpv, hnv⟩ := hval' v p n hv
        rw [hpv, hnv]; cases pol' v <;> simp
      · left; exact ⟨v, Or.inl ⟨Finset.mem_erase.mpr ⟨hva, hvU⟩, hv⟩⟩
theorem kwSplitU_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (hcard : S.card = k) :
    KWSplitU S T := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    simp at hcard
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have li := live_size tail
    by_cases haU : a ∈ U
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU] at hcard; omega
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU] at hcard
        exact kwSplitU_keep hd4 hab haU hbU hzU (kwTightU tail (by omega))
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU] at hcard
        have hfl := flip_flip hd
        have hfl4 : flipOp d < 4 := by rcases hfl.1 with h | ⟨_, h⟩ <;> omega
        have hbf : bin d a b = bin (flipOp d) b a := bin_flip hd a b
        have hzU' : bin (flipOp d) b a ∉ U := by rw [←hbf]; exact hzU
        have htail' : Live true T k (insert (bin (flipOp d) b a) U) := by rw [←hbf]; exact tail
        have hcard'' : (insert (bin (flipOp d) b a) U).card = k + 1 := by rw [←hbf]; omega
        rw [Finset.insert_comm a b U]
        exact kwSplitU_keep hfl4 hab.symm hbU haU hzU' (kwTightU htail' hcard'')
      · rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU] at hcard
        obtain ⟨A, g, hAS', hAg, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := ih tail (by omega)
        set z := bin d a b
        by_cases hzA : z ∈ A
        · let A' := insert a (insert b (A.erase z))
          have hAEU : A.erase z ⊆ U := by
            intro v hv; obtain ⟨hvz, hvA⟩ := Finset.mem_erase.mp hv
            exact (Finset.mem_insert.mp (hAS' hvA)).resolve_left hvz
          have hAeq : insert z (A.erase z) = A := Finset.insert_erase hzA
          have hAg0 : KWRoomsU (insert (bin d a b) (A.erase z)) g := by change KWRoomsU (insert z (A.erase z)) g; rw [hAeq]; exact hAg
          have hAg' : KWRoomsU A' g := kwForkU hd4 hab (fun h => haU (hAEU h)) (fun h => hbU (hAEU h))
            (Finset.notMem_erase z A) hAg0
          have hsdiff : insert a (insert b U) \ A' = insert z U \ A := by
            ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨rfl | rfl | hvU, hva, hvb, hvA⟩
              · exact absurd rfl hva
              · exact absurd rfl hvb
              · exact ⟨Or.inr hvU, fun h => hvA ⟨fun e => hzU (e ▸ hvU), h⟩⟩
            · rintro ⟨rfl | hvU, hvA⟩
              · exact absurd hzA hvA
              · exact ⟨Or.inr (Or.inr hvU), fun e => haU (e ▸ hvU), fun e => hbU (e ▸ hvU), fun h => hvA h.2⟩
          refine ⟨A', g, ?_, hAg', pol0, own0, ?_, huniq0, hrect0, hcov0⟩
          · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv1; simp
            rcases Finset.mem_insert.mp hv1 with rfl | hv2; simp
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAEU hv2))
          · intro v p n ho; rw [hsdiff]; exact hval0 v p n ho
        · have hAU : A ⊆ U := fun v hv => (Finset.mem_insert.mp (hAS' hv)).resolve_left (fun e => hzA (e ▸ hv))
          have haA : a ∉ A := fun h => haU (hAU h)
          have hbA : b ∉ A := fun h => hbU (hAU h)
          let pz := pol0 z
          let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol0 v
          let own : Sig → Row → Row → Prop := fun v p n =>
            (v ∈ U \ A ∧ own0 v p n) ∨
            (own0 z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
          refine ⟨A, g, fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAU hv)), hAg,
            pol, own, ?_, ?_, ?_, ?_⟩
          · intro v p n ho
            rcases ho with ⟨hvUA, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
            · obtain ⟨hvU, hvA⟩ := Finset.mem_sdiff.mp hvUA
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              obtain ⟨_, hpv, hnv⟩ := hval0 v p n ho
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), hvA⟩, by simp [pol, hva, hvb, hpv, hnv]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).1 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, haA⟩, by simp [pol, hv.1, hv.2]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).2 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, hbA⟩, by simp [pol, hab.symm, hv.1, hv.2]⟩
          · intro v w p n h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
            · exact huniq0 v w p n ho1 ho2
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · rw [hv, hw]
            · exact absurd hpa1 hpa2
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · exact absurd hpa2 hpa1
            · rw [hv, hw]
          · intro v p n p' n' h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
            · exact Or.inl ⟨hv, hrect0 v p n p' n' ho1 ho2⟩
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) haU
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) hbU
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) haU
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
            · exact absurd (e1.symm.trans e2) hab
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) hbU
            · exact absurd (e1.symm.trans e2) hab.symm
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
          · intro p n hpT hnT
            rcases hcov0 p n hpT hnT with ⟨v, hv⟩ | hg
            · obtain ⟨hvSA, _, _⟩ := hval0 v p n hv
              obtain ⟨hvS', hvA⟩ := Finset.mem_sdiff.mp hvSA
              rcases Finset.mem_insert.mp hvS' with rfl | hvU
              · by_cases hpa : uPickA d pz a p n
                · exact Or.inl ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
                · exact Or.inl ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
              · exact Or.inl ⟨v, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvU, hvA⟩, hv⟩⟩
            · exact Or.inr hg
def onlyU (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => (Nat.testBit x p == Nat.testBit x n) || Nat.beq x a)
def findWU (l : List Nat) (p n : Nat) : Nat :=
  (l.find? (fun x => Nat.testBit x p != Nat.testBit x n)).getD 0
def kwPolU (l : List Nat) (q : KwD) : Option Nat :=
  let a := findWU l q.1 q.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 != Nat.testBit a q.2.2.2.1) then
    some a
  else none
def kwEdgeU (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findWU l q.1 q.2.2.1
  let b := findWU l q.1 q.2.2.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 == Nat.testBit a q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 b && onlyU l q.2.2.2.2.2 q.2.1 b && (Nat.testBit b q.1 == Nat.testBit b q.2.2.2.2.2) &&
      !(Nat.beq a b) then
    some (a, b)
  else none
def kwListU (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then (kwPolU l q).isSome
  else (kwEdgeU l q).isSome
private lemma onlyU_own {l : List Nat} {T p n a : Nat} {pol : Sig → Bool} {own : Sig → Row → Row → Prop}
    (H : KWOwnU (l.map W).toFinset (W T) pol own)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), own (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.1 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.2.1 v _ _ hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with heq | hxa
  · rw [h1, h2] at heq; cases pol (W x) <;> simp at heq
  · rw [Nat.eq_of_beq_eq_true hxa] at hv; exact hv
private lemma findWU_lt {l : List Nat} (lt : ∀ x ∈ l, x < 2^64) (p n : Nat) : findWU l p n < 2^64 := by
  unfold findWU
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => exact Nat.two_pow_pos 64
  | some x => exact lt x (List.mem_of_find?_eq_some hf)
theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2^64) (q : KwD) (hT : kwOK T q = true) (h : kwListU l q = true) :
    Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨pol, own, H⟩ := kwTightU run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwListU] at h
  cases hsent : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hsent, Bool.cond_false] at h
    dsimp only [kwEdgeU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
        onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
        !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h3⟩, h4⟩, _⟩, hne⟩ := hchk
      obtain ⟨_, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨_, _, oa2⟩ := onlyU_own H h2 t2 t4
      obtain ⟨_, _, ob1⟩ := onlyU_own H h3 t1 t6
      obtain ⟨_, _, ob2⟩ := onlyU_own H h4 t3 t4
      have ee := H.2.2.1 _ _ _ _ (H.2.2.2 _ _ _ _ _ oa1 oa2) (H.2.2.2 _ _ _ _ _ ob1 ob2)
      have heq := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  · rw [hsent, Bool.cond_true] at h
    dsimp only [kwPolU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
      obtain ⟨hp1, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨hp2, _, oa2⟩ := onlyU_own H h2 t2 t4
      have v1 := (H.2.1 _ _ _ oa1).2.1
      have v2 := (H.2.1 _ _ _ oa2).2.1
      rw [bit_W] at v1 v2
      exact hdiff (v1.trans v2.symm)
private lemma onlyU_split {l : List Nat} {T p n a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64),
      (W a ∈ (l.map W).toFinset \ A ∧ own0 (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
      (W a ∈ A ∧ ((bit ⟨p, hp⟩ g = true ∧ bit ⟨n, hn⟩ g = false ∧ ownA (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
                  (bit ⟨p, hp⟩ g = false ∧ bit ⟨n, hn⟩ g = true ∧ ownA (W a) ⟨n, hn⟩ ⟨p, hp⟩))) := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  have huniq : ∀ v ∈ (l.map W).toFinset, bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v → v = W a := by
    intro v hv hne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W, bit_W] at hne
    rcases hl x hx with heq | hxa
    · exact absurd heq hne
    · rw [Nat.eq_of_beq_eq_true hxa]
  rcases hcov0 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn) with ⟨v, hv⟩ | hg
  · obtain ⟨hvSA, h1, h2⟩ := hval0 v _ _ hv
    have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases pol0 v <;> simp
    have hva : v = W a := huniq v (Finset.mem_sdiff.mp hvSA).1 hne
    subst hva; exact Or.inl ⟨hvSA, hv⟩
  · cases hpg : bit ⟨p, hp⟩ g <;> cases hng : bit ⟨n, hn⟩ g
    · exact absurd (hpg.trans hng.symm) hg
    · obtain ⟨v, hv⟩ := hAg.1 ⟨n, hn⟩ ⟨p, hp⟩ hng hpg
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inr ⟨rfl, rfl, hv⟩⟩
    · obtain ⟨v, hv⟩ := hAg.1 ⟨p, hp⟩ ⟨n, hn⟩ hpg hng
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inl ⟨rfl, rfl, hv⟩⟩
    · exact absurd (hpg.trans hng.symm) hg
private lemma kwPolU_in_A {l : List Nat} {T a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (hp : kwPolU l q = some a) : W a ∈ A := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, _⟩, t4⟩, t5⟩, _⟩ := hT
  dsimp only [kwPolU] at hp
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
  · rw [hchk, Bool.cond_false] at hp; cases hp
  · rw [hchk, Bool.cond_true] at hp
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Option.some.inj hp).symm
    subst ha_eq
    simp only [Bool.and_eq_true, bne_iff_ne] at hchk
    obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
    obtain ⟨hp1, _, r1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hp2, _, r2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    rcases r1 with ⟨hSA1, ho1⟩ | ⟨hA1, _⟩
    · rcases r2 with ⟨_, ho2⟩ | ⟨hA2, _⟩
      · have v1 := (hval0 _ _ _ ho1).2.1
        have v2 := (hval0 _ _ _ ho2).2.1
        rw [bit_W] at v1 v2
        exact False.elim (hdiff (v1.trans v2.symm))
      · exact hA2
    · exact hA1
private lemma kwEdgeU_diff {l : List Nat} {T a b : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (lt : ∀ x ∈ l, x < 2^64)
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (huniq0 : ∀ v w p n, own0 v p n → own0 w p n → v = w)
    (hrect0 : ∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n')
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (he : kwEdgeU l q = some (a, b)) :
    (W a ∈ A) ↔ (W b ∉ A) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeU] at he
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
      !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findWU l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hpa_eq⟩, h3⟩, h4⟩, hpb_eq⟩, hne⟩ := hchk
    have hWne : W (findWU l q.1 q.2.2.1) ≠ W (findWU l q.1 q.2.2.2.2.1) := by
      intro ee; have := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [this, Nat.beq_refl] at hne; exact Bool.noConfusion hne
    obtain ⟨hp, hna, ra1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hpa, hn, ra2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    obtain ⟨_, hnb, rb1⟩ := onlyU_split hAS hAg hval0 hcov0 h3 t1 t6
    obtain ⟨hpb, _, rb2⟩ := onlyU_split hAS hAg hval0 hcov0 h4 t3 t4
    have hA_claim : ∀ (x : Nat) (hxA : W x ∈ A) (hxe : Nat.testBit x q.1 = Nat.testBit x q.2.2.2.1)
        (r1 : (bit ⟨q.1, hp⟩ g = true ∧ bit ⟨q.2.2.1, hna⟩ g = false ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩) ∨
              (bit ⟨q.1, hp⟩ g = false ∧ bit ⟨q.2.2.1, hna⟩ g = true ∧ ownA (W x) ⟨q.2.2.1, hna⟩ ⟨q.1, hp⟩))
        (r2 : (bit ⟨q.2.2.2.1, hpa⟩ g = true ∧ bit ⟨q.2.1, hn⟩ g = false ∧ ownA (W x) ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩) ∨
              (bit ⟨q.2.2.2.1, hpa⟩ g = false ∧ bit ⟨q.2.1, hn⟩ g = true ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.2.2.2.1, hpa⟩)),
        (bit ⟨q.1, hp⟩ g = true ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
        (bit ⟨q.1, hp⟩ g = false ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
      intro x _ hxe r1 r2
      rcases r1 with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases r2 with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
      · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
      · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
    constructor
    · intro haA hbA
      rcases ra1 with ⟨hSA, _⟩ | ⟨_, ra1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases ra2 with ⟨hSA, _⟩ | ⟨_, ra2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases rb1 with ⟨hSA, _⟩ | ⟨_, rb1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      rcases rb2 with ⟨hSA, _⟩ | ⟨_, rb2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      have ha_o := hA_claim _ haA hpa_eq ra1' ra2'
      have hb_o : (bit ⟨q.1, hp⟩ g = true ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
                  (bit ⟨q.1, hp⟩ g = false ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
        rcases rb1' with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases rb2' with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
        · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
        · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
      rcases ha_o with ⟨hg1, oa⟩ | ⟨hg1, oa⟩ <;> rcases hb_o with ⟨hg2, ob⟩ | ⟨hg2, ob⟩
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
      · rw [hg1] at hg2; cases hg2
      · rw [hg1] at hg2; cases hg2
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
    · intro hbNA
      by_contra haNA
      rcases ra1 with ⟨_, oa1⟩ | ⟨hA, _⟩
      · rcases ra2 with ⟨_, oa2⟩ | ⟨hA, _⟩
        · rcases rb1 with ⟨_, ob1⟩ | ⟨hA, _⟩
          · rcases rb2 with ⟨_, ob2⟩ | ⟨hA, _⟩
            · exact hWne (huniq0 _ _ _ _ (hrect0 _ _ _ _ _ oa1 oa2) (hrect0 _ _ _ _ _ ob1 ob2))
            · exact hbNA hA
          · exact hbNA hA
        · exact haNA hA
      · exact haNA hA
def kwU1 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0
  bif Nat.beq q0.1 q0.2.2.2.2.2 && Nat.beq q0.2.1 q0.2.2.2.2.1 then
    match kwPolU l q0, kwPolU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some a, some b, some (a', b') => Nat.beq a a' && Nat.beq b b'
    | _, _, _ => false
  else
    match kwEdgeU l q0, kwEdgeU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some (a, b), some (b', c), some (c', a') => Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
    | _, _, _ => false
theorem kwU1_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^64)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwU1 kwAt l e0 e1 e2 = true) : Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hk_cases : k' + 1 = k ∨ k' = k := by omega
  rcases hk_cases with htight | heq
  ·
    obtain ⟨pol, own, H⟩ := kwTightU run (by omega)
    have hKWS : KWSplitU (l.map W).toFinset (W T) := by
      refine ⟨∅, zero, Finset.empty_subset _, ⟨fun _ => true, fun _ _ _ => False, ?_, ?_, ?_, ?_⟩,
        pol, own, ?_, H.2.2.1, H.2.2.2, ?_⟩
      · intro p n hp _; rw [bit_zero] at hp; cases hp
      · intro _ _ _ h; exact False.elim h
      · intro _ _ _ _ h; exact False.elim h
      · intro _ _ _ _ _ h; exact False.elim h
      · intro v p n ho; obtain ⟨hv, h1, h2⟩ := H.2.1 v p n ho; exact ⟨by simp [hv], h1, h2⟩
      · intro p n hp hn; exact Or.inl (H.1 p n hp hn)
    obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := hKWS
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
  · obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := kwSplitU_live run (by omega)
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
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
  nKcs : Nat
  kcAt : Nat → List Nat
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
def kcCheck (u : Bool) (k : Nat) (kwAt : Nat → KwD) (kd : List Nat) : List Nat → Bool
  | [e0, e1, e2] => Nat.beq kd.length k && (bif u then kwU1 kwAt kd e0 e1 e2 else kwK3 kwAt kd e0 e1 e2)
  | [e0, e1, e2, e3, e4, e5] => !u && Nat.beq (Nat.add kd.length 1) k && kwK4 kwAt kd e0 e1 e2 e3 e4 e5
  | _ => false
def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKws && Nat.beq kd.length (k+1) && (bif u then kwListU kd (t.kwAt j) else kwList kd (t.kwAt j))
  else bif Nat.blt i 30000 then
    let j := i - 10000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKcs && kcCheck u k t.kwAt kd (t.kcAt j)
  else
    let code := i - 30000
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
def kidOK (u : Bool) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (pCuts : List PCutV) (pRest : List (Nat × Nat × Nat)) (rest : List Nat) (hints : List (Nat × Nat))
    (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  pCuts.any (pCutEval u k z kk.1 kk.2.1) ||
  pRest.any (fun r => sepFast u r.2.1 r.2.2 a b z kk.1 kk.2.1)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  let pRest := sepPair u T t.posRows p.2.2
  let pCuts := prepCuts u shCuts p.2.2 p.1 p.2.1
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u k rlen nextN nextAt t pCuts pRest p.2.2 hints p.1 p.2.1 z oBase)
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
  (∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.kc {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true := h.2.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2.2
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
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 10000
        · rw [h2,Bool.cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,Bool.cond_false] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
            rw [←kid_fin]
            cases hpl : (t.permAt ((i - 30000) % t.nPerms)).isEmpty
            · rw [hpl, Bool.cond_false] at he
              apply perm_sound (t.permAt ((i - 30000) % t.nPerms)) (ht.p _ hpi)
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 30000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 30000) / t.nPerms)).map W).toFinset := by
                rw [←beqL_ok he]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn _ hnj
            · rw [hpl, Bool.cond_true] at he
              rw [beqL_ok he]
              exact hn _ hnj
          · rw [h3,Bool.cond_true] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨hlt_kc, hkc⟩ := hi
            have hall := List.all_eq_true.mp (ht.kc _ hlt_kc)
            rw [←kid_fin]
            cases hkl : t.kcAt (i - 10000) with
            | nil => rw [hkl] at hkc; cases hkc
            | cons e0 l1 =>
              cases l1 with
              | nil => rw [hkl] at hkc; cases hkc
              | cons e1 l2 =>
                cases l2 with
                | nil => rw [hkl] at hkc; cases hkc
                | cons e2 l3 =>
                  cases l3 with
                  | nil =>
                    rw [hkl] at hkc hall
                    simp only [kcCheck, Bool.and_eq_true] at hkc
                    have sz := Nat.eq_of_beq_eq_true hkc.1
                    have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                    have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                    have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                    cases u
                    · exact kwK3_sound nd' sz sub he0 he1 he2 hkc.2
                    · exact kwU1_sound nd' sz sub he0 he1 he2 hkc.2
                  | cons e3 l4 =>
                    cases l4 with
                    | nil => rw [hkl] at hkc; cases hkc
                    | cons e4 l5 =>
                      cases l5 with
                      | nil => rw [hkl] at hkc; cases hkc
                      | cons e5 l6 =>
                        cases l6 with
                        | nil =>
                          rw [hkl] at hkc hall
                          simp only [kcCheck, Bool.and_eq_true, Bool.not_eq_true'] at hkc
                          obtain ⟨⟨hu, hlen⟩, hk4⟩ := hkc
                          have sz := Nat.eq_of_beq_eq_true hlen
                          have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                          have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                          have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                          have he3 := ht.k e3 (Nat.blt_eq.mp (hall e3 (by simp)))
                          have he4 := ht.k e4 (Nat.blt_eq.mp (hall e4 (by simp)))
                          have he5 := ht.k e5 (Nat.blt_eq.mp (hall e5 (by simp)))
                          subst hu
                          exact kwK4_sound nd' sz sub he0 he1 he2 he3 he4 he5 hk4
                        | cons _ _ => rw [hkl] at hkc; cases hkc
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hlt_kw, hlen⟩, hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          cases u
          · exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
          · exact kwU0_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := pCutEval_sound hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepFast_sound b.lt ht.s hk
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
  TL [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0]) (
  TL [0xffffccc0ffffccc0,0xeeeceeeceeeceeec,0xffffaaa0ffffaaa0,0xffa0aaa0ffa0aaa0,0xfaaafaaac888c888,0xfff0aaa0fff0aaa0,0xfff0faf0fff0faf0,0xfcfca8a8cccc8888])) (TN (
  TL [0x3030fcfc3030fcfc,0xf3f3c0c0f3f3c0c0,0xeac0eac0eac0eac0,0xba30ba30ba30ba30,0xfaf0faf0aa00aa00,0xaa00aa00faf0faf0,0x3322332233223322,0xfcfcfcfca8a8a8a8]) (
  TL [0xfefeaaaafefeaaaa,0xfafac8c8aaaa8888,0xfca8cc88fca8cc88,0xfff0ccc0fff0ccc0,0xfaaafaaafaaa0000,0xfafafafafafaf0f0,0xfcfcfcfcfcfcf0f0,0xfffaaaaafffaaaaa]))) (TN (TN (
  TL [0xf0f0ffff00000000,0xf2f2f2f222222222,0xfafafafaaaaaaaaa,0x22222222f2f2f2f2,0x2222ff222222ff22,0xf4f44444f4f44444,0xbbbbb0b0bbbbb0b0,0x22222222ff22ff22]) (
  TL [0xececececec00ec00,0xecececececec0000,0xfafaf0f0fafaf0f0,0xf0f0f0f0a0a00000,0xf0f0f0f0c000c000,0xfcf0fcf0fcf0fcf0,0xfafac8c8fafa0000,0xffffccccffff0000])) (TN (
  TL [0xbabababababababa,0x88888888cccccccc,0xaa0aaa0aaa0aaa0a,0xaaaaffffaaaaaaaa,0xa0aaa0aaa0aaa0aa,0xfcfcccccfcfccccc,0xaa00aaaaaaaaaa,0xaaaaa0a0aaaaa0a0]) (
  TL [0xeaeaaaaaeaeaaaaa,0xeecceecccccccccc,0xffffffffc0c00000,0xa8a8a0a0a8a8a0a0,0xffaaffaaff00ff00,0xffaaffaa00000000,0xfffffffffcfc0000,0xfafaeaeafafaeaea])))) (TN (TN (TN (
  TL [0x88888888ff88ff88,0xffffffff0f0f0000,0xf0f0f0f000f000f0,0xf8f8f8f888888888,0x88888888f8f8f8f8,0x22222222eeeeeeee,0xe4e4e4e4e4e4e4e4,0x2222eeee2222eeee]) (
  TL [0xff88ff88ff88ff88,0xf8f8a8a8f8f8a8a8,0xf8f8f8f8a8a8a8a8,0xf8f8f8f8c8c8c8c8,0xf8f8f8f8f8f80000,0xf0f0f0f0c0c00000,0xf8888888f8888888,0xfff0fff0ff00ff00])) (TN (
  TL [0xf0f0f0f0,0xe0e0e0e0e0e0e0e0,0xeeeeeeee,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xff22ff22ff22ff22,0xdd00dd00dd00dd00,0x4444444444444444]) (
  TL [0xfefefefefefefefe,0xfefeeeeefefeeeee,0xfefefefeeeeeeeee,0xeaaaeaaaeaaaeaaa,0xffa00000ffa00000,0xa8a0a8a0a8a0a8a0,0xececccccececcccc,0xff00a000ff00a000]))) (TN (TN (
  TL [0xfafafafafafafafa,0x3232fafa3232fafa,0xaa00aa00aa00aa00,0xfafac8c8fafac8c8,0xf3f3a2a2f3f3a2a2,0xaa88aa88ffccffcc,0xfafafafac8c8c8c8,0xf5f5f5f5c4c4c4c4]) (
  TL [0xfaaafaaafaaafaaa,0xf0f0f0f0f0f00000,0xfff0fff0fcf0fcf0,0xfff0fff0ccc0ccc0,0xfffffafaffff0000,0xffffffffffcc0000,0xfac8fac8aa88aa88,0xfac8aa88fac8aa88])) (TN (
  TL [0xaa88aa88aa88aa00,0xeeeeeeeeeeeeaaaa,0xeeeaeeeaeeeaccc0,0xfefeaaaaeeeeaaaa,0xfca8a8a8cc888888,0xffffffff88880000,0xffffffff88008800,0xffff8800ffff8800]) (
  TL [0xfcfcfcfcf0f0f0f0,0xfffafffafffafffa,0xfffffafafffffafa,0xffffffaaffffffaa,0xaa00aa0000000000,0xf0a0f0a0f0a0f0a0,0xfffffcfcfffffcfc,0xfffff000fffff000]))))) (TN (TN (TN (TN (
  TL [0x3300330033003300,0xf0f0f0f000000000,0x6666666666666666,0xffffffff00000000,0x7272727272727272,0xf0f0f0f0c0c0c0c0,0xfafafafa,0xbb88bb88bb88bb88]) (
  TL [0xfca8a8a8fca8a8a8,0xeaeaeac0eaeaeac0,0xfc00fc00cc00cc00,0xffaaaaaa00000000,0xfa00fa00aa00aa00,0xffffffffccc0ccc0,0xfcfc0000cccc0000,0xfac8c8c8aa888888])) (TN (
  TL [0xcfcccfcccfcccfcc,0x7530753075307530,0xf3f3f0f033330000,0x3030ff303030ff30,0xaaa0aaa0aaa0aaa0,0xfcfcfcfccccccccc,0xfff0fff0fff00000,0xfff0f0f0ff000000]) (
  TL [0xffffffffff000000,0xfafafaf0aaaaaa00,0xf8f0f8f0f8f0f8f0,0xf8f8f0f0f8f8f0f0,0xffffffff80808080,0xf0f08080f0f08080,0xf0f0f0f080808080,0xf0c0f0c0f0c0f0c0]))) (TN (TN (
  TL [0xb3a0b3a0b3a0b3a0,0xeaeac0c0eaeac0c0,0x33223322ffaaffaa,0xa0a0ececa0a0ecec,0xcc00cc00cc00cc00,0xb3b3a0a0b3b3a0a0,0xfafaf0f0aaaa0000,0xcccc00cccccc00cc]) (
  TL [0xfcf0eca0fcf0eca0,0xfcf0fcf0cc00cc00,0xecececececa0eca0,0xffffc0c0ffffc0c0,0xffc0ffc0ffc0ffc0,0xfcfca8a8fcfca8a8,0xf0f0a0a0f0f0a0a0,0xffaa0000ffaa0000])) (TN (
  TL [0xaaaaffaaaaaaffaa,0xa0a0a0a0aaaaaaaa,0xffc8c8c8ffc8c8c8,0xeaeaeaeaeaea0000,0xffaaaaaacc888888,0xffaaaaaaffaaaaaa,0xeeecaaa0eeecaaa0,0xeecceecceeccaa00]) (
  TL [0xfcfcfcfcfcfccccc,0xfff0fff0fff0f0f0,0xaaaaaaa0aaaaaaa0,0xaaaaaaaaaaa0aaa0,0xaa88aa8888888888,0xa8a88888a8a88888,0xeeeeececeeeeecec,0xeeeeeaeaeeeeeaea])))) (TN (TN (TN (
  TL [0xe0e0eeeee0e0eeee,0xaaaaaa00aaaaaa,0xeeeeee00eeeeee,0xe0e0e0e0eeeeeeee,0x2222222222222222,0xfafafafa00000000,0xbbb0bbb0bbb0bbb0,0xccc0ccc0ccc0ccc0]) (
  TL [0xfefe0000fefe0000,0xee00ee00ee00ee00,0xeeee0000eeee0000,0xfef0fef0ee00ee00,0xf0e0f0e0f0e0f0e0,0xfff0ffe0fff0ffe0,0xfff0fff0ffe0ffe0,0xffffeeeeffffeeee])) (TN (
  TL [0xaa88aa88aa88aa88,0xffffffffcccccccc,0xaaaaaaaaeeeeeeee,0xaa22aa22aa22aa22,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc,0xf000f000f000f00,0xbbaabbaabbaabbaa]) (
  TL [0xcccccc00cccccc00,0xcccccccccc00cc00,0xfafafafaf8f8f8f8,0xffccffcc00000000,0xaaaaaaaa88888888,0xaaa8aaa8aaa8aaa8,0xf0f0f0f0f0f0a0a0,0xf0f0f0f0f0f0c0c0]))) (TN (TN (
  TL [0x3030baba3030baba,0xf5f5f5f5f5f50000,0xccffff00cc00cc,0x7350735073507350,0x5050505050505050,0xbb33bb33aa00aa00,0xffffaaaaffff0000,0xa8a8fcfca8a8fcfc]) (
  TL [0xffaaaaaaff000000,0xffffeac0ffffeac0,0xfcfcf0f0ececa0a0,0xfcfcfcfc00000000,0xeaeaeaeaeac0eac0,0xfffff0f0ffff0000,0xfffffaf0ffffaa00,0xccccccccc0c0c0c0])) (
  TL [0xf0f0e0e0f0f0e0e0,0xf0f0f0f0e0e0e0e0,0xffccffcccccccccc,0xffccffccaa880000,0xffa0a0a0ffa0a0a0,0xfafafafaaaaa0000,0xfefefefecccccccc,0xececececececa0a0]))))) (TN (TN (TN (TN (TN (
  TL [0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffaaffaaffaaffaa,0xeeeeeeeeeeeeeeee,0xfafafafac8c80000,0xfefefafacccc0000,0xaaaaaaaa]) (
  TL [0xfafafafaeaeaeaea,0xaaa0aaa0aa80aa80,0xffc0ccc0ffc0ccc0,0xffeaaaaaffeaaaaa,0xffaaaaaaffaa0000,0xff00aa00ff000000,0xffc0c0c0ffc0c0c0,0xfefcfefcaa00aa00])) (TN (
  TL [0xf3f3f3f3a2a2a2a2,0xfcfcfcfcfcfc0000,0xaaaaaaaaffffaaaa,0xf0fff0ffa0aaa0aa,0xaaccee00aaccee,0xc0c0c0c0c0c0c0c,0xf3f3f3f3f3f30000,0xaaffff00aa00aa]) (
  TL [0xff00ff00ff000000,0xf0c0c0c0f0c0c0c0,0xfff0f0f0fff0f0f0,0xaaa0aaa0aa00aa00,0xffccffccffcccccc,0xfafaaaaafa00aa00,0xfafaaaaafaf0aa00,0xfaeaeaeafaeaeaea]))) (TN (TN (
  TL [0xffff00ffffff0000,0x22222222aaaaaaaa,0xff000000ff000000,0x33333333cccccccc,0x33003300ffccffcc,0xff00aa00ff00aa00,0xf5f5a0a0f5f5a0a0,0xeca0eca0eca0eca0]) (
  TL [0xfcf0fcf0a8a0a8a0,0xfcfcf0f0fcfcf0f0,0xfcf0ccc0fcf0ccc0,0xfafaf0f0aaaaa0a0,0xaa88aa88aa00aa00,0xfafa0000fafa0000,0xffcceeccffcceecc,0xfcf0fcf0eca0eca0])) (TN (
  TL [0x3333333333003300,0xaaaaaaaaaa00aa00,0xaaaaaaaaffaaffaa,0xaa00aa00aaaaaaaa,0xaaaafafaaaaafafa,0xa0a0aaaaa0a0aaaa,0xaaaaaaaafafafafa,0xaa00aaaaaa00aaaa]) (
  TL [0xaaaaa8a8aaaaa8a8,0xfffffcfcffff0000,0xfcfcfcfcecececec,0xa888a888a888a888,0xfaaaaaaafaaaaaaa,0xfaaafaaaaaaaaaaa,0xfff0fff000000000,0xfafafafafafaaaaa])))) (TN (TN (TN (
  TL [0xffffffffcccc0000,0x3333ffff00000000,0xe2e2e2e2e2e2e2e2,0xeee0eee0eee0eee0,0xe0eee0eee0eee0ee,0xcc00cccccccccc,0xee00eeeeeeeeee,0xeeeee0e0eeeee0e0]) (
  TL [0xf0808080f0808080,0xfff8fff8ff88ff88,0xece0ece0ece0ece0,0xeeeeeeeeeeee0000,0xfff0fff0ffc0ffc0,0xeae0eae0eae0eae0,0xecece0e0ecece0e0,0xfe00fe00fe00fe00])) (TN (
  TL [0x5500550055005500,0xff00ff0000000000,0xffffffffff00ff00,0xecececececececec,0xffffaaaaffffaaaa,0xcccccccc00000000,0xffffccccffffcccc,0xaaaa0000aaaa0000]) (
  TL [0xeaeaeaeaaaaaaaaa,0xececececcccccccc,0xffffffffaa000000,0xffffffffcc000000,0xffffffffaa00aa00,0xcc88cc88cc88cc88,0xff00ff00aa00aa00,0xff00ff00cc00cc00]))) (TN (TN (
  TL [0xfafafafafafa0000,0xf0fff0ffc0ccc0cc,0xccaaee00ccaaee,0xaa00aa00eecceecc,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xf5f5c4c4f5f5c4c4,0xaa00aacceeccee]) (
  TL [0xf0c0f0c0f0c00000,0xeaeaeaeaea00ea00,0xf0f0f0f0a000a000,0xfaf0faf0aaa0aaa0,0xffc00000ffc00000,0xfafafafaeaeaaaaa,0xfcfcf0f0a8a8a0a0,0xfcfc0000fcfc0000])) (TN (
  TL [0xffffffffaaaa0000,0xffffffffcc00cc00,0xff888888ff888888,0xf8f8f8f8c8c88888,0xeee0eae0eee0eae0,0xf0f0c0c0f0f0c0c0,0xf0f0f0f0a0a0a0a0,0xffff0000eeee0000]) (
  TL [0xfff0ff00fff0ff00,0xf0f0f0f0f000f000,0xf0f0f000f0f0f000]))))) (TN (TN (TN (TN (
  TL [0x7474747474747474,0xb8b8b8b8b8b8b8b8,0x7770777077707770,0x3330333033303330,0x88888888ffff8888,0xf8f88888f8f88888,0x7777707077777070,0x3333303033333030]) (
  TL [0xf0f0f0f080800000,0xff88ff88ff00ff00,0xffffffff88888888,0xf0f0f0f080008000,0xff88ff00ff88ff00,0xffff8888ffff8888,0xf8f0f8f088008800,0x8080808080808080])) (TN (
  TL [0xf8f8f8f8f8f8f8f8,0x7070707070707070,0xf000f000f000f000,0xffff0000,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xff00ff00,0xffffff00ffffff00]) (
  TL [0xf0000000f0000000,0x8880888088808880,0xfffffff0fffffff0,0x8888808088888080,0xfafafafaf0f0f0f0,0xeeeeeeee00000000,0xfef0fef0fef0fef0,0xfefef0f0fefef0f0]))) (TN (TN (
  TL [0xa0a0ffa0a0a0ffa0,0xcccccccc,0xffcc0000ffcc0000,0x3232323232323232,0x3030303030303030,0xcccc8888cccc8888,0xcccc0000cccc0000,0x2222aaaa2222aaaa]) (
  TL [0xffeeaaaaffeeaaaa,0xeeeeeeeecccccccc,0xfaf8aa88faf8aa88,0xfaf0faf0c8c0c8c0,0xffaaffaacc88cc88,0xfaf0faf0eac0eac0,0xf0c0a080f0c0a080,0xffffffffaaa0aaa0])) (TN (
  TL [0xeeeaeeeaeeeaeeea,0xfcf0fcf0ccc0ccc0,0xfac8c8c8fac8c8c8,0xfcfcf0f0cccc0000,0xffccccccffcccccc,0xa8a8a8a888888888,0xfcfcfcfccccc0000,0xeaeaeaeaeaeac0c0]) (
  TL [0xeeeeeeeeeecceecc,0xaaa0a0a0aaa0a0a0,0xff00f000ff000000,0xaaaaaa00aaaaaa00,0xeeeeeeaaeeeeeeaa,0xa000a000a000a000,0xa0a00000a0a00000,0xa0a0a0a000000000])))) (TN (TN (TN (
  TL [0xffffffffffff0000,0x22222222ffff2222,0x2222ffff22222222,0xf2f22222f2f22222,0xfafaaaaafafaaaaa,0xbbbbbbbbbb00bb00,0xccccc0c0ccccc0c0,0x2222f2f22222f2f2]) (
  TL [0xfefefefefefe0000,0xffff000000000000,0xfff00000fff00000,0xe0e0e0e0e0e00000,0xffffeee0ffffeee0,0xeeeeeee0eeeeeee0,0xffa0ffa0ffa0ffa0,0xffffa0a0ffffa0a0])) (TN (
  TL [0x88888888aaaaaaaa,0xaaaaaaaa00000000,0x5555000055550000,0xeaeaeaeaeaeaeaea,0xa8a8a8a8a8a8a8a8,0xaaaaeeeeaaaaeeee,0xa2a2a2a2a2a2a2a2,0x5555555500000000]) (
  TL [0xfffffffffafa0000,0xfcfcececfcfcecec,0xaaaaaaaaaa88aa88,0xf0f0f0f0f0c0f0c0,0xaaaaaa88aaaaaa88,0xe0c0e0c0e0c0e0c0,0xc8c0c8c0c8c0c8c0,0xfaf0faf000000000]))) (TN (TN (
  TL [0xffffffffaaaaaaaa,0x33003300bbaabbaa,0x7373505073735050,0x3333333300000000,0xf3f0f3f033003300,0x33003300f3f0f3f0,0xaaaaaaaa0a0a0a0a,0x3333cccc3333cccc]) (
  TL [0xfffffffff0f0f0f0,0xf0a0a0a0f0a0a0a0,0xfafaf8f8aaaa8888,0xfcf8cc88fcf8cc88,0xffaacc88ffaacc88,0xfff0fff0faf0faf0,0xff00cc00ff00cc00,0xfff0fcf0fff0fcf0])) (
  TL [0xc8c8c8c8c8c8c8c8,0xffaaffaaffaa0000,0xfaf8faf8aa88aa88,0xaa80aa80aa80aa80,0xffc0eac0ffc0eac0,0xcccccccccccc0000,0xffccaa88ffccaa88,0xffccffccffcc0000])))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s10_T : Nat := 0xe8e8e8e8e8e8e8e8
def s10_R : List Nat := [0, 1, 2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 0, SliceN true s10_R s10_T (s10_zAt i) := by omega
noncomputable def s10_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
noncomputable def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s10_kcAt (_ : Nat) : List Nat := []
def s10_permAt (_ : Nat) : List Nat := []
noncomputable def s10_t : FTabs := ⟨0, s10_cutAt, [(3,8),(5,32),(6,64)], 0, s10_kwAt, 0, s10_kcAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s10_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st2 (_ : Nat) : List Nat := []
theorem s10_I2 : LevelNF true s10_T 2 0 s10_st2 := by intro j hj; omega
noncomputable def s10_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s10_st3 (i : Nat) : List Nat := getW swAt (s10_stT3.get (0,0) i)
noncomputable def s10_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s10_h3 (i : Nat) : List Nat := s10_hT3.get [] i
noncomputable def s10_chk3 (j : Nat) : Bool := stOKF true s10_T s10_t 2 0 s10_st2 (s10_st3 j) (s10_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_C3 : sp s10_chk3 1 0 := span_ok (by decide +kernel)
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
noncomputable def s9_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s9_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s9_cT.get (0,[]) i
noncomputable def s9_cutAt (i : Nat) : CutV := mkCutF true s9_zAt (s9_cAt i)
noncomputable def s9_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s9_kcAt (_ : Nat) : List Nat := []
def s9_permAt (_ : Nat) : List Nat := []
noncomputable def s9_t : FTabs := ⟨1, s9_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s9_kwAt, 0, s9_kcAt, 0, s9_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_W : FTabsP true s9_R s9_T s9_t :=
  ⟨cutsGoodF s9_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s9_T (s9_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s9_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s9_T (s9_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s9_st3 (_ : Nat) : List Nat := []
theorem s9_I3 : LevelNF true s9_T 3 0 s9_st3 := by intro j hj; omega
noncomputable def s9_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s9_st4 (i : Nat) : List Nat := getW swAt (s9_stT4.get (0,0) i)
noncomputable def s9_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s9_h4 (i : Nat) : List Nat := s9_hT4.get [] i
noncomputable def s9_chk4 (j : Nat) : Bool := stOKF true s9_T s9_t 3 0 s9_st3 (s9_st4 j) (s9_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C4 : sp s9_chk4 1 0 := span_ok (by decide +kernel)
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
noncomputable def s12_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s12_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s12_cT.get (0,[]) i
noncomputable def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
noncomputable def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s12_kcAt (_ : Nat) : List Nat := []
def s12_permAt (_ : Nat) : List Nat := []
noncomputable def s12_t : FTabs := ⟨1, s12_cutAt, [(3,8),(13,8192),(14,16384),(7,128),(11,2048)], 0, s12_kwAt, 0, s12_kcAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s12_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st3 (_ : Nat) : List Nat := []
theorem s12_I3 : LevelNF true s12_T 3 0 s12_st3 := by intro j hj; omega
noncomputable def s12_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s12_st4 (i : Nat) : List Nat := getW swAt (s12_stT4.get (0,0) i)
noncomputable def s12_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s12_h4 (i : Nat) : List Nat := s12_hT4.get [] i
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_C4 : sp s12_chk4 1 0 := span_ok (by decide +kernel)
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
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s1_kcAt (_ : Nat) : List Nat := []
def s1_permAt (_ : Nat) : List Nat := []
noncomputable def s1_t : FTabs := ⟨4, s1_cutAt, [(7,128),(13,8192),(19,524288),(30,0x40000000),(27,0x8000000),(29,0x20000000)], 0, s1_kwAt, 0, s1_kcAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s1_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st5 (_ : Nat) : List Nat := []
theorem s1_I5 : LevelNF true s1_T 5 0 s1_st5 := by intro j hj; omega
noncomputable def s1_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stT6.get (0,0) i)
noncomputable def s1_hT6 : BTree (List Nat) := 
  TL [[0x4003002001]]
noncomputable def s1_h6 (i : Nat) : List Nat := s1_hT6.get [] i
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 0 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C6 : sp s1_chk6 1 0 := span_ok (by decide +kernel)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

def s21_T : Nat := 0xe880e880e880e880
def s21_R : List Nat := [0, 1, 2, 3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S1 : SliceN true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S2 : SliceN true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S3 : SliceN true s21_R s21_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s21_B s10_B s10_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 4, SliceN true s21_R s21_T (s21_zAt i) := by
  intro i hi; interval_cases i
  · exact s21_S0
  · exact s21_S1
  · exact s21_S2
  · exact s21_S3
noncomputable def s21_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s21_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s21_cT.get (0,[]) i
noncomputable def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
noncomputable def s21_kwT : BTree KwD := 
  TL [(11,12,10,13,9,14),(7,12,6,13,5,14)]
noncomputable def s21_kwAt (i : Nat) : KwD := s21_kwT.get (0,0,0,0,0,0) i
noncomputable def s21_kcAt (_ : Nat) : List Nat := []
def s21_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [0]
  | 5 => [0,2]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | _ => []
noncomputable def s21_t : FTabs := ⟨4, s21_cutAt, [(7,128),(11,2048),(13,8192),(14,16384)], 2, s21_kwAt, 0, s21_kcAt, 9, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s21_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 9 0 = true) i (Nat.zero_le i) hi⟩
def s21_st2 (_ : Nat) : List Nat := []
theorem s21_I2 : LevelNF true s21_T 2 0 s21_st2 := by intro j hj; omega
noncomputable def s21_stT3 : BTree (Nat × Nat) := 
  TL [(0x4008007006,0)]
noncomputable def s21_st3 (i : Nat) : List Nat := getW swAt (s21_stT3.get (0,0) i)
noncomputable def s21_hT3 : BTree (List Nat) := 
  TL [[8193]]
noncomputable def s21_h3 (i : Nat) : List Nat := s21_hT3.get [] i
noncomputable def s21_chk3 (j : Nat) : Bool := stOKF true s21_T s21_t 2 0 s21_st2 (s21_st3 j) (s21_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C3 : sp s21_chk3 1 0 := span_ok (by decide +kernel)
theorem s21_I3 : LevelNF true s21_T 3 1 s21_st3 := levelStepF s21_B s21_W s21_I2 s21_C3
noncomputable def s21_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002007006,0)]
noncomputable def s21_st4 (i : Nat) : List Nat := getW swAt (s21_stT4.get (0,0) i)
noncomputable def s21_hT4 : BTree (List Nat) := 
  TL [[12289,61442311]]
noncomputable def s21_h4 (i : Nat) : List Nat := s21_hT4.get [] i
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 1 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C4 : sp s21_chk4 1 0 := span_ok (by decide +kernel)
theorem s21_I4 : LevelNF true s21_T 4 1 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
noncomputable def s21_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001006,0)]
noncomputable def s21_st5 (i : Nat) : List Nat := getW swAt (s21_stT5.get (0,0) i)
noncomputable def s21_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0xfa400c03e8802,0xea643183a988c5,0xea6c3203a9a8c7]]
noncomputable def s21_h5 (i : Nat) : List Nat := s21_hT5.get [] i
noncomputable def s21_chk5 (j : Nat) : Bool := stOKF true s21_T s21_t 4 1 s21_st4 (s21_st5 j) (s21_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C5 : sp s21_chk5 1 0 := span_ok (by decide +kernel)
theorem s21_I5 : LevelNF true s21_T 5 1 s21_st5 := levelStepF s21_B s21_W s21_I4 s21_C5
noncomputable def s21_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s21_st6 (i : Nat) : List Nat := getW swAt (s21_stT6.get (0,0) i)
noncomputable def s21_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xea661043a98840,0xea6e10c3a9a042,0xea721143a9c044]]
noncomputable def s21_h6 (i : Nat) : List Nat := s21_hT6.get [] i
noncomputable def s21_chk6 (j : Nat) : Bool := stOKF true s21_T s21_t 5 1 s21_st5 (s21_st6 j) (s21_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C6 : sp s21_chk6 1 0 := span_ok (by decide +kernel)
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
noncomputable def s19_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s19_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s19_cT.get (0,[]) i
noncomputable def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
noncomputable def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s19_kcAt (_ : Nat) : List Nat := []
def s19_permAt (_ : Nat) : List Nat := []
noncomputable def s19_t : FTabs := ⟨1, s19_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(14,16384),(21,2097152),(30,0x40000000)], 0, s19_kwAt, 0, s19_kcAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s19_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st6 (_ : Nat) : List Nat := []
theorem s19_I6 : LevelNF true s19_T 6 0 s19_st6 := by intro j hj; omega
noncomputable def s19_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s19_st7 (i : Nat) : List Nat := getW swAt (s19_stT7.get (0,0) i)
noncomputable def s19_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s19_h7 (i : Nat) : List Nat := s19_hT7.get [] i
noncomputable def s19_chk7 (j : Nat) : Bool := stOKF true s19_T s19_t 6 0 s19_st6 (s19_st7 j) (s19_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_C7 : sp s19_chk7 1 0 := span_ok (by decide +kernel)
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
noncomputable def s16_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s16_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s16_cT.get (0,[]) i
noncomputable def s16_cutAt (i : Nat) : CutV := mkCutF true s16_zAt (s16_cAt i)
noncomputable def s16_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s16_kcAt (_ : Nat) : List Nat := []
def s16_permAt (_ : Nat) : List Nat := []
noncomputable def s16_t : FTabs := ⟨1, s16_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s16_kwAt, 0, s16_kcAt, 0, s16_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_W : FTabsP true s16_R s16_T s16_t :=
  ⟨cutsGoodF s16_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s16_T (s16_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s16_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s16_T (s16_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s16_st3 (_ : Nat) : List Nat := []
theorem s16_I3 : LevelNF true s16_T 3 0 s16_st3 := by intro j hj; omega
noncomputable def s16_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s16_st4 (i : Nat) : List Nat := getW swAt (s16_stT4.get (0,0) i)
noncomputable def s16_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s16_h4 (i : Nat) : List Nat := s16_hT4.get [] i
noncomputable def s16_chk4 (j : Nat) : Bool := stOKF true s16_T s16_t 3 0 s16_st3 (s16_st4 j) (s16_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_C4 : sp s16_chk4 1 0 := span_ok (by decide +kernel)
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
noncomputable def s17_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s17_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s17_cT.get (0,[]) i
noncomputable def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
noncomputable def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s17_kcAt (_ : Nat) : List Nat := []
def s17_permAt (_ : Nat) : List Nat := []
noncomputable def s17_t : FTabs := ⟨1, s17_cutAt, [(3,8),(5,32),(9,512),(6,64),(10,1024)], 0, s17_kwAt, 0, s17_kcAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s17_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st3 (_ : Nat) : List Nat := []
theorem s17_I3 : LevelNF true s17_T 3 0 s17_st3 := by intro j hj; omega
noncomputable def s17_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s17_st4 (i : Nat) : List Nat := getW swAt (s17_stT4.get (0,0) i)
noncomputable def s17_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s17_h4 (i : Nat) : List Nat := s17_hT4.get [] i
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 0 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C4 : sp s17_chk4 1 0 := span_ok (by decide +kernel)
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
noncomputable def s13_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s13_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s13_cT.get (0,[]) i
noncomputable def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
noncomputable def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s13_kcAt (_ : Nat) : List Nat := []
def s13_permAt (_ : Nat) : List Nat := []
noncomputable def s13_t : FTabs := ⟨4, s13_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(12,4096),(18,262144),(26,67108864),(28,0x10000000)], 0, s13_kwAt, 0, s13_kcAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s13_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st5 (_ : Nat) : List Nat := []
theorem s13_I5 : LevelNF true s13_T 5 0 s13_st5 := by intro j hj; omega
noncomputable def s13_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s13_st6 (i : Nat) : List Nat := getW swAt (s13_stT6.get (0,0) i)
noncomputable def s13_hT6 : BTree (List Nat) := 
  TL [[0x4003002001]]
noncomputable def s13_h6 (i : Nat) : List Nat := s13_hT6.get [] i
noncomputable def s13_chk6 (j : Nat) : Bool := stOKF true s13_T s13_t 5 0 s13_st5 (s13_st6 j) (s13_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C6 : sp s13_chk6 1 0 := span_ok (by decide +kernel)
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
noncomputable def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
noncomputable def s24_kwT : BTree KwD := 
  TL [(3,4,2,5,1,6),(3,8,2,9,1,10)]
noncomputable def s24_kwAt (i : Nat) : KwD := s24_kwT.get (0,0,0,0,0,0) i
noncomputable def s24_kcAt (_ : Nat) : List Nat := []
def s24_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | 2 => [2,1]
  | 3 => [1,2]
  | 4 => [1,2,1]
  | 5 => [1,0]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | 9 => [0,1,2]
  | 10 => [0,1,2,1]
  | _ => []
noncomputable def s24_t : FTabs := ⟨4, s24_cutAt, [(3,8),(5,32),(9,512),(6,64),(12,4096),(10,1024),(7,128)], 2, s24_kwAt, 0, s24_kcAt, 11, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s24_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s24_st2 (_ : Nat) : List Nat := []
theorem s24_I2 : LevelNF true s24_T 2 0 s24_st2 := by intro j hj; omega
noncomputable def s24_stT3 : BTree (Nat × Nat) := 
  TL [(0xb00a009001,0)]
noncomputable def s24_st3 (i : Nat) : List Nat := getW swAt (s24_stT3.get (0,0) i)
noncomputable def s24_hT3 : BTree (List Nat) := 
  TL [[12290]]
noncomputable def s24_h3 (i : Nat) : List Nat := s24_hT3.get [] i
noncomputable def s24_chk3 (j : Nat) : Bool := stOKF true s24_T s24_t 2 0 s24_st2 (s24_st3 j) (s24_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C3 : sp s24_chk3 1 0 := span_ok (by decide +kernel)
theorem s24_I3 : LevelNF true s24_T 3 1 s24_st3 := levelStepF s24_B s24_W s24_I2 s24_C3
noncomputable def s24_stT4 : BTree (Nat × Nat) := 
  TL [(0xa00c003002001,0)]
noncomputable def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stT4.get (0,0) i)
noncomputable def s24_hT4 : BTree (List Nat) := 
  TL [[8193,61452800]]
noncomputable def s24_h4 (i : Nat) : List Nat := s24_hT4.get [] i
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 1 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C4 : sp s24_chk4 1 0 := span_ok (by decide +kernel)
theorem s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
noncomputable def s24_stT5 : BTree (Nat × Nat) := 
  TL [(0x400300d002001,0)]
noncomputable def s24_st5 (i : Nat) : List Nat := getW swAt (s24_stT5.get (0,0) i)
noncomputable def s24_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0xea7670c3a9d1c2,0xea6a7183a9a1c5,0xfa402003e8807]]
noncomputable def s24_h5 (i : Nat) : List Nat := s24_hT5.get [] i
noncomputable def s24_chk5 (j : Nat) : Bool := stOKF true s24_T s24_t 4 1 s24_st4 (s24_st5 j) (s24_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C5 : sp s24_chk5 1 0 := span_ok (by decide +kernel)
theorem s24_I5 : LevelNF true s24_T 5 1 s24_st5 := levelStepF s24_B s24_W s24_I4 s24_C5
noncomputable def s24_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s24_st6 (i : Nat) : List Nat := getW swAt (s24_stT6.get (0,0) i)
noncomputable def s24_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xea645043a98940,0xea6e50c3a99942,0xea725143a9c144]]
noncomputable def s24_h6 (i : Nat) : List Nat := s24_hT6.get [] i
noncomputable def s24_chk6 (j : Nat) : Bool := stOKF true s24_T s24_t 5 1 s24_st5 (s24_st6 j) (s24_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C6 : sp s24_chk6 1 0 := span_ok (by decide +kernel)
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
noncomputable def s22_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s22_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s22_cT.get (0,[]) i
noncomputable def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
noncomputable def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s22_kcAt (_ : Nat) : List Nat := []
def s22_permAt (_ : Nat) : List Nat := []
noncomputable def s22_t : FTabs := ⟨1, s22_cutAt, [(3,8),(5,32),(9,512),(26,67108864),(6,64),(19,524288),(28,0x10000000),(14,16384),(21,2097152),(25,33554432)], 0, s22_kwAt, 0, s22_kcAt, 0, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s22_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s22_st6 (_ : Nat) : List Nat := []
theorem s22_I6 : LevelNF true s22_T 6 0 s22_st6 := by intro j hj; omega
noncomputable def s22_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s22_st7 (i : Nat) : List Nat := getW swAt (s22_stT7.get (0,0) i)
noncomputable def s22_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s22_h7 (i : Nat) : List Nat := s22_hT7.get [] i
noncomputable def s22_chk7 (j : Nat) : Bool := stOKF true s22_T s22_t 6 0 s22_st6 (s22_st7 j) (s22_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C7 : sp s22_chk7 1 0 := span_ok (by decide +kernel)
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
noncomputable def s23_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s23_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s23_cT.get (0,[]) i
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s23_kcAt (_ : Nat) : List Nat := []
def s23_permAt (_ : Nat) : List Nat := []
noncomputable def s23_t : FTabs := ⟨1, s23_cutAt, [(6,64),(1,2),(10,1024),(12,4096),(3,8),(5,32),(9,512)], 0, s23_kwAt, 0, s23_kcAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s23_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st3 (_ : Nat) : List Nat := []
theorem s23_I3 : LevelNF true s23_T 3 0 s23_st3 := by intro j hj; omega
noncomputable def s23_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s23_st4 (i : Nat) : List Nat := getW swAt (s23_stT4.get (0,0) i)
noncomputable def s23_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s23_h4 (i : Nat) : List Nat := s23_hT4.get [] i
noncomputable def s23_chk4 (j : Nat) : Bool := stOKF true s23_T s23_t 3 0 s23_st3 (s23_st4 j) (s23_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_C4 : sp s23_chk4 1 0 := span_ok (by decide +kernel)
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
theorem s0_S21 : SliceN true s0_R s0_T (0xf0f0f0f0,5,[1, 0, 4, 3]) := mkSlice (w:=4) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) s0_B s10_B s10_L (by decide +kernel)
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
theorem s0_S45 : SliceN true s0_R s0_T (13369548,4,[0, 2, 4]) := mkSlice (w:=2) s0_B s10_B s10_L (by decide +kernel)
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
  | 21 => (0xf0f0f0f0,5,[1,0,4,3])
  | 22 => (0x5555555500000000,5,[1,2,3,4])
  | 23 => (0x5000500050005000,4,[1,4,5])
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
  | 45 => (13369548,4,[0,2,4])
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
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(12,[(0,0,2)]),(1,[(0,1,2)]),(17,[(1,0,1)]),(11,[(1,0,2)]),(25,[(0,0,3)]),(16,[(0,0,2)]),(46,[(0,0,2)]),(11,[(1,1,2)])])) (
  TL [(15,[(1,0,1)]),(1,[(0,0,1)]),(12,[(0,0,1)]),(14,[(0,0,1)]),(28,[]),(29,[]),(30,[]),(15,[(1,0,2)])])) (TN (TN (
  TL [(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[])]) (
  TL [(14,[(0,0,2)]),(10,[(1,1,2)]),(51,[]),(46,[(0,2,3)]),(46,[(0,1,2)]),(25,[(0,0,2)]),(25,[(0,0,1)]),(52,[])])) (
  TL [(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[])]))) (TN (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[])]) (
  TL [(25,[(0,1,2)]),(46,[(0,0,1)]),(10,[(1,0,2)]),(17,[(1,1,2)]),(13,[(1,0,2)]),(17,[(1,1,3)]),(32,[(1,0,2)]),(17,[(1,2,3)])])) (
  TL [(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(15,[(1,1,2)]),(37,[])])) (TN (TN (
  TL [(16,[(0,0,1)]),(24,[]),(25,[]),(26,[]),(27,[]),(10,[(1,0,1)]),(11,[(1,0,1)]),(13,[(1,0,1)])]) (
  TL [(32,[(1,1,2)]),(32,[(1,2,3)]),(53,[]),(54,[]),(17,[(1,0,3)])])) (
  TL [(46,[]),(12,[(0,1,2)]),(1,[(0,0,2)]),(47,[]),(48,[]),(49,[]),(50,[]),(13,[(1,1,2)])])))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwT : BTree KwD := TN (TN (TN (
  TL [(25,52,24,53,17,60),(25,3,17,11,9,19),(25,44,9,60,24,45),(19,6,18,7,3,22),(60,3,44,19,28,35),(35,6,3,38,34,7),(60,3,56,7,52,11),(41,3,33,11,9,35)]) (
  TL [(60,42,56,46,44,58),(19,6,3,22,18,7),(22,42,18,46,6,58),(60,6,44,22,28,38),(19,9,17,11,3,25),(35,5,3,37,33,7),(46,56,44,58,42,60),(26,9,10,25,24,11)])) (
  TL [(29,52,28,53,21,60),(37,6,5,38,36,7),(60,9,44,25,28,41),(41,21,9,53,33,29),(38,33,36,35,34,37),(58,44,42,60,56,46),(7,56,5,58,3,60),(38,3,34,7,6,35)])) (TN (TN (
  TL [(38,3,6,35,34,7),(26,3,18,11,10,19),(22,3,6,19,18,7),(35,24,34,25,1,58),(26,17,56,51,18,25),(25,50,17,58,24,51),(22,3,18,7,6,19),(41,3,9,35,33,11)]) (
  TL [(11,33,9,35,3,41),(60,21,52,29,28,53),(38,5,6,37,36,7)])) (
  TL [(38,28,6,60,36,30),(26,52,24,54,18,60),(19,44,3,60,17,46),(37,3,5,35,33,7),(19,36,18,37,1,54),(7,33,21,51,3,37),(37,18,33,22,36,19),(37,34,36,35,33,38)]))
noncomputable def s0_kwAt (i : Nat) : KwD := s0_kwT.get (0,0,0,0,0,0) i
noncomputable def s0_kcT : BTree (List Nat) := TN (TN (
  TL [[0,1,2],[3,4,5],[6,7,8],[6,9,10],[11,12,13],[14,4,8],[1,4,15],[16,7,17]]) (
  TL [[34,35,27],[36,4,37],[38,14,39],[40,41,42]])) (
  TL [[1,18,19],[20,14,21],[22,23,24],[25,9,26],[6,7,27],[28,29,30],[14,4,27],[31,32,33]])
noncomputable def s0_kcAt (i : Nat) : List Nat := s0_kcT.get [] i
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | 2 => [0,2,4]
  | 3 => [0,2,3,4,2,3,2]
  | _ => []
noncomputable def s0_t : FTabs := ⟨93, s0_cutAt, [(7,128),(11,2048),(19,524288),(22,4194304),(35,0x800000000),(25,33554432),(37,0x2000000000),(26,67108864),(38,0x4000000000),(41,0x20000000000),(29,0x20000000),(60,0x1000000000000000),(58,0x400000000000000),(46,0x400000000000),(53,0x20000000000000),(15,32768),(51,0x8000000000000),(45,0x200000000000),(57,0x200000000000000),(43,0x80000000000),(23,8388608),(30,0x40000000),(54,0x40000000000000)], 43, s0_kwAt, 20, s0_kcAt, 4, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 43 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 43)) 20 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s0_st6 (_ : Nat) : List Nat := []
theorem s0_I6 : LevelNF true s0_T 6 0 s0_st6 := by intro j hj; omega
noncomputable def s0_stT7 : BTree (Nat × Nat) := 
  TL [(0x400e003002001,5),(0x400f003002001,5),(0x12002001011010,20491)]
noncomputable def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stT7.get (0,0) i)
noncomputable def s0_hT7 : BTree (List Nat) := 
  TL [[0x33030027017015],[0x33030027015],[0x3601503802d018]]
noncomputable def s0_h7 (i : Nat) : List Nat := s0_hT7.get [] i
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 0 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C7 : sp s0_chk7 3 0 := span_ok (by decide +kernel)
theorem s0_I7 : LevelNF true s0_T 7 3 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x4003002001013,81925),(0x5004003001013,20),(0x4003002001015,81925),(0x4016002001006,81925),(0x3002001006017,20484),(0x4003002018001,81925),(0x4003002001019,81925),(0x400300201a001,81925)]) (
  TL [(0x4003002001086,81925),(0x3002001087010,0x14005004),(0x4003002001087,0x39014005),(0x4088003002001,81925),(0x4089003002001,81925),(0x408a003002001,81925),(0x900300208b001,0x14005004),(0x408c003002001,81925)])) (
  TL [(0x400300200104d,81925),(0x4e003002001007,81925),(0x404f003002001,81925),(0x4003050002001,81925),(0x4003002051001,81925),(0x4003052002001,81925),(0x4003002001007,167941),(0x4003002001053,81925)])) (TN (
  TL [(0x402300d002001,81925),(0x400300d002032,81925),(0x4003002001033,81925),(0x4003034002001,81925),(0x36003002001035,20484),(0x3002001035017,20484),(0x4003002001035,167941),(0x300200102a035,20484)]) (
  TL [(0x400300200106b,81925),(0x400300200106c,81925),(0x400306d00105a,81925),(0x406e00200105a,81925),(0x406f003002001,81925),(0x4003002001070,81925),(0x4003002001071,81925),(0x4072003002001,81925)]))) (TN (TN (TN (
  TL [(0x4023002001006,81925),(0x4024003002001,81925),(0x4003002001025,81925),(0x4003002001026,81925),(0x4003027002001,81925),(0x4003002001028,81925),(0x400300d002001,167941),(0x300d00200102a,20484)]) (
  TL [(0x4003002001094,81925),(0x4b003002001095,81925),(0x4096003002001,233477),(0xb004012002001,233477),(0x4b003012002001,233476),(0x97004003002001,81925),(0x98004003002001,81925)])) (
  TL [(0x400305e00105d,81925),(0x400305f00105c,81925),(0x4061003002060,81925),(0x4061003002001,167941),(0x4003002001062,81925),(0x4016002001063,81925),(0x4064003002001,81925),(0xc004016002001,81925)])) (TN (
  TL [(0x400303f001035,81925),(0x4003002001040,81925),(0x4003002001035,139269),(0x41003002001035,20484),(0x4042003002001,81925),(0x4043003002035,81925),(0x4003002001044,81925),(0x4003002001045,81925)]) (
  TL [(0x3002001011010,0x1400500b),(0x12002001011010,83902467),(0x400300200107b,81925),(0x300200107c060,0x14005004),(0xb012002001011,81925),(0x407d003002001,81925),(0x400300200107e,81925),(0x300200107f011,0x14005004)])))) (TN (TN (TN (TN (
  TL [(0x400300200101b,81925),(0x400300100601c,81925),(0x400300200101d,81925),(0x401e003002001,81925),(0x400300200101f,81925),(0x4003001006020,81925),(0x4003002001021,81925),(0x4003002001006,139269)]) (
  TL [(0x400300200108d,81925),(0x1200200108e010,20484),(0x408f003002001,81925),(0x4012002001010,20491),(0x4003002001090,81925),(0x3091002001010,0x14005004),(0x4003002001092,81925),(0x4093003002001,81925)])) (
  TL [(0x4003002001054,81925),(0x12002055001010,83902467),(0x4003002056001,81925),(0x4057003002001,81925),(0x3002058001007,0x14005004),(0x4003002001059,81925),(0x400300200105a,82011),(0x300200105c010,0x14005004)])) (TN (
  TL [(0x4003002037001,81925),(0x4003038001035,81925),(0x3012002001035,0x39005004),(0x400300200103a,81925),(0x400300200103b,81925),(0x403c003002001,81925),(0x403d003002035,81925),(0x400300203e001,81925)]) (
  TL [(0x4003002001073,81925),(0x4003002001074,81925),(0xb002001075011,81925),(0x4003002076001,81925),(0x4003002001011,82039),(0x4003002001078,81925),(0xb003002001011,0x79014005),(0x400300200107a,81925)]))) (TN (TN (
  TL [(0x400302b002001,81925),(0x400302c002001,81925),(0x400302d002001,81925),(0x400300d00102e,81925),(0x400300200102f,81925),(0x4003030002001,81925),(0x4003031002001,81925),(0x400300d002001,139269)]) (
  TL [(0x4065003002001,81925),(0x4003002001010,82011),(0x4003002001066,81925),(0x4e00300200105d,81925),(0x4067003002001,81925),(0x4068003002001,81925),(0x4069003002001,81925),(0x406a003002001,81925)])) (TN (
  TL [(0x4046003002001,81925),(0x4003002047001,81925),(0x4003002001048,81925),(0x4003002001035,81993),(0x4023002001035,81925),(0x300200101104a,0x14005004),(0x4b00300200104a,0x14005004),(0x400300200104c,5)]) (
  TL [(0x4009003002001,167941),(0x400300200105d,167941),(0x4003002001080,20),(0x4003002001081,81925),(0x4082003002001,81925),(0x4003083002001,81925),(0x4003002084001,81925),(0x4085003002001,81925)]))))
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x1007004005003001,0x100801d00900600a,94236],[0x100700501701c001,0x18027009026025],[0x18015005001004],[0x1006008015004017,0x2a02901d022],[0x101001600a015005,0x14013012017],[0x1006004003007015,0x101102b02601d008,16],[0x1008006004003005,0x1010011009007015,24],[0x1006004003015005,0x1007025002008018,65553]]) (
  TL [[0x1002017013005016,0x100800100400302d,98313],[0x100101801c004007,0x100902700601200a,65553],[0x100400903101c008,0x101a01403000702b,0x2e00a011010015,0xc0600009015],[0x102501601801a005,0x102f03802e030036,88],[0x101601a018005004,0x100600702500a001,0x58030003008009],[0x101a016015008014,0x100305003300a001,0x3800b007006002],[0x100900501a00a008,0x1006017002004003,0x31026025014012,0x20b60000e018],[0x101802601601a005,0x100802d004003025,167945]])) (
  TL [[0x102b008004003015,0x2d01d00a001006],[0x101501301c007009,0x102a03203a00a006,196645],[0x1007015014001009,0x1005002004003017,0x1c010011006],[0x1026015013004007,0x32035033],[0x1013001026007004,0x101000800900300a,0x35032033011],[0x1018025005015008,0x1011010006007030,208965],[0x103201a008015017,0x3002702d02b],[0x100200400302b01c,0x35009008001005]])) (TN (
  TL [[0x102d025017006004,0x2101001b02a],[0x30003008001006],[0x1003001026008006,0x1010011007005002,48],[0x100301a015005004,0x100900600701c018,196616],[0x102e00a018015005,0x1c014013012027],[0x101800a017015005,0x1014013012010016,39],[0x101a015017003008,0x3203001002d02b],[0x102b01c015003008,0x101b01102a03002e,213037]]) (
  TL [[0x1001003015007006,20482],[0x100100302b006017,0x2d008009002005],[0x102b008006004017,0x2d00901d],[0x7016017006015],[0x1001014015004009,0x1010011007006005,225331],[0x100102b003026017,0x1008009007002005,213037],[0x1002014008005015,0x1018010011007006,213029],[0x1004003015014009,0x1001007006005002,0x17016008]]))) (TN (TN (TN (
  TL [[0x1025018006004017,0x103002d02a012013,139318],[0x101c019015004005,0x1036022030017018,229426],[0x1017016015004005,0x1009008007006002,48],[0x1006017004003015,28680],[0x1007015005004001,0x100600902501701c,155656],[0x1009006004003008,0x2b007005015],[0x1015021017003008,0x103002b02d01a027,52],[0x101b01101c003008,0x3002b02d015]]) (
  TL [[0x1015002014008006,0x101000700500100a,0x13038030035011],[0x1015012030007009,0x3703200d013],[0x103f030038015008,0x1101001b],[0x103101601b015014,0x1a00503203002d],[0x101402a01502d030,0x38008031],[0x102c01a016015014,0x100400300a001031,0x800b002006],[0x100402d030029013,0x500d035003]])) (
  TL [[0x1025014015003008,0x3c00501c00900a],[0x1027014006004008,0x3300500a],[0x1002007015001005,0x18008003],[0x101a028027017015,0x2b02d030,61442321],[0x1002001014027015,0x1030010011007006,51],[0x102a03b02d017006,0x25010008,61456898],[0x1027015009004014,0x100700604c003002,0x3d037033010011],[0x103002d017006025,0x1008031004036029,0x1001b02a]])) (TN (
  TL [[0x1008009003004005,24],[0x1008001005009004,0x1011010006007002,51],[0x1010013012008005,94230],[0x101201102d008005,98323],[0x100101700501c004,0x1006007032002018,0x37030008009],[0x101101701c00a004,0x18026032],[0x1017001016005004,0x1008009006007002,0x32018030],[0x1005008007009006,0x1037011010001002,50]]) (
  TL [[0x101501800402d007,0x3602601202b,61458712],[0x101200502e02d018,0x1a011015,61458969],[0x1003002015005004,24],[0x1017001004003008,0x101100602b015027,0x2d007030005010],[0x103001502d012004,0x38032026,61459082],[0x100a02d029013004,0x100300202e053001,0x500d008009],[0x100a029013016004,0x1008009003002001,0x2d00d005],[0x100102502d007004,0x1003016010009002,0x26012008015006]])))) (TN (TN (TN (TN (
  TL [[0x1004003015007005,0x1011009008002001,16],[0x1007006015004005,8],[0x1005015017008009,0x30006007002],[0x1008014009004005,0x1003025018002015,0x34010011007006],[0x1004003015009005,0x1011002001007006,98320],[0x1015009006004005,98312],[0x100402b006007017,0x1008009002005003,0x35018034],[0x1013012008015005,0x101601000f02a014,23]]) (
  TL [[0x1001026003009008,0x37007005002],[0x101401601801b005,0x3602e03001a],[0x100301a016014004,0x100705003300100a,0xf009006],[0x101401601801b005,0x3005303802d036,61459340],[0x100402601c017009,0x1006007002005003,0x35008001],[0x1018001015004005,0x1026008014006012,0x10011009027016],[0x2005015007006],[0x100100a02d015004,0x100200600702e030,83947523]])) (
  TL [[0x1014003009004008,0x37007006001],[0x101c03800502d018,0x3601a011015012],[0x1015027001009004,0x101000300600700a,0x3d037033011],[0x101802d01701c005,0x32003004030025],[0x1003001013006009,0x102a00802b004015,0x17007005002037,46033],[0x1032015013007009,0x1001002005003004,0x29035011010006],[0x100800600402b015,0x1d01202700702d],[0x100a015001004005,0x1014006012027018,0x10011009008]])) (TN (
  TL [[0x1004007026005015,0x10011002003025],[0x1032007003004005,6],[0x100503002e017015,0x2d03101a011008],[0x1032001009017008,0x100600700200500a,48],[0x101c017015008009,0x1007002005003004,0x2d001006],[0x1018001008005004,0x1010006007025002,213009],[0x101801c00a008004,38],[0x101802b01701c007,0x1009008005002026,225332]]) (
  TL [[0x100102d003015006,0xf00900500200a],[0x1002018013005004,0x34033003],[0x1026015007012004,0x33038030],[0x100a00101c017006,0x1003008009002005,0x3803603702d],[0x101802e02c007015,0x101701b00501c02d,249873],[0x1003002009005008,0x33025018007006],[0x103100400702d026,0x1201503602b01a],[0x102602b01800701c,0x1001003005002004,0x2d009008]]))) (TN (TN (
  TL [[0x1015005008003004,0x1009007025018006,0x1e011010],[0x1007006015004005,0x102603802501e030,50],[0x1025015004005006,0x1010011009008003,196649],[0x101100101c003006,21],[0x100200300101c006,0x100a007009008005,52],[0x1009008015004005,0x100702501e030018,0x34011010006],[0x1018003004005008,0x1010011007006025,52],[0x1017015018005008,0x101001601201301a,135198]]) (
  TL [[0x1018001005014004,0x100300600702500a,0x33011010],[0x100402701802d007,73771],[0x102602e003007017,0x1006002005004018,0x35034008009],[0x102500a009015006,0x30014013],[0x101c016017004015,0x4b04f03202804e],[0x1002016015017004,0x1009008007006005,48],[0x101701c015009014,0x1006032004003002,0x1605000800a007],[0x101a016015004006,0x100500202d00a001,0x2900300b009008]])) (TN (
  TL [[0x1025015008004014,0x100700600200100a,0x34010011],[0x1009004018005015,0x1010011007006025,52],[0x100a001007017006,0x1034008009002005,217112],[0x101c018015009007,0x2e01102a012],[0x102d02a006017004,16],[0x101502b004003007,0x100800601202e001,0x17011009018026],[0x1018015006009007,0x101203201c038001,0x1102b02e003026,47128],[0x1008006004003015,188459,20490240]]) (
  TL [[0x101702f015003008,0x2b02d033027],[0x101001a003015008,48],[0x1006008015004003,176170,20508672],[0x1014006004003008,0x101100700a00102b,0x3603002e010],[0x102b014006003004,0x103002e00100a008,0x11010007],[0x102b018025006005,0x103503b041055030,0x38013056],[0x1025002015005006,0x11010008009001],[0x101301801701c005,0x100103702d038025,0x54030032]]))))
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 3 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_0 : sp s0_chk8 12 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_1 : sp s0_chk8 12 12 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_2 : sp s0_chk8 12 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_3 : sp s0_chk8 12 36 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_4 : sp s0_chk8 12 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_5 : sp s0_chk8 12 60 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_6 : sp s0_chk8 12 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_7 : sp s0_chk8 12 84 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_8 : sp s0_chk8 12 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_9 : sp s0_chk8 12 108 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_10 : sp s0_chk8 12 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_11 : sp s0_chk8 12 132 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_12 : sp s0_chk8 7 144 := span_ok (by decide +kernel)
theorem s0_C8 : sp s0_chk8 151 0 := (range_split s0_C8_0 (range_split s0_C8_1 (range_split s0_C8_2 (range_split s0_C8_3 (range_split s0_C8_4 (range_split s0_C8_5 (range_split s0_C8_6 (range_split s0_C8_7 (range_split s0_C8_8 (range_split s0_C8_9 (range_split s0_C8_10 (range_split s0_C8_11 s0_C8_12))))))))))))
theorem s0_I8 : LevelNF true s0_T 8 151 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x4003002006035,81925),(0x4003002001035,81925),(0x99003002001006,0x14005004),(0x300200100609a,0x14005004),(0x300d002001006,0x14005004),(0x400300d001006,81925),(0x61003002001006,0x14005004),(0x3002001006011,0x14005004)]) (
  TL [(0x4003002001087,81925),(0x4009003002001,0x79014005),(0x9003002001010,0x14005004),(0x4003002001010,0x1400500c),(0x4009003002001,0x39014005),(0x900300200109c,0x14005004),(0x40030020be001,81925),(0x40030020010bf,81925)])) (
  TL [(0x300200103509f,0x14005004),(0x40030ac002001,81925),(0x400300200104a,81925),(0x4061002001007,81925),(0x300205500105d,0x14005004),(0x4003002001007,0x140ad005),(0x30020ae001011,0x14005004),(0x3002055001007,0x14005004)])) (TN (TN (
  TL [(0x301200d002001,0x14005004),(0x400300d002001,0x140a0005),(0x300d0020010a1,0x14005004),(0x4003002001006,81925),(0x400300d002001,81925),(0xa4003002001035,0x14005004),(0x30a5002001035,0x14005004),(0x4003002001035,0x140050a6)]) (
  TL [(0x40030020010c9,81925),(0x40030020010ca,81925),(0x4003002001020,81925),(0x40030020cb001,81925),(0x40030020010cc,81925),(0x40030020cd001,81925),(0x40030020010ce,81925),(0x5004003002001,34)])) (
  TL [(0x300200106305a,0x14005004),(0x400300200105a,0x1400500c),(0x30020010b6010,0x14005004),(0x30020010a905a,0x14005004),(0x900300200105a,0x14005004),(0x300200101105a,0x14005004),(0x300200107c05a,20484),(0x400300200105a,0x1400500b)]))) (TN (TN (TN (
  TL [(0x3012002001006,0x14005004),(0x4003002001006,0x140a0005),(0x30020010060a1,0x14005004),(0x400300d001035,81925),(0x300d002001007,0x14005004),(0x300d00200105a,0x14005004),(0x300d002001063,0x14005004),(0x300d002001010,0x14005004)]) (
  TL [(0x30020010a905d,0x14005004),(0x4b00300200105d,0x14005004),(0x30020010a90a1,0x14005004),(0x4003002001095,81925),(0x400300200101c,81925),(0x4003012002001,233477),(0xb004003002001,0x39014005),(0x400300208b001,81925)])) (
  TL [(0x61003002001010,0x14005004),(0x40030020010b1,81925),(0x400300200105c,81925),(0x4003002001063,0xb2014005),(0x4061003002001,0x140af005),(0x4003002001010,0x1400500a),(0x400300200105d,0x140ad005),(0x4061003002001,0xb2014005)])) (TN (
  TL [(0x30020010a8010,0x14005004),(0x3002055001035,0x14005004),(0x300200103505a,0x14005004),(0x309b002001035,0x14005004),(0x4003002001035,0x1400500b),(0x300200103509c,0x14005004),(0x30020010a809c,0x14005004),(0x309d002001035,0x14005004)]) (
  TL [(0x3002008001011,0x14005004),(0xb003002001011,81925),(0x3012002001011,0x14005004),(0x30020010110a1,0x14005004),(0x40030bc002001,81925),(0x4003002001060,81925),(0x5004003002001,41),(0x400300200102a,5)])))) (TN (TN (TN (TN (
  TL [(0x9003002001006,0x14005004),(0x300200100605d,0x14005004),(0x309b002001006,0x14005004),(0x4003002001006,0x1400500b),(0x300200100609c,0x14005004),(0x309d002001006,0x14005004),(0x4003002001006,0x1409e005),(0x300200100609f,0x14005004)]) (
  TL [(0x30020010a9010,0x14005004),(0x30020010c0010,20484),(0x300200108e010,0x14005004),(0x4003002001010,0x1400500b),(0x30020010b7010,0x14005004),(0x3012002001010,20484),(0x40030020c1001,81925),(0x40030020010c2,81925)])) (
  TL [(0x3002001007011,0x14005004),(0x300205f001007,0x14005004),(0x4003002001007,0x140af005),(0x3002055001010,0x14005004),(0x30020010b005d,0x14005004),(0x4b003002001007,0x14005004),(0x30020550010a1,0x14005004),(0x400300200105a,0x1400500a)])) (TN (TN (
  TL [(0x30a7002001035,0x14005004),(0x30020010a8035,0x14005004),(0x40030010a8035,81925),(0x61003002001035,0x14005004),(0x3002001075035,0x14005004),(0x4003002001035,0x1400500c),(0x30020010a9035,0x14005004),(0x3002008001035,0x14005004)]) (
  TL [(0x5004023002001,20),(0x4043003002001,81925),(0x4003002001032,81925),(0x4b003012002001,0x14005004),(0x40030020cf001,81925),(0x40030020010d0,81925),(0x40030020d1001,81925),(0x40030020010d2,81925)])) (
  TL [(0x30020010b705a,0x14005004),(0x40030020b8001,81925),(0x40030020010b9,81925),(0x3002001075011,0x14005004),(0x30020010ba011,0x14005004),(0x4003002001011,0x79014005),(0x3002001011010,0x14005004),(0x30020010bb05d,0x14005004)]))) (TN (TN (TN (
  TL [(0x300d0a2002001,0x14005004),(0x300d0020010a3,0x14005004),(0x309b00d002001,0x14005004),(0x400300d002001,0x1400500b),(0x300d00200109c,0x14005004),(0x309d00d002001,0x14005004),(0x400300d002001,0x1409e005),(0x300d00200109f,0x14005004)]) (
  TL [(0x40030020010c3,81925),(0x40030020c4001,81925),(0x40030020010c5,81925),(0x403d003002001,81925),(0x400300200102e,81925),(0x40c6003002001,81925),(0x40030020010c7,81925),(0x40030020010c8,81925)])) (
  TL [(0x6100300200105a,0x14005004),(0x5004016002001,20),(0x4003002001017,5),(0x4061003002001,0x39014005),(0x6100300200109c,0x14005004),(0x40030020b3001,81925),(0x40030020010b4,81925),(0x30020010b505a,0x14005004)])) (TN (
  TL [(0x4003002001035,0x1409e005),(0x30020010a809f,0x14005004),(0x3012002001035,0x14005004),(0x4003002001035,0x140a0005),(0x30020010350a1,0x14005004),(0x30020010a80a1,0x14005004),(0xaa003002001035,0x14005004),(0x4003002001035,0xab014005)]) (
  TL [(0xc003002001063,81925),(0x4003002001063,0x79014005),(0x300205f00105d,0x14005004),(0x3002008001063,0x14005004),(0x300200106305d,0x14005004),(0x3012002001063,0x14005004),(0x30020010630a1,0x14005004),(0x40030020010bd,81925)]))))
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x1006005004003001,0x9008002007],[0x1006005003004001,0x100c00200b00a007,0x1101000f00e00d,0x120500004014],[0x1017015003005001,0x1014013012002018,0x19009007016,20482502],[0x1015004005003001,0x101a01900b017018,0x900701b],[0x100500400a003001,0x100901d008007006,0x2001f01e01701c,0x427183a98c02,0x4604c0011012,0x323540012014],[0x100501701c00a001,0x1026025018003007,9,61451265],[0x101800a015005001,0x1016028014013012,0x17019007003,0xea804603a9cc03,61475608],[0x101501d007004003,0x100500a001008006,0x17019024009022,0x247243aa2a00,0x5872c00061ca,0x5cf3000169cc,77841]]) (
  TL [[0x100801d00c00a004,0x100200102e006012,0x1001100e00f00b,0xee6a9281390a49,62507348],[0x103601801a016005,0x102e01b02503002f,0x400300a001052,0x4c0480001011,0x5404c0018812,0x200500008814,0x709583b9e915,0x24e600003098,0x28e68000409a],[0x101b01a018016005,0x101200b001003004,0x2e036008014006,0x5a35c3ba2403,0x220600004ad7,32792],[0x100a01c018007001,0x102d027036012009,65553,0xee6ae3c3b92404],[0x101a016015008014,0x100505003300900e,0xf03102c004003,0xedd8e103b9db82,0x22050138bb86,0xee8a4540008014,0x700580005815,0x24e600003098],[0x100501401601a008,0x101200b00203300f,0x1b059027017006,0xeea100c3ba49c0,0x62b5800168d6,0x223600007317,33496],[0x100e00300a009008,0x100b00202a01c001,0x2501001100c00d,0x4cd3c139114f],[0x100b005003004001,0x100d00c00200a012,0x3701101000f00e]])) (
  TL [[0x100d001007017006,0x100800900400500a,0x1002d02a01a012,0xec3c80c3b0ca00,0x22f303b10c03,0x3055c001a017,113239],[0x100801b006002001,0x100d04300a01d004,0x3f00e00f00c,20486468],[0x100a01b011003001,0x100c00200b009007,0x1800500f00e00d,0x4e28d343b12b4c,61950034],[0x100201b01200a001,36903,61965314],[0x1012015004006003,0x100b03602e025008,0x1b01a002,20492935],[0x101c015017009001,0x104400502600a007,0x3a00201800402a,0xec6901413899c1,0xec6a45c138b890,0x3636c0009417],[0x102b01d015004003,0x101101b01c008006,0xc01202e026010,0xec4aa1c3b1e201,90576],[0x1026015012007004,0x103203302d006003,0x3800c04203a013,0x1401c3b1ea01,0x120400018010,0x6ad44000d811]])) (TN (TN (
  TL [[0x100200a03001c004,0x101100b01d001038,0x802000601f010,0xeb6ec203adb302,61723405],[0x1009008015006007,0x101803401f030004,0x2900302600a001,0x1a038000900d,0x72040000780f,0x54b44001a8d1,0x3836c000f014,68315],[0x102500a01c017004,0x101f00200103002d,0x1201e008020006,0x54b503ae0402,0x200540008815,67995],[0x1007017019003001,0x100e00d00c00200b,0x1501801101000f,0x460480002951,18772],[0x100600300100400a,0x100b00201f00801e,0x1100e00f00c00d,0x4005000082ce],[0x1007006005001004,0x1033014013012002,0x900803d],[0x1007006005001004,0x101a03003e01800b,0x900801b],[0x1007005004006001,0x103103f00d018012,0x9008032]]) (
  TL [[0x100600801000c004,0x100200a00101201d,0x2a00e00f00b],[0x101d01201000c001,0x100f00e00200b003,0x2a00a00d,61840326],[0x101500e00600b004,0x100200a001012008,0x1d01001100c00d,0x540283ab2886],[0x102a02501000d00a,0x100f00b00201d003,0x2705b00c00100e],[0x101d01201100c001,0x100f00e00200b003,0x902d00d00a],[0x101b00e00200a009,0x100100c00d01d003,0x5c02601001100b],[0x101d01200f00b001,0x100200a00d00c003,0x1703e011010],[0x1201000f00b,0xeb5a5003ab6840,0xec3ed003afca40]])) (
  TL [[0x100302b02d006017,0x1007005001015038,0x1101b01a01d009,0xed728203b5aa00,62253577],[0x100a02d01c02b017,0x100d012025001015,0x1a031040027003,0x6e0503b62404,0x20068000881a],[0x100303102d018007,0x1015012006001036,0x11010009005039,62272000],[0x102d02b01c017006,0x101202500100a003,0x1501a01d027007,0x220303b65a00],[0x1008004006015003,0x100502e01a02b016,0x1d01401201b002,0x4e32e24000b889,0x223600016816,33496],[0x100601d015004003,0x101202e02602b008,0x1101a01702c00c,0x207303b18a00,92177],[0x1008006015004003,0x2b01002a011,61958656],[0x103201a01601b015,0x100d00c00700200b,0x1001101702b003,62292996]]))) (TN (TN (TN (
  TL [[0x1017019015005004,0x100b03001800101c,0x1001102a012038,0xeaea8081388982,0x60340005188,0x44238000e80d,0xe74c001b28e,0x127500011bd3,0x6405800123d4],[0x101200c009015007,0x103900100f00e00d,0x1701900303202a],[0x1001015005004017,0x101901d00302d002,0x25024009023007,0x160243abca00,0x5472c00091ca,0x60064000880c],[0x100500600a004001,0x9002007008],[0x101700701c001004,0x102100802000601f,0x902601b03003a,61604866],[0x1008006004015003,0x100a02d01c01d017,0x1a02001f01e001,0x56b4c3ac2402,0x200540008815],[0x100400501c001006,0x102001e003017009,0x3802d03b021008,0xeb1880c3ac4402,0x4a05c3ac8403,80857],[0x100700501c00a001,0x100402d009026025,0x1001101a027003,0x300583aca402,68248]]) (
  TL [[0x101800a002012006,0x102d02702c001025,0x1a00801500b01c,0x36f303bb4a00,98331],[0x1002030008012006,0x100e00c02603800d,0x1a00b02502a00f,0x36f603bb7203],[0x102501301c017012,0x101600200a02d018,0x402702c006001,0x4e40f083bb9a00,0x5472c00193c8,0x20830000880c],[0x100301d00c00b001,0x101000f00e00a002,0x17056009047011,0xeeea3483aebbc6,112660],[0x100800c01500b004,0x100f00200a001006,0x2e01d01001100e,0x4e280283aaa886],[0x1030014015011010,0x101b02a05005401a,45071,0xee08e103aeca40,0xeef26183bbb085,0xeefa73c3bb0287,62654610],[0x101603201b015014,0x102c00e00b03101a,0x700d002005009,0xeefc44c3bbe910,0x1e4580006415,0x2005c0008817,62662936],[0x102602501000f00a,0x100b00201d003032,0xe00100c00d,0xeed092c3ba494b]])) (
  TL [[0x100901800a005001,0x101b00701c017016,0x27036014013012,0x5a35c3b36b8e,0x200600008818],[0x100d01d01200c001,0x100f00e00200b003,0x1700904a011010,0x4e281383b3a3ca,112660],[0x100600b01500a004,0x100d002001012008,0x1001100e00f00c,0xecda928001700a,0x3af343b3a8cd],[0x100101002d017006,0x102a01b00404b01d,0x503b00a011008,0xed008083b3e401,0xecf10303b42406,0x250543b42915,0x190600006918],[0x1027015009004014,0x100204c00300100a,0x2e00e048006005,0xed204543b44914,0x2625c0015015,0x660600009397,0x7ad60001b958,0x50b6c000b0db],[0x100402e02d018007,0x100c001012003036,0x2a00903100804d,0xed2a4643b4a404,0x20068000881a],[0x100a025014008015,0x101c00900f001002,0x3c01200600b01d,0xece24403b4e405,0x60b683b4e917,0x34b6c000d8db],[0x1028016017004015,0x100a00104b01b01c,0x600b002032003,0x1004c0018ad2,0xed424540015013,0x262600027016,0x4e2680009398,41882]])) (TN (
  TL [[0x100700501c00a001,0x102600902d015025,0x1802701101001a,61618688],[0x1008015004006003,0x103804201200702d,0x900502600100a,0x2e7443ac1a01,95185],[0x1006015004017003,0x100500100a02d008,0x1102b01a009007,61598208],[0x1001005006018004,0x101a02d02c002012,0x1700800900a01b,0x6456c001801b,115547],[0x1015007006004005,0x100100201e03200b,0x3016031033014,0xebaa43c3ae9c04,0xebb435c000ec0f,0x12b6400040d9,0x2eb6800170da],[0x100f001009017008,0x100700400500a032,0x2d03101a033006,0x1c82c3aeea00,0x22f3000081cc,98326],[0x102701c017015008,0x100a00100f030003,0x1a02b02602501d,0x627283af1a00,0x1c02c0016bca,0x68a64000880c],[0x1025001005008004,0x102d012002015018,0x600700a01b01a,0xebd28203af2a02,0x5cf54000b9d5,106522]]) (
  TL [[0x1015006012003004,0x101a02502e02b008,0xd00c03602601b,0x587403b7f287,92625],[0x101201500d00c004,0x303d039002033,0xedd25283b6cb87,0xee023443b78a4a],[0x102d00d002012004,0x101003002a00b01c,0xc02e053026011,0xee0a808138e3c0,0xedeaa30138b288,0x5875000033d3,0xee0285800043d4,172059],[0x100200d02d012004,0x100802c00600c026,0x1101002a017025,0xee1af043b84a00,125073],[0x102601b00300200a,0x100c00d027043001,0x3401001100e00f,0x4e3a5243b5dac4],[0x100500a00f003001,0x100d00c00200b030,0x34007039011010,0x125343b3c9c7,0xedfad38000b94e,0x6404c000c00f],[0x2a03901000f003,0xeb929003ac4940,0xecfa5043b24841,0xedc6d043b60241,0xee2ad143b88945],[0x3901b01100f003,0xeb9a9143ac6945]])))) (TN (TN (TN (TN (
  TL [[0x1015006004003005,0x102f014012018008,0x17019016,61492227],[0x101d005004015003,0x100700a001018006,0x1200200b017019,0x347303aa6a00,0x4a044000dbcc,16411],[0x1015007018005004,0x1002012025001006,0x1a02d02c00c00b,0x6034000dbc6,0x44050000eb8d,0x3205400049d4,0x6006c000bad5],[0x100100b007015005,0x103101400d00c002,0x17019032003016,0xeaaf0283aa8c04,61516815],[0x1001015009008017,0x102200501d00300f,0x33027019023007,0x34f243aaca00,0x5af2800189ca,0x22030000700b,0x480640018016,103065],[0x1008009015005004,0x100b002018025001,0x1b01a00e02d012,0x14e203aaea02,0x4404c000180d,0x3205400039d3,0x68068000bad5],[0x101800b015009005,0x100f00e013012002,0x1900301602a001,0xeacb0403ab0c05,47835],[0x100d001007006017,0x102200501d00302b,0x12026024009019,0xeae080c3ab4a00,0x34f243ab8c03,0x5472c000600a,0x220300016bcb,0x3055c001a017,113239]]) (
  TL [[0x101801c00a007001,0x9027012006,62454272],[0x100702601b00a001,0x18009027,62446080],[0x101a01b016018005,0x100200b004001003,0x7033014013012,0x1272c3ba9200,0x200300016bcb,0x6c050000880c,62564632],[0x101b00b016007005,0x100100201501a02d,0x5a053036033014,0xeeb901013891c1,0x4e28e3c3b78b8e,0x12b643bae915,0x20068000881a],[0x100601601802d005,0x101500b00100701a,0x903601b01400c,0xeeca7203bb1200,0x22030000800c],[0x101802a011010005,0xa00b01b01a01c,0xecaa1343baaa8c,0xeeba7483b7ab4d],[0x101d01b01500200a,0x100f00c00d00b001,0x2702601001100e],[0x101501700a011003,0x100d00c00200b001,0x3801b01000f00e,88914]])) (
  TL [[0x100d001007012004,0x101703000900a026,0x802c00600c01b,0x5a7303b20a00,0x6606c00173cc,0x6ad6c001915b],[0x1030027015009004,0x102b02d001008003,0x500a04602a00e,0xe73c3b23201,0x36044001d3cf,0xec92844000b9d1,0x660680023a99,0x7ad68001b95a],[0x104800100e009004,0x100202e02a00f006,0x1b03700703a00b,0x2eb6c3b28405],[0x100301802602d007,0x1012001038036006,0x1101a00a00c042,0xecaa2603b29a01],[0x1002025018005008,0x102d00703000a001,0xb003015045017,0xc0283b2d200,0x3473000091ca,0x66068000dbcc],[0x1026009030012007,0x103202701300d006,0x2a00f00e008001,0xecbc80c3b163c1,0x14024001c3c6,0x4e2ea38000218e,0x6a0443b2ba90,0x2e760000d818],[0x101501302d012004,0x1017002026006003,0x10011049025,0xecce8043b31bc0],[0x100600401d015003,0x100701202b02e008,0x2a02d01a032017,0xecd24643b1e404,0x20b6800088da]])) (TN (TN (
  TL [[0x102d005004006001,0x102c01801300c007,0x9008032],[0x100400a005003001,0x101501d009006007,0x2b02501700801c,0x4cf103a98a00,0x6c7180013bc5,95180],[0x100700500300a001,0x102501800901701c,38,61450752],[0x101500a004005001,0x1012018017009007,0x16028027014013,0x62383aa3c03,0x1035c00030d6,0xeb8246000170d8,0x3806c3ae2b18],[0x1012018005001004,0x101c01b01a02703e,94217,61458944],[0x100a018006007001,0x100402701700901c,0x3031040012005,0x103643aa7c04,94426],[0x100701c018001006,0x100502d02702c012,0x17009004,61495808],[0x1005008015003004,0x104101202e018006,0x100a01b01a030,0x4a0303ac8a01,0xeb9483c00039cf,0x127403ae740f,47569]]) (
  TL [[0x2a01000d002,0xeb625003ab8840,0xec00d003b10a40],[0x100302601100200a,0x100d04f02705d01d,0x100b00e00f00c,0xeef87303b02ac0,106514],[0x103000a00f00d001,0x100200b00301d005,0x1701101000c,0x4e280383ada9c6],[0x102901302a030012,0x100400600d002038,0x1100f008,0xef0484c3bc4a0e,62655003],[0x102a02601000200a,0x100f00c00d01d003,0x2703200b00100e],[0x101d01200f00c001,0x100d00a00200b003,0x17011010,0xee1cd383b3204e],[0x102a00e00d00a009,0x100b00201d00301c,0x2501001100c001,188427],[0x101d01201100b001,0x100f00e00d00c003,0x900200a,20520973]])) (
  TL [[0x100301601a006015,0x100d00c00502600b,0x1b02b010011017,0x4e3471c3b69200],[0x101c02b01d00d00a,0x100b00200c001025,0x2701001100e00f,0x780440018010,116756],[0x103601b01d011001,0x100b003010009007,0xf00e00d00c002,0x3003c00051c5,20502610],[0x103400d002012004,0x100b00100a026018,0x2c00600c01b01a,0x10f2c3b6aa00,0x5cf3000169cc,0x6606c3b6ca16],[0x101802d02602e007,0x100a00103d00d004,0x1105100903801b,0x200183b6f200,0x240240001808,0x18028000300a,0x5872c000400b,0x7302c3b70a0b,109143],[0x103100403602d026,0x101002702a01a052,0x302e00a00d011,0xedd26483b74406,0x102680009395,91034],[0x100401802600702d,0x100300d00103602e,0xa00800c006012,0x340243b76a00,0xede2658000880c,62367896],[0x103c00a002025008,0x101501c02a03f001,0x1b01a00601200b,0x660683b7d200]]))) (TN (TN (TN (
  TL [[0x103000800600a004,0x102102001f00b01c,0x3801a01b029,20484307],[0x101700601c00400a,0x101100303202d008,0x1a01d02001f01e,0x62b4c001e2d2,0x6005c00152d4],[0x100a025018006004,0x100d00b012001002,0x1a01b02c02d00c,0x10f5000101d4,0x38f5400109d5,98331],[0x101e006015005004,0x103802500a030007,0xd002003001026,0xeb2a43c138908f,0x280400019810,0x62044000b011,0x40b640004019,0x42b68000e0da],[0x103000a01c017008,0x101f00401e00f001,0x2d01a027020006,0x62b4c3ace402,0x200540008815,107161],[0x100200a025008004,0x101202d00b001015,0x1f01a01b00e00f,0xeb46c343acfb02,0x4275400033d3,0x68068000e3d5],[0x1009015008004005,0x100100a01e030018,0x12013002003025,0xeb4a440000780f,0x54b44000b0d1,0x3ee5c0003017,0x3836c001a018,68315],[0x100100a01c017006,0x100802000401e00d,0x2d01201a02601f,0xeb6080c3ad6402,0x54b503ad8c03,0x200540008815,106519]]) (
  TL [[0x101d01b00c002001,0x100f00e00a00b003,0x9030011010],[0x100101100e00a009,0x100b00201d00301b,0x2600f00c00d,20518924],[0x100903400d00b001,0x100e00200a00301d,0x1703501101000f,37842],[0x101b01500f00200a,0x100c00d03901d003,0x1001100100b,61819584],[0x100c01100600d003,0x100200b00100a015,0x3201b01000f00e,0x72d243ace986],[0x101b00f008006002,0x100a00101d004015,0xe00b00c00d039],[0x101b00a01100d001,0x100e00200b00301d,0x903400c00f],[0x101d01200e00b001,0x100a00200d00c003,0x2a011010]])) (
  TL [[0x101b00a016017015,0x101a013012003001,0x1001102b02d01c,62211075],[0x1b01d02a010002,0xeb88d003a9e840,0xed1a5083b42842,0xed3ed083b4b242,0xecd49183b1b846],[0xa02a01201000b,0xeb8a9143aa0845],[0x101701c015009014,0x100101a01601b00a,0xe01001103102c,0xa02583b54915,0x24e600009898],[0x1016027015014017,0x103200800a01a01c,0xf00b002001033,0xed6100c138c1c1,0x247100009804,0x5a358001b00e,0x1c05c0018ad6,0x20c60000d818],[0x100102a01000300a,0x100b00202602502e,0x3200e00f00c00d],[0x100c007003006001,0x100200b00a012005,0x3701101000f00e],[0x1003001016017015,0x102d02b01300700a,69648,62231040]])) (TN (
  TL [[0x1015009008004005,0x100101301200201e,0x1d00301602a00b,0xebe24403af7c05,0xee5c0003097,0x5c36c000c018,47835],[0x102b02601c017006,0x100a00100d015003,0x1201a02702501d,0xebf880c3afba00,0x5472c3b00403,0x220300016bcb,0x6805c000800c],[0x100101700501c004,0x100b019018030002,0x1101002a038012,0x146203b00a02,0xe74c3b02a08,0x1275000033d3,0x6475800043d4,0xebb266c001ba59,95131],[0x1015009008006007,0x100101201f004018,0x303202a03900c,0x5c36c0002b94,47835],[0x102d001005017004,0x100900600700a002,0x1101002a012008,0x600643b04a00,0x64964000c159,113563],[0x101c025017004015,0x100a00100202d003,0xb02702602b01d,0x247283b07a00,0x2203000151cb,0x60064000820c],[0x100101700701c006,0x100d01b012019018,0xa01101002d02a,0xa6483b09a03,0x680500002292,0x1275c001ba54,17367],[0x102b018017006007,0x102d02a01201f004,0x300c001011010,0xae543b0bc06,0x12e68000409a]]) (
  TL [[0x101c00901200a001,0x39027017,62448643],[0x100502701700a001,0x1052036006026025,0x1101002a01b01a,0xee28808138a1c1,0x1203c3b90406,0x30048138f891,0xee60001d895,92186],[0x1006015004008003,0x100b02e02502b030,0x1b01a012002,0xee2a8443b91201],[0x1030025012006005,0x104102b00203803b,0x1b015033004003,0x340183b92a01,0x1b03c0005007,0x120400016810,0x2e044001a951,174107],[0x1038002012005006,0x102d00900a001025,0x801500b003017,0x347303b94a00,0x6006c000dbcc],[0x103801701c012005,0x102a00100202d030,0x903700a010011,0xa806c3b96a02],[0x100202d005012017,0x100400900d006001,0x1102a036,0x4e40f083b98a00],[0x100201d01200b001,0x100f00e00d00c003,0x17057009011010,0x6e050138984d]]))))
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 151 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_0 : sp s0_chk9 12 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_1 : sp s0_chk9 12 12 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_2 : sp s0_chk9 12 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_3 : sp s0_chk9 12 36 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_4 : sp s0_chk9 12 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_5 : sp s0_chk9 12 60 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_6 : sp s0_chk9 12 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_7 : sp s0_chk9 12 84 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_8 : sp s0_chk9 12 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_9 : sp s0_chk9 12 108 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_10 : sp s0_chk9 12 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_11 : sp s0_chk9 12 132 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_12 : sp s0_chk9 12 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_13 : sp s0_chk9 12 156 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_14 : sp s0_chk9 8 168 := span_ok (by decide +kernel)
theorem s0_C9 : sp s0_chk9 176 0 := (range_split s0_C9_0 (range_split s0_C9_1 (range_split s0_C9_2 (range_split s0_C9_3 (range_split s0_C9_4 (range_split s0_C9_5 (range_split s0_C9_6 (range_split s0_C9_7 (range_split s0_C9_8 (range_split s0_C9_9 (range_split s0_C9_10 (range_split s0_C9_11 (range_split s0_C9_12 (range_split s0_C9_13 s0_C9_14))))))))))))))
theorem s0_I9 : LevelNF true s0_T 9 176 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stT10 : BTree (Nat × Nat) := TN (TN (
  TL [(0x4003002001006,81925),(0x400300d002001,81925),(0x4003002001035,81925),(0x4003002001007,81925),(0x4061003002001,81925),(0x400300200105a,81925),(0x4003002001011,81925),(0x4003002001063,81925)]) (
  TL [(0x400300200109f,81925),(0x4003012002001,81925),(0x5004003002001,82080),(0x40030020010a1,81925)])) (
  TL [(0x4009003002001,81925),(0x4003002001010,81925),(0x400300200105d,81925),(0x400309b002001,81925),(0xb004003002001,81925),(0x400300200109c,81925),(0x400309d002001,81925),(0x5004003002001,82078)])
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := TN (TN (
  TL [[0x100d00b002003001,0x1001100e00f00c,0xea6af003a98b80,0xea6ef043a99b81,0xea7ad083a9c942,0xea7ed0c3a9d943,0xea7cd103a9d144,0xea80d143a9e145,0xea8a6183aa0946,0xea62b183aa39c6,0xea9251c3a99b86,0xeaa65203aa7b47,0xea945243aabb48,0xeaa85283aa8349,0xeaa252c3aac34a,0xea965303aaab4b,0xeaa45343aa6b4c,0xea985383aab34d,0xeab213c3aa734e,0xeac493c3aae94f,0xeaca1403ab234f,0xeade9403ab4950,0xeae21443ab8350,0xeaf29443abb151,0xeae41483abe351,0xeaf69483aba952,0xeace14c3abd352,0xeada94c3ab5953,0xeab41503ab7353,0xeac29503aaf154,61545300],[0x100d00b00201d00a,0x1001100e00f00c,0xea8a2003aa0840,0xeafaa003aa38c0,0xea6ee043abfbc0,0xeb021083abfbc1,0xeb1210c3ac4242,0xeb041103ac7243,0xeb141143ac3a44,0xea6ae183ac6a45,0xeb1611c3abebc6,0xeb061203ac8247,0xeb181243ac3248,0xeb081283ac7a49,0xeb2212c3ac2a4a,0xeb261303acc24b,0xeb241343acb24c,0xeb281383acba4d,0xeb3213c3acaa4e,0xeb4493c3ace94f,0xeb4a1403ad234f,0xeb5e9403ad4950,0xeb621443ad8350,0xeb729443adb151,0xeb641483ade351,0xeb769483ada952,0xeb4e14c3add352,0xeb5a94c3ad5953,0xeb341503ad7353,0xeb429503acf154,61676372],[0x100d00b00201d001,0x1001100e00f00c,0xeb7af003a98b80,0xeb827043abe981,0xeb92d083ae2942,0xeba2d0c3ae6943,0xeb94d103ae3144,0xeba4d143ae7145,0xeafa6183a988c6,0xebb2e183aeab46,0xebba51c3aedbc6,0xebca5203af0b47,0xebbc5243af4b48,0xebcc5283af1349,0xebda12c3af534a,0xebea1303afa24b,0xebdc1343afd24c,0xebec1383af9a4d,0xebfa13c3afca4e,0xec0c93c3b0094f,0xec1a1403b0634f,0xec2e9403b08950,0xec321443b0c350,0xec429443b0f151,0xec341483b14351,0xec4e9483b0e952,0xec5214c3b11352,0xec6294c3b16953,0xebfc1503b19353,0xec0a9503b01154,61889364],[0x100b01201b001002,0x101000f00e00d00c,17,0xec78f043b1a9c1,0xebeed183ac0946,0xec86d203b1e987,0xec98d243b22949,0xeca2d303b2684c,0xecb25343b2a84d,0xecc4d343b2fa4d,0xecd69483b32852],[0x101b00a01200200b,0x101100e00f00c00d,16,0xebba9003aa4840,0xec8c1103b1e881,0xece29143b37a44,0xecf2e1c3b3b887,0xed025243b40049,0xed14d243b43a49,0xed229283b4694a,0xed32c443b4c111,0xed429503b4e954],[0x101102a01b003010,0x100f00c00d00b002,14,0xed54f003b529c0,0xebf29183ac2946,0xed5a91c3b48947,0xed6a5203b58848,0xed7ad203b5d248,0xecda5303b6094b,0xed92e383b62b4c,0xeda2d3c3b6694f],[0x100c01201d03900d,0x101000f00e00200b,17,0xedb4f003b6a9c0,0xebc6d183aa6846,0xedbad1c3b28847,0xedca5283b7084a,0xede0d283b74a4a,0xed94a303b7884b,0xed8a9383b2484e,0xedf21443b7a98f,62384721],[0x100c01203900100d,0x101000f00e00b002,17,0xee10f043b819c1,0xee210083b86202,0xebded183ac4946,0xee226203b79b47,0xee38d283b8a94a,0xee42d2c3b8e84b,0xecfa5383b2c04e,0xedc4d383b58a4e,0xee529443b92851]]) (
  TL [[0x102a01201b01000d,0xc00f00e00200b,0xef84f003bde9c0,0xef98f043be39c1,0xefa30083be8202,0xeb5a5183ab6846,0xec2ad183b18a46],[0x100c02a012011002,0x1000b00f00e00d,0xeb625003ab8840,0xec38d003b0ca40,0xefb4a043bea981,0xeeeed0c3b92843,0xedf8d103b33044,0xefb06183bb2a85,0xeed0a1c3beda86,0xedf2d203b33848,0xeeecd243b94049,0xefba1483bc41cf,62663060],[0x102a03901200e00c,0x1001100d00b002,0xeb6a5003aba840,0xec40d003b0ea40],[0x101b01202a010002,0xb00f00e00d00c,0xefccf003bf09c0,0xefe0f043bf59c1,0xeb725183abc846,0xec4ad183b10a46,0xeef2d203b94848,0xedfad303b3484c]])) (
  TL [[0x101b01d01200200b,0x101100e00f00c00d,16,0xebced003aa8840,0xee66e083b96882,0xed045103b2d044,0xedd0d103b5ba44,0xee729143b9a945,0xee301243b89886,0xed829283b9fa49,0xee8a9503ba0954],[0x101102a01b001010,0x100f00c00d00b002,14,0xeea0f043ba59c1,0xebe2d183ac6946,0xee7a5203b38947,0xeeaae283ba8b48,0xeeb292c3b9c94b,0xed0a5303b2e84c,0xedd2d303b5ca4c,0xeec2d3c3bae94f,62597265],[0x100b01201d01b002,0x101000f00e00d00c,17,0xeee0f003bb49c0,0xebd6d183aaa846,0xeee2d203b90848,0xed125243b30849,0xeddad243b5fa49,0xec821303bac28b,0xeea69343b8c84d,0xeef69483bba852],[0x103901201b00d002,0x101101000f00e00b,12,0xeb325003aac840,0xebfed003afea40],[0x101b03900c00200b,0x1001100e00f,0xeb3a5003aae840,0xec06d003b00a40,0xeefa20c3b7bb81,0xed3c5103bc1b83,0xee885143b67a44,0xedeae1c3baea45,0xef02e203bbf888,0xeebe9243ba1149,0xed9a9283b5014a,0xef0c3403bc40ce,62671188],[0x102a03901b01000f,0xe00d00c00200b,0xef24f003bc69c0,0xef38f043bcb9c1,0xeb425183ab0846,0xec12d183b02a46,0xeda891c3b50947,0xeec892c3ba294b],[0x100c03901b00f002,0xe01101000b00d,0xeb4a5003ab2840,0xec56d003b06a40,0xef46a043bce981,0xef56a183bd2986],[0x101b01200e00200b,0x1001100c00d02a,0xeb525003ab4840,0xec5ed003b08a40,0xef66e103bd6884,0xef72e243bdb889]])
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 176 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C10_0 : sp s0_chk10 12 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C10_1 : sp s0_chk10 8 12 := span_ok (by decide +kernel)
theorem s0_C10 : sp s0_chk10 20 0 := (range_split s0_C10_0 s0_C10_1)
theorem s0_I10 : LevelNF true s0_T 10 20 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
noncomputable def s0_stT11 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,20)]
noncomputable def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stT11.get (0,0) i)
noncomputable def s0_hT11 : BTree (List Nat) := 
  TL [[0,0xea6a5003a98840,0xea76d003a9ca40,0xea825043a9e841,0xea96d043aa4241,0xeaa65083aa6842,0xeab6d083aab242,0xea8450c3a9f043,0xea98d0c3aa3a43,0xeaa85103aa7044,0xeab8d103aaaa44,0xeaa25143aa7845,0xeab2d143aac245,0xea865183a9f846,0xea92d183aa3246,0xeaa451c3aa8047,0xeab4d1c3aaba47,0xea885203aa0048,0xea94d203aa2a48,0xeac25243aae849,0xead0d243ab3249,0xeada5283ab484a,0xeae8d283ab9a4a,0xeaf452c3aba84b,0xeb00d2c3abea4b,0xeaf25303abb04c,0xeafcd303abfa4c,0xeade5343ab584d,0xeae4d343ab8a4d,0xeac45383aaf04e,0xeaced383ab2a4e]]
noncomputable def s0_h11 (i : Nat) : List Nat := s0_hT11.get [] i
noncomputable def s0_chk11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 20 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C11 : sp s0_chk11 1 0 := span_ok (by decide +kernel)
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

def s34_T : Nat := 0xe8a8e8a8e8a8e8a8
def s34_R : List Nat := [0, 1, 2, 3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_L : LowN false s34_R s34_T 5 := lower_down s9_L

def s35_T : Nat := 0xe8e8e8e8e8e8e8e8
def s35_R : List Nat := [0, 1, 2]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_L : LowN false s35_R s35_T 4 := lower_down s10_L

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
noncomputable def s5_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s5_cutAt (i : Nat) : CutV := mkCutF true s5_zAt (s5_cAt i)
noncomputable def s5_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s5_kcAt (_ : Nat) : List Nat := []
def s5_permAt (_ : Nat) : List Nat := []
noncomputable def s5_t : FTabs := ⟨0, s5_cutAt, [(3,8),(6,64),(9,512)], 0, s5_kwAt, 0, s5_kcAt, 0, s5_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_W : FTabsP true s5_R s5_T s5_t :=
  ⟨cutsGoodF s5_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s5_T (s5_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s5_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s5_T (s5_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s5_st2 (_ : Nat) : List Nat := []
theorem s5_I2 : LevelNF true s5_T 2 0 s5_st2 := by intro j hj; omega
noncomputable def s5_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s5_st3 (i : Nat) : List Nat := getW swAt (s5_stT3.get (0,0) i)
noncomputable def s5_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s5_h3 (i : Nat) : List Nat := s5_hT3.get [] i
noncomputable def s5_chk3 (j : Nat) : Bool := stOKF true s5_T s5_t 2 0 s5_st2 (s5_st3 j) (s5_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_C3 : sp s5_chk3 1 0 := span_ok (by decide +kernel)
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
theorem s25_S5 : SliceN false s25_R s25_T (0x5050505050505050,5,[1, 4, 5, 3]) := mkSlice (w:=4) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S6 : SliceN false s25_R s25_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S7 : SliceN false s25_R s25_T (0x3030000030300000,4,[0, 3, 5]) := mkSlice (w:=20) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S8 : SliceN false s25_R s25_T (0xa0a00000a0a,4,[1, 3, 5]) := mkSlice (w:=1) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S9 : SliceN false s25_R s25_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s25_B s49_B s49_L (by decide +kernel)
theorem s25_S10 : SliceN false s25_R s25_T (0xffffffff,8,[1, 0, 4, 3, 2]) := mkSlice (w:=0) s25_B s44_B s44_L (by decide +kernel)
theorem s25_S11 : SliceN false s25_R s25_T (0xffff0000ffff,8,[0, 1, 5, 2, 3]) := mkSlice (w:=0) s25_B s44_B s44_L (by decide +kernel)
theorem s25_S12 : SliceN false s25_R s25_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S13 : SliceN false s25_R s25_T (13369548,4,[0, 2, 4]) := mkSlice (w:=2) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S14 : SliceN false s25_R s25_T (0xf0f0f0f,7,[0, 1, 3, 4]) := mkSlice (w:=0) s25_B s46_B s46_L (by decide +kernel)
theorem s25_S15 : SliceN false s25_R s25_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S16 : SliceN false s25_R s25_T (0xff00ff00ff00ff,8,[1, 0, 2, 5, 4]) := mkSlice (w:=0) s25_B s44_B s44_L (by decide +kernel)
theorem s25_S17 : SliceN false s25_R s25_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s25_B s46_B s46_L (by decide +kernel)
theorem s25_S18 : SliceN false s25_R s25_T (0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s25_B s44_B s44_L (by decide +kernel)
theorem s25_S19 : SliceN false s25_R s25_T (0xc0c0c0c0c0c0c0c,5,[0, 3, 4, 5]) := mkSlice (w:=2) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S20 : SliceN false s25_R s25_T (0xffff0000,5,[1, 0, 3, 2]) := mkSlice (w:=16) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S21 : SliceN false s25_R s25_T (0xf000f000f000f0,5,[1, 0, 5, 4]) := mkSlice (w:=4) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S22 : SliceN false s25_R s25_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s25_B s47_B s47_L (by decide +kernel)
theorem s25_S23 : SliceN false s25_R s25_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S24 : SliceN false s25_R s25_T (0xf000f000f000f00,5,[0, 1, 4, 5]) := mkSlice (w:=8) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S25 : SliceN false s25_R s25_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S26 : SliceN false s25_R s25_T (0xaaaaaaaaaaaaaaaa,7,[1, 3, 5, 2, 4]) := mkSlice (w:=1) s25_B s38_B s38_L (by decide +kernel)
theorem s25_S27 : SliceN false s25_R s25_T (0xcccccccccccccccc,7,[0, 2, 4, 3, 5]) := mkSlice (w:=2) s25_B s38_B s38_L (by decide +kernel)
theorem s25_S28 : SliceN false s25_R s25_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S29 : SliceN false s25_R s25_T (0x3000300030003000,4,[0, 4, 5]) := mkSlice (w:=12) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S30 : SliceN false s25_R s25_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S31 : SliceN false s25_R s25_T (0xf0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S32 : SliceN false s25_R s25_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S33 : SliceN false s25_R s25_T (0xffff0000ffff0000,8,[1, 0, 3, 2, 5]) := mkSlice (w:=16) s25_B s47_B s47_L (by decide +kernel)
theorem s25_S34 : SliceN false s25_R s25_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S35 : SliceN false s25_R s25_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S36 : SliceN false s25_R s25_T (0xff000000ff00,5,[0, 1, 5, 2]) := mkSlice (w:=8) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S37 : SliceN false s25_R s25_T (0xf0f0f0f0,5,[1, 0, 4, 3]) := mkSlice (w:=4) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S38 : SliceN false s25_R s25_T (0xcccc0000cccc,5,[0, 2, 5, 3]) := mkSlice (w:=2) s25_B s41_B s41_L (by decide +kernel)
theorem s25_S39 : SliceN false s25_R s25_T (0xff000000ff0000,5,[1, 0, 2, 5]) := mkSlice (w:=16) s25_B s34_B s34_L (by decide +kernel)
theorem s25_S40 : SliceN false s25_R s25_T (0xc0c0c0c,4,[0, 3, 4]) := mkSlice (w:=2) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S41 : SliceN false s25_R s25_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S42 : SliceN false s25_R s25_T (0xff00ff00ff00ff00,8,[0, 1, 4, 5, 2]) := mkSlice (w:=8) s25_B s47_B s47_L (by decide +kernel)
theorem s25_S43 : SliceN false s25_R s25_T (0xf000f000,4,[0, 1, 4]) := mkSlice (w:=12) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S44 : SliceN false s25_R s25_T (0xf0f000000000000,4,[0, 1, 3]) := mkSlice (w:=48) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S45 : SliceN false s25_R s25_T (0xf0000000f000,4,[0, 1, 5]) := mkSlice (w:=12) s25_B s35_B s35_L (by decide +kernel)
theorem s25_S46 : SliceN false s25_R s25_T (0x2222222222222222,4,[3, 5, 2, 4]) := mkSlice (w:=1) s25_B s30_B s30_L (by decide +kernel)
theorem s25_S47 : SliceN false s25_R s25_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) s25_B s30_B s30_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,4,3,5])
  | 1 => (0xf0f0f0f0f0f0f0f0,8,[1,0,5,4,3])
  | 2 => (0xf000f000f000f000,7,[0,1,4,5])
  | 3 => (0xf0f00000f0f00000,5,[1,0,3,5])
  | 4 => (0x3333333333333333,7,[0,3,5,2,4])
  | 5 => (0x5050505050505050,5,[1,4,5,3])
  | 6 => (0x5000500050005000,4,[1,4,5])
  | 7 => (0x3030000030300000,4,[0,3,5])
  | 8 => (0xa0a00000a0a,4,[1,3,5])
  | 9 => (0xffff000000000000,7,[0,1,2,3])
  | 10 => (0xffffffff,8,[1,0,4,3,2])
  | 11 => (0xffff0000ffff,8,[0,1,5,2,3])
  | 12 => (0x5500550000000000,4,[1,2,4])
  | 13 => (13369548,4,[0,2,4])
  | 14 => (0xf0f0f0f,7,[0,1,3,4])
  | 15 => (0x5555000000000000,4,[1,2,3])
  | 16 => (0xff00ff00ff00ff,8,[1,0,2,5,4])
  | 17 => (0xff000000ff,7,[0,1,2,5])
  | 18 => (0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5])
  | 19 => (0xc0c0c0c0c0c0c0c,5,[0,3,4,5])
  | 20 => (0xffff0000,5,[1,0,3,2])
  | 21 => (0xf000f000f000f0,5,[1,0,5,4])
  | 22 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 23 => (0xff00000000,4,[0,1,2])
  | 24 => (0xf000f000f000f00,5,[0,1,4,5])
  | 25 => (0xf0000000f0,4,[0,1,5])
  | 26 => (0xaaaaaaaaaaaaaaaa,7,[1,3,5,2,4])
  | 27 => (0xcccccccccccccccc,7,[0,2,4,3,5])
  | 28 => (0x3333333300000000,5,[0,2,3,4])
  | 29 => (0x3000300030003000,4,[0,4,5])
  | 30 => (0xa0a0a0a,4,[1,3,4])
  | 31 => (0xf0f0000,4,[0,1,3])
  | 32 => (0xaa000000aa,4,[1,2,5])
  | 33 => (0xffff0000ffff0000,8,[1,0,3,2,5])
  | 34 => (0x3333000000000000,4,[0,2,3])
  | 35 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 36 => (0xff000000ff00,5,[0,1,5,2])
  | 37 => (0xf0f0f0f0,5,[1,0,4,3])
  | 38 => (0xcccc0000cccc,5,[0,2,5,3])
  | 39 => (0xff000000ff0000,5,[1,0,2,5])
  | 40 => (0xc0c0c0c,4,[0,3,4])
  | 41 => (0xcc000000cc,4,[0,2,5])
  | 42 => (0xff00ff00ff00ff00,8,[0,1,4,5,2])
  | 43 => (0xf000f000,4,[0,1,4])
  | 44 => (0xf0f000000000000,4,[0,1,3])
  | 45 => (0xf0000000f000,4,[0,1,5])
  | 46 => (0x2222222222222222,4,[3,5,2,4])
  | 47 => (0x4444444444444444,4,[2,4,3,5])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 48, SliceN false s25_R s25_T (s25_zAt i) := by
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
noncomputable def s25_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(17,[(0,0,2)]),(14,[(0,0,3)]),(14,[(0,0,2)]),(17,[(0,1,2)]),(14,[(0,1,3)]),(18,[(0,1,2)]),(14,[(0,2,3)]),(22,[(1,1,2),(1,0,1)])])) (
  TL [(27,[]),(28,[]),(29,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(30,[]),(18,[(0,0,2)]),(2,[(1,1,3)])])) (TN (TN (
  TL [(16,[(0,0,1)]),(17,[(0,0,1)]),(18,[]),(17,[]),(14,[]),(19,[]),(20,[]),(21,[])]) (
  TL [(2,[(1,2,3),(1,1,3)]),(44,[]),(9,[(1,2,3)]),(14,[(0,0,2),(0,2,3)]),(18,[(0,1,2),(0,0,1)]),(45,[]),(9,[(1,1,3),(1,2,3)]),(46,[])])) (
  TL [(2,[(1,0,3)]),(18,[(0,0,2),(0,0,1)]),(16,[(0,1,2),(0,0,1)]),(2,[(1,1,2)]),(34,[]),(17,[(0,0,3),(0,0,1)]),(35,[]),(36,[])]))) (TN (TN (TN (
  TL [(8,[]),(9,[]),(10,[(0,0,1)]),(11,[(0,0,1)]),(12,[]),(13,[]),(14,[(0,0,1)]),(15,[])]) (
  TL [(1,[(1,0,2),(1,0,1)]),(2,[(1,1,3),(1,0,1)]),(17,[(0,0,3)]),(17,[(0,1,3)]),(14,[(0,1,2)]),(9,[(1,0,3)]),(42,[(1,0,1),(1,1,2)]),(43,[])])) (
  TL [(2,[(1,2,3)]),(31,[]),(32,[]),(33,[(1,0,1)]),(9,[(1,0,2)]),(2,[(1,0,2)]),(9,[(1,1,3)]),(9,[(1,1,2)])])) (TN (TN (
  TL [(22,[(1,0,2)]),(1,[(1,1,2)]),(22,[(1,1,2)]),(1,[(1,0,2)]),(23,[]),(24,[]),(25,[]),(26,[])]) (
  TL [(47,[])])) (
  TL [(17,[(0,2,3)]),(37,[]),(38,[]),(16,[(0,1,2)]),(39,[]),(40,[]),(9,[(1,0,1)]),(41,[])])))
noncomputable def s25_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s25_cT.get (0,[]) i
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF false s25_zAt (s25_cAt i)
noncomputable def s25_kwT : BTree KwD := TN (TN (TN (TN (TN (TN (TN (
  TL [(19,24,50,25,49,26),(26,21,24,22,18,25),(25,50,17,26,24,19),(7,24,6,25,5,26),(11,52,14,37,3,60),(37,6,36,7,5,38),(11,21,13,7,3,25),(38,5,36,7,6,37)]) (
  TL [(60,18,56,22,6,26),(19,36,18,37,17,22),(19,9,17,11,3,41),(25,3,8,19,17,11),(19,6,18,11,3,22),(38,50,44,22,42,60),(22,3,18,11,6,19),(60,42,50,38,44,22)])) (
  TL [(7,44,6,37,5,38),(60,21,28,37,52,25),(7,52,6,37,5,22),(25,18,56,19,49,26),(26,33,24,35,18,41),(22,13,21,7,6,25),(60,6,44,22,28,38),(22,33,21,35,50,37)])) (TN (TN (
  TL [(19,6,18,7,3,22),(22,3,6,19,18,7),(35,6,34,7,3,37),(37,56,52,25,33,60),(37,28,52,25,5,60),(11,18,10,19,3,25),(35,9,33,11,3,41),(22,44,28,38,6,60)]) (
  TL [(22,33,20,35,50,37),(60,50,56,22,52,26),(11,49,9,19,3,41),(7,52,5,22,6,60),(11,28,42,25,13,22),(35,13,3,41,21,7),(7,24,21,26,6,25),(19,44,17,7,3,25)])) (
  TL [(22,13,20,7,14,25),(25,10,13,26,24,11),(11,52,9,38,3,60),(22,33,28,35,18,37),(37,56,36,41,33,60),(41,52,33,60,40,37),(7,56,6,41,21,26),(35,56,34,41,33,26)]))) (TN (TN (TN (
  TL [(19,10,18,11,3,26),(35,14,34,11,3,38),(60,3,44,19,28,35),(37,42,44,11,33,38),(19,9,17,11,3,25),(22,56,28,26,18,60),(22,9,28,11,6,25),(37,18,52,19,33,22)]) (
  TL [(38,33,44,35,42,37),(35,21,3,37,49,19),(11,50,6,35,3,26),(35,14,3,38,42,7),(7,44,14,37,13,38),(19,42,3,26,50,35),(7,28,6,25,13,26),(26,21,24,19,18,25)])) (
  TL [(19,42,3,22,50,11),(25,50,17,26,56,19),(60,3,52,11,21,35),(11,50,3,26,10,19),(11,56,10,25,9,26),(35,9,17,11,3,41),(22,44,20,38,42,60),(19,10,18,7,3,26)])) (TN (TN (
  TL [(35,28,34,25,3,60),(19,44,17,38,3,60),(35,21,33,19,3,37),(37,18,33,22,36,19),(37,28,5,60,44,25),(37,50,36,35,49,22),(22,49,20,35,18,37),(11,21,9,22,3,25)]) (
  TL [(37,28,36,25,13,60),(22,44,52,38,14,60),(38,28,6,60,36,22),(19,13,17,7,3,60),(11,52,42,37,3,60),(19,44,50,37,3,60),(7,49,5,19,3,60),(41,50,49,26,44,35)])) (
  TL [(38,9,6,41,36,11),(19,44,3,60,18,37),(60,3,52,11,44,19),(19,52,18,37,17,22),(37,18,33,22,52,19),(25,18,21,26,28,19),(11,28,10,25,13,26),(22,21,52,19,18,37)])))) (TN (TN (TN (TN (
  TL [(25,42,24,41,9,26),(60,18,56,22,52,26),(25,3,17,11,9,19),(11,24,14,25,13,26),(25,14,24,11,9,22),(11,21,13,19,3,25),(19,13,21,11,3,25),(25,50,3,26,24,35)]) (
  TL [(35,52,44,37,33,60),(7,28,3,25,21,19),(7,18,6,19,3,38),(38,17,36,19,18,37),(11,17,9,19,3,41),(7,18,6,19,3,26),(37,42,36,7,33,38),(19,6,18,7,3,26)])) (
  TL [(41,18,49,26,42,19),(35,14,3,38,34,7),(7,28,14,25,5,22),(25,14,28,11,9,22),(41,14,9,38,44,11),(11,28,14,25,13,26),(25,14,9,22,28,11),(35,14,3,38,42,11)])) (TN (TN (
  TL [(22,9,52,11,6,25),(11,33,9,35,3,41),(22,56,52,26,17,60),(26,52,24,22,17,60),(22,3,17,7,6,19),(38,21,6,37,36,22),(19,36,50,37,49,38),(19,42,50,35,3,26)]) (
  TL [(35,6,3,38,42,7),(38,3,42,7,6,35),(11,28,3,25,9,7),(26,21,18,25,24,19),(38,21,6,37,52,7),(41,18,56,19,33,26),(41,28,56,25,5,60),(19,14,18,7,3,26)])) (
  TL [(7,56,3,60,13,26),(7,56,6,41,3,60),(7,52,6,37,21,22),(19,44,3,60,49,38),(7,36,6,37,9,38),(35,9,33,7,3,37),(37,6,9,38,36,7),(37,13,52,25,21,60)]))) (TN (TN (TN (
  TL [(22,44,6,60,20,38),(26,52,56,22,18,60),(22,44,6,60,52,38),(19,13,3,25,21,7),(7,56,6,25,3,60),(7,56,5,26,3,60),(60,3,56,7,44,19),(7,36,6,37,5,38)]) (
  TL [(22,49,5,19,18,37),(7,33,3,37,5,35),(26,21,56,7,18,25),(7,33,3,37,5,19),(25,33,28,37,5,60),(37,3,33,7,5,19),(26,5,56,7,18,25),(60,5,33,25,28,37)])) (
  TL [(19,14,18,11,3,22),(25,6,28,7,9,22),(7,56,21,26,3,60),(41,6,42,7,9,38),(37,14,52,11,5,38),(7,28,14,25,13,22),(22,13,28,7,6,25),(38,13,44,7,6,37)])) (TN (
  TL [(11,36,10,37,9,38),(60,3,44,19,21,35),(7,44,14,37,5,38),(35,14,34,7,3,38),(11,44,10,41,9,38),(41,18,42,19,49,26),(41,14,9,38,42,11),(7,24,6,25,13,26)]) (
  TL [(26,49,56,19,18,25),(26,9,56,7,42,25),(60,9,44,25,28,37),(7,36,6,37,5,22),(25,42,9,26,24,11),(41,10,44,11,9,38),(22,5,49,7,18,37),(60,9,24,41,44,25)]))))) (TN (TN (TN (TN (TN (
  TL [(25,50,24,35,3,26),(35,28,50,25,3,60),(26,21,24,7,3,25),(35,21,49,7,3,37),(35,24,34,25,33,26),(11,50,3,26,42,35),(25,52,17,60,24,37),(25,52,24,37,17,60)]) (
  TL [(35,21,33,7,3,37),(37,28,6,25,5,60),(60,9,14,25,28,41),(11,28,14,25,9,26),(41,6,28,7,9,38),(41,3,9,35,17,11),(35,36,42,37,33,38),(25,44,9,60,24,37)])) (
  TL [(22,49,21,19,18,37),(41,14,9,38,42,7),(7,24,14,25,5,26),(35,14,42,7,3,38),(11,17,9,7,3,25),(11,18,3,26,10,7),(38,49,52,19,42,37),(37,42,49,38,52,11)])) (TN (TN (
  TL [(37,42,52,41,33,38),(25,42,56,41,9,26),(22,42,6,26,50,38),(41,21,49,25,9,37),(38,3,34,7,6,35),(19,28,50,25,49,22),(19,42,3,26,50,11),(35,28,50,25,49,22)]) (
  TL [(19,44,3,60,17,38),(35,28,42,25,3,60),(7,42,3,38,14,41),(7,42,14,41,3,38),(37,14,36,7,5,38),(26,21,18,25,24,22),(26,9,28,11,42,25),(7,42,3,38,6,11)])) (
  TL [(11,33,3,41,9,35),(38,9,36,11,14,41),(19,24,18,25,5,26),(41,21,3,25,9,37),(41,28,9,60,10,25),(11,28,9,60,10,25),(37,34,52,35,49,38),(38,49,36,19,34,37)]))) (TN (TN (TN (
  TL [(19,42,50,11,3,26),(19,44,49,38,3,60),(41,3,9,35,33,11),(25,44,28,37,9,60),(37,28,36,25,5,60),(25,52,56,37,17,60),(25,42,9,26,56,41),(25,52,24,37,21,60)]) (
  TL [(7,44,6,37,9,38),(60,42,56,38,44,22),(7,24,6,25,5,22),(60,21,24,37,52,25),(7,24,6,41,5,26),(11,17,9,35,3,25),(35,9,33,7,3,41),(19,44,18,37,17,38)])) (
  TL [(11,28,6,25,5,22),(11,18,6,19,3,22),(25,18,28,19,5,26),(11,33,5,35,3,41),(26,5,24,7,18,25),(37,6,5,38,36,7),(7,36,5,38,6,37),(7,28,6,25,21,22)])) (TN (
  TL [(38,28,36,22,14,60),(37,28,36,25,21,60),(25,3,21,11,13,19),(25,44,13,60,24,37),(26,52,24,22,50,60),(26,3,50,11,42,19),(22,3,18,7,14,19),(7,49,5,19,3,37)]) (
  TL [(11,44,42,37,9,38),(7,49,13,35,3,37),(35,9,49,11,3,41),(11,36,42,37,9,38),(7,33,13,35,3,37),(38,9,36,11,6,41),(19,36,18,37,49,38),(35,28,33,22,3,60)])))) (TN (TN (TN (TN (
  TL [(37,34,36,35,33,38),(11,50,42,19,3,26),(22,33,20,35,18,37),(7,34,6,35,3,38),(11,50,10,19,3,26),(35,6,34,7,3,38),(60,3,56,7,52,11),(37,3,33,7,5,35)]) (
  TL [(19,14,18,11,3,26),(19,24,18,25,21,26),(25,18,24,19,21,26),(19,9,21,11,3,25),(38,5,6,37,36,7),(7,24,14,25,21,26),(37,50,52,19,33,38),(38,5,52,7,6,37)])) (
  TL [(11,18,42,19,3,26),(11,56,42,25,13,26),(11,50,3,26,42,19),(11,24,42,25,13,26),(19,44,18,41,49,38),(26,33,56,35,18,41),(25,52,24,41,21,60),(19,6,18,7,49,38)])) (TN (TN (
  TL [(22,3,18,7,21,35),(37,42,36,41,33,22),(60,42,56,22,44,26),(19,28,18,25,21,22),(25,18,24,19,3,26),(19,6,17,7,3,22),(35,6,3,37,33,7),(38,21,36,22,6,37)]) (
  TL [(38,21,36,7,42,37),(38,21,6,37,36,7),(19,42,18,7,3,26),(37,28,5,60,52,25),(11,44,9,38,10,41),(25,52,28,37,49,60),(11,44,42,37,9,7),(37,42,44,11,33,7)])) (
  TL [(25,6,28,7,17,26),(25,36,28,37,17,60),(7,44,6,37,13,38),(22,9,6,25,52,11),(35,6,3,38,18,7),(11,44,14,37,9,38),(11,24,6,25,9,26),(26,9,24,11,6,25)]))) (TN (TN (TN (
  TL [(37,3,5,35,33,7),(7,49,21,19,3,37),(26,52,24,22,18,60),(19,28,18,25,17,22),(25,18,28,19,21,26),(35,21,49,19,3,37),(7,42,14,35,3,38),(7,36,14,37,13,38)]) (
  TL [(19,13,3,25,21,11),(7,44,14,37,21,38),(7,36,14,37,21,38),(25,18,49,22,21,26),(7,28,5,22,6,60),(25,50,56,19,17,26),(19,36,50,37,21,38),(19,52,50,37,17,22)])) (
  TL [(22,56,49,26,18,60),(60,18,56,22,49,26),(22,42,18,38,3,26),(41,28,9,60,44,25),(19,36,18,37,17,38),(25,10,9,26,24,11),(35,24,42,25,49,26),(35,28,3,60,34,25)])) (TN (
  TL [(41,6,9,38,44,7),(26,17,18,25,24,19),(26,9,24,11,10,25),(11,18,6,19,3,26),(26,3,18,11,6,19),(41,3,33,11,5,35),(60,3,36,19,28,35),(35,6,18,7,3,38)]) (
  TL [(41,21,9,37,3,25),(35,44,42,37,33,38),(26,9,18,41,3,25),(7,33,9,35,3,37),(11,36,14,37,9,38),(19,21,49,7,3,37),(22,17,52,19,18,37),(19,36,17,38,18,37)])))))) (TN (TN (TN (TN (TN (TN (
  TL [(41,3,33,11,9,35),(7,24,14,25,13,26),(7,42,14,11,3,38),(25,10,24,11,9,26),(7,56,13,26,3,60),(22,9,20,11,6,25),(22,42,18,38,6,26),(35,24,50,25,49,26)]) (
  TL [(11,24,6,25,5,22),(22,5,24,7,6,25),(22,3,6,19,18,11),(35,6,42,7,3,38),(38,33,36,35,42,37),(7,42,3,38,14,11),(7,24,14,25,3,60),(37,6,36,7,21,38)])) (
  TL [(19,9,3,25,17,11),(19,28,18,25,21,26),(35,28,3,60,50,25),(7,52,6,37,21,38),(19,10,3,26,18,11),(7,18,3,22,6,19),(7,52,6,37,5,38),(37,18,52,19,49,22)])) (TN (TN (
  TL [(38,28,44,22,6,60),(7,33,5,35,3,37),(22,56,52,26,18,60),(22,44,52,38,6,60),(35,6,3,37,34,7),(25,42,28,41,9,26),(37,42,44,41,33,38),(37,28,44,25,5,60)]) (
  TL [(19,28,50,25,21,22),(7,49,5,35,3,37),(37,6,52,7,5,38),(19,24,18,25,17,22),(19,10,3,22,18,11),(11,24,10,25,9,22),(35,13,33,7,3,37),(7,56,14,25,3,60)])) (
  TL [(7,56,6,41,17,26),(26,33,24,35,50,41),(41,50,33,26,40,35),(35,14,18,11,3,38),(35,14,3,38,18,11),(35,14,18,7,3,38),(11,44,10,41,9,22),(19,5,33,7,3,37)]))) (TN (TN (TN (
  TL [(11,17,9,19,3,25),(25,14,24,11,9,26),(7,49,21,35,3,37),(25,6,24,7,9,22),(19,13,21,7,3,25),(25,42,9,26,24,41),(60,33,56,37,52,41),(22,42,50,38,6,26)]) (
  TL [(35,9,33,11,3,37),(11,21,3,25,13,7),(60,49,56,37,52,25),(26,33,18,41,24,35),(37,3,52,19,33,7),(11,18,10,35,3,26),(60,18,49,22,52,26),(26,52,18,60,17,22)])) (
  TL [(35,13,33,7,3,41),(11,52,10,37,3,60),(19,42,18,11,3,26),(38,9,44,11,6,41),(60,3,56,7,49,11),(35,28,50,25,33,22),(11,28,14,25,9,22),(35,36,34,37,33,38)])) (TN (
  TL [(11,24,14,25,13,22),(25,14,13,22,24,11),(25,14,3,22,24,7),(38,3,42,7,14,35),(38,28,14,60,36,22),(41,52,40,37,33,60),(37,3,49,7,21,35),(37,28,21,60,36,25)]) (
  TL [(60,3,28,7,52,11),(22,5,28,11,6,25),(11,33,5,35,3,37),(19,36,50,37,17,38),(19,13,17,11,3,25),(7,28,6,25,13,22),(22,9,6,25,20,11),(38,9,6,41,44,11)])))) (TN (TN (TN (TN (
  TL [(11,24,10,25,9,26),(37,42,36,11,33,38),(22,56,20,26,18,60),(37,42,33,38,36,41),(19,24,18,25,17,26),(37,18,36,19,33,22),(25,18,24,19,17,26),(26,17,24,19,18,25)]) (
  TL [(26,3,18,7,6,19),(26,5,24,7,6,25),(7,33,5,35,3,41),(26,3,6,19,18,7),(41,6,44,7,9,38),(25,6,24,7,9,38),(22,17,52,35,18,37),(35,9,17,11,3,25)])) (
  TL [(11,28,10,25,13,22),(11,24,10,25,13,26),(11,17,13,19,3,25),(41,6,40,7,9,38),(60,3,56,7,28,35),(19,44,3,60,18,41),(19,44,18,41,3,60),(19,44,18,41,21,38)])) (TN (TN (
  TL [(26,3,18,11,10,19),(26,3,18,11,9,19),(60,3,28,35,52,11),(26,52,18,60,24,22),(25,50,21,26,28,19),(25,42,24,11,9,26),(26,9,56,11,42,25),(60,42,56,38,44,26)]) (
  TL [(22,44,52,38,42,60),(60,18,28,19,21,26),(26,21,18,60,24,7),(35,14,3,38,18,7),(41,3,17,11,9,19),(35,24,18,11,3,26),(22,3,28,35,18,7),(37,24,36,25,21,60)])) (
  TL [(38,13,36,7,6,60),(60,21,52,25,13,37),(38,50,44,26,42,60),(60,42,50,38,44,26),(11,24,6,25,5,26),(26,5,24,11,6,25),(26,3,6,19,18,11),(25,6,9,22,28,7)]))) (TN (TN (TN (
  TL [(11,52,3,60,14,37),(37,42,52,41,49,38),(11,44,14,41,13,38),(38,5,36,7,3,37),(41,14,9,38,40,11),(25,44,24,41,9,60),(60,9,44,25,28,41),(41,28,9,60,40,25)]) (
  TL [(7,24,6,25,9,22),(38,24,44,22,6,60),(22,9,24,7,6,25),(60,6,24,38,44,22),(41,21,33,25,13,37),(60,3,49,7,52,11),(11,18,10,7,3,26),(25,14,56,7,9,22)])) (
  TL [(37,56,50,41,33,60),(60,33,56,37,50,41),(41,50,33,26,56,35),(11,44,14,41,9,38),(25,44,28,41,9,60),(41,14,44,11,9,38),(7,49,3,37,21,35),(7,49,3,37,21,19)])) (TN (
  TL [(11,52,9,22,3,60),(11,18,3,26,10,19),(35,21,3,37,49,7),(7,33,6,35,3,37),(22,3,49,7,6,19),(19,6,3,22,49,7),(60,3,44,19,56,7),(7,28,6,25,21,26)]) (
  TL [(25,10,24,7,9,26),(26,9,24,7,10,25),(60,9,24,37,44,25),(37,6,36,7,5,22),(60,9,28,41,44,25),(7,36,6,37,13,38),(19,9,49,11,3,25),(60,9,14,25,21,41)]))))) (TN (TN (TN (TN (TN (
  TL [(26,21,24,7,18,25),(41,21,33,25,9,37),(25,14,24,7,9,22),(22,13,20,7,6,25),(22,3,18,7,6,19),(22,49,20,19,18,37),(37,42,3,38,36,11),(37,42,36,41,33,38)]) (
  TL [(60,9,28,41,14,25),(37,50,36,19,33,38),(19,44,18,37,3,60),(7,28,3,25,5,19),(25,49,28,37,21,60),(60,21,49,25,28,37),(22,56,17,26,18,60),(26,21,18,25,24,7)])) (
  TL [(7,42,6,11,3,38),(19,42,3,26,18,11),(19,9,17,7,3,25),(35,9,3,41,33,7),(7,33,5,19,3,37),(22,9,21,11,6,25),(22,42,18,38,14,26),(22,9,14,25,21,11)])) (TN (TN (
  TL [(25,50,28,35,17,26),(26,17,24,19,3,25),(41,3,17,11,9,35),(41,6,9,38,24,7),(37,56,36,25,33,60),(25,44,24,37,9,60),(60,3,28,35,44,19),(22,33,52,35,18,37)]) (
  TL [(19,42,3,22,18,35),(7,24,3,25,5,19),(25,3,9,19,24,7),(35,28,56,19,3,60),(35,21,3,37,33,19),(22,44,50,37,6,60),(41,52,44,37,33,60),(41,28,49,25,5,60)])) (
  TL [(60,49,56,37,52,41),(7,36,6,37,21,38),(7,50,3,22,6,35),(22,13,21,7,14,25),(7,44,14,41,5,38),(26,9,10,25,24,11),(22,9,6,25,21,11),(11,56,9,26,42,25)]))) (TN (TN (TN (
  TL [(25,3,21,11,9,19),(60,3,52,11,28,35),(37,56,36,25,49,60),(25,44,24,37,13,60),(25,3,17,11,13,19),(25,18,17,26,24,19),(25,44,9,60,28,37),(22,3,50,7,6,19)]) (
  TL [(37,42,33,38,36,35),(35,44,34,37,33,38),(19,42,18,35,3,22),(19,36,18,37,9,38),(7,33,9,35,3,41),(38,33,44,19,42,37),(60,6,28,38,44,22),(19,28,18,25,5,22)])) (
  TL [(11,28,10,25,9,26),(7,24,5,26,6,25),(7,50,6,35,3,22),(22,9,6,25,28,11),(7,44,6,41,5,38),(11,52,13,22,3,60),(19,44,21,38,3,60),(11,28,10,25,9,22)])) (TN (
  TL [(35,14,3,38,34,11),(60,3,42,19,28,35),(35,6,3,38,34,7),(7,28,6,25,5,26),(19,13,17,7,3,25),(19,6,3,22,18,7),(7,56,6,41,5,26),(22,33,21,35,18,37)]) (
  TL [(38,21,52,22,6,37),(7,24,13,26,6,25),(11,52,9,7,3,25),(19,9,52,11,3,25),(25,3,52,11,9,19),(25,42,56,11,9,26),(11,18,3,26,42,19),(26,3,18,11,42,19)])))) (TN (TN (TN (TN (
  TL [(7,28,6,25,5,22),(11,21,9,7,3,25),(35,5,33,7,3,37),(7,18,6,19,3,22),(41,18,42,19,33,26),(25,52,28,37,17,60),(26,21,28,7,18,25),(11,18,10,19,3,26)]) (
  TL [(11,21,9,19,3,25),(26,44,24,38,42,60),(37,14,21,38,44,7),(19,9,3,25,21,11),(26,52,18,60,56,22),(11,52,3,60,10,37),(19,24,17,26,18,25),(37,42,36,35,33,38)])) (
  TL [(22,3,52,35,18,7),(26,3,56,35,18,11),(11,50,3,26,10,35),(7,34,3,38,6,35),(7,52,5,22,6,37),(7,36,42,37,5,38),(19,42,3,22,50,7),(11,36,42,37,13,38)])) (TN (TN (
  TL [(60,21,52,25,28,37),(38,21,36,7,6,37),(37,42,36,41,49,38),(25,42,24,41,13,26),(26,21,28,22,18,25),(37,28,5,60,36,25),(22,44,20,38,6,60),(19,42,18,35,3,26)]) (
  TL [(25,42,56,11,9,19),(37,6,52,7,13,38),(11,44,10,37,9,38),(37,34,44,35,49,38),(25,10,56,11,13,26),(25,50,24,19,49,26),(26,49,24,19,50,25),(19,13,3,25,17,7)])) (
  TL [(38,24,36,26,18,60),(38,24,44,26,18,60),(35,28,3,60,33,26),(7,33,21,35,3,37),(37,6,52,7,21,38),(37,6,21,38,52,7),(35,9,3,41,33,11),(37,34,33,38,36,35)]))) (TN (TN (TN (
  TL [(25,52,56,37,49,60),(7,52,14,37,13,22),(7,42,3,38,14,35),(11,52,3,60,9,22),(7,24,6,25,21,26),(38,21,52,7,6,37),(25,6,9,22,24,7),(11,50,10,35,3,26)]) (
  TL [(26,9,24,11,14,25),(37,6,36,7,13,38),(11,56,10,41,9,26),(22,33,52,35,50,37),(26,21,24,11,18,25),(35,5,33,11,3,37),(37,18,49,22,36,19),(7,36,5,22,6,37)])) (
  TL [(11,24,42,25,9,26),(19,44,50,41,17,38),(11,44,10,41,13,38),(19,42,3,26,18,35),(25,14,28,7,9,22),(41,14,44,7,9,38),(11,44,42,41,13,38),(7,28,14,25,21,22)])) (TN (
  TL [(60,3,24,7,52,11),(38,3,18,7,6,35),(25,3,9,19,17,11),(38,33,36,35,34,37),(11,17,3,25,9,19),(35,5,3,37,33,7),(11,21,3,25,9,7),(7,56,6,25,5,26)]) (
  TL [(22,17,36,19,18,37),(19,36,17,22,18,37),(19,36,18,37,33,22),(22,33,36,19,18,37),(26,36,56,22,18,60),(60,18,56,22,36,26),(25,6,28,7,5,60),(26,6,56,22,18,60)]))))))
noncomputable def s25_kwAt (i : Nat) : KwD := s25_kwT.get (0,0,0,0,0,0) i
noncomputable def s25_kcT : BTree (List Nat) := TN (TN (TN (TN (TN (TN (TN (
  TL [[0,1,2],[3,4,5,6,7,8],[9,10,11,12,13,14],[15,16,17,18,19,8],[20,1,21],[9,1,22],[3,23,5,24,7,25],[9,10,26,12,27,28]]) (
  TL [[68,66,446],[372,251,447],[386,89,448],[45,102,449],[54,102,55,450,89,66],[45,116,17,33,55,184],[451,215,195],[451,215,452]])) (TN (
  TL [[56,59,128,137,220,28],[103,59,128,137,220,28],[3,59,128,137,68,28],[59,63,53,54,55,8],[219,276,277],[270,278,279],[280,102,281],[282,66,283]]) (
  TL [[103,174,484],[103,59,173,101,174,175],[594,444,329,185,548,595],[596,444,589,185,72,257],[231,136,445],[270,444,63,185,597,257],[56,24,453],[56,116,192,24,598,184]]))) (TN (TN (
  TL [[44,45,17,113,19,55],[31,28,77],[0,48,80,50,81,28],[1,190,183,34,8,66],[31,28,86],[31,23,84,54,55,8],[44,191,192,193,194,66],[44,50,195]]) (
  TL [[368,260,81,369,370,34],[529,4,75,496,536,34],[538,66,266],[539,540,55,24,58,541],[542,369,543],[545,540,55,24,19,541],[40,546,329,547,548,248],[549,550,551,426,552,427]])) (TN (
  TL [[364,110,371],[372,45,191,50,68,14],[63,64,65,168,89,66],[59,116,53,33,148,184],[334,45,116,50,24,33],[336,337,116,339,24,33],[44,46,192,47,58,147],[44,46,192,72,58,8]]) (
  TL [[644,304,330,6,76,34],[62,350,185,168,8,66],[354,6,38,54,28,34],[226,76,373],[56,59,192,649,134,206],[124,329,53,57,134,8],[124,329,128,57,460,210],[63,64,227,34,8,66]])))) (TN (TN (TN (
  TL [[12,54,123],[124,4,5,24,125,8],[4,34,126],[35,4,75,37,38,34],[28,66,112],[51,127,53,54,55,8],[54,8,112],[59,63,128,54,28,34]]) (
  TL [[483,83,491,174,399,110],[470,59,63,159,309,54],[470,59,46,159,480,33],[493,59,128,468,494,28],[34,495,496],[497,118,275,159,134,148],[403,498,250],[493,68,221]])) (TN (
  TL [[63,64,227,168,322,225],[51,54,323],[40,57,323],[103,137,315],[103,72,104],[324,52,53,72,325,154],[103,6,323],[103,280,227,101,325,203]]) (
  TL [[118,148,579],[56,59,116,137,24,627],[137,628,68,269,28,128],[459,48,629,137,47,33],[48,49,80,54,28,168],[467,48,49,137,161,54],[630,76,581],[631,215,447]]))) (TN (TN (
  TL [[59,63,247,54,55,8],[59,128,53,28,55,66],[228,64,63,68,72,250],[224,68,221],[224,59,128,159,68,28],[224,59,63,251,72,54],[137,54,252],[68,66,253]]) (
  TL [[3,59,128,137,193,28],[56,59,128,137,193,28],[3,161,233],[464,242,150],[231,51,64,12,242,102],[159,28,419],[383,528,570],[71,55,266]])) (TN (
  TL [[63,228,65,400,8,58],[228,401,108],[297,220,268],[44,58,216],[402,58,216],[44,63,64,47,193,168],[63,403,404],[63,254,405]]) (
  TL [[3,232,573],[185,606,96],[685,686,269],[594,687,329,688,57,595],[62,184,689],[3,280,329,101,57,54],[3,690,192,193,528,66],[3,330,192,193,528,66]]))))) (TN (TN (TN (TN (
  TL [[3,4,75,6,76,34],[23,34,77],[31,23,32,78,79,34],[0,49,80,1,81,34],[34,66,82],[61,83,84,34,8,66],[85,34,86],[23,32,84,34,8,66]]) (
  TL [[3,101,269],[231,12,269],[467,48,80,468,70,28],[464,48,80,12,13,28],[231,59,128,12,13,28],[12,232,469,54,55,89],[12,232,13,54,28,168],[470,59,53,50,471,148]])) (TN (
  TL [[297,63,64,298,220,92],[6,210,99],[46,147,216],[100,102,126],[100,75,299,102,300,66],[59,128,53,28,148,66],[10,11,275,28,148,66],[51,127,53,54,148,8]]) (
  TL [[434,173,247,174,331,110],[616,444,128,617,618,619],[103,280,329,101,57,54],[103,280,173,101,174,175],[594,444,329,185,57,595],[183,1,190,257,606,34],[56,444,128,185,220,606],[231,444,128,136,70,606]]))) (TN (TN (
  TL [[219,128,53,220,58,217],[128,66,218],[103,220,221],[219,127,53,72,58,8],[222,127,53,72,58,8],[223,72,68,33,14,34],[224,50,195],[64,225,216]]) (
  TL [[343,59,128,443,193,28],[3,280,329,137,72,54],[44,566,46,251,72,78],[179,46,17,6,567,8],[44,251,447],[44,134,375],[44,48,46,251,72,78],[44,46,192,72,134,8]])) (TN (
  TL [[383,19,289],[308,81,268],[290,384,385],[290,220,268],[56,68,221],[115,45,64,50,220,14],[72,68,58,34,8,66],[351,352,65,68,58,66]]) (
  TL [[383,659,660,113,19,55],[113,193,19,28,55,66],[124,59,128,443,193,28],[49,88,150],[42,33,661],[56,662,484],[103,57,314],[56,128,53,350,7,66]])))) (TN (TN (TN (
  TL [[84,61,83,82,158,34],[44,59,46,159,47,33],[40,10,11,138,160,28],[40,51,127,159,161,54],[162,163,139,54,164,34],[114,34,98],[31,61,141,54,95,34],[1,8,165]]) (
  TL [[99,250,423,6,424,425],[99,515,423,6,424,425],[337,41,516,517,518,519],[520,516,337,521,339,522],[56,46,128,6,76,34],[343,47,104],[124,280,523,113,19,55],[343,4,5,47,19,8]])) (TN (
  TL [[12,28,347],[274,10,11,101,68,28],[44,46,17,72,134,8],[56,128,53,220,328,66],[348,63,53,57,134,8],[3,59,53,101,134,148],[3,59,46,101,47,33],[103,4,5,161,58,8]]) (
  TL [[56,59,116,554,24,509],[215,639,68,269,28,128],[3,48,46,640,47,78],[48,63,128,641,79,168],[103,48,63,640,161,78],[634,642,233],[137,643,68,269,28,128],[258,215,269]]))) (TN (TN (
  TL [[224,68,268],[63,128,53,34,8,66],[219,128,53,68,58,217],[51,63,64,54,102,34],[219,63,53,72,58,8],[263,72,68,78,79,34],[219,63,128,72,68,34],[219,137,269]]) (
  TL [[418,114,104],[101,54,585],[101,6,76,54,102,34],[137,220,58,102,55,66],[113,47,19,54,55,8],[156,55,189],[388,54,389],[137,54,400]])) (TN (
  TL [[420,421,422],[114,169,419],[59,5,128,55,28,158],[103,59,5,137,58,55],[264,250,423,72,424,425],[243,41,128,426,244,427],[428,128,243,429,339,430],[56,68,431]]) (
  TL [[23,32,704,34,8,66],[63,128,227,34,8,66],[103,127,227,72,134,8],[103,63,227,57,134,8],[137,28,703],[215,206,283],[42,148,706],[40,63,128,161,70,168]])))))) (TN (TN (TN (TN (TN (
  TL [[44,45,46,29,47,33],[0,48,49,50,1,33],[51,52,53,54,55,8],[56,4,5,57,58,8],[56,52,53,6,7,8],[59,60,53,33,55,25],[56,61,5,47,58,25],[56,46,53,62,7,25]]) (
  TL [[103,63,247,6,7,8],[156,4,36,54,102,34],[459,48,167,137,68,28],[290,76,373],[138,37,38,54,28,34],[454,59,128,159,460,28],[344,59,53,159,134,148],[461,70,431]])) (TN (
  TL [[215,72,134,54,206,8],[137,285,58,14,55,262],[137,286,287],[59,33,288],[59,229,53,33,55,147],[3,59,46,137,47,33],[63,64,53,34,8,66],[64,66,289]]) (
  TL [[599,575,602,576,282,593],[603,251,447],[56,116,444,24,185,184],[592,550,549,576,604,78],[434,41,173,605,174,175],[270,185,445],[258,444,128,185,68,606],[32,110,111]]))) (TN (TN (
  TL [[114,168,96],[9,27,202],[42,203,204],[205,8,111],[90,206,207],[84,23,157,82,158,34],[42,190,208,28,203,66],[90,23,209,54,206,8]]) (
  TL [[434,127,53,72,134,8],[434,63,53,161,134,8],[44,63,53,47,117,8],[103,280,329,137,72,54],[3,280,75,137,68,102],[561,562,17,57,7,89],[467,49,80,57,563,88],[57,89,564]])) (TN (
  TL [[44,45,46,50,72,33],[46,8,375],[3,59,46,101,72,54],[376,304,330,72,68,34],[377,220,150],[49,80,192,34,8,66],[228,52,65,72,58,8],[296,63,65,6,7,8]]) (
  TL [[459,220,150],[651,220,652],[653,48,329,137,57,54],[3,59,128,101,193,28],[3,59,227,101,654,203],[274,655,11,137,68,28],[113,28,656],[234,113,55]])))) (TN (TN (TN (
  TL [[32,66,111],[3,47,93],[128,66,140],[31,141,84,28,55,66],[142,32,143,28,55,66],[144,23,32,54,28,34],[31,85,145,54,28,34],[78,34,146]]) (
  TL [[103,247,59,58,137,112],[483,59,128,284,399,28],[224,59,63,159,161,54],[372,59,53,159,134,148],[372,59,247,502,325,249],[470,59,116,159,97,33],[159,503,68,269,28,128],[504,505,68,269,28,128]])) (TN (
  TL [[271,33,233],[334,271,116,29,24,33],[335,251,195],[336,337,338,339,340,33],[103,7,341],[3,59,46,215,72,54],[215,342,68,269,28,128],[343,127,53,47,19,8]]) (
  TL [[634,63,53,161,134,8],[44,46,53,47,134,147],[372,48,128,635,68,79],[336,116,53,636,637,184],[56,46,53,62,7,147],[103,59,53,101,7,148],[585,76,250],[418,19,218]]))) (TN (TN (
  TL [[59,63,128,54,28,168],[219,63,53,57,58,8],[258,59,128,137,68,28],[56,59,116,137,24,33],[255,59,259,137,260,33],[103,59,128,137,68,28],[261,262,253],[263,79,264]]) (
  TL [[434,575,128,576,68,175],[231,68,221],[574,72,134,46,17,8],[243,128,53,34,8,66],[47,8,577],[434,41,578,576,72,78],[231,243,128,72,68,34],[390,127,53,72,134,8]])) (TN (
  TL [[412,11,227,411,58,110],[348,328,218],[40,52,65,161,58,8],[40,352,65,193,58,66],[12,102,413],[12,102,414],[54,102,55,168,89,66],[131,55,266]]) (
  TL [[61,8,691],[692,72,58,127,65,8],[179,46,17,62,125,8],[343,63,53,62,125,8],[56,59,128,215,220,28],[467,48,80,137,68,102],[470,51,64,251,81,102],[694,695,696,137,68,28]]))))) (TN (TN (TN (TN (
  TL [[6,34,99],[3,100,75,101,76,102],[103,6,104],[35,105,4,42,6,33],[106,107,108],[109,110,111],[103,4,5,6,7,8],[35,4,73,6,76,34]]) (
  TL [[304,479,281],[470,59,46,159,309,33],[470,59,128,159,81,28],[470,59,63,159,97,54],[470,81,221],[470,97,453],[470,480,93],[103,83,5,481,58,482]])) (TN (
  TL [[308,59,63,138,309,54],[310,184,218],[59,46,53,33,148,147],[311,59,63,312,313,54],[103,6,314],[103,215,315],[44,58,266],[115,64,65,193,194,66]]) (
  TL [[258,59,128,215,220,28],[40,57,314],[179,46,17,57,58,8],[45,33,233],[343,45,116,50,24,33],[59,63,128,621,28,168],[343,63,53,62,19,8],[56,622,192,57,134,8]]))) (TN (TN (
  TL [[63,128,130,168,89,66],[231,59,63,12,232,54],[59,54,233],[113,55,234],[235,236,237],[34,66,170],[54,34,238],[239,19,240]]) (
  TL [[224,134,218],[40,134,218],[40,51,329,251,568,54],[3,59,128,101,68,28],[3,68,221],[4,8,240],[500,134,240],[500,59,128,159,68,28]])) (TN (
  TL [[388,78,314],[127,8,218],[390,47,314],[391,309,314],[390,134,218],[390,72,314],[392,127,53,276,134,8],[390,393,394]]) (
  TL [[280,673,672],[402,58,375],[42,33,675],[62,184,676],[556,533,573],[103,276,573],[677,245,375],[115,45,116,137,24,33]])))) (TN (TN (TN (
  TL [[137,57,58,54,176,8],[177,32,84,178,28,110],[156,23,84,33,55,147],[179,180,17,62,19,8],[181,66,182],[102,66,112],[42,33,171],[42,1,183,33,55,184]]) (
  TL [[40,63,64,161,70,168],[343,4,527,47,528,89],[309,34,419],[1,81,471,34,89,66],[4,34,431],[4,353,529,34,403,530],[531,4,532,72,325,154],[3,5,329,58,57,82]])) (TN (
  TL [[23,32,84,34,25,262],[63,128,355,34,25,262],[103,127,5,72,7,25],[44,46,132,72,7,25],[103,63,5,57,7,25],[124,63,5,47,125,25],[334,4,356,72,58,8],[47,8,234]]) (
  TL [[6,154,645],[101,28,99],[101,148,564],[113,646,647,269,28,128],[319,6,21],[630,76,150],[319,6,306],[319,48,80,137,220,28]]))) (TN (TN (
  TL [[44,46,17,72,58,8],[124,63,53,47,19,8],[3,46,53,47,58,147],[103,59,53,137,58,55],[56,59,128,137,68,28],[256,59,128,137,68,28],[256,59,53,137,58,55],[256,72,233]]) (
  TL [[459,48,167,137,282,28],[258,59,128,215,282,28],[258,185,445],[56,59,116,284,24,33],[284,316,68,269,28,128],[459,282,581],[575,175,221],[243,128,53,244,89,66]])) (TN (
  TL [[138,232,160,54,28,168],[438,128,243,439,161,430],[40,59,53,251,134,148],[40,59,247,440,134,249],[40,59,247,441,331,249],[1,89,442],[54,102,300,34,89,66],[260,89,442]]) (
  TL [[634,57,233],[44,87,17,57,58,8],[467,708,709,57,220,210],[59,148,218],[710,643,68,269,28,128],[3,329,128,57,220,210],[3,59,192,137,58,55],[56,329,128,72,68,34]]))))))) (TN (TN (TN (TN (TN (TN (
  TL [[0,29,30],[31,23,32,33,14,34],[35,4,36,37,38,34],[15,18,39],[40,41,11,42,13,14],[35,31,4,42,6,33],[35,31,4,42,37,33],[35,42,43]]) (
  TL [[115,116,192,24,58,184],[334,116,65,24,58,184],[115,24,453],[115,71,116,284,24,33],[372,45,191,137,68,102],[156,85,145,54,102,34],[454,59,63,455,37,456],[124,128,243,457,458,430]])) (TN (
  TL [[284,54,254],[56,51,53,137,58,55],[51,64,53,102,55,66],[272,33,252],[63,8,218],[103,63,128,72,68,34],[103,137,269],[59,128,227,28,203,66]]) (
  TL [[56,63,64,57,193,168],[56,59,128,284,220,28],[56,63,444,57,185,184],[575,175,379],[599,576,600],[44,575,46,576,47,586],[464,41,259,576,260,78],[601,576,600]]))) (TN (TN (
  TL [[31,87,84,54,55,8],[42,1,190,54,28,34],[142,55,196],[31,32,84,102,55,66],[40,197,127,198,199,33],[31,91,84,28,55,66],[90,23,32,54,28,34],[200,38,201]]) (
  TL [[3,551,549,553,554,555],[500,4,556,72,325,154],[224,59,557,558,559,249],[44,46,128,72,68,34],[343,4,5,62,125,8],[50,28,419],[56,4,209,72,134,8],[40,329,560,57,220,210]])) (TN (
  TL [[296,76,373],[10,28,373],[290,11,275,76,7,66],[374,19,295],[63,64,65,168,8,66],[179,6,93],[115,58,266],[44,58,375]]) (
  TL [[226,127,227,72,58,8],[226,63,227,57,58,8],[565,63,227,47,19,8],[343,4,650,47,19,8],[565,19,579],[44,528,216],[418,127,53,72,134,8],[267,63,53,57,134,8]])))) (TN (TN (TN (
  TL [[54,34,129],[59,128,130,28,55,66],[131,23,132,54,55,8],[59,133,128,54,28,34],[72,68,134,34,8,66],[69,135,136,28,55,66],[137,57,58,54,55,8],[138,97,139,54,28,34]]) (
  TL [[420,282,221],[493,325,436],[372,68,221],[372,325,436],[420,59,128,499,282,28],[500,325,436],[470,159,269],[418,59,128,113,501,28]])) (TN (
  TL [[56,327,192,220,328,66],[56,329,330,72,68,34],[115,58,216],[40,331,216],[44,63,65,47,19,8],[228,63,65,161,134,8],[51,127,53,332,148,8],[333,152,17,72,58,8]]) (
  TL [[6,8,564],[6,76,7,34,8,66],[372,68,379],[68,225,446],[72,68,134,34,8,225],[59,128,53,28,148,217],[63,168,268],[63,128,53,168,89,66]]))) (TN (TN (
  TL [[219,116,53,24,58,184],[103,68,221],[137,54,254],[255,63,247,57,58,8],[103,59,247,137,58,55],[256,59,173,137,174,175],[24,184,253],[185,257,252]]) (
  TL [[46,538,17,34,8,66],[376,45,192,137,58,55],[57,88,571],[138,33,572],[103,72,573],[83,66,189],[3,63,64,161,242,168],[574,17,446]])) (TN (
  TL [[40,329,65,57,58,8],[40,406,329,407,57,408],[409,113,410],[103,215,410],[109,66,111],[40,52,352,161,193,213],[173,110,111],[378,411,373]]) (
  TL [[23,32,209,34,8,66],[264,588,250,284,72,54],[274,11,657,68,134,66],[383,350,373],[56,64,192,220,328,66],[103,63,192,57,134,8],[376,330,192,68,58,66],[124,128,53,193,528,66]]))))) (TN (TN (TN (TN (
  TL [[31,32,84,28,55,66],[87,32,84,88,89,66],[90,23,91,54,28,92],[44,47,93],[61,34,94],[31,23,32,54,95,34],[1,34,96],[97,34,98]]) (
  TL [[42,114,472,54,55,89],[138,97,139,54,28,168],[232,168,413],[473,474,475,63,128,476],[231,63,128,232,13,168],[12,28,462],[467,41,477,12,13,28],[45,54,478]])) (TN (
  TL [[46,34,301],[46,302,17,34,8,66],[303,46,302,6,76,34],[59,46,128,54,28,34],[304,34,281],[305,6,306],[307,49,80,6,76,34],[59,63,53,54,148,8]]) (
  TL [[270,444,63,185,57,257],[23,157,84,34,620,262],[103,329,5,72,7,620],[44,46,132,72,7,620],[103,63,5,57,7,620],[124,63,5,47,125,620],[372,59,128,159,68,28],[40,10,11,159,68,28]]))) (TN (TN (
  TL [[226,64,227,68,58,225],[228,63,65,72,58,8],[40,63,64,72,68,34],[228,63,64,72,68,34],[229,147,216],[64,110,230],[54,102,55,34,8,66],[49,168,150]]) (
  TL [[228,127,65,72,58,8],[1,34,419],[497,81,373],[497,10,11,159,81,28],[224,127,53,72,134,8],[224,63,53,161,134,8],[103,59,128,137,282,28],[372,193,221]])) (TN (
  TL [[44,46,65,47,58,25],[115,19,216],[228,386,233],[228,331,216],[40,63,65,161,58,8],[40,45,64,387,70,14],[3,59,128,101,70,28],[388,78,389]]) (
  TL [[56,137,663],[575,593,664],[372,282,664],[185,257,254],[103,57,233],[665,282,666],[583,184,668],[280,55,672]])))) (TN (TN (TN (
  TL [[166,48,167,50,81,28],[54,28,55,168,89,66],[166,48,49,50,114,54],[169,66,170],[42,54,171],[114,169,96],[149,1,172],[119,10,173,12,174,175]]) (
  TL [[343,19,341],[343,5,4,19,47,82],[329,34,373],[40,280,329,524,72,54],[497,159,525],[10,329,11,54,28,34],[40,51,53,159,134,148],[40,526,275,502,325,249]])) (TN (
  TL [[324,63,53,161,134,8],[103,63,128,349,350,168],[59,52,128,54,28,34],[351,52,352,72,68,34],[56,4,353,72,68,34],[56,52,128,6,76,34],[231,59,128,12,70,28],[124,59,63,354,47,54]]) (
  TL [[56,116,192,24,134,184],[6,92,99],[179,46,17,6,7,8],[644,49,80,6,76,34],[3,57,314],[101,6,7,54,148,8],[101,6,76,54,28,34],[354,24,125,54,148,8]]))) (TN (TN (
  TL [[128,225,218],[256,128,53,68,58,225],[3,63,128,72,68,34],[270,271,63,272,72,33],[255,63,128,72,68,34],[229,147,218],[128,110,273],[274,11,275,68,58,66]]) (
  TL [[137,47,58,586,55,147],[137,78,587],[574,284,72,131,46,54],[68,284,72,588,250,54],[493,494,221],[459,68,581],[228,589,395,57,58,8],[215,590,591]])) (TN (
  TL [[56,353,432,68,72,250],[56,433,353,72,68,34],[131,4,356,54,55,8],[434,331,341],[232,168,435],[40,63,128,161,242,168],[40,331,436],[437,331,240]]) (
  TL [[137,628,707,269,28,128],[40,52,53,161,134,8],[3,59,192,101,134,300],[594,329,128,161,193,450],[3,59,329,101,161,54],[594,59,128,554,193,28],[87,91,84,210,8,66],[57,220,58,210,8,66]])))))) (TN (TN (TN (TN (TN (
  TL [[63,64,65,34,8,66],[40,67,11,50,68,14],[40,45,64,69,70,14],[44,71,46,50,72,33],[44,45,63,29,47,33],[40,45,46,50,47,33],[35,4,73,6,38,34],[15,31,17,74,19,55]]) (
  TL [[232,168,462],[124,63,128,161,70,168],[434,59,128,12,70,28],[256,59,128,215,68,28],[12,55,463],[464,48,80,12,70,28],[12,55,448],[15,45,17,465,466,55]])) (TN (
  TL [[290,64,227,220,58,66],[274,220,268],[63,8,216],[228,63,65,57,58,8],[291,66,292],[293,76,294],[11,66,295],[296,64,65,220,58,66]]) (
  TL [[101,6,7,54,249,8],[103,59,63,101,57,54],[115,271,116,29,24,33],[372,45,191,50,282,14],[42,33,543],[607,271,338,608,340,33],[609,540,55,610,58,541],[611,612,613,614,399,615]]))) (TN (TN (
  TL [[87,210,211],[212,213,96],[31,23,84,33,55,147],[31,23,32,54,214,34],[3,59,46,215,47,33],[142,23,32,54,214,34],[64,66,216],[128,217,218]]) (
  TL [[101,54,254],[103,63,53,57,7,89],[3,59,63,101,57,54],[3,280,329,215,72,54],[115,45,64,137,220,102],[40,45,64,12,242,102],[409,59,128,443,68,28],[565,10,11,443,68,28]])) (TN (
  TL [[378,6,233],[351,63,65,57,58,8],[115,220,268],[115,220,379],[220,66,253],[290,380,381,220,58,66],[382,220,150],[115,193,268]]) (
  TL [[74,55,234],[124,59,5,113,19,55],[274,655,657,215,134,206],[10,249,579],[383,125,579],[497,251,525],[274,10,11,137,68,102],[383,113,658]])))) (TN (TN (TN (
  TL [[33,147,112],[44,46,17,47,19,8],[54,28,148,34,8,66],[149,81,150],[151,152,17,153,19,8],[4,154,155],[31,23,32,54,102,34],[156,23,157,54,28,34]]) (
  TL [[506,59,116,507,508,509],[128,59,510,129,511,512],[513,59,128,504,514,28],[311,59,116,312,97,33],[409,59,128,443,193,28],[418,47,104],[47,193,19,168,8,66],[100,4,5,54,55,8]])) (TN (
  TL [[344,127,53,72,134,8],[40,127,53,161,134,8],[137,345,220,269,28,128],[3,59,5,137,58,55],[56,127,192,276,134,8],[56,127,192,72,134,8],[316,137,68,59,128,28],[316,137,72,346,127,54]]) (
  TL [[461,116,53,24,134,184],[343,116,53,24,584,184],[41,175,221],[103,59,128,101,68,28],[258,29,638],[103,59,128,215,68,28],[103,63,128,161,193,168],[137,55,253]]))) (TN (TN (
  TL [[49,34,150],[265,6,93],[219,59,128,137,220,28],[219,59,53,137,58,55],[46,8,266],[103,128,53,76,7,66],[103,63,53,6,7,8],[267,128,63,68,72,250]]) (
  TL [[118,55,579],[580,469,579],[48,28,581],[582,116,53,583,584,184],[258,59,128,215,68,28],[48,79,221],[137,68,58,102,55,66],[137,72,58,54,55,8]])) (TN (
  TL [[415,156,416],[137,242,58,102,55,66],[56,61,5,47,58,147],[4,89,341],[54,102,55,169,89,66],[417,54,104],[418,19,341],[97,168,419]]) (
  TL [[56,116,697,24,469,25],[698,699,700,29,27,14],[127,8,216],[634,127,65,72,134,8],[228,127,65,57,58,8],[3,59,701,215,702,78],[137,28,264],[215,28,703]]))))) (TN (TN (TN (TN (
  TL [[3,23,75,6,76,34],[54,89,112],[113,114,19,54,55,89],[115,45,116,113,24,33],[35,4,36,6,76,34],[9,118,23,12,1,33],[119,10,120,12,114,33],[121,12,122]]) (
  TL [[103,280,329,137,57,54],[103,57,104],[219,5,4,58,57,82],[3,242,373],[483,174,484],[40,485,11,486,242,487],[3,5,488,58,489,490],[3,491,11,399,242,492]])) (TN (
  TL [[228,58,216],[44,19,216],[56,59,116,215,24,33],[215,316,68,269,28,128],[317,220,318],[319,220,320],[319,47,321],[319,220,150]]) (
  TL [[56,63,192,57,134,8],[226,10,623,137,68,28],[215,28,264],[252,34,8,68,134,225],[293,38,126],[37,34,624],[625,113,122],[626,118,275,113,19,55]]))) (TN (TN (
  TL [[219,59,128,137,68,28],[219,51,53,137,58,55],[113,54,241],[168,66,170],[3,63,128,161,242,168],[103,4,5,72,58,8],[243,128,53,244,245,246],[59,63,247,248,249,154]]) (
  TL [[224,51,53,251,134,148],[138,114,139,54,28,34],[372,59,128,159,193,28],[224,59,53,159,134,148],[40,51,329,251,161,54],[3,46,128,72,68,34],[3,59,46,137,72,54],[464,70,150]])) (TN (
  TL [[228,57,233],[228,63,395,57,58,8],[348,59,63,101,57,54],[63,8,396],[59,63,247,54,249,8],[226,173,397,174,58,110],[63,25,111],[398,173,352,174,399,110]]) (
  TL [[3,329,679,57,220,210],[3,100,329,101,57,54],[3,59,329,101,232,54],[628,681,682],[59,203,683],[44,194,218],[428,128,243,457,458,430],[3,329,128,548,514,684]])))) (TN (TN (TN (
  TL [[156,23,84,54,55,8],[56,127,53,6,7,8],[179,46,17,62,185,8],[124,4,75,6,38,34],[186,23,187,54,28,92],[31,23,32,54,28,34],[188,34,96],[31,55,189]]) (
  TL [[344,532,329,325,72,533],[103,4,5,57,58,8],[260,34,419],[531,59,128,159,68,28],[344,51,53,251,134,148],[534,280,75,524,81,102],[40,63,64,161,242,168],[23,34,535]])) (TN (
  TL [[351,127,65,72,58,8],[357,358,268],[357,64,227,358,359,66],[360,361,362],[363,364,365,174,58,110],[366,19,112],[367,19,112],[368,309,81,369,370,34]]) (
  TL [[319,49,80,6,76,34],[307,49,80,37,38,34],[648,76,150],[307,24,2],[307,6,306],[565,113,525],[319,76,150],[103,52,53,6,7,8]]))) (TN (TN (
  TL [[258,68,221],[270,128,63,68,72,250],[270,68,221],[270,59,63,137,72,54],[103,59,63,137,72,54],[103,51,53,137,58,55],[56,59,128,215,68,28],[256,51,53,137,58,55]]) (
  TL [[434,41,243,576,161,78],[231,575,46,576,47,586],[434,41,259,576,260,78],[592,550,128,576,282,593],[343,116,53,24,19,184],[324,63,247,161,134,8],[103,6,233],[434,174,484]])) (TN (
  TL [[443,54,241],[115,116,17,24,58,184],[100,4,75,54,102,34],[56,59,128,284,68,28],[56,353,444,282,185,262],[3,280,329,284,72,54],[56,329,444,72,185,184],[56,185,445]]) (
  TL [[3,329,128,161,193,450],[103,47,711],[258,137,410]])))))))
noncomputable def s25_kcAt (i : Nat) : List Nat := s25_kcT.get [] i
def s25_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | 2 => [0,2,4]
  | 3 => [0,2,3,4,2,3,2]
  | _ => []
noncomputable def s25_t : FTabs := ⟨89, s25_cutAt, [(7,128),(22,4194304),(19,524288),(25,33554432),(11,2048),(37,0x2000000000),(26,67108864),(35,0x800000000),(60,0x1000000000000000),(38,0x4000000000),(41,0x20000000000)], 712, s25_kwAt, 1019, s25_kcAt, 4, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP false s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 712 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s25_kcAt j).all (fun e => Nat.blt e 712)) 1019 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s25_st5 (_ : Nat) : List Nat := []
theorem s25_I5 : LevelNF false s25_T 5 0 s25_st5 := by intro j hj; omega
noncomputable def s25_stT6 : BTree (Nat × Nat) := TN (
  TL [(0xd3003002001063,233492),(0x4b0030d4002001,729092),(0xd60d5003002063,57),(0x390d5003002063,0),(0x4b0610d7002095,20),(0xb204b0030d8001,0),(0xa0da0120d9001,81925),(0x504b0db002095,20)]) (
  TL [(0x1404b069002095,0),(0x1400b0dd0dc001,0),(0x40df0080010de,233477),(0x50040960e0001,57),(0x4b0030e20020e1,20),(0x40120e3002001,5),(0x40e40030020de,57),(0x40e5003002001,57)])
noncomputable def s25_st6 (i : Nat) : List Nat := getW swAt (s25_stT6.get (0,0) i)
noncomputable def s25_hT6 : BTree (List Nat) := TN (
  TL [[32803],[36902],[0x2600900e00d],[0x2600e00d,4168007],[0x1007004010009008,13],[57357,4323332],[0xd00700e,5212673],[36872,0xfa4604040b180,4239746]]) (
  TL [[0x900d008004],[57353],[36872,4118794],[36872,0xfb631403e90c1,4110475],[0x1e00800d,0xfba728040b1c7],[0x7008006,0x106671805371c2,4161993],[0x3800e009,0xfae32003eb8c4],[57353,0xfae32003ed8c4,4110541]])
noncomputable def s25_h6 (i : Nat) : List Nat := s25_hT6.get [] i
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF false s25_T s25_t 5 0 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C6_0 : sp s25_chk6 12 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C6_1 : sp s25_chk6 4 12 := span_ok (by decide +kernel)
theorem s25_C6 : sp s25_chk6 16 0 := (range_split s25_C6_0 s25_C6_1)
theorem s25_I6 : LevelNF false s25_T 6 16 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
noncomputable def s25_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x4024003002001,942085),(0x4024003002001,946181),(0x4024003002001,82152),(0x4024003002001,954373),(0x4024003002001,958469),(0xeb004016002001,81925),(0x4024003002001,167941),(0x40ec003002001,167941)]) (
  TL [(0xd6004016002001,57),(0x108003012002001,233476),(0x96108003002001,233476),(0x4108003002001,57),(0x5004109002095,20),(0x500410900210a,20),(0x4b0030d4002001,81924),(0x50d60030020fc,20)])) (TN (
  TL [(0x40da016002001,233477),(0x50040030f8001,178),(0xd3003002001063,81925),(0x30020f9001063,0x3901404b),(0x69003002001063,81995),(0x4b0030bc002001,0x390b2004),(0x40030d4002001,729093),(0xad0fa003002063,20)]) (
  TL [(0xdd003038001095,81925),(0x4003012002001,233741),(0x960030fe0010de,0x39005004),(0xb043115002095,81925),(0xb04b043002095,81925),(0x40030e20020e1,81925),(0x30120d9002001,0x116005004),(0x40120d9002001,1138693)]))) (TN (TN (
  TL [(0x400302c002001,167941),(0x40ee02c002001,81925),(0x40ef02c002001,81925),(0x400302c002001,82160),(0x40f102c002001,81925),(0x40f202c002001,81925),(0xb0dd00302c001,81925),(0xdd00400302c001,81925)]) (
  TL [(0x4012083002001,233477),(0x10f003002001063,233492),(0x4110003002001,233477),(0x5111003002063,20),(0xdd0040dc003001,20),(0x10f004012002001,57),(0xd6003012002063,57),(0x4012112002001,81925)])) (TN (
  TL [(0x40610d7002095,81925),(0x50040030d8001,178),(0x5004067002095,20),(0x6700e003002001,20484),(0x4003012002001,233727),(0x4003012002001,708864),(0x500a0030d9001,82177),(0x4b061102002095,81925)]) (
  TL [(0x40030e3002001,81925),(0x1170030020010de,0x39014004),(0x1170030020010de,233476),(0xdf0030020010de,0x39005004),(0xe4096003002001,233476),(0x4096003002001,233686),(0x40e40030020de,81925),(0x4118003002001,81925)])))) (TN (TN (TN (
  TL [(0x4024003002095,81925),(0xeb004003002095,81925),(0xeb04b003002095,81925),(0x50eb003002095,20),(0x4003012002001,233707),(0x401e0030020ca,81925),(0x401602c002001,81925),(0x4e0030ed002001,81925)]) (
  TL [(0x10b0030020010fc,81925),(0x510c0030020fc,20),(0x4003012002001,487693),(0x4b003002001095,41),(0xb10e012002001,119),(0x40090e0002001,81925),(0x5004096083001,20),(0xfd003083002001,81925)])) (TN (
  TL [(0x4085003002001,233645),(0x40fb003002001,233477),(0xf700e003002001,20484),(0xfd0030020010fc,81925),(0xd60d5003002063,81925),(0x50d5003002063,20),(0xb20d6003002063,57),(0x4b0030fe001063,178)]) (
  TL [(0xda0120d9002001,0x14005004),(0x4b003102002095,0x140050d6),(0x30020fe0010e1,81995),(0xd604b003002095,82179),(0x40f6012002001,20491),(0xdd0d6003002095,81925),(0xd604b003002095,233492),(0x30020fe001095,81995)]))) (TN (TN (
  TL [(0x409600302c001,81925),(0x50dd00302c001,20),(0x401202c002001,233477),(0xf3004003030001,81925),(0x4003012002001,20724),(0x50f5061002063,20),(0x40db002001007,81925),(0xf70f6003002001,20484)]) (
  TL [(0x41130080010de,81925),(0x40960080010de,233477),(0xd6114003002063,57),(0xd60030020fe063,233492),(0xd610d003002063,233492),(0x40120e0002001,233477),(0x30d7002001095,81995),(0x40120e0002001,5)])) (
  TL [(0x10304b061002095,20),(0x10404b061002095,81925),(0xdd04b061002095,81925),(0x1404b061002095,57),(0x5004069002095,20),(0x4105003002001,233477),(0x106004012002001,57),(0x10704e012002001,57)])))
noncomputable def s25_st7 (i : Nat) : List Nat := getW swAt (s25_stT7.get (0,0) i)
noncomputable def s25_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x7005001008006],[0x7005001008006],[0x1007005001008006,4],[0x8007001009006],[0x500600d008],[0xa00800d009],[0xd005006009008],[0xd005009008]]) (
  TL [[0xa00d009,21709058],[0xe008009,0x11387343aa7105],[0x4000e030009008,0xea7641803ec803],[0x9040008,0xea7e41403ec802,4401484],[0x1002b00900d],[0x4301000900d,4589573],[0x26008009,61450634],[0xd010007009]])) (TN (
  TL [[0x1d00d00e009008,4589953],[0x1002a00800d],[0x8018009,61442516],[0xd026023004,61442575],[0x2300400900d],[0xe023009026,61450513],[0x9005022008,61450386],[0x2601000900d]]) (
  TL [[0x3400e009008,0x108c33c043c0c8,4440273],[67436553,0xfae22803ed986],[0xd009008,0xfae45c03ed90c],[0x2b00d00e009,0x10f021c043c186,4337800],[0xe00d009,0x108c220043c187],[0x1001e00800d,61540626],[0xd05800e008006],[0xe01d00600800d,0xeac441405371c2,0xfe072c04199c7,4257806]]))) (TN (TN (
  TL [[0xd005009008],[0xe009004008],[0x700600e00d009],[53257],[0xe009004008],[53257],[0xe016009008],[57353]]) (
  TL [[0x400604000e009,4372877],[0x800900e],[0x900602600e],[0x1f00900700e],[57353,61516294],[0xe008009,61518341],[0xd00e009,61522433],[0x1040035002006009,32771]])) (TN (
  TL [[0x100100401f010008,12312,61475090],[65549,0xea8a430041f805],[0x1001c00800d],[0x101f01900900d008,35],[0x400d009007008,4522192],[0x700e00600d008],[0x3503800700804f,4136968],[0xd009010008,0x102c7203aa59c3,0xfe403403e91cc]]) (
  TL [[0x1002001007008006,0xd00a009,61548817],[0x5902600e009008],[0xe038008009,0xfae31403ec803,0xfb63283ab4a08,4110542],[0x9017008,0xeab243403ed90c],[0x3800803b00e009,0xfb63143ab4902,0xfae34403eb8ca],[0x800e009,0xfae32803ed8c5,0xfae3443ab6910,4118740],[0x2600e038009,61557268],[0xb00500100e009,61567500]])))) (TN (TN (TN (
  TL [[16801800],[0xd002007008],[0x1009003007010008,13],[0xd010007008],[67145736],[139270],[0x800d009],[0xe004009008]]) (
  TL [[0x100803401600900e,12323,0x108c6100423181,4440273],[0x2602e00d007009,4196672],[0x100e008004009007,6,4110474],[0x1200d008009,22118918],[0xe007008004],[0x42002008022006],[0x4002700900e],[0x4400802600e009]])) (TN (
  TL [[0x600e03b00900d],[0x900600e00d,61446278],[0x2301f00900d008,0xfaa33003ee081],[0x302600e008009,0xfee62c03fb982],[0x102600701000900e,13,61458964],[0x2601000d00e,0xea7a83803f9949],[0x902600e00d,0xea7223014b410a,61466892],[0x2300a00800e00d,0xea8a8043aa21c1,21713410]]) (
  TL [[0x1c00d00e,0xea928280537a02],[0x800e009,0x102c8240538205],[0x102300400e00800d,30,0x14e67243ab0a06,0x102c74003ee9cd],[0x400800701000d,0x102c61c05381c0,5472393],[0x1f007004006,0x14de2240419986],[0xd00703c008009,0x102c610040b180,4239828],[0x400800900d,0x14e0228040b187],[0x900d008,0x14ee7103ab3201,0x102c73405381c9,4239824]]))) (TN (TN (
  TL [[0x800e009],[0x803e01600e009],[0x4006008009],[155670],[0x100d03b022006007,4],[0xd010007009],[0x18034023009],[0x1042009026006008,7,0x106673403ea8c3,4106387]]) (
  TL [[0x4001e00e009055,4126723],[0x4000e008009,0xfb631403ec984,0xeab234403ed8ca],[0x2600d00900e],[0x1f00900e00d,0xeabe80003eb9c0,0xfae33003eb808,4110483],[0x1f00e02600900d,0xeab622003eb887,4110474],[0x100d004006009008,7,0x11ae24c3aaea07],[0x1007041010008009,13,0xea8282003f91c1],[0x7008006009,0x103e5143aa3a04,4634634]])) (
  TL [[0x101000d007008004,9],[0x100800700d010009,3,0x102c61c3aa59c0,4100488],[0xd050007009008,0x102c608040b180,0xfac33003e9183,61499660],[0x900d008004,61507851],[0x800d004,61507852],[0x2300b00900d],[0x600d009008004,61509892],[0xe009008004]])))
noncomputable def s25_h7 (i : Nat) : List Nat := s25_hT7.get [] i
noncomputable def s25_chk7 (j : Nat) : Bool := stOKF false s25_T s25_t 6 16 s25_st6 (s25_st7 j) (s25_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_0 : sp s25_chk7 12 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_1 : sp s25_chk7 12 12 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_2 : sp s25_chk7 12 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_3 : sp s25_chk7 12 36 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_4 : sp s25_chk7 12 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_5 : sp s25_chk7 12 60 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_6 : sp s25_chk7 12 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_7 : sp s25_chk7 12 84 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_8 : sp s25_chk7 12 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C7_9 : sp s25_chk7 12 108 := span_ok (by decide +kernel)
theorem s25_C7 : sp s25_chk7 120 0 := (range_split s25_C7_0 (range_split s25_C7_1 (range_split s25_C7_2 (range_split s25_C7_3 (range_split s25_C7_4 (range_split s25_C7_5 (range_split s25_C7_6 (range_split s25_C7_7 (range_split s25_C7_8 s25_C7_9)))))))))
theorem s25_I7 : LevelNF false s25_T 7 120 s25_st7 := levelStepF s25_B s25_W s25_I6 s25_C7
noncomputable def s25_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (TN (
  TL [(0x3012002001006,0xe6005004),(0x3119002001006,0xe6005004),(0x3012002001006,0xe7005004),(0x511a003002001,283),(0x311c002001006,0xe7005004),(0x11e11d003002001,20),(0x3012002001006,0x140e8004),(0x11f003002001006,0x14005004)]) (
  TL [(0x107004157002001,81925),(0x4e003157002001,0x1400514f),(0x164004016002001,81925),(0x10704e157002001,81925),(0x40f7003002001,233477),(0x4016002001095,81925),(0x4e003002001095,0x1400500b),(0x4e003002001095,81925)])) (TN (
  TL [(0x40f6003002001,81925),(0x96003012002001,0xe9005004),(0x4096003002001,954373),(0x4003012002001,0xe9005128),(0x4003012002001,0xe900500b),(0x4146012002001,233477),(0x4b003002001063,82240),(0x41430ef002001,81925)]) (
  TL [(0x17f003002001095,0x1400500b),(0x17f003002001095,81925),(0x17f003012002001,0x1400500b),(0x4003012002001,233816),(0x13b0040ef002001,0x1400500b),(0x182003012002001,0x14005004),(0x4182003002001,81925),(0x4003012002001,0x140050fa)]))) (TN (TN (
  TL [(0x400302c002001,0x140ad005),(0x6900300d002001,0x14005004),(0x400312e002001,81925),(0x406e12e002001,81925),(0x400300d002001,0x2900500b),(0x301200d002001,487428),(0x400312f002001,81925),(0x312c002001063,0x14005004)]) (
  TL [(0xb004126002001,167941),(0xb004012002001,119),(0x416e003002001,167941),(0x96003126002001,0x29005004),(0x10e003012002001,487428),(0x4003083002001,0x14154005),(0x416f003002001,81925),(0x1700020080010bd,0x14005004)])) (TN (
  TL [(0x15700205e001063,0x14005004003),(0x4085003002001,0x140ad005),(0x3012002001063,0x390ad004),(0x5004061002095,495636),(0xb00a0ee002001,81925),(0x4096003002001,233477),(0x408a003002001,729093),(0x4003157002001,82264)]) (
  TL [(0x4043003002001,0x39005128),(0x4043012002001,0x3900500b),(0x30120020010de,0x39005004),(0xdd04b18a002001,0x1400500b),(0xb04b18a002001,81925),(0x960030020010de,0x39005004),(0xb0dd18a002001,81925),(0x960df003002001,0x39005004)])))) (TN (TN (TN (
  TL [(0x3012002001006,0x29005004),(0x3126002001006,0x29005004),(0x3083002001006,0x14005004),(0x24003002001063,0x14005004),(0x85003002001006,0x14005004),(0xeb003002001063,81925),(0xd6003002063006,81925),(0x4024003002001,0x1400500c)]) (
  TL [(0x40030bc002095,81925),(0x40030bc002001,0x140050dd),(0x4b0030bc002001,0x39014004),(0x400316a002001,81925),(0x40030d4002001,81925),(0x155003002001063,0x14154005),(0x406e16b002001,81925),(0x414a126002001,81925)])) (TN (
  TL [(0x4003052002001,0x1400500a),(0x4012052002001,81925),(0x4126002001007,167941),(0x4150003002001,81925),(0x4057003002001,0x1400500a),(0x4151003002001,81925),(0x40030fe001007,729093),(0x96057003002001,0x14005004)]) (
  TL [(0x40030d9002001,0x14101005),(0x3102002001095,0x1400500404b),(0x3102002001095,0x1400504b),(0x30020fe0010e1,0x14005004),(0x4b003002001095,0x14103004),(0x4b003002001095,82179),(0x403d003002095,81925),(0x16c003002001095,0x14005004)]))) (TN (TN (
  TL [(0x400302c002001,0x1413d005),(0x309d02c002001,0x14005004),(0x301202c002001,0x14005004),(0x401202c002001,81925),(0x400302c002001,0x39014005),(0x409600300d001,0x39014005),(0x409600300d001,0x1400500b),(0x409600300d001,233477)]) (
  TL [(0x4085003002001,0x39014005),(0x4085003002001,233477),(0x4b003002001063,82294),(0xd6003012002063,81925),(0x3012002001063,233547),(0x4003112002001,81925),(0x3002178001063,0x1400504b),(0x50d6003002063,1544212)])) (TN (
  TL [(0xb00a0ef002001,81925),(0x12d00c016002001,81925),(0x5004061002095,729108),(0x4067003002001,233477),(0x4069003002001,729093),(0x4003012002001,0x390ad00a),(0x4e003157002001,0x1400500a),(0x4003157002001,0x140050ff)]) (
  TL [(0x4096003002001,1642501),(0x4b00300200118c,81925),(0x4192003002001,81925)]))))) (TN (TN (TN (TN (
  TL [(0x4122003002001,81925),(0x4123003002001,81925),(0x4124003002001,81925),(0x4125003002001,81925),(0x302c002001006,0x14005004),(0x1e00300d002001,0x14005004),(0x3030002001006,0x14005004),(0x2400300d002001,0x14005004)]) (
  TL [(0x40db003002001,81925),(0x4003012002001,0x14005100),(0x4003012002001,0x39005100),(0x4003012002001,20736),(0x3d168003002001,0x14005004),(0x4168003002001,81925),(0x4105003002001,81925),(0x4003002001095,0x14005106)])) (TN (
  TL [(0x4003052002001,82093),(0x4064002001007,81925),(0x3614e002001007,20484),(0x4057003002001,82093),(0x4061002001007,0x140050dd),(0x61069002001007,0x14005004),(0x4069002001007,81925),(0xf5003002001063,81925)]) (
  TL [(0x4003002001095,0x1410313b),(0x4186012002001,233477),(0x4186162002001,81925),(0x4187162002001,81925),(0x12002038001095,0x14005004),(0x40df003002001,233477),(0x4043012002095,0x1400500b),(0xb004043002095,81925)]))) (TN (TN (
  TL [(0x31320a2002001,0x39014005004),(0x9d1330a2002001,81924),(0x312c0a2002001,0x14005004),(0x4134003002001,81925),(0x413500d002001,0x39014005),(0x40f100d002001,0x1400500b),(0x40f100d002001,0x14005136),(0x40f200d002001,0x1400500b)]) (
  TL [(0x4003083002001,0x39014005),(0x10f003002001063,81925),(0x4096008001063,81925),(0x12002008001063,0x39005004),(0x4173003002001,81925),(0x174003002001063,0x39005004),(0xd6009003002063,81925),(0x8a003002001063,0x14005004)])) (TN (
  TL [(0xd60040030020b1,81925),(0x30020fe0010b1,0x14005004),(0x406e016002001,81925),(0x415c003002001,81925),(0x1550030020010fc,0x140ad005),(0x400e003002001,167941),(0x400e003002001,5),(0x15d003002001063,81925)]) (
  TL [(0x188004003002001,233492),(0x3d0030020010ca,0x14005004),(0x403d0030020ca,81925),(0x3d18e003002001,0x14005004),(0x18f0030020010ca,0x14005004),(0x40430030020ca,81925),(0x4300300200118c,0x14005004),(0x404300300218c,81925)])))) (TN (TN (TN (
  TL [(0x3012002001006,0x3900404b),(0x401e003002001,0xab014005),(0x309d0020ca006,0x14005004),(0x4024003002001,0x1409e005),(0x4024003002001,0x14005128),(0x4003129002001,0x140050eb),(0x4024003002001,0x1400512a),(0x4003012002001,0x140050eb)]) (
  TL [(0x416c003002001,81925),(0x4b0030020010fc,81925),(0x4043003002001,167941),(0x96003012002001,0x29005004),(0x4096003002001,167941),(0x406e012002001,233477),(0x4b003012002001,487428),(0x155004012002001,233477)])) (TN (
  TL [(0x30020f9001063,0x1400504b),(0x30020f9001063,0x39014005004),(0x61016002001063,0x14005004),(0x67003002001063,0x14005004),(0x61003002001063,0x3901404b),(0x69003002001063,0x14005004),(0xb00a016002001,81925),(0x4069003002001,82093)]) (
  TL [(0x4b003002001095,0x14005104),(0xf6003012002001,20484),(0xd604b003002095,81925),(0x4b003002001095,0x140050dd),(0x4b003002001095,233492),(0x30020fe001095,0x14005004),(0x4162002001095,81925),(0x189003002001095,81925)]))) (TN (TN (
  TL [(0x4003141002001,81925),(0x4003142002001,81925),(0x4143012002001,954373),(0x4143144002001,81925),(0x4146145002001,81925),(0x4057003002001,81925),(0x4147003002001,81925),(0x4003012002001,0xe900500a)]) (
  TL [(0x40030e0002001,0x39014005),(0x30d7002001095,0x14005004),(0x40030e0002001,81925),(0x1700030020010bd,0x39014004),(0x1740030020010bd,0x39005004),(0x417b003002001,81925),(0x417c003002001,81925),(0x4003012002001,0x1400517d)])) (
  TL [(0x5004061002095,233492),(0x4161003002001,0x390b2005),(0xb004016002001,233477),(0xb004012002001,233645),(0xb00a162002001,81925),(0x106004003002001,233492),(0x4e003012002001,233476),(0x4096016002001,233477)]))))) (TN (TN (TN (TN (TN (
  TL [(0x4003002001120,0x140050eb),(0x411f003002001,81925),(0x5121003002001,700699),(0x401e003002001,81925),(0x4024003002001,81925),(0x4003012002001,0x1411e005121),(0x4024003002001,0x14005121),(0x40990a2002001,81925)]) (
  TL [(0x4003012002001,233563),(0x40f7003002001,1462277),(0x401600200110a,81925),(0x4e003002001095,0x14005107),(0x4003012002001,1466459),(0xd6004016002001,81925),(0x167003012002001,0x14005004),(0x40db003002001,0x140050dd)])) (TN (
  TL [(0x414c003002001,81925),(0x4b00300200114d,81925),(0x43003012002001,0xea005004),(0x4043003002001,958469),(0x4143012002001,233477),(0x4b061002063007,81925),(0x14e0020f9001007,0x14005004),(0x360020f9001007,20484)]) (
  TL [(0x4003012002001,0x390050fa),(0x4003012002001,20730),(0x4183003002001,81925),(0x4003002001095,0x14005184),(0x4003162002001,0x140050fa),(0x4185003002001,81925),(0x40120d9002001,0x1400500b),(0x4b003002001095,0x1410300b)]))) (TN (TN (
  TL [(0x40ee00d002001,0x1400500b),(0x40ef00d002001,0x1400500b),(0x400302c002001,0x140af005),(0x8a00300d002001,0x14005004),(0x400302c002001,81925),(0x4003030002001,81925),(0x51300a2002001,20),(0x41310a2002001,20)]) (
  TL [(0x85003002001063,0x1400500c),(0xc085003002001,81925),(0x30020fe001063,0x1400500c),(0xfa003002001063,81925),(0x171003002001063,81925),(0x4003083002001,0x140af005),(0x4003083002001,0x14172005),(0x4012083002001,81925)])) (TN (
  TL [(0x4067003002001,81925),(0x1590040030020b1,81925),(0x4067016002001,81925),(0x5b0040030020b1,82265),(0x500400315a0b1,20),(0x415b003002001,81925),(0x40fb003002001,81925),(0x30120020010b1,0x39005004)]) (
  TL [(0x4003012002001,233686),(0x301200200118c,0x39005004),(0xb004012002001,233477),(0x4b003012002001,233768),(0x189003012002001,0x39005128),(0xb189012002001,233477),(0x4003012002001,0x3900518d),(0x4b003012002001,233476)])))) (TN (TN (TN (
  TL [(0x4127003002001,81925),(0x4003038095006,81925),(0x3012002095006,0x14005004),(0x4b003002095006,0x14005004),(0x4b003002095006,81925),(0x4024003002001,0x1400500b),(0x24003012002001,0x39005004),(0x4024003002001,233477)]) (
  TL [(0x4085003002001,81925),(0x40dc003002001,167941),(0x1550030020010fc,0x14154005),(0x414a003002001,168111),(0x414a126002001,167941),(0x4b003002001063,82039),(0x155003002001063,0x140af005),(0x406e0ef002001,81925)])) (TN (
  TL [(0x4057003002001,0x14005128),(0x152003012002001,0x39005004),(0x4057003002001,0x1400500b),(0x4152003002001,233477),(0x4003153002001,81925),(0x40030f8002001,0x39014005),(0x40030f8002001,81925),(0x40030bc002001,0x1415400500a)]) (
  TL [(0x43003002001095,0x14005004),(0x4043003002095,81925),(0x96003002001095,0x14005004),(0x3012002001095,0x39005004),(0x4003002001095,0x14005104),(0x4003002001095,0x140050d6),(0xd6004003002095,81925),(0x4003002001095,0x140050dd)]))) (TN (TN (
  TL [(0x401200d002001,0x3900500b),(0x400313e002001,81925),(0xf300400300d001,0x1409e005),(0xaa003030002001,0x14005004),(0x409604300300d,81925),(0x4b0030ac002001,0x1400513f),(0x40610ac002001,0x14140005),(0x4b0030ac002001,0x14140004)]) (
  TL [(0xd6003002001063,233492),(0x40960080010de,81925),(0xd600317a002063,81925),(0xd6114003002063,81925),(0x140d6003002063,57),(0x30020fe001063,0x3901404b),(0x30020fe001063,81995),(0x3162002001063,0x3901404b)])) (
  TL [(0x400315f002001,0x140050ff),(0x4003012002001,0x140050ff),(0x4b061002001095,81925),(0x4061102002095,81925),(0x5004061002095,82179),(0x5004061002095,1441812),(0x504b061002095,20),(0x13a004061002095,81925)])))) (TN (TN (TN (TN (
  TL [(0x3012002001006,0xe9005004),(0x3012002001006,0xea005004),(0x4003002001007,0x140050eb),(0x57003002001006,0x14005004),(0x4016002001006,233477),(0x4124016002001,81925),(0x3012002001006,0x1400504e),(0x4024003002001,0x1400500a)]) (
  TL [(0x4003162002001,0x14005100),(0x4003169002001,0x14005100),(0x40030bc0020fc,81925),(0x4003083002001,81925),(0x1550030bc0020fc,81925),(0x1550090bc002001,81925),(0x155003083002001,81925),(0x40090bc002001,0x14154005)])) (TN (
  TL [(0xd6003002063007,81925),(0x4e003002001007,0x1400500a),(0x4003002001007,0x140050ff),(0x40da016002001,81925),(0x4e003002001007,0x1400514f),(0x4e003002001007,233492),(0x4003050002001,0x39014005),(0x4009052002001,81925)]) (
  TL [(0x4b012002001095,0x1400500b),(0x4012002001095,0x1400513b),(0xd604b003002095,0x1400500b),(0x4b003002001095,0x1400500b0dd),(0xdd003002001095,0x1400500b),(0x4003002001095,0x14005188),(0x188004003002095,81925),(0x40030d9002001,0x116014005)]))) (TN (TN (
  TL [(0x40f200d002001,0x14005137),(0x400302c002001,0x14138005),(0x13900300d002001,0x14005004),(0x4139003002001,81925),(0x400302c002001,0x1400513a),(0x401202c002001,0x1400500b),(0x400302c002001,0x1400513b),(0x312c13c002001,0x14005004)]) (
  TL [(0x40dc003002001,233477),(0x31750020010ca,0x14005004),(0x4003175002001,81925),(0x43085003002001,0x14005004),(0x4085003002001,0x14176005),(0x85003012002001,0x39005004),(0x4085003002001,0x14177005),(0x4003012002001,20849)])) (TN (
  TL [(0x415e003002001,81925),(0x415e016002001,81925),(0x400f003002001,5),(0x109016002001063,0x14005004),(0x50d6003002063,729108),(0x4b003002001063,233650),(0x40030fe001063,729093),(0x4156003002001,233492)]) (
  TL [(0xdd00418a002001,0x1400518b),(0x18b00418a002001,81925),(0x18b00417a002001,81925),(0x1130030020010de,0x14005004),(0x1170030020010de,0x14005004),(0x4190003002001,0x140050dd),(0x4043003002001,0x140050dd),(0x4043003002001,1642501)])))) (TN (TN (TN (
  TL [(0x4024003002001,0x140a0005),(0x400312b002001,81925),(0x312c002001007,0x14005004),(0x6700300d002001,0x14005004),(0x406100d002095,81925),(0xa00302c002001,81925),(0x401600d002001,0x1400500b),(0x401600d002001,0x1400512d)]) (
  TL [(0x1550030020010fc,0x140af005),(0x16d0030020010fc,81925),(0x5155003002001,41),(0x10e003002001063,82039),(0x40df003002001,167941),(0x4003012002001,487436),(0x4b06e002001095,81925),(0x4003002001095,167941)])) (TN (
  TL [(0x12d00a016002001,81925),(0x5b004016002001,20),(0x4b0030bc002001,0xb2014005004),(0x40030bc002001,0x390b2005),(0xad00c003002063,233492),(0x4003083002001,0x140ad005),(0x155003002001063,0x140ad005),(0x156003002001063,0x14005004)]) (
  TL [(0x960030020010de,0x39014005004),(0xdd00418a002001,0x1400500b),(0x4316c003002001,0x14005004),(0x430f6003002001,0x14005004),(0x4003012002001,0x390050dd),(0x18b004012002001,233477),(0x4003012002001,233787),(0x96043003002001,0x39005004)]))) (TN (TN (
  TL [(0x4b003002001063,82248),(0x41460ef002001,81925),(0x4149003002001,81925),(0x414a003002001,82248),(0x4b003002001095,81925),(0x41460ee002001,81925),(0x414b003002001,81925),(0x4146016002001,81925)]) (
  TL [(0xb04b0ee002001,81925),(0x17e0040ef002001,81925),(0x408a003002001,81925),(0xb17f0ee002001,81925),(0x1800040ee002001,81925),(0x4181003002001,233492),(0x40ee002001095,0x1400500b),(0x40ee002001095,81925)])) (
  TL [(0x12d004016002001,233477),(0x4e003012002001,57),(0x96003012002001,0x390ad004),(0x4096003002001,233645),(0x4003012002001,0x390ad128),(0x69003012002001,20484),(0x163004016002001,81925),(0x4069003002001,81925)])))))
noncomputable def s25_st8 (i : Nat) : List Nat := getW swAt (s25_stT8.get (0,0) i)
noncomputable def s25_hT8 : BTree (List Nat) := TN (TN (TN (TN (TN (TN (
  TL [[0x100a007001008006,20489,61442562],[0x100a007001008006,20489,61442562],[0x100e007001008006,20490,0x4e2c8103a9aa02],[0x100f008007005001,0x1000d006,20498508],[0x100e007001008006,20490,0x4e2c8103a9aa02],[0x1006008007005001,0x1000d012,20504651],[0x100e007001008006,83927044,0x4e2c8103a9ca02],[0x100e007001008006,83939339,20492804]]) (
  TL [[0x100e007006008004,0xf01f009],[0x103c00e041009008,0xa01702f010,0xfc434c03f10cf],[0x101d02204d01600d,0x905300e],[0x100e04101f008004,0x17026009],[0x1504000e03b008,0x4fba4443b2210a],[0x100a00e02700900d,16,0xec8281c14dfa02],[0x101800d008007004,3],[0x1010008004009007,0xa01100d03c00e,21799431]])) (TN (
  TL [[0x101f00d007006009,0x100e005026017010,270361,0xfaa51c03e9047],[0x101b00701d006009,8,0x106674c03ed9cf],[0x103002203b01b009,4160,21147910],[0x2200600d009007,4118919],[0x100d004007009006,139328],[0x602900e008004,4766017],[0x400d010007009,21176834],[0x103b00d007006009,50487325]]) (
  TL [[0x101d01800e008004,3,0xfa4368043c0d5],[0x100e03c004008010,0x18041011,21799431],[0x101602b00800400e,12304],[0x1d03b00d009,4110410],[0x101600700600d009,2,4149386],[0x100800602d00e009,40971],[0x102d00501000e009,3,0xecfc4141554085,0x555222403e9047,0x4f8873003f214c,4137295],[0x100800600300d009,67149862,4118919]]))) (TN (TN (
  TL [[0x100e004001009008,0xa017041006,0xfc804013ec10b,61561111],[0x1005001042009008,0x700e02601f],[0x100700e009006008,0x27043024],[0x102b00700600800e,53284,0x4fbe34803e914e],[0x500d009008,61573391],[0x100e007006008009,15,20906190],[0x1001007006008009,0x2500a003010],[0x100100e00800900d,50589740,61579779]]) (
  TL [[0x2200900800d,0xecc644003f8946],[0x100700800400e006,21,0xecbe21c1519186,62064845],[0x102b00500d019009,73738,0x53104443b2b105],[0x101d02300801b009,13,4164051],[0x100900800400700e,10,0xecc2840151aa0f],[0x1004006043044009,0x100a00f00e040010,7],[0x100e01d007006009,0x100301a022],[0x102100600e003008,9]])) (TN (
  TL [[67133449,0x10548080415201],[0x100d00600100e009,0x402701003b008,0xeba2868047f08b],[0x100400800600900d,57408,0xeba28083ae39c1],[0x101001a00100900d,32775],[0x3e00e016008,21561616],[0x1503b00900e008],[0x104003b01b00e008,5,61765894],[0xd02601e007009]]) (
  TL [[0x3900700d009,22438148],[0x3900800600d009,0x14f261c3b75106,0xedc2454053788a],[0x100600400800d009,59],[0x4400800e009],[0x103701600e008009,71],[0x104000e03b008009,13,0xfb631803ec805,0xfb633003ec98b,0xed723443b4a90d,0xedfa3603b7c917],[0xe016009008,0xedf42083b81181,0xed7e320043c043,0x559c33c3b4e109,22444304],[0x101b00900e03b008,127040,0xedfa20c03ed882,0xed4641c03ed886,22407447]])))) (TN (TN (TN (
  TL [[0x100a00d005009008,6,61491714],[0xa00d005009008,61499906],[0x1009007025001006,0x100b00802300500e,13,0x10f071804231c5,20720135],[0x100900d00100e006,0x3010007008031,0xea9880813bf201,4155843],[0x100703100100e006,0x800501000900d],[0x100d00e010009007,0x12008011,20726274],[0x100d01000e007009,69656],[0x100b006001009007,12296]]) (
  TL [[0x1007024006009008,0x26005027043025],[0x100e02b016008009,61446,0x51dc43c14fb904],[0x2300e026008009,0xfba3443ae298b,62015761],[0x100102600500700e,122884],[0x1042022026009008,50335787,0x100e51814fe204,0xeb9262803ee948,0xec9224803ee94c],[0x1007008044034009,0x102200f016005003,0xd04300e],[0x100700d00600e009,0x3900200400801a],[0x100d003016008009,118794]])) (TN (
  TL [[0x1008003006009007,0x100d00e005012044,38,4141269],[0x303b026035009,0xfcc5201463a07],[0xa00d009],[0x102b01e02201601d,0x4600900103503e,4126722],[0x100500600900d007,0x300801203900e],[0x100101e01f008004,0x100e04600302b03e,11],[32781,0xeb6a804146c1c1],[0x101c00800600e009,0x101700701d01b01e,13,4299215]]) (
  TL [[0x1006044004005008,0x100a01702301f04f,0x2600702b035,0xfc803c3b04a09,4136976],[0x105900302500e009,1,0xed9681803fba04,4176395],[0x100d003009008010,14,0xed9e8143b699c4,0xedaa7283b06a09,0xfe4240040b1cf,0xfe405003e91d3],[0x100402300100500d,0x101e00800e04c010,3,0xedb24643b62a07],[0x101000100d02e007,0x2300805900a,62282177],[0x1008004009010007,13,0x545c8083b679c1,0xec2281c15611c3,0x102c5303b6e9c8,62316685],[0x1010007006008004,0x1f027001],[0x100901000701a006,0x100405900802700d,4098,4176321]]))) (TN (TN (
  TL [[0x102b00600e004008,0xa01702a,0x502c43c03f200f,0x10ae3543ac0914,61618455],[0x100f006002009008,28682],[0x100800600200e009,0x700a00b00d,0xeb228203ac7a02,0x4fb483403f218d],[0x2b00d00e009,0x10ae5343acba02,61655444],[0x100b00600400d008,10,0x502e44403f2091,0x50304543acc914,0x4f644603acd916],[0x4800b00f00e009,61632780],[0x104900600f00e009,8,61638922],[0x3b00e015008009,0xeb2c4283ac50ca]]) (
  TL [[0x100600400e00900d,40968],[0x100603900e00d009,0x1001f03b,0xecee2183ae8984,0xed0e448040600a],[0xd00a00e009,0x54e48201538a02],[57353,0x54e48343b42201,62147092],[0xa00d00e009,0xed128243b43a02],[0x1025007009006008,0x2a01f035,62154961],[0x101000300700900e,0xd026008054,62159361],[0x102600e010007009,13]])) (TN (
  TL [[0x900f01600700d,0x52e844014b9908],[0xf00d009],[0x1001c00800d,61851918],[0x1900d008,0x136213c3afe10a,0x53104443afe891,61872274],[0x1900d008,0x531044414c490e,61880466],[0xe00900700d008,0xec0a4683b00919],[0x100e02e007009008,0xa01702f010],[0x102f02e004007008,0xa00f012009006]]) (
  TL [[0x800c00a00900e,22532358],[0xd00e003007009,0x560a8201451a03],[0x101d00d007006009,0xe005017010,0xfc851c03e9047]]))))) (TN (TN (TN (TN (
  TL [[0x1007001006008004,0xf00b00e005009],[0x100d00700e006009,65551],[0x101000f00d009008,40],[0x100500100d008004,0x2900200e],[0x100100700d008006,0xb005025024],[0x100c00f007009008,0x100502602b00100e,73744],[0x1009001007008006,0xd02c005010024],[0x100b00d00800e009,0xf007005006001]]) (
  TL [[0x1023016018009008,0xa03400103e,0xfb20083ad4881,0xec7c8303af4109,4442449],[0x100900300e00800d,0xa002006],[0x900400d008],[0x100602900e00d008,59,0xec0a6140505141,0xec5883c3ae1887],[0x1007009006004008,0x3e01201000f],[0x102b016012008007,41022,4442449],[0x102601d00f00e00d,82,61942164],[0x100800d007006004,16785424]])) (TN (
  TL [[0x1026007006008009,10,21258631],[0x1034004008009010,176150,21262477],[0x1008004003006009,66],[0x101700d007006009,4153,61681925],[0x1018034023001009,0xd00f003010016,61688083],[0x100200100800d004,36930],[0x4200400800900d],[0x1100d010007009,61680135]]) (
  TL [[0x1001008007006004,0x1000200d],[0x100600d009008004,98345],[0x100a00100d008004,167938],[0x100d01b029008004,20511],[0x100900e00300800d,6,0x557480c043c1c3,0xed66824043c1c9,0x106674804111ce,5331161],[0x5601f008,0x557821403eb802,0xed6e248155e890],[0x100600e01e00900d,0x1a027008,0x10f02280419987,4137424],[0x100700e02b00600d,26,0xed662203b5e046,0xed7a22c03f2149,62261456]]))) (TN (TN (
  TL [[0x103d00e00d008009,55],[0x26016020009],[0x100d02c00800e009,0x702403b006,4110738],[0x100401100200900e,57],[0xe00700d009,0xeafc444140410e],[0xe009008,0x50164403ac090f],[0xe009008,0x50164403ac090f],[0xf00e00d009,61614351]]) (
  TL [[0x104400d00400e009,0x1040006026008043,0xa00b023,0x1494640052498f,0xfaa3440409891,0x107e644152f911,0xece64583b38914],[0x4400e009,0x53ce80c1532202,62106068],[0x4002a02700900e,62081537],[0x100400d00800e009,262150,0xecee80c3b38a01],[0x100e00a01601d009,12322,62120396],[0x100802600600400e,36875,62114307],[0x700900e,0xecfa43c15338cf],[0x100900100300400e,0x2900800d]])) (TN (
  TL [[0x100d01101000700e,73774],[0x100400e02300100d,0x3016005010,0x528281c14a0201],[0x100a00e00d009008,0x100401202202b001,2],[0x101d01c00e00d008,0x1000a009,0x4e782180400142,0x4e78348139e0cb],[0x2300800d009007,0x522445c04151c1],[0x101f01900d009008,59,0xfaa51c14a6085,21653650],[0x2301f009008,0x529810814a7081,0x529e7283aec946,21659790],[0x900e02601000d,21674126]]) (
  TL [[0xa00600d008004,0x521c44c156d105],[0x101600e010007006,0x1001003022026004,10],[0x101e00701001d006,0x22016026,0x150c01c04d1140],[0x100e009010007004,0x101600802d006026,118814,5517321],[0x100400e001007006,0xa00302202d010,5050817],[0x101900700d00600e,0x2b01e00b],[0x101a00e007009006,13],[0x100700d00600900e,11,22438292]])))) (TN (TN (TN (
  TL [[0xd009008,0xeac28103ab1a02],[0x100300800f006007,0x400900e00a00b,0xfa42543ab2906],[0x103600300e001006,0xd007022,61549058],[0x2007009008006],[0x100d00900b00e007,0x3017008006],[0x100d00c008007009,0x3700f02a,0xea6e8403a9920e,0x4f4084c03ec9d3,4162011],[0x1038008006023007,0xd00b009003,0xfa424813d0904,0xff675013d1112],[0x100a00d007008009,0xb00400e006003,0xfb273c13d1a0e,0x4f4a84013d220f,0xeac286c3ab2212]]) (
  TL [[0x101a00d007006009,0x100e00502701001d,38,0xfee51c03e9047],[0xd010003007009,0xec9a8201450a03],[0x102b00500d019009,18,0x53104443b27105],[0x1b00800e009],[0x100d01b00e009008,0x1202203b,22049030],[0x100600d009008004,14],[0x100e004008007009,10,22059535],[0xe00800900d]])) (TN (
  TL [[0x1008007003018009,0xd00e020,0xeb7283c03eb18f,61729243],[0x102200802300d004,0x18010006,0xfaa80803eaa01,61729054],[0x100101600800d009,57347,0x106e2381478a02],[0x100901900100800d,0x100e00301c016010,163875,21467649],[0x102302600400900d,14,0xeb824603ade88e],[0x100e00100400900d,0x1f003023019008,0xeb8246403ea9c1],[0x100f00e01600800d,9,0x51ee440147b108],[0x100800d004,0x51f2448147c092]]) (
  TL [[0x103c00d007010009,12296,0x55848143b699c1,0x102c6383b0aa08,4100495],[0x1f007006009,0xfa41201562986,0x558c73c03ea948,62327248],[0x803c010009,0xedba6103b6a940,0xff61283b72987,62343636],[0x101003c007008009,53332,0x102c00c040b181,0xfa46101563a03,0xec32820040b185,0xfb20283b72a09,4239835],[0x1400400800900d,0xec3a81c3b711c3,0x102c5303b749c8,62351502],[0x100900500100d008,3,0xedda4643b79201],[0x800400900d,0x532881c1564202],[0x100a01100400800d,3,21799431]]))) (TN (TN (
  TL [[0x101000500d00700e,0x1e004002],[0x100503b00e00d008,42,0x508882803eb941],[0x103b00d007006009,184349],[0x103b00d007006009,50487325],[0x101d02802b00800e,4],[0x100e00d007006009,0x100301701d],[0x1001005010008004,0x2600b00e023,61675666],[0x100600d022009007,32827,61671706]]) (
  TL [[0x100e006042004008,0x702200a00b00d,0x10e42583b52914,4634776],[0x1041001009010008,0x3018002023,0xebe282403f91c1,62212377],[0x1026007006009008,0x4200300e001022,0x103e5183afba04,0x11ae0303b32987,62220561],[0x101d02900800e004,6],[0x100f00b00800e004,24617],[0x100d00700e006009,65541,0xfa411c1542105],[0x1026001012008004,0xb00e003],[0x100600a00300e009,0xb00404e034,0x551c83c03ec9cf]])) (
  TL [[0x100800d004,0xec3a43c3b1090e,21799185],[0x102300e00900800d,331805,61942036],[0x900d008,21805330],[0x100600d009008004,21,0xec524483b0f105],[0xf00300d008,0x533244014cc108],[0xa00600800d004,0xec524343b11105],[0x100a00d00800e009,4],[0x103b01b00e008009,0x1d03001500d,21813520]]))))) (TN (TN (TN (TN (TN (
  TL [[0x500100d008007,0xea6e8143a99203,61463046],[0x100700d00600800e,67145729],[0x1000d001007],[0x1007001008006004,0xf00b00e005009],[0x100b007009006008,0xe00d00f],[0x101e00e009007008,94211],[0x100b001008006007,0x101100d00e005022,0x9003012,4100242],[0x100f007006008009,16398]]) (
  TL [[0x3b00d008009],[0x1505100e008,0xec904280438002,0x52be24414af890,20900113],[0x100f00e02700900d,65546,0xec8a81c14aea02],[0x101d018008007004,155651,4124885],[0xe03b00d009,0xec6083c03f300a],[0xa02200d00e009,0xec6285014b3902],[0x103100700300900e,0x100d01600200802b,4,0xec7084c044f9d0,5263771],[0x103400c016008009,0x3e01801d02300e,0xebc842c03ec804,61985294]])) (TN (
  TL [[0x100e00d007006009,0x100301701d],[0x1000d00300700e,0x50ce8201433203],[0x101000600d00800e,0x1701d00a],[0x101001902b00e00d,84111366,0x50d84441435905],[0x6009008004],[0xd010003007009,61680131],[0x10003009008],[0xf009003008006]]) (
  TL [[0x800400d009,0xfae23003ed987],[0x2900d009,4110409],[0xa02300e012009,4118865],[0x100200100e008004,0x26052023010,4440277],[0x800400d009,4118919],[0x101d02902600900d,0x2a00e005,0xfb651c03e9047],[0x102b00e00800d009,0x22002006],[0x2e00d008007004]]))) (TN (TN (
  TL [[0x4400e009008,61581583],[0x101600600e00d009,15,61589775],[0x100600500400e008,278550,0xeaea45003f2010,61593879],[0x100500104500e008,59],[0x100e007009006008,0x1602400d],[0x1001007006008009,0x2500a003010],[0x2602002500e009,20955470],[0x2602002500e009,20955469]]) (
  TL [[0x100700100e009006,50384945],[0x703100e006009],[0x102300101000900d,311299,62077441],[0x2901000900d,61762057],[0x1100d00900e007,0x54a4808150b9c2],[0x100400600500900e,65604,4108686],[0x100600801000e009,0x101f023040004044,40983,0x10ae35403eb00e,0x107e76c05249da],[0x2700900e,0xecde62c3b34a07,0x10ae53414aea0b,62097812]])) (TN (
  TL [[0x101602800f00d008,45],[0x100e02e00d007012,43,0xfba04c03ee84a],[0x101001602d00f00d,102414,0xfd603c03f3848],[0x100e02e00d007012,43,0xfba05003ee84a],[0x100600701600e001,135181],[0x1007001008006004,0x1200b00e005010],[0x101600d00700600e,0x4009005010031,0xeb76218149e105,0x12a612403f6807,0xebaa6500419010],[0x100400e00800900d,241670,0xebaa80804191c2,61733006]]) (
  TL [[0xa00d00e009,0xed843143b44903,0xfae1283b82986,62236884],[0x100800400e00d009,24633,22438408],[0x600d009008004],[0xd00e009],[0x800400e00900d],[0xd008004],[0x2900400900d008,22452492],[0x100400d00e008009,10]])))) (TN (TN (TN (
  TL [[0x100c00e009008007,15],[0xd007008006],[0x1032001002008006,7,61508098],[0x100d001003008007,51,61516291],[0x101000d003007008,9,0xeaba80c3aac9c3],[0x100200d007008006,11,0xeaae4283aa8904,0x4e7844c03e9093],[0xe00600d009008,61526278],[0x600900d008,0xfa413c3aaf105,61544594]]) (
  TL [[0x100d00700600e009,0x39004001],[0x102301b01d008009,0xd039030],[0x1003007008034009,0x104302200f016005,13,0x102e6140423184],[0x1014030012005008,57353],[0x103001d023008009,40973],[0x100400d00900e007,65546,0x540a8201502202],[0x100500700800900e,0x44034003016],[0x101a00d007006009,0x101d02202700800e,0x2004012026010]])) (TN (
  TL [[0x100600300d009007,14,4137098],[0x400900d00e008,0x1062218048c981],[0x100200d007009006,0x300e008004,4149386],[0x3900e008,4118850],[0x101e00d025008007,0x1003e004009,4102157],[0x100b04500400d008,10],[0x100503e02a00d008,0x1002304500e,0x512260803eb941,0xeb6a828146b98a,0x108004803eb84c,21428370],[0x5007008009,0xfaa4440415104]]) (
  TL [[0x100e01a007009006,32781],[0x101a00d007006009,0x100800b00e010027,16932907,0xfa411c03fb940],[0x101c00e059008009,0x101b00b00f027001,0xd002004003018],[0x6009008004],[0x100800d01002e007,0x1003009059,4176321],[0x100e01000d009007,0x100300802b011],[0x100e00d010009007,0x100801102601802e,245762,0x10b212003fb940],[0x103400e059008009,0x102302b01d02f001,0x2603c010027041,27098]]))) (TN (TN (
  TL [[0xd006009008,0xeb384443acc90f],[0x100d007009006008,0x3f025024],[0x100602600e00d016,303119,61663499],[0x100d00600e009003,0x101602500a00b008,38,0xfae0383acea09],[57353],[0x101600100300d009,0x802a025],[0x100d009007001008,15],[0x101600100700d009,0x800a01701f]]) (
  TL [[0xe02600900d],[0x102a01e00f00e009,64,0xfb251003ef943,0xed2a6503b488cf],[0x100e01802603c009,131088,62167176],[0x4b01001800900e,0xed328501502a10],[0x1402600e00d,0xebd261c3b4b846,0xed122283b4e848,0xed421343b4c88c],[0x100400900800e00d,31,0xed4e80403ed9c1,0x107e2603b4ea0a],[0x4c00802300d00e,0xed5e8043b561c1,0xfe45183b30203,61827601],[0xe02600400d009,4323473]])) (
  TL [[0x102e009012007008,0x3700f00d016,0x13d435403ff0d1,0x114076c03f1016],[0x102e012007009008,0x103b00302b00d02f,0xa00b00200e035,0x104863c03ff0cf,0x532683c03ee9cf,0x13d434c3b02212,0xec0286c049c09a],[0x1010003008009007,16397],[0x100700d024001008,0x1003a00401f025,0xfe40343b059c5,0xec1a34803ef80e],[0x101802e008001004,65549,0x53284403b0890f],[0x100801a01000100d,7,61888960],[0x4010003009008,0xec2a5083b06940,0xec325183b08983,0xec3a7383af8087],[0x100401000900d008,0x1800101f]])))) (TN (TN (TN (TN (
  TL [[0x100100a007009006,32802,61467138],[0x100a02800e00d008,20486,61475330],[0x100900800d001007,0x301002e00e,0xfb27103a9f203,61479429],[0x100702d001009006,0xe00500d],[0xa00900d008,20672962],[0x102201000f00900d,14,0x4edc65003f580f],[0xa00e009007008,61487618],[0x100b00500e008007,0x100301200f00d006,9,61485337]]) (
  TL [[0x2900900400d008],[0x102901d00e00800d,9],[0x1043007025006009,0x27026008005023,0x108c5240423144],[0x102500700e006009,0x44023043],[0x1023043025007009,0x27026008005,0x108c5240423144],[0x1008025009005007,86031],[0x1043023025007009,0x27026008,0xfac53403eb149],[0x1004006009005008,0x700f03b015]])) (TN (
  TL [[0xe00d010007009],[0x100800e00d009007,50397230],[0x100102e00d008007,0x901603b,4133078],[0x101e02201601d00e,0x900d046035,0xfe21083ad8181,0xeb626500411142],[0x101200900700e008,0x102604101002b01d,13,0xeb5c80c03f1003,0xfc402803f1004,0x102c76c03f1013],[0xe00400900800d,0x102c5303ad99c3],[0x100b00700400d008,0x3c04600a,0x516a44403ef891],[0x103b007006008009,0x1f042035,21258628]]) (
  TL [[0x105300e00800d009,28675,0xed828203b5b202,0x145623c043c18e],[0x100800400300d009,0x2b01d006053,22409738],[0x100700e00d018009,0x1000300802e,0x108c2280536188,4184282],[0x300700e009008,0x14d882803f1203,0x108c4780423112],[0x100905701600e008,52,0x101a30c043c181,0xed6243c043c0c9,0x10f03483b50110,0x10f0058043c0d5,22411542],[0x100d008007006004,33619977],[0x700d006008004,22409422],[0x104d00900800500d,0x1d037006,0x103e0403b63106,0xed92250040f811,62286100]]))) (TN (TN (
  TL [[0xf00e00d009,61614351],[0x900400e008,0xeb0e45c3ac0914,61602075],[0x100500100e009008,44,20955405],[0x100200900800e004,20481],[0x100600a00800e009,28683,4137359],[0x100600200e00900d,32772,61626882],[0x102a002006009008,28685],[0x101600e00d008009,0x1e02c03e,0xfae04813eba01,0xfc834c140aa12]]) (
  TL [[36872],[0x103500100700e006,0xa01d003],[0x101e00702200600e,0x4009026025,4257805],[0x101a00d00600e009,11],[0x100800600400e009,0x3900d00700a],[0x100600400d00e009,8],[0x100800400600900e,65546],[0xa00e007009,0xed1083c3b41a01]])) (TN (
  TL [[0x101002700e00d009,0x1d001002,0x100c01c1478981,0x52b465014ac9cb],[0x102701000e00d009,118818,0x100c01c1478981,21688724],[0x2301f009008,0x52be5183aef042,0x52c272814b0188,21696654],[0xe01600d009,0x106e2381478a02],[0x2600901000d00e,0xebc224414b390e,0xebd28483af2911],[0x100900a00800e00d,18,0xebd282014b4a02,0x52d64403af690e],[0x2300801000d,0xebea8043afa1c1,0xebda44814b6202],[0x100e006026008004,48,0x52e441403fb803]]) (
  TL [[0x1600800c00e009],[0x100f00c00e008009,71],[0x100e047018007009,42],[0x100702800100900e,0x105503d012018016,0x4000d01000600b,0xfbe61003ec983,62163213],[0x100803000100e009,0xd00700b01d038,0xfb261403ec983,0xedea76c3b84a09,62376475],[0x100802b00e016009,61492,0xee048383b85104],[0x100b00800600e009,13,0xee1a44c3b8320e],[0xd00e009,0x51e8444157c905]])))) (TN (TN (TN (
  TL [[0x1012006003008007,11,4100116],[0x100d00700e006008,0x2b016024],[0x102c00800100d009,14],[0x100f02600d008016,0x700e005001009,0x104403c13e2900,4106256],[0x1007024009001008,0x102600401f02500d,58],[0x100d00e016008007,0x9040025,20871442],[0x800f00e00d009,61557007],[0xf00e00d009,61569295]]) (
  TL [[0x100700803400e009,0x1003023022016005,53286,0x108c0100423181,0xfee61403f8005,0x108c35c043c0d5,62032151],[0x5400d003007009,0x522460c0400941,0x544461014dba03,62040584],[0xd008005009,0x544a23015120cb],[0x100401000a00700e,32781,0x540a8201502202],[0x103b02301b01f008,0x2200900d037,0xeca421403eb802,62052498],[0xe008009006007,0xecb235003eb84a],[0x1010003008009007,0x4100e00403c00d,22114820],[0x1203b00900d008,0xecba4481517a07]])) (TN (
  TL [[0x900f01600d,0x5204440147b108],[0xe00d009,0x52086381481189],[0x102201d02600900e,176150,0x106a050047e907,61745697],[0x100d00e005022008,21,0xeb924440403811,61745302],[0x101402601000900d,1,61761809],[0x100e027044001009,0x1023040004006008,0x2600a017,21530891],[0x2300800d009007,0x522445c04151c1],[0x103b00e001004006,0x101004002e007030,0x900d00301f,4176347]]) (
  TL [[0xf05900d00800b,0xedea46c03f8914,4163869],[0x104403400800900e,0x1e05902b016,62369923],[0x102600d00601a009,0x101d00b00e058043,7,4100233],[0x1017019006007009,0x1f00d05800e042,4100233],[0x403b009008],[0x6008009004],[0x6008009004],[0xd00e008009,0xedcc41805378c6,0x14f273c03eb8cc,0x558a45403ea8d5,4110552]]))) (TN (TN (
  TL [[0xa00401000e,0x50988201425a02],[0x100701d01a006016,0x103500502b022009,53250],[0x102200700601d01a,0xe03502b,4102471],[0x102202a023005004,14],[0x100d008003009007,16400],[0x101e01000800e004,8245],[0x101e00100800e004,0xb002035],[0x100d01c01600800e,0x102b04600a01d01e,36898]]) (
  TL [[0x8009004],[0x104300700600d009,33890338],[0x102900100800e004,33574939],[0x101004400800e004,82],[0x101002300800e004,82],[0x1009014012008004,0xe006026,0x5218444147a905],[0x103700f00e008004,155678],[0x100e008004009010,122895,0x532881c13f2202]])) (
  TL [[0x2a00801500900d,0x532e4483b17910],[0x400a00e008009,0x53382183b19985,61958604],[0x100e00d039009008,11,0x113873c3b0d106,0xec6a45c03e9817],[0xe030040009008,0xebd641803ec802,0xec7a4403b1c890,61970706],[0x100800e00700d009,11,4514183],[0x6008009004],[0x101602200e00800d,0xa009053],[0x100500100800d004,0x2900200e]])))))
noncomputable def s25_h8 (i : Nat) : List Nat := s25_hT8.get [] i
noncomputable def s25_chk8 (j : Nat) : Bool := stOKF false s25_T s25_t 7 120 s25_st7 (s25_st8 j) (s25_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_0 : sp s25_chk8 12 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_1 : sp s25_chk8 12 12 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_2 : sp s25_chk8 12 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_3 : sp s25_chk8 12 36 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_4 : sp s25_chk8 12 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_5 : sp s25_chk8 12 60 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_6 : sp s25_chk8 12 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_7 : sp s25_chk8 12 84 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_8 : sp s25_chk8 12 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_9 : sp s25_chk8 12 108 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_10 : sp s25_chk8 12 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_11 : sp s25_chk8 12 132 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_12 : sp s25_chk8 12 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_13 : sp s25_chk8 12 156 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_14 : sp s25_chk8 12 168 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_15 : sp s25_chk8 12 180 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_16 : sp s25_chk8 12 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_17 : sp s25_chk8 12 204 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_18 : sp s25_chk8 12 216 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_19 : sp s25_chk8 12 228 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_20 : sp s25_chk8 12 240 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_21 : sp s25_chk8 12 252 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_22 : sp s25_chk8 12 264 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_23 : sp s25_chk8 12 276 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_24 : sp s25_chk8 12 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_25 : sp s25_chk8 12 300 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_26 : sp s25_chk8 12 312 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_27 : sp s25_chk8 12 324 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_28 : sp s25_chk8 12 336 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_29 : sp s25_chk8 12 348 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_30 : sp s25_chk8 12 360 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_31 : sp s25_chk8 12 372 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_32 : sp s25_chk8 12 384 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_33 : sp s25_chk8 12 396 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_34 : sp s25_chk8 12 408 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_35 : sp s25_chk8 12 420 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_36 : sp s25_chk8 12 432 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_37 : sp s25_chk8 12 444 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_38 : sp s25_chk8 12 456 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_39 : sp s25_chk8 12 468 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C8_40 : sp s25_chk8 3 480 := span_ok (by decide +kernel)
theorem s25_C8 : sp s25_chk8 483 0 := (range_split s25_C8_0 (range_split s25_C8_1 (range_split s25_C8_2 (range_split s25_C8_3 (range_split s25_C8_4 (range_split s25_C8_5 (range_split s25_C8_6 (range_split s25_C8_7 (range_split s25_C8_8 (range_split s25_C8_9 (range_split s25_C8_10 (range_split s25_C8_11 (range_split s25_C8_12 (range_split s25_C8_13 (range_split s25_C8_14 (range_split s25_C8_15 (range_split s25_C8_16 (range_split s25_C8_17 (range_split s25_C8_18 (range_split s25_C8_19 (range_split s25_C8_20 (range_split s25_C8_21 (range_split s25_C8_22 (range_split s25_C8_23 (range_split s25_C8_24 (range_split s25_C8_25 (range_split s25_C8_26 (range_split s25_C8_27 (range_split s25_C8_28 (range_split s25_C8_29 (range_split s25_C8_30 (range_split s25_C8_31 (range_split s25_C8_32 (range_split s25_C8_33 (range_split s25_C8_34 (range_split s25_C8_35 (range_split s25_C8_36 (range_split s25_C8_37 (range_split s25_C8_38 (range_split s25_C8_39 s25_C8_40))))))))))))))))))))))))))))))))))))))))
theorem s25_I8 : LevelNF false s25_T 8 483 s25_st8 := levelStepF s25_B s25_W s25_I7 s25_C8
noncomputable def s25_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (TN (TN (
  TL [(0x193003002001006,0x14005004),(0x4003002001006,942085),(0x194003002001006,0x14005004),(0x4003002001006,946181),(0x4003002001006,1658885),(0x4099002001120,81925),(0x3002001006120,0x1400500404b),(0x5004003002001,230)]) (
  TL [(0x4003002001095,0x14103005),(0x4003002001095,0x160014005),(0x309d002001095,0x14005004),(0x3012002001095,0x14005004),(0x4b003002001095,0x14005004),(0x4b003002001095,81925),(0xaa003002001095,0x14005004),(0x4003002001095,0x39014005)])) (
  TL [(0x403d003002001,81925),(0x4003016002001,0x1400500a),(0xa004016002001,81925),(0x40030bc002001,0xb2014005),(0x4061003002001,82039),(0x500c003002063,82093),(0x3002008001063,0x140ad005004),(0x9003002001063,0x140ad005004)])) (TN (
  TL [(0x400302c002001,81925),(0x309d00d002001,0x1400500b004),(0x301200d002001,0x1400500b004),(0x301200d002001,0x39005004),(0x316200d002001,0x39014005004),(0x400300d002001,0x1419b005),(0x400300d002001,0x3901400500b),(0x40aa00300d001,0x140050f3)]) (
  TL [(0x4003012002001,167941),(0x4003012002001,487429),(0x406e003002001,0x39014005),(0x4009003002001,82039),(0x1550030020010fc,81925),(0x4003002001063,82039),(0x4009003002001,167941),(0x406e002001095,81925)]))) (TN (TN (TN (
  TL [(0xc6003002001006,0x14005004),(0x309d002001006,0xab014005004),(0x400300200119c,81925),(0x40030020ca006,0xab014005),(0x40030020ca006,81925),(0x3012002001006,0x1409e005004),(0x24003002001006,0x14005004),(0x24003012002001,0x14005004)]) (
  TL [(0x4b00318a002001,0x14005004),(0x4b00317a002001,0x14005004),(0x43003012002001,0x140a0005004),(0x960030020010de,0x14005004),(0x40030020010de,81925),(0x400318a002001,0x140050dd),(0x400317a002001,0x140050d6),(0x4003012002001,0x140050d6)])) (
  TL [(0x50040030021b6,20),(0x50041b7002001,20),(0x50041b8002001,20),(0x4061003002001,0x1b9014005),(0x4e003157002001,0x14005004),(0x4e003157002001,81925),(0x41ba003002001,81925),(0x40030020011bb,81925)])) (TN (
  TL [(0x5004003002001,427),(0x5004003002001,428),(0x30020f9001007,0x14005004),(0x4061002063007,81925),(0x610020f9001007,0x14005004),(0x3002055001007,0x1400500a),(0x6100205f001007,0x14005004),(0x4061002001007,0x140af005)]) (
  TL [(0x30020fe001063,0x14005004),(0x3162002001063,0x39014005004),(0x3162002001063,0x14005004),(0x1700030020010bd,0x14005004),(0x1740030020010bd,0x14005004),(0x90030020010bd,0x39014005004),(0x309d0020010bd,0x14005004),(0x30120020010bd,0x14005004)])))) (TN (TN (TN (TN (
  TL [(0x1200d002001006,0x14005004003),(0x146003002001006,0x14005004),(0x143003002001006,0x14005004),(0x3002001007006,0x1400500404b),(0x4003002001006,0x390b2005),(0x3198002001006,0x14005004),(0x3157002001006,0x14005004),(0x3016002001006,0x14005004)]) (
  TL [(0x40030020011d4,81925),(0x97004003002001,81925),(0xc603d003002001,0x14005004),(0xaa0030020011d5,0x14005004),(0x40030020011d5,0x140050f3),(0x40030020011d5,81925),(0x403d003002001,0x1409e005),(0x403d003002001,0xab014005)])) (
  TL [(0x406e003002001,0xb2014005),(0x4061003002001,167941),(0xc003002001063,0xb2014005),(0x3016002001063,0x14005004),(0x4016002001063,81925),(0x4b003002001063,0xb2014005),(0x4003002001063,0x390b2005),(0x4009003002001,0x390140ad)])) (TN (
  TL [(0x40030ac002001,0xab014005),(0x40030ac002001,0x39014005),(0x40031a4002001,81925),(0x4143003002001,0xe9014005),(0x4b003002001007,0x1400513f),(0x4003002001007,0x140051a5),(0x40030020011a6,81925),(0x4061003002001,0x14148005)]) (
  TL [(0x300205f0010bd,0x14005004),(0x30ef002001063,0x14005004),(0x4b003002001063,0x79014005),(0x3083002001063,0x14005004),(0x4003083002001,81925),(0x12002008001063,0x14005004),(0x3002008001063,0x39014005004),(0x40030020630bd,81925)]))) (TN (TN (
  TL [(0x319e002001063,0x14005004),(0x300d002001063,0x1400504b),(0x300d002001063,0x39014005004),(0x40090a2002001,81925),(0x40030ac002001,81925),(0x30ee00d002001,0x14005004),(0x30ef00d002001,0x14005004),(0x900300d002001,0x39014005004)]) (
  TL [(0x4003002001095,0x140ad005),(0x4003002001095,0xb2014005),(0x61069003002001,0x14005004),(0x4069003002001,0x39014005),(0x4069003002001,81925),(0x4003162002001,0x3901400500a),(0x4003162002001,0x1400500a),(0x40030bc002001,0x14005155)])) (TN (
  TL [(0x17f003002001007,0x14005004),(0x4b003002001007,0xb2014005004),(0x1b0003002001007,0x14005004),(0x4003002001007,0x390b2005),(0x3002038001007,0x14005004),(0x4b003002001007,0x1400500b),(0x4003002001007,0x1400513b),(0x300203f001007,0x14005004)]) (
  TL [(0x17f003012002001,0x14005004),(0x43003012002001,0x140af005004),(0x4043003002001,0x140af005),(0x4003012002001,0x3901400500c),(0x4003012002001,0x3900500c),(0x40c6003002001,0x1400500c),(0x4161003002001,0x140af005),(0x4003002001095,0x140af00500b)]))))) (TN (TN (TN (TN (TN (
  TL [(0x3197002001006,0x14005004),(0x3012002001006,0x14005121004),(0x9900300d002001,0x14005004),(0x4099002001007,81925),(0x40030020010bd,81925),(0x4099003002001,0x140ad005),(0x4003002001063,0x1411e005),(0x4099003002001,0x79014005)]) (
  TL [(0x43003012002001,0x39005004),(0x96003012002001,0x39005004),(0x4096003002001,233477),(0x4003012002001,0x39005128),(0xb004012002001,233477),(0x4b003012002001,233476),(0x189003012002001,0x39005004),(0x41d0003002001,0x39014005)])) (
  TL [(0x4003157002001,0x1400500c),(0x4009016002001,81925),(0x4043003002001,81925),(0x40030ee002001,0x1400500a),(0x41b3003002001,0xb2014005),(0x40030020010b1,0x1400505b),(0x40030020010b1,82011),(0x40030020010b1,0x140051b4)])) (TN (
  TL [(0x9600301200d001,0x14005004),(0x409600300d001,81925),(0x41a3003002001,81925),(0x301200d002001,0x140a0005004),(0x40030ac002001,0x1400513f),(0x40030ac002001,0x14140005),(0x610ac002001007,0x14005004),(0x30ac002001007,0x1400500404b)]) (
  TL [(0x3002008001063,0x14154005004),(0x316b002001063,0x14005004),(0x40030020011c4,81925),(0x4003002001063,0x14154005),(0x414a003002001,0x79014005),(0x1c5003002001063,81925),(0x40030020010ca,81925),(0x414a003002001,0x39014005)]))) (TN (TN (TN (
  TL [(0x300d002001007,0x39014005004),(0x400300d0020b1,81925),(0x6100300d002001,0xb2014005004),(0x40610a2002001,81925),(0x40030bc002001,81925),(0x40030a2002001,0x1400500a),(0x400300d002001,0x390b2005),(0x315700d002001,0x14005004)]) (
  TL [(0x98004003002001,81925),(0x30120020011dc,0x14005004),(0x40031dd002001,81925)])) (
  TL [(0xb004016002001,81925),(0x4e003012002001,0x14005004),(0x4109016002001,81925),(0x4096016002001,81925),(0x12d004016002001,81925),(0x4e003012002001,81925),(0x40030020011bd,81925),(0x43003012002001,0x1400500a004)])) (TN (
  TL [(0x4003002001007,0x14005158),(0x4003002001007,0x140ad00500a),(0x4e003002001007,0x14005004),(0x4e003002001007,81925),(0x4003002001007,0x390140ad),(0x1af003002001007,0x14005004),(0x4003050002001,81925),(0x3002055001007,0x39014005004)]) (
  TL [(0x40030ef002001,0x1400500c),(0x903d003002001,0x14005004),(0x9043003002001,0x14005004),(0x4009003002001,0x14176005),(0x4b0030ee002001,0x14005004),(0x9003012002001,0x39005004),(0x4009003002001,0x1c7014005),(0xb0040ee002001,0x140af005)])))) (TN (TN (TN (TN (
  TL [(0x3002001063006,0x1400504b),(0x30ee002001006,0x14005004),(0x30ef002001006,0x14005004),(0x3012002001006,0x1400500c004),(0x3199002001006,0x14005004),(0x309b002001006,0x39014005004),(0x400300200119a,81925),(0x4003002095006,0x1400500b)]) (
  TL [(0x300203f0010c8,0x14005004),(0x31d70020010c8,0x14005004),(0x40031d7002001,81925),(0x30120020010c8,0x14005004),(0x40031d8002001,0x1409e005),(0x31d90020010ca,0x14005004),(0x40031d8002001,81925),(0x30120020010ca,0x14005004)])) (
  TL [(0x4003157002001,0x1400500a),(0x61067003002001,0x14005004),(0x4067003002001,81925),(0x4003012002001,0x140ad00500a),(0x4061002001095,81925),(0x5004061002095,20),(0x400309b002001,0x390b2005),(0xb004003002001,0x390b2005)])) (TN (
  TL [(0x4146003002001,0x39014005),(0x40031a7002001,81925),(0x4061002001007,0x14140005),(0x4b003002001007,0x14140004),(0x1a8003002001007,0x14005004),(0x4143002001007,81925),(0x40030020010c8,81925),(0x4003002001063,0x14140005)]) (
  TL [(0x85003012002001,0x14005004),(0x4085003002001,81925),(0x3012002001063,0x14005004043),(0x43003002001063,0x14005004),(0x96003002001063,0x14005004),(0x3012002001063,0x14176005004),(0x4003002001063,0x14176005),(0x3012002001063,0x1400504b)]))) (TN (TN (
  TL [(0x4b0030a2002001,0x14005004),(0x413500d002001,81925),(0x30f100d002001,0x14005004),(0x40f100d002001,81925),(0x30f200d002001,0x14005004),(0x40f200d002001,81925),(0x1a100300d002001,0x39014005004),(0x5004135002001,20)]) (
  TL [(0x4b0030bc002001,0x14005004),(0x40030bc002001,0xab014005),(0x40030bc002001,0x39014005),(0x406e003002001,0x1ad014005),(0x3002008001063,0x14005155),(0x30021bf001063,0x14005004),(0x6e012002001063,0x14005004),(0x1c0003002001063,0x14005004)])) (TN (
  TL [(0x4b003002001007,0x39014004),(0x30021b1001007,0x14005004),(0x30021b2001007,0x14005004),(0x30020fe001007,0x39014005004),(0x30020fe001007,0x14005004),(0x306d002001063,0x14005004061),(0x40030bc002001,0x1400500a),(0x61003002001063,0x1ad014005004)]) (
  TL [(0x41cd003002001,81925),(0x41ce003002001,81925),(0x4003002001095,0x1400513a00b),(0x4003002001095,0x1400513a),(0x3102002001095,0x1400500b004),(0x40030d9002001,0x1400500b),(0x4003002001095,0x1410300500b),(0x4186003002001,0x39014005)])))))) (TN (TN (TN (TN (TN (TN (
  TL [(0x5004003002001,231),(0x5004003002001,405),(0x4b003002001120,0x14005004),(0x4099003002001,0x1411e005),(0x4099003002001,0x11b014005),(0x4003002001006,0x3911b005),(0x4003002001006,0xab11b005),(0x3196002001006,0x14005004)]) (
  TL [(0x403d003002001,0x1400500b),(0x40c6003002001,0x1400500b),(0x4043003002001,0x1400500b),(0x4043003002001,0x39014005),(0x18b004003002001,0x39014005),(0x4b003012002001,0x39005004),(0x189003012002001,0x14005004),(0x4003012002001,0x3900500b)])) (
  TL [(0x300205e001063,0x140ad005004),(0x300205e001063,0x14005004),(0x3157002001063,0x140ad005004),(0x3157002001063,0x14005004),(0x3012002001063,0x140ad005004),(0x4003002001063,0x390140ad),(0x4009003002001,0x390b2005),(0x40610ef002001,81925)])) (TN (
  TL [(0xf300400300d001,81925),(0x41a2003002001,81925),(0x309d00d002001,0xab014005004),(0x300d0020010c8,0x14005004),(0x300d0020010ca,0x14005004),(0x300d030002001,0x14005004),(0x4003030002001,0x1409e005),(0x4003030002001,81925)]) (
  TL [(0xb004003002001,167941),(0x4003126002001,167941),(0x4003012002001,119),(0x5004016002001,20),(0x40031c1002001,81925),(0x50040031c2001,20),(0x5004003002001,451),(0xc003002001063,0x1ad014005)]))) (TN (TN (TN (
  TL [(0x4024003002001,81925),(0x43003002001006,0x14005004),(0x3012002001006,0x14005128004),(0x3012002001006,0x1400500404b),(0x3012002001006,0x140a0005004),(0x14600300d002001,0x14005004),(0x14300300d002001,0x14005004),(0x3132002001007,0x14005004)]) (
  TL [(0x4043003002001,0x140a0005),(0x301200200118c,0x14005004),(0x4b0030020011da,0x14005004),(0x4b003012002001,0x191005004),(0x1db003012002001,0x14005004),(0x40030020011da,81925),(0x400300200118c,81925),(0x4003012002001,1642501)])) (
  TL [(0x50040030021bb,20),(0x50041bc002001,20),(0x4109003002001,0xb2014005),(0x4061003002001,0x14165005),(0xb004016002001,0xb2014005),(0x4109016002001,0xb2014005),(0x12d004016002001,0xb2014005),(0x4109003002001,81925)])) (TN (
  TL [(0x6114e002001007,0x14005004),(0x61036002001007,20484),(0x4b061002001007,0x14005004),(0x4061002001007,0x39014005),(0x406e002001007,81925),(0x4003002001007,0x1ad014005),(0x3002001063007,0x1400504b),(0x30021ae001007,0x14005004)]) (
  TL [(0x4b0030020010bd,0x14005004),(0xaa0030020010bd,0x14005004),(0x40030020010bd,0x39014005),(0x40030ee002001,0x1400500c),(0x4088003002001,81925),(0x4003012002001,0x140af00500c),(0x40090ee002001,81925),(0x40c6003002001,81925)])))) (TN (TN (TN (TN (
  TL [(0x4016002001006,81925),(0x3012002001006,0x1400500a004),(0x400306d001006,81925),(0x6e003002001006,0x14005004),(0x4003002001006,167941),(0x14a003002001006,0x14005004),(0x2008001063006,0x14005004003),(0x12002001063006,0x14005004003)]) (
  TL [(0x309d0020011d6,0x14005004),(0xc60030020011d6,0x14005004),(0x40030020011d6,81925),(0x40c6003002001,0xab014005),(0xaa0030020010ca,0x14005004),(0x309d0020010ca,0x14005004),(0xaa0030020010c8,0x14005004),(0x40031d7002001,0x1409e005)])) (
  TL [(0x4064003002001,81925),(0x4003016002001,0x1400500c),(0xc004016002001,81925),(0x40030ef002001,0x1400500a),(0x4061003002001,0x390b2005),(0x4061016002001,0xb2014005),(0x4061016002001,81925),(0x4003157002001,0x140ad00500a)])) (TN (
  TL [(0x4003002001063,0x14148005),(0x4146003002001,0x79014005),(0x13f003002001063,81925),(0x4003002001095,81925),(0x4146003002001,0x140af005),(0x4003002001007,0xe9014005),(0x4061003002001,0xe9014005),(0x4003012002001,954373)]) (
  TL [(0x174003002001063,0x14005004),(0x9003002001063,0x1400504b),(0x9003002001063,0x39014005004),(0x30ee002001063,0x14005004),(0x3002038001063,0x14005004),(0x4012002001063,0x1400500b),(0x300203f001063,0x14005004),(0x85003002001063,0x14005004)]))) (TN (TN (
  TL [(0x19f00300d002001,0x14005004),(0x1a000300d002001,0x14005004),(0x41a10a2002001,81925),(0x31320a2002001,0x14005004),(0x31330a2002001,0x14005004),(0x9d00d0a2002001,0x14005004),(0x1200d0a2002001,0x14005004),(0x300d0a2002001,0x39014005004)]) (
  TL [(0x1550030bc002001,81925),(0x40030bc002001,0x14154005),(0x306d002001063,0x1400500c),(0x31be002001063,0x14005004),(0x500400306d001,82095),(0x90030bc002001,0x14005004),(0x40030bc002001,0x1400500b),(0x40030bc002001,0x1409e005)])) (TN (
  TL [(0x4003002001007,0x140050f5),(0x57003012002001,0x14005004),(0x4057003002001,81925),(0x4003002001007,0x140050d6),(0x4b003002001007,0x140050dd004),(0x4003002001007,0x140050dd),(0x4b003002001007,0x191014005004),(0x4b003002001007,0x39014005004)]) (
  TL [(0x4003002001095,0x140af005),(0x4003002001095,0x79014005),(0x908a003002001,0x14005004),(0x408a003002001,0x39014005),(0x408a003002001,81925),(0x4003162002001,0x3901400500c),(0x40030020011cc,81925),(0x4161003002001,0x39014005)]))))) (TN (TN (TN (TN (TN (
  TL [(0x121003002001063,81925),(0x40030020010b1,81925),(0x4099003002001,0xb2014005),(0x4099003002001,0x39014005),(0x30a2002001006,0x14005004),(0x300d002001006,0x1400500b004),(0x9d00d002001006,0x14005004003),(0x300d002001006,0x1409e005004)]) (
  TL [(0x41d1003002001,0x39014005),(0x1d2004003002001,0x39014005),(0x4003012002001,233477),(0xb004162002001,0x39014005),(0x41d0003002001,81925),(0x41d1003002001,81925),(0xb004162002001,81925),(0x40030020011d3,81925)])) (
  TL [(0x4003002001006,81925),(0x40030021b5063,81925),(0x309d0020010b1,0x14005004),(0x30120020010b1,0x14005004),(0x4b0030020010b1,0x14005004),(0xaa0030020010b1,0x14005004),(0x40030020010b1,0x39014005),(0x500400306d001,729108)])) (TN (
  TL [(0x400300d002001,81925),(0x610030ac002001,0x14005004),(0x40030ac002001,0x140ad005),(0x40030ac002001,0x79014005),(0x50040030ac001,729108),(0x40030ac002001,0x1400500b),(0x40030ac002001,0x1409e005),(0x4b0030ac002001,0x14005004)]) (
  TL [(0x30020080010bd,0x14005004),(0x90020080010bd,0x14005004),(0xc003002001063,0x140af005),(0x3012002001063,0x1400500c),(0x1c6003002001063,0x1400500c),(0xc003002001063,0x39014005),(0x120020010ba063,83902467),(0x3002008001063,0x140af005004)]))) (TN (TN (
  TL [(0x301600d002001,0x14005004),(0x401600d002001,81925),(0x6100300d002001,0x39014005004),(0x6e00300d002001,0x14005004),(0x400300d002001,167941),(0x19d00300d002001,0x14005004),(0x14a00300d002001,0x14005004),(0x30a2002001063,0x14005004)]) (
  TL [(0x4043003002001,0x1400500a),(0x4003012002001,0x1417600500a),(0x4061003002001,0x191014005),(0x4003012002001,0x3901400500a),(0x4003012002001,0x3900500a),(0x403d003002001,0x1400500a),(0x4161003002001,0xb2014005),(0x4003002001095,0x140ad00500b)])) (TN (
  TL [(0x40030020b1007,81925),(0x4003002001007,82011),(0x4003052002001,81925),(0x4003002001007,0x29014005),(0x4003002001007,167941),(0x300205f001007,0x140af004),(0x300205f001007,0xb2014005004),(0x300205f001007,0x1400404b)]) (
  TL [(0x17f0030ee002001,0x14005004),(0x41c8003002001,81925),(0xb0040ee002001,81925),(0x40030020011c9,81925),(0x4009003002001,0x141ca005),(0xb0040ef002001,0x79014005),(0x41cb003002001,81925),(0xb0040ef002001,81925)])))) (TN (TN (TN (TN (
  TL [(0x4003002095006,81925),(0x3012002001006,0x1400500b004),(0x3012002001006,0x39005004),(0x4003002001006,0x1419b005),(0x1e003002001006,0x14005004),(0x1e00309d002001,0x14005004),(0x401e003002001,81925),(0x3d003002001006,0x14005004)]) (
  TL [(0x4043003002001,0x1409e005),(0x4043003002001,0xab014005),(0x96043003002001,0x14005004),(0x30120020010de,0x14005004096),(0x30120020010de,0x14005004),(0x4043003002001,0x14005128),(0x4043003002001,0x14176005),(0x4b00318a002001,0x140050dd004)])) (
  TL [(0x4003016002001,233477),(0x5004016002001,57),(0x4003012002001,233645),(0x5004003002001,41),(0x4043003002001,0xb2014005),(0x4b003157002001,0x14005004),(0x61003012002001,0x39005004),(0x40030020011b6,81925)])) (TN (
  TL [(0x4143003002001,0x79014005),(0x400300200114d,81925),(0x4003002001007,0xea014005),(0x4143003002001,0xb2014005),(0x4003012002001,958469),(0x4143003002001,0x39014005),(0x40031a9002001,81925),(0x50040031aa001,20)]) (
  TL [(0x3012002001063,0x39014005004),(0x3012002001063,0x39005004),(0x3002178001063,0x14005004),(0x4b003002001063,0x179014005),(0xd6003002001063,81925),(0x50d6003002063,20),(0x4b003002001063,233492),(0x30020fe001063,0x39014005004)]))) (TN (TN (
  TL [(0x50040f1002001,20),(0x50040f2002001,20),(0x41a1003002001,0x39014005),(0x319900d002001,0x14005004),(0x309b00d002001,0x39014005004),(0x300d002001095,0x14005004),(0x300d02c002001,0x14005004),(0x400302c002001,0x1400500b)]) (
  TL [(0x414a003002001,167941),(0xc06e002001063,81925),(0x6e0021bf001063,0x14005004),(0x6e1c0002001063,0x14005004),(0x4003002001063,0x14077005),(0x406e003002001,0x79014005),(0x155003002001063,81925),(0x40030020010fc,81925)])) (TN (
  TL [(0x4061003002001,0x1ad014005),(0x30020f9001063,0x14005004),(0x61003002001063,0xb2014005004),(0x36003002001063,20484),(0x61003002001063,0x1400504b),(0x61003002001063,0x39014005004),(0x4061003002001,0x390140ad),(0x4061157002001,81925)]) (
  TL [(0x4187003002001,0x39014005),(0x3002038001095,0x14005004),(0x4012002001095,0x1400500b),(0x4b003002001095,0x1400500b),(0x4003002001095,0x1400513b),(0x4003002001095,0x140051cf),(0x3102002001095,0x14005004),(0x40030d9002001,81925)]))))))
noncomputable def s25_st9 (i : Nat) : List Nat := getW swAt (s25_stT9.get (0,0) i)
noncomputable def s25_hT9 : BTree (List Nat) := TN (TN (TN (TN (TN (TN (TN (
  TL [[0x1008007005006001,0xb004003002,0xea6835413889c6],[0x100800700a005001,0xd00600c,0x4e2670c13891c2,61450321],[0x1008007005006001,0xb004003002,0x4e2a718138a205,61464789],[0x100800700a005001,0x1000d011006,0x4e3070c138b9c2,0xea821443a9f203],[0x100800700a005001,53263,0xea8c808138d9c2,0xea96148138e9c3],[0x100f008007005001,0xd006003,0xea80810138f1c4,0xea8c814138f9c5,20512850],[0x100d009001008007,5,0xea648143aa7a04,0xea9681c3a9da06,0xeaa282c139020a],[0x1201400500100a,0x4e485041391940,20523333]]) (
  TL [[0x1007004008010001,0x100202700a02e00d,60,0x54568083dd79c1,0xf7802403c70a08,0xf78a4583de0896,63596823],[0x100a01a01000d001,0x27007006043,0x54588083dd99c1,0x55862443c72a08],[0x1008003002009006,0x1001016010027004,0xd00a00f,0x4fbe60803fb941,0x4fbe620148ca02,0x55886343de4a08],[0x1003002027006009,0x100100e00a00d010,155659,0xfee504139e0c1,0xf3e28083de6982,0xf7a26203aec8c7,0xf7b26343deaa08,64940443],[0x100d03c007009003,0x101100100a00e010,65,0xf76a50413cc0c1,0xee6480c3df0983,0xebba31c3de0985,0xf7d28243df2989,0xff61443df698e],[0x14003010009,0xf4526083ddc941,0xf7ec70c3df8943,0xebc23183de2984,0xf1d281c3c6c987,0xf7fa5303dfc9c8,0x545a1383d7608d,65014228],[0x100b03c00700300d,0x1001f00a00e,62478851],[0x100100a00400800d,0x10027014,0xf1e282013e19c1,0xf7ba2503e02891,0xf8024583e04915,65038616]])) (
  TL [[0x100a00f008004009,0x1005002014012020,12309],[0x102800f00e01600d,0x2100302f009,0x51fa210147e181,0x51fc4643c04a12,21494171],[0x102f01602100e00d,86031,0x520220c1480141,0x52063483c0898b,0x520a6503c0a912],[0x103501600501500f,0x101d00d00e00a009,151595,0x100e010041b803,0x520c21803f9806,0x520e41813e38c6,0x100e03c041b80e,0x521024403f9811,0x520e444141a0d1,0x106e0603c0c856,0x52126683c0e999],[0x1015008004007001,0xa02600f,0x521861c1485887,0x521833c14869cc,0x521e34014871cf,21528658],[0x1020014001010009,155694,62982611],[0x1026001044008009,0x100602000e027010,0x2304000d007,0x10547083c12a01,0x52224603c14a11],[0x100e001007004006,0x104002e03003b009,0x1f026012023,0xf05a47003ec0dc,0xfee78c03fb9e2]])) (TN (
  TL [[0x102000100a024025,0x100c01100f021002,11,0x4f645003ac0840,0x4f5e10813ec001,0x4f6410c3b13982,0xec625103b0d044,0xecb65143b27045,0x4f6411c13d9006,0xec4a62013d9048,0xecb25243b28049,0xec665283b0e04a,0x4f6413013d904b,0xed625343b5704d,0xed665383b5804e,0xed721443b5a850,0xed761483b5e8d1,0xed6e14c3b5f8d2,0xed825503b50854],[0x100601200f009008,0x26007003004,62236946],[0x100800600f00e009,0xd007024002,0xed928243b64202,0xed7244813ed20f],[0x101503b00e008009,57,0xed503443b66a08,0xeda27583b60111],[0x101d00400f009008,44,0xfc82803b55114],[0x100d007009006008,0x101e00500102400e,0x3f004012025002,0xedaa44013ff090],[0x2400600400d008,0xed824440440011,0xed844500440014,0x50304643b68918,0x4f644743b6911b,0x4f8647c140c91e,21018912],[0x2600b00e00d]]) (
  TL [[0x1200503900a009,0x51962043ad8840,0xf3ec2143cfc981,0xf4026183cfe946,0x541e51c3cf3887,0x54225301508148,0x542253c15091cc,0xf4162483d041cf],[0x101500400800a009,61451,0x54282101501843,0x542a5203b91085,0xf42073c150b089,63981714],[0x100201200d008004,0x1101500b001014,0xf40a440150b8d0,0x5432454150c111,63994134],[0x101500700400600e,0xa001008,0x543433c1486182,0x543634014d59cf],[0x100504300d007003,15,0x5410704150e141,0x543a51015048c4,0x543e714150f1c4,0xf1025241488946,0xf422534151004d,0xf42a34815108d1],[0x104300a00600e001,53255,0x544670813f09c1,0x544c1343d0da02,0xf43a3481513891],[0x102301b00501f008,0xc01203b00a,0x54501081454841,0x4fba6081514882,0x541e1383d09045,0x541e14415151cf,0xf44e2483d108d1],[0x1041010003002001,13,0x5456710141b1c1,0x545a13815161c5,64047314]]))) (TN (TN (TN (
  TL [[0x100103003400e008,0xb011035023],[0x100600a00300f007,0x100d00b00e009008,12,0xebf24383afaa02],[0x100700a009005001,0xd006003002008],[0x300d00e007],[0x100702200600e001,12301,61851728],[0x100a002009008006,67121159,61860354],[0x100d00b007008006,0x101102102202000f,12,0xeaa631013991c2,0xeaa43143ab49c4,0x4e647183ab61c5,0xfa452403ec947,0xfa415803ec94e,0xfb216403e9017],[0x100300f00e00b009,10,0x4e6461c139f981,0xec087403b009cf,0xfda5583af61d3,0xfa456403e9157,61819291]]) (
  TL [[0x101600c00300e009,0x4703704400a,0xf92a8483ce9a0e,65145363],[0x100304701e018009,0x3702a01600e00a,0xf9328483b8320e],[0x100301700e007009,0xb03900d02d008,0x12322340549188],[0x103b00f00b02100e,0x100701b03002801c,262157,0xfbe51003ec942,0xfbe51803ec945,0xfb252803ec948,0xfb253003ec94b,0x53944483d6a90d,0xfb255003f8953,0xf94235c3e4e8d6,0xf88a66c3e0895b],[0x100a00600b007001,0x100300201300d00f,16,0x4e8c13413b084c,22526034],[0x102f03400e016009,0x3e00f04402100c,0xf9442103e52981,0xf4048383d7010b,0xf8928483e0a9d2,22528281],[0x102b02e03c026009,61472,0x4e8261c3d6c903,0x51304583e4f88a],[0x102e00b02000e009,155658,0xf95461c3d5e903,0xf95c83814c808a,0xf8487483e59a10,65178139]])) (
  TL [[0x21003002001,0x534e51014d3143,0x535612014d5047,21846030],[0x2001300f00a,0x523a10813b7840,0x535c51814d6846],[0x2101300f00a,0x535e10813c7040,0x536211814d8142],[0x101200100d008004,0x18029002019,0xf25a4543c96114],[0x104100800a004009,0x101203c02e01f00e,0x1100f016027020,0x536c22014da887,0xf25c8383c6498a,0xf2628483c95a0f],[0x101400400800a009,0x11041020,0xeef4210144c081,0x52ea61814db886,0xf26a52014dc087,0xf27a73c3c9d9cc],[0x101300a00800400e,0x101503b00102100f,0xb002003011,21569859],[0x202100a003001]])) (TN (
  TL [[0x1101400100a,0x50f050413f0940,0x50f4514143c845],[0x1101400500a,0x50f8104143d940,0x50fc514143e941],[0x100900800300f006,0x10005002,0x4e84804141a1c1,0x506a808141a1c2],[0x101f002010003001,53315,62597330],[0x1002009008003006,0xd01000f,0x505c60403ec941,0x505a60803ec942,0xfe655403f9951,0xeeda4603bb48d7],[0x101600d008007003,0x3e02200e012005,0x511680414451c1,4127047],[0x101f023001008009,0xd003020010,0x511a8443bb9201,21262740],[0x102b004008009010,90164,0x511e250144708f,0x511e2543bba914]]) (
  TL [[0x101002304c00e00d,0x102000a04500501d,0x40003027,0xf5f68043d7c1c1,0xf46080c13e19c2,0xf4b262803f9147,0xf5d24643c54a15],[0x104303900400900d,0xe00a03e008010,0xf5da478041f894],[0x102703901000d009,0x100800300e004001,0x2000a00f01f016,0x543080c153ca02,0x4c144000e84f],[0x1003004009002006,0x101d045001021008,53263,0x54f680c13a0983,0x4e8262403eb946,0x4e8c2383d2688d,64481755],[0x100300200e00f006,0x1002601702100b,0x507e80c13a0983,0xfa4514153e8c5,0xfae14013a0989,64489883],[0x100602900800e004,0x300200f01b,0xf6024703d7e91b,22102301],[0x100300200900f006,0x21001008004,0xeae280813a0982,20580744],[0x100f003002006009,0x100d00a01000b00e,135169,0xeaea80813a0982,0x550266c13a0988]])))) (TN (TN (TN (TN (
  TL [[0x102000100800e009,0x100500600b00d007,61473,0xeb1a80c03ec983],[0x1008002007006005,0xb004003,0xeb2835413b61c6],[0x1002008007006001,0xb00502d004003,0xeb3035413b6a05],[0x100300100d009007,0x1601000e008,0xeb3c82c3acca04,0xeb2e8343ac920c],[0xa00500d008,61671700],[0x100500f003008007,0x100b00c00d02a001,9],[0x100100700f006008,0xb00900a01e,0x4e9080c3ab8a02],[0x100100f00d009008,0x100702000a01e021,0x1000b00c,0xeaf28081399182,0x4ea880c1399183,0x4e7a624139e0c4]]) (
  TL [[0x2100a003002001],[0x100200a00400800d,0x1021005020001039,50622505,21018944],[0x100901200f008004,0x1402000e,0xeaba4481570883],[0x100300f00d00b007,0x601200e00a,61536771],[0x101200f00e00b00d,0x2102f028014,4282708],[0x100a00600b007001,0x100201400d01100f,0x10012021003],[0x1007006008009004,33628175,0x51124501571105],[0x102d01200f010007,0x100e022026004009,8,0xf8ea2183b6d9c0,0x150c0203e3c906,0x500a4543e3e895]])) (
  TL [[0x101d01c00e00d008,0x100500101500a010,0x4012003011,0xf05621c13ed186,0xf0f244414a30d1,0xf0fa45414a38d5,21639382],[0x100a01901f009008,0xc012023005,0xf1041141446881,0x529073013ee987,0x529414414a49cf,0xf10a34414a5891,0x52a22483c44911],[0x102600100901000d,14,0x52ac45414aa890,63203608],[0x101002700e00d009,0x101600300a00f001,0x1d012020,0x52b0608139e0c1,0x52b660c3c48a02,0xeff26243c3ca03,21684635],[0x100a00f01000e00d,0x2702101d,0x52b650813b90c1,0xf12a70814ae982,0x52c63103c4e202,0x52ac6203c4e947,0x52ca65014b20d2],[0x100901101000d00e,73738,0x52cc80814a31c2,0x52704303c50a09,0xf14a86414b2115],[0x104000801000a00d,73787,0x52cc80814a2201,0x52b82503c54911,0xf14a45814b2914],[0x100600d026008004,0x1503000e017014,0x52e241803fb803,0xf1684503c56913,21735702]])) (TN (
  TL [[0x100f02500d00700e,0x15003012001010,62359825],[0x100f03b00d00e008,0x100102c01500a004,0x2500b00c012,0x507a61813a0984,0x4f862301420a0b,0x4f8604403e9811,62368017],[0x101100f014005009,0x100202000a013015,0x1200c003],[0x100d00702d001009,0x1010022019012006,0x400300a00c008,0x508c6201422987,0xedfa4443b7c910,0xee0a4543b82114],[0x104700d007003009,172054,0xedf48143b729c1],[0x103b00d007003009,0x2a01601d001,0xedfc8143b83204],[0x101000a003002001,0xd041013,20570190],[0x102300f010008004,0x100200a03d005001,0x1801500b,0xee1e2583b84914]]) (
  TL [[0x101f021010009008,0x104502301200f001,50339850,0x51ba60403eb941,0x507680413f69c1,0x54b271c13a0987,0x51ba33c152d207,0x545284413a3191,20590745],[0x102700700d006009,0x101d00e02000a010,0x2600f01a001016,0x10f0504139e0c1,0xf3e2808152d982,0xf3da80c152d983,0x635400090d4],[0x100a00e01000d009,32,0x4f0e2443d13202],[0x100702704400e006,0x100302004302501f,13,0xf35680c13d91c1,0xfee5203d239c6,0xfee530152e18a,0xfee55413d9193],[0x1002043027044025,0x301401300100a,0x4f645003adc840,0x54ba60c1488801,0xf4ce5143c12944,0x54bc61c13d9006,0xf04e5283d32949,0xf3526303cd598b,0xf4d65383d3494d,0xf4de3483d368d1,64194900],[0x2a00302700e009,0xf4ee80c3d36a01,0x541883c151fa0e,0xf4fa66c3d3ca12],[0x100d04304400e009,0x100f03e006004008,0x1001202602b022,0x806603d38a01,0xf4fa4700011899,64223518],[0x101f00200e003001,13,22229202]]))) (TN (TN (
  TL [[0x100b01002000d00e,0x2600301703a,0x4fc880c3b26202,20916742],[0x1202000e009,62009859],[0x102c00800e00900d,0x601004303f001,0xec9a4643b22203],[0x101501302100f00e,33796133,0x4fd633c13f5144,20930768],[0x101501300f00100e,0x1011002020021025,0xa00b00c003,20932932],[0x100500f00e008009,0x26025044020,0xeca275813f8110],[0x102601602000f009,151566,0xecaa75813f88cf],[0x100600d01500e008,67129403,0xeca446c3b2d114,0xecba4743b2c11c]]) (
  TL [[0x100d010008004001,0x100a01400702e009,0x3c002027,0x532882014ed9c1,0xf29a45c3c3c090],[0x100100a01c01000d,0x2704302100e,0xf17282014b3202,0xf28a45414ee090],[0x100102901f008004,0x1042002018026009,25,0xf2784603bc2881],[0x101200a00d008004,86027,0xf2f62583cc7086,63740056],[0x1019029042008004,0x100501300100200a,0x2d003011021,0xef122043b1a940,0xf00a10c3cc7042,0xf01a61014ee844,0xf20c7303c6098a,0xf32e13c3c9288e,0xf2ee1483c9e091,63699090],[0x402900f00d008,0xf32248014e991e],[0x100f00301600800d,0x101e00e005029009,192522,0x527621014ef181,0x53be4643c80a12],[0x1015005025007009,0xd03800301300f,0x52222101488883,0x53c07143ccc904,0x5222238042314b,0x522223c14f090e,0x53c47403cce90f]])) (TN (
  TL [[0x102b00e018016010,0x103c00102a00300a,0x4101f009012034,0x51a660c13cc0c1,0x51a86103bdfa03,0x51aa6143b8ba04,0x51a864c0001192,30936],[0x100e00700a00900d,0x3c01c00f047016,0xef8480c04091c3,0xfe62403b87204,4231314],[0x100e00901001600d,0x3c01f00300a001,62798339],[0x100903b00a00800d,21,0x51ae2441420a01,0x519446c3be4911],[0x1046002003008006,0x104400901600500d,0x3e00f010022,0xec2a80413d91c1,0xfd451c13d91c2],[0x100d008007003009,0x16004047,0xeec481414211c1],[0x1008002003006009,0x101d00103b00400d,22,0x51b4814146ca04],[0x1008002003006009,0x1000d00a005,0x503a7083b24a01]]) (
  TL [[0x101801602b00a00e,33599497,0x554a83c155220e,0xf68084c3d9c993],[0xb00802d00e009,64629020],[0x100400a01000e009,0x100c03401a00502d,0x1900b02b,0x55502181553885,0xfa41203d45106,0xfc8538155488a,0x4f8825013e21ce,0x4f882543da4914,22368533],[0x100800700b00d009,143398,0xf67847803ed988,64645408],[0x1500802900d009,0xfae1301556187,0xf6a23683d9e919,64661786],[0x100302301400e009,0x101100f008001004,0xc01200d026034,0x555a24c03ec802,0x607683dac913],[0x100402301400e009,0x100c016005007003,0xf01101200a034,0x556035003e9005,0x53ae76c1558914],[0x102300600e008004,0x3a002018052,0x10f03643d94918,0xf6ba47c3d9891c,4100320]]))))) (TN (TN (TN (TN (TN (
  TL [[0x100700f008006009,0x102000a01e00100d,0xb00c021,0xeac28081399182,0x4e3680c1399183,0x4e7a624139e0c4],[0x100d001008006007,0x102202300500b009,18,0xead280803f69c2,0xeaca718138b104],[0x1008007001024009,0x100e02500f006005,0x401f002016020,0x4e8223413a01cc,0x4e822383ab690d,0x4c04413a110e,20584913],[0x100d00f002003001,16,0x4e3c71413a21c4,20588621],[0x100f00a003002001,0x1001300d,20590669],[0x1009007008001004,0x1018017002012005,61471,0xeae245013a4110,20597015],[0x101200a004010001,0x101100e027007006,13,0x4e9680413a51c1,0x108c13413a6202],[0x100700600100d009,0x100a01001a00f022,0x1801d002005020,0x4e6e34413a198c,0x4e6e35413a6911,0x66603aba915,0x8668000f89a]]) (
  TL [[0x39017008009,0xf7f44183dcd0c6,0x12321283e16987,0xfae130050514a,0xf86a74c3e189cf,0xf7ea46014ee8d8,5263386],[0x103900e015009008,16425,0xfb200c3e16981,0xf2326143e1c883,0xf7fc2183dcf046,0x559a73c3dc60cc,0xf87c25c3e1c1d3,0xfa60603e21117,22407384],[0xa04001503b008,0xf88a1083b66980,0xf23a6101556143,0xf5a62183dd1045,0xf7203283d71906,0xf8942403c868cb,0xf70a3443e26851,65181842],[0x100401500e00d009,0x8007029,0xf8aa2103e18981,0x559a61c3c90985,0xf8b284c040600c,0xf8c23603e2e917,0x55a23681568119],[0x3901500400800d,0xf86a5043b68940,0xf8042143c7e984,0xf20061c3e1c146,0xf8ca3443e01888,65224850],[0x2900a00e009,0xf8a260c3af8840,0xf7241143d60884,0xf58621c3e29986,0xf8ba6343dca04a,65206735],[0x100400a00800d00e,0x40039009,0x55a42180505141,0xf8d26243d77888,0x55a26383dcc08c,0x55a88483e3098f,0xf8da45c3e32a13],[0x101200a00d008004,0x2b01500b,0xf7544183dd3086,0xf8d62583c96915]])) (
  TL [[0x100f00301e007009,0xd026008,0xf09a4641492187],[0x102801300f02100e,0xa00203003b015,0x524c33c1492882,0x523e65014938d0],[0x101300b020015009,0x102d03100500a02b,0xc01100f002,63062476],[0x101e00301600e008,0x102100d03b00f02f,40969,0x52522101494181,0x52544643c20a12],[0x101c01900f00d008,0x100500101600e015,0x301802800a01d,0xf0a245413aa111,0x3e268000801a,8602],[0x102100d007012003,0x1d00100900c,0xf0a48101497984,0x52608141497985,0x525e62814988c6,0x525e62c3c2aa0a,0xfba14414990cc],[0x101202100d007003,12,0x525e510139c8c1,0x517e3143c2d1c4,0x525e52414999c5,0x50fe3283c2e9c9,0x50e21383bb788c],[0x100e00b00700d003,73751,0x526a430149a204,0x4ea223c3bb588e,63021136]])) (TN (
  TL [[0xb00f00e009,62327297],[0x100f01302100e009,262182,0xed8a5503b6494c,62286228],[0x100a01402000e009,0x2b00200c011026,0x503e55013ed14c],[0x100802b00700e009,0x103901d01e040017,53285],[0x100d02500100f007,0x103801500e023016,241683,0x505022803f1145,0x505243c141408f,0x505474003f1010,62335191],[0x101000e001009008,0x102e03d01501600f,0x2501300a,0x4fda6143b74982,0xfc4038141588b,0x50584401415890,62351510],[0x101500f00d009001,0x102b002025007010,3,0xfb20383b749c5,0xfbe03c14168ce,0x505c34803eb812,4126739],[0x101600300100d009,0x2a018047025,0xedca8141419204,62351878]]) (
  TL [[0x1003006008044009,0x102200f016005043,0xe040010034,0xf38a8443d22a01],[0x100700d00600e009,0x101002000a027001,233475,0xf39280c3ce8a02],[0x100900a003002001,0x1001300d,22155342],[0x100100a01f010009,0x104403400400e003,69671,0x548a80815221c1],[0x100101d007006009,0x100d01a005022015,0x1200200a,64112917],[0x101204b00e003001,13,22163905],[0x202100a003001],[0x1009014012008004,0x100b00500602a00d,8213,0x54924541524111]]))) (TN (TN (TN (
  TL [[0x100102c00800d009,253966,61917465],[0x2101600102500e,0x4f8051413a5144,0x4f8433813e08cb,20846932],[0x101502600800d016,0x100f00500100e009,0x702b01003b,0x4f8c41c13e2900,0x104404413e390a,0xec3a47403ea812],[0x101301502000f009,0x302b001025,0x4f9233c13e4149,20861136],[0x101502000f005009,0x101100200a025013,12,20863305],[0x102500f00e007016,0xd02f00900303e,0x4f8241013e6084,0x4f9a46403f1145],[0x100e03f03b00d008,0x1000901d015005,0xec4c4443b1210c,0x4fa246c13e8114],[0x101602000f008009,0x2504100e005026,20879632]]) (
  TL [[0x100202900a00e009,0x1021005020001003,83,20783168],[0x103900a006009003,0x4002b00100e,0xf97280815851c2,0x1066534158588d,64379022],[0x1020012014005009,0x100300200f03f025,0xb00a00c]])) (
  TL [[0x100a05301300f00d,8225,0xf2886043b14940,0x52f860c3ca2883,0xf01261c14e0047,0xf29e2203ca5848,0x538414014e0849,0x53841483ca90d0,0xf1f265014e18d2],[0x100b02000a00e009,8209,0x538883c14e220e,0xf2a884c14e2993,63457819],[0x102d01301500f009,40993,0xf13a10c13bb040,0x521621c14e3047,0x52005203bd1848,0x538e13c3cac1cc,0x52f873c14e40cf,0x533465014e48d0],[0x103001300f02100e,0xa03b015,0x513450c14e5082,0x539834014e58cf,63465876],[0x100a05301300f00d,12321,0xf2b06043b16940,0xf2b220c3c5a982,0x538011c14be183,0xf2be1203c08987,0x53821243ca7888,0xf2c434014e1050,0x539a34814e1052,63474068],[0x1102000e00a009,0x51462043ad4840,0x539e21814e7085,0x533821c3cb3986,0x538a53c14e21cc,0xf22a8503cb21cf],[0x100201400a003001,33],[0x101603100700900e,0xb02f03900d,0x113e74c03ef085,0xfbc26c3c8e216,0x141468c3cb491b]])) (TN (
  TL [[0x103b00d007003009,0x2601601d001,0xee9c8143ba9204],[0x100800102e00d007,0x1602303b009,0xef2a47003f10dc,0xef3247c03f10df],[0x100e01000d009007,0x100102600a01803c,0x1602001202e011,0xfc450413cc0c1,0xee6480c1450183,0xee5e8101450184,0x514064c3bca98f,30936],[0x101102600a010009,0x3c020012,0x514450414508c1,0x514050c141e1c1,0x51463143bcf9c3,0xef42530144f14b,0xef4a750145014f],[0x100100400900800d,16,0xef4a45813a09c1],[0x100e03c00900d007,0x1000a001,0xee4e8103b95a03],[0x104d04604103c025,0x1300301400100a,0x505050013b0840,0x515a5041456041,0x513e5101457182,0x51601181457945,0x51166201414146,0x51645281458949,0x5168538145994d,62736724],[0x103c04600700d008,9,62736897]]) (
  TL [[0x100f00300d007009,0x2002601e,0x52f6228154a187],[0x100e007006008004,0x1200200500900f,0xeae244813a0883],[0x101500700600e009,0x100200f00501301a,0xb02b00401f,0xfb202013a0883,0xeaea44813a0892],[0x100200900800e004,0xb029005006010,0x5492450154a913],[0x100400300a008009,0x4401600c00e,0x552e848154b20e,64522771],[0x100600e009008004,41,0xf62445c1540883],[0x100d01b00800e004,0x2012005006029,0xf6324543d8c114],[0x101003400800e004,0xf044052,0xf63a4503d7f085]])))) (TN (TN (TN (TN (
  TL [[0x100d00e010009007,0x12008003011,0x4f108243ae2a04,0xeb9283c13c4a0a],[0x100a01e00100f008,0xb009010,0x4f1880c13a9202],[0x100d00700f006009,0x100a01e001020010,0x800c022021005,0xeaea8081399182,0x4e9a80c1399183,0x16354139e0c4],[0x100b006001009007,0x802300d,61762050],[0x100e00c008009007,0x102102000f001003,53259,0xeba280813c9182],[0x100601d00f00d008,0x100b02302a029007,9],[0x100200700a005001,0x1000d006008003,0x4f30148139e051],[0xd002007008006,61778191]]) (
  TL [[0x1008003002006009,20490,0x503a7083b32a01],[0x101000d006009001,0x103f02c025024007,0xa042003041,0xfae14403ef80f,0xfae05403ef813],[0x102501602400100e,0x100f03f02002102c,0xb00c003011002,20942],[0x100a003002006009,4110,0x55d66343ba8a02],[0x1024007006008009,0x100f012010005002,37,62073104],[0x104303f02500100e,0xd00600704b,5050455],[0x1025024020005009,0x101100f03f02c002,0x2600b00a00c],[0x100900e00a006003,45057,0x55de62013f3202,65284616]])) (
  TL [[0x1003009007008016,0x101401e02f02e00f,0xd00e005,0x531e464149d884],[0x101902801c00f008,0x1013023001026009,4,0xfe600814c5881,0x4ea622403ea845,0xfaa05014c28cd,0xf0b84603c670d7],[0x102d02801901c00f,0x100a015013001002,49169,0xec3a50014c8040,0x531600814c8881,0xef341103bfe843,0xef3612013a9807,0x53242283c00049,0xf1807303c2c8cb,0xf1a41403c6984f,0xf1ac1483c2e091,63302036],[0x100e00800902f02e,0x101002b00d012007,0x1701602303503b,0xf1aa47c3c64215,63318562],[0x102b010002003001,13,0x53287243b109c6,0x532a1383c1e9ca,63359186],[33566721,0xf1c250c3c6e940,0xf15811c3c72944,0xef9812014cb147,0xf1d23303c5c948,0xf1e25383c7684e],[0x101d01500e00d008,0x100f00a02303b052,18,0xf1e04303c7a981],[0x1400d008,0xf1f24403c7a10c,0xf2044583c7f913,63453463]])) (TN (
  TL [[0x100d012014008004,0x100b00500601d03a,0x11002015,0xee8a4403ba20d0,0x50b4454142c911],[0x101301400c00100e,0x100202000a01500f,0x1200b003011],[0x100700d008009001,0x302e004010,62343617],[0x100a02e00d007009,0x2a041016,0xedf48103b769c1],[0x100100e00d007009,0x2a01801600a02e,0xee068103b83203],[0x100d009002003001,270352,21166529],[0x100900300a002001,33],[0x1010007004009001,0x101f00e00600a00d,0x1103d003027,0x50c480814309c1,0xee924581431890]]) (
  TL [[0xa00200900e,0xf5427403d4e981,64301467],[0x103900a02703100e,0x1021005013001002,0xc003011,0xf53a5083ae0840,0xf06a5103d2a983,0x53fc5143d31085,0xf3b072c3d3b886,0xf5525403d4a1cc,0xf5625503d570d2,64334228],[0x100700b00600e009,12301,0xf40080c3d4ea02],[0x100700d00e006009,0x101a02002701002b,0x301200101900b,0xf4088083cdb9c1,0x4f0e238152990c],[0x102800102102700e,0x1201103001c040,0x54a26283cfe202,0x547e4483d3c90d],[0x100300600a00e009,0x3900d00b008,0x542e80c3d50a02],[0x100100a01000e009,0x100b004008003027,69663,0x509680813e19c1,0xf5724581538090],[0x300a00e009,0xf41480c3d57202,0xf5728503d5ea0a,64358939]]))) (TN (TN (
  TL [[0x100300c01600e009,0x4703700f00a,62126606],[0x100f02502000e009,3,0xecd643014030cc,0xed0255014038cd],[0x102000f00e008009,0x25005026,0x501444014048cf,62138838],[0x100a00f02000e009,0x2c02b026,0x501833413f18cc,0xed1253c3b3710d],[0x102602000f00e009,37,0xed1a75813ed0cf],[0x100a00f02000e009,0x3f02b026015,0x501a33413f30cc,62163279],[0x600900e008,0xed2c45013fc10f,0xed0c46c3b4191a,0xed324743b4811c],[0x2102001500f003,0x502010c13b2840,20985927]]) (
  TL [[0x100e00c02b020009,0x11047003,0xf36a62414fb0c0,0x53f07603c0c94c,63818203],[0x101502202500f007,0x102b005026035009,40978,0x53f424414fd086,63826193],[0x102b01500f009008,0x102c02002600a004,0x2500c00d012005,0xfa401814fda04,0xfba52413eb886,0x52126303c0e98b,0x4fae04403e9011,0xf3722583ce0911],[0x103100600100d00e,0x1019014010007012,0x202700802201a,0x528a62c3ce3887,0xf39244414fe98c,0xf3a045000051d3,0x222603ce8915,0x86680001998],[0x1043027007009003,0x100f008044016005,143373,0xf35280413d9181,0x522261c03eb142,0xfac5503ce29d0],[0x100500e044006003,0xd02002201f,0xf33a80413d91c1,0xf33680813d91c2,0x108c5300409947,4360529],[0x101003900600300e,0xd02b001,63881730],[0x100d00b00600300e,0x39020017010,0xf3a08183ce8a03]])) (TN (
  TL [[0x100a00c00e00900d,41,0xefbe80c3beb9c3,0x102c5383ba3a04,21428369],[0x100500d008007003,0x104004101000902b,0xf00a012,0x51c28041470181,0x51c431803e9942],[0x100500d008007003,0x104d01000900e03e,0xf00a04c,0xefc2804145a1c1,4127047],[0x904500d008,62859777],[0x100100904500d008,0x103c00200f02303e,65578,0xefd280414679c1,0xfae51c13e19c2,0x519e6441448989,0x51ae6541465211,0x10800643be4a15,21428377],[0x100700d010006001,0x102600900301f025,0x1800e012,0xfac0443bf79c7,0xfac05813c3111,21440790],[0x102b005016025007,0x100d03e02f012009,61476,0x51ce4101473084,0x51d271814741c5,0x51ce43c147288f,0xfba56c1475119],[0x100701000d006001,0x902303100e,0x106e2403bf79c1]]) (
  TL [[0x102001101400f009,0x100c00a003013015,0x12002005],[0x102001100b014009,0x101500500a00f013,0x1200c003002],[0x100600400800900d,0x101e05301200e01f,266242,0x10f06480423091],[0x100e01f01000d009,0x100b00f01200a001,0x3c002027041,63400456],[0x100202400700d006,67235848,0xfee05c0409812,0x111237c13ec117,4474913],[0x1007024006009008,0x100502600f02500d,67182594,0x4fb023c13ec084,0xf6d23543b3090f],[0x100800d007006004,2,0xf2924703db691b,0xf31a47c3db891e],[0x100100a00d008004,0x100201500b012019,98345,0xf6f24443dba910,63531285]])))))) (TN (TN (TN (TN (TN (TN (
  TL [[0x1101400500100a,0x4e4e5041393140,20529477],[0xf01300500100a,0x4e545081394940,20535622],[0x100a00d008007009,0x16003001,61520387],[0x1008007005001004,0x1018017002012010,15,0x4e5e4403aada0f,0xeaba4501398113,4100184],[0x100500700600100d,0x101d01000a00f008,0x201c01b01a019,0x4e6684003f9940,0x4e3644413990d1,0x4e684501399094,0x4e6405403e9015,0xeacc1583ab0915,0x6660000c098,0x8668000f89a],[0x500a00100d008],[0x101000a00d001007,5,61524483],[0x100700100f006008,0xb00900a01e,0x4e5e80c3aaea02]]) (
  TL [[0x100700f006008004,0x14011013009002,0xf79241013ef884,21547283],[0x101400600e008004,0xf002011013015,0xee5244c1562084],[0x101300d00601a009,0x100802b01500f007,0x12003014011031,0xf7a22103b641c0,0xf8281203dea904,0xf7de22813ed188,0xf82e24803f214b,0xf3e244c3e0c893,0x1636800021d4],[0x101500b01900d009,0x101000802600402b,0xc01200a,0xf7cc2183b661c0,0xfa41203df5106,0xf7b8230140f988,0xee624543e0e895,65083542],[0x1009012014008004,0x100a05300602a00d,0x201500b011,0x55924443e12910,22434072],[0x103b00400a008009,233486,0xf84a8483e10989],[0x101802b00d00a00e,0x47002003009,0x554883c1565a0e,65102355],[0x100600900d008004,167957,0xf8524643dee884]])) (
  TL [[0x1012008001009010,0x6020004,0x522680403f91c1,0x4e9480803f91c2,63015068],[0x1005020023010012,0x100302700a00c008,14,0x522a804148a1c1,0x522a808148a1c2,0x5222348148b203,0x1324060148b8d5],[0x1006004001010009,0x101f00d007040008,65,0xf06224c04151c1],[0x1027007010006009,0x101f00400100e041,0x1200a00f016008,0x523480c148ca02,0x4c1440010189,6356],[0x100600100e010009,0x2700704000800d,0xf06a8083c0d9c1,0x132424c148da03,63031842],[0x100a00400101000d,81958,0x52388083c0f9c1,0xfee5343c10a09,63031444],[0x100d03b00e01b008,118848,0xf0804303c11907,0xf08444c148f910,0xf0924543c22914,21563675],[0x101302001500f009,0x302d03100102b,0xf09c3401491087]])) (TN (
  TL [[0x102601602100e00d,20,62310733],[0x102000800400e009,0x100b00201401100a,21],[0x100f00700800e026,0x1016022025012009,0xd00a003,0xedbe4503b6da02],[0x100e00d007001009,0x104102602b03f025,66],[0x104302c02400100e,0xd00602600704b],[0x100e025026016009,258091,0x503835413f38d3],[0x1024007006008009,0x2500a003010],[0x102c002024025009,0x100f02102000103f,0xb00a00c011,0x4fce10c3ac4840,0x503a518140e045,0x503812813f3848,62318675]]) (
  TL [[0x100501401200d008,10,0x52906043b20940,0x529260c3d16883,0x54546201518987,0xf462338150884e,0x546634c3d1b910],[0x1200503900a009,0x51962043ada840,0xef722083d1c981,0xf47a5183d0b085,0xf43e21c3d00986,0x54205201507947,0x5468730150894c,0xf46273c150894f,64100498],[0xf00b00a015,0xec8a500151b040,0xf44a50c1513843,0x546e11c3d15044,0x5472120151c147,0xf4821383d1a9cc],[0x2101300f00a,0x547e10813c7040,0x53961181520142],[0x101301400f005009,0x100a01500c020012,12290],[0x100b00f015001014,0x21012011],[0x101400f01300500a,18,20947264],[0x103100901000100d,0x7006026,0xf3c08083cd79c1,22020241]]))) (TN (TN (TN (
  TL [[0x100100a01300b00f,0xc003011002005,0xeb1a5001399040,0x4e7e008139e941,0xeb9a50c3ade843,0xeb605103acd044,0x4e6e5143ae3085,0x4e645183ae3886,0xeb361201399007,0xeb801243ad6948,0x4e645283ae8149,0xebca530139914b,0xebfa5343af81cc,0xec1253c3b0384f,0xec185403b03050,0xec1c1481399151,0xec0054c3b08952,0xebda6503af4154],[0x100d00b007006009,0x103101a01002b020,0x100f00501902d,0x223583ae510c,0x1075c00060d7,20787480],[0x100300900e00b007,0x801700d006,0xff67603b00a02],[0x100d00800e007009,45062,0xec1c80803ec982,0xec1a81003ec984,0x4f4685c13d2216,0x4f5286813d2a18,0x4f548803af921b,61835811],[0x100600a003008007,0x903900400b,0xec2280803e91c2],[0x100700502400600e,0x100101602b009008,0x3a004012003011,0x4f6243413d808d,0xec2a43813d908e,20814289],[0x1024007001008009,0x100203b00e005006,0x2503a012,0x4f6a43813da10d],[0x100e01600d009007,0x102503c001026018,0x302001d03d012,0x4f5e60813db8c1,0x4f706103b0ba02,0x3e55013dca04,0x1e35400081d4]]) (
  TL [[0x101700d02b007009,0x100a02d010008003,0xb01200400c01a,0x3276c3d67106],[0x100a00600900e003,0x1000b00100d,0xf9126203ce8a02,0xf8aa66c3e46a08],[0x100a00d007003009,4110,0x54be6383b83203,4184145],[0xc00a00e009,0xf8bc84c157e212,65235483],[0x200300a00e009,0x554883c157ea0e,22540819],[0x100900a003002001,0x1002100d,22546510],[0x102100a00e003001,53250,0xf96a348158204d],[0x2901100e00a009,0xf95a60413d5040,0xf9626183e5b085,0xf85073c3d5d887]])) (
  TL [[0x2100a001003],[0x2100a003,20738112],[0x101001901500f00d,0x102b00501600e02d,9,0xf0ac41814dd086,0x104412403ea808,0x53162540411012,63080725],[0x100900f010008004,0x101500b001002029,24,0xf25a4503c99113],[0x101501d00e00f00d,0xa022053,63555864],[0x101501001900f00d,0x902201600e02d,0xf0bc41814c5886,0x104412403ea808,0x53162540411012,0xf26e2603c2c915],[0x101501d00e00f00d,0xa022053,0xf2724603c9f915],[0x101501302000f009,0x101102d00200a02b,12,0xf288730147e148]])) (TN (
  TL [[0x1002004003006009,0x4200d010008,0xeed2238144798d,62638360],[0x1002015003009006,15,0x511e5383bb688c,62638291],[0x4700d007003009,0xeeca4283bbf203,62654862],[0x1500400800900d,0xef0a2541448891,62671125],[0x1041010002003001,53315,0x50c4710144a1c1,0x512c348144a9c5],[0x100901000a00d001,0x700602600e,0x4e782443b90203],[0x100d003010007009,14,0xef1a8103b90a00,0x512c8243ba4a05,0xeeca838144c20a,62687759],[0x100d009008007003,0xf010022012005,0x513260403ec941,0x5136804144d1c1,0x513470803ec942,21287110]]) (
  TL [[0x100d00e007009003,0x102100100c00a010,15,0x550460c03ec143,0xf60c80c15419c3,0x54cc4281541189,0x4e8c240146e88e],[0x100e00b00700300d,0x1f00a00f,64510467],[0x100100a00400800d,33615893,0x55022501514091],[0x101400300f01e009,0xd026023008034],[0x103103001b01a00f,0x1011013005015001,12,0x4fd25001399040,0x550e50813a0842,0x550a110152b843,0x5514218141f885,0x550e51c13f4847,0x550e1241545848,0x551a140154604f,64516178],[0x100704e03400e009,8,64514335],[0x102100f00800400e,0x201503b034,22321282],[0x100a00c00800400e,0x101400102100f002,0xb003011015]])))) (TN (TN (TN (TN (
  TL [[0x102100a01000f00d,34,0xeb4a7081399142,0x4ee670c13b90c3,0x4eea61813ba0c4,0xeb5614813bb147,61671828],[0x100d00500800e007,0xf00602f00b009,0xeb584843ad6a02],[0x1012011007006001,53264,0x4ef671413a59c4,0x4efa13813be04b,20705361],[0x1002007006008001,0xb005004003,0xeb6835413bf9c6],[0x100a00c00d008005,18,0x4f0070c13a39c2,0xeb6a14413c0986,20713618],[0x1008002007006005,0xb030004003,20718085],[0x100e001005003006,0x1016009007008023,0xd010012022,0x10f071c04231c6,0x4ef88283adca09,0x4f0a84013c320f],[0x100300d00100e006,0x9007008010,0x4efc8243adea03,0xeb6882c3ae0a0a]]) (
  TL [[0x100c008004009006,0x101200200100f007,53281,0xeaba80813c8182,22481288],[0x100f00c00800400e,0x1012006021030034,0xd010007,0xfbe51803ef944,0xfb253003ec94a],[0x100d00700f00c001,0x100300201300600a,65554],[0x100300401400f00e,0xa030012007015,22489365],[0x100e00d00700a003,11,0x55d08241403203],[0x100904300a006003,0x101d001016008026,14,0xf90260804d1141,0xebf231c1574a02,0xf8f28203e3a988],[0x100e00d00a007003,266251,22499843],[0x100e007008009006,0x1002010001025024,0xa00f03e,0x503a240140e88b,62073104]])) (
  TL [[0x100203402d008004,0x101101401300100a,45059,0x511010413e2140,0x4f881083bba881,0x52dc1101477843,0xf1202243c17045,0x52ec1383c571cc,0x52ec14414bc84f,0x52f214c14bc852],[0x100302800f00d009,143390,0x52f884c14bd88a],[0x102100a00f00d009,155726,0x513451814ab082,0x513412014be847,0xf16a62c14bf088,0x52fe34814be18c,21758356],[0x102f00900d007016,0xa01e00303100f,0xf1628481494884,21760281],[0x1d01900d008,0x530e4403c5e10c,0xf1824543c5e914,0x531446c3c63896],[0x101001901500f00d,0x102201600e00902d,40,0xfaa02014c5886,0x530a2540407049,0xf1962603c2c915],[0x101302801500f009,0xa00302d021001,0xeff210c139e840,0x521621c14c2847,0x531833c3bcb848,0x531a34014be1cf,21772692],[0x102f00700902e008,0xa017012010,0xf19a47c3c6491c]])) (TN (
  TL [[0x100504c00a00e010,0x104300b00100400f,0x1102703d,0x509680813e19c1,62425366],[0x102200700601d01a,0x103503100100902b,0x1401100b00d005,0x509a34013d998c,0xee2a44414270d1,0xee3245414278d5,0x666014280d8,0x8668000909a],[0x1043041010003001,73741,0xee4071414289c1],[0x101000a003002001,0xd043041021,62458066],[0x101000800e005004,0x1011002035006014,58,0xee524503b92910],[0x100600a00900d001,65543,0x50a624414291c1],[0x101900d007001009,0x101001f022026006,0x1800a00c012008,0x50a862003ea808,0xee60450142a894,0xee62454142a895,0x86680001998],[0x103900a009,0xee442143ac8840,0xee726183b9a946,0x50ae51c3b89887,0xee7a5303b86948,0xee8253c142c1cc,62538191]]) (
  TL [[0x101700b00600300e,0x10026020,0xf50a66c3d42203],[0x101000700900300e,73745,0x54cc42414baa04,0xf512828153398a],[0x101200600d00400e,0x1f02901b008,0xfee63803fb98c,0x10083743d4291c,64252189],[0x100304401000e009,0x101600801e004001,0x2000a00f01f027,0x54d480c1534a02],[0x100d00e044006003,0x2002201f005,0xec7680415359c1,0xf36680815359c2,4233543],[0x3900e00600300d,64266754],[0x1005010006009003,0x102000a008040044,0x2300e012,0xf5368043d4b9c1,22159810],[0x100703900d00600e,0x1d001020031010,0xf4a26283cec202]]))) (TN (TN (
  TL [[0x102400e009006008,0x1011016005001007,0x2003a004012003,0x4f6023413d8088,0x4f6423813f990d,0x4fb47443b3090e],[0x1024007006008009,0x100201600e005001,0x2502003a012,0xecca43813fa90d],[0x102602502000e009,86031,0xecd243c13e48cf,0xecda44013f60d0,20955476],[0x101602002500e009,0x102703c02b02600f,0x1d03d012046044,0xfc85340409800,0xecc283413d900d,0x4ff483c13fc98f,0x4fe684813d8192,0x6e75400151d4,0xece256c13e9116],[0x102b026021016009,0x3701e01d03800c,0x4ff88403b32a0d,0xecea45c13faa12,4319578],[0x102b00e016020009,155663,62105876],[0xf02102000e009],[0x102c00d00800e009,0x2500f03e03b,0xece235813fc215,0xecf246403eb8d9]]) (
  TL [[0x101300f015005009,12325,0xf34230c1488843,0x53c861814f19c4,0x53ca5243cd2987,0xf352330148884c,0x53ce73414f30cd],[0x100f015008005009,0x2500a03d,0xf35a62014f1a04,0x4f9662c3bf6949,21971216],[0x101400d01200e001,0x1025006007003010,155657,0xf35e7183cd3a03,0xfbe03c040980e,0x102604814f48cf,0x53d434c03ef813],[0x104400700e006009,0x1025001016003027,0x2003700f02a01f,0x53d880c3ccea02,0x2075000090d4,0x1a7540013155,137563],[0x101201601401000e,135169,21989697],[0x1024007005006009,0x102501300f015008,67235854,0x53e640c14f9083,0x4e8443814f908e],[0x1007006024009008,0x100502501301500f,0xd004012,0xf36241013ef884,0xec7243c13ef88f],[0x1024007006008009,0x201200500f015,20818192]])) (TN (
  TL [[0x104702e00d007009,0x102a01603c,21074369],[0x103900e02d017009,0xa003002,0xfcc5283be6987,0xefb074c3be89cf],[0x100a04203902d009,0x1021005013001002,0xc003011,0xeefa6103ace840,0x508a5183bc7085,0xef82520146d947,0xefc07303bec94c,21422415],[0x100d03c026007009,0xf02b02e,0xef2242413a09c1,0x5130458146e88f],[0x103400c00700e009,0xd02a00301801d,0xee6c8103be7203,0xfbe7743bada06,4239843],[0x102103c034016009,0x100f03e02f00100e,12300,0xeebe8143b9d203,0x51a24403bc0988],[0x100e00700a00d009,12300,0xee7c8103be9203,0x108025003ef990],[0x100c00800a00d009,0x1003e00e004007,0xee848103bed203,4325524]]) (
  TL [[0x100a034004008010,0x3c02701400e001,0xf4b823c14cb208,0xf66a45c3d96914],[0x100a01a00d009001,0x2027007010006,0x5402808155a1c1,0x556a2443c1ea08],[0x100602900800e004,0x4500200501b,22102147],[0x102900d01b008004,0x1500b014012,0xf6bc2180402043,0xf6c62603da9896],[0x101b029045008004,0x100502000100200a,0x30003011013,0x556c1083b2e940,0x556e1103d46843,0xf0926283d2f886,0xf69e148155b04f,64665746],[0x400800f00d009,0xfae23803ed988,0xf6c24803da111e],[0x100d00f00a003001,0x10012002013],[0x102901500f00d009,0x1026003004014012,0x1100c023008007,0xfae1303c7a98b,0x557235414eb98c,64694549]]))))) (TN (TN (TN (TN (TN (
  TL [[0xd010012003001,0x4e9e71413a71c4,20611150],[0x101401000a003001,0xd012021002,20613198],[0x101c00f00500800d,0x100101601000e015,0x301802800a01d,0x4e8661813a0180,0x4ea844413a98d1,0xeaf245413a98d5,0x8668000f89a],[0x100100200d008004,0x102901500b012005,24,61597973],[0x100700800600f009,0x102000502a01e001,0xb00c021,0x4e8480813b0982,0xeada80c13b0983,0x4ec632813b10c4],[0x102400700d008006,84037633,0xeb0245c0409817],[0x1026001007009008,0x100502b02500f00c,73744,61614595],[0x1024009007008006,0xf00502c010001,61622552]]) (
  TL [[0x100a01500e008004,0xb01401200d,0x55aa21803ed943,64538901],[0x100a00600800d004,0x201500b014,0x5592444156a110,22458648],[0x101500a004008009,167993,0xf08a6183b91085,0xf8da2483e2c9cf],[0xa00800d004,0xf8ce44c3e2c910,22460693],[0x100f020008004009,0x101100500a013015,2,0xf8e473014ef148],[0x101300a00800400e,0x103b00102100f002,50401301,22470979],[0x100a00f00400800d,233474,0xf8e4604140c140,0xf20261c3e04883,0xf8543403e07888],[0x2100300a002001]])) (
  TL [[0x100a00b007005001,0xc006003002008],[0x100701d00600e001,0x2100300d,0x4f6412c3c31201,21610706],[0x1009010012006003,0x100f00400100803e,0xd02101600a,0xf0ca808149d982,21617032],[0x100d01000600e003,0x102100a00100900b,18,0x525200803ef142,0xfbc5203c34a02,0x527a4301494988,0xefe623813a888d,0xf0da66c04a9850],[0x101001100e007003,0x100100c00a00900d,73761,0xeaf680c149f183,0xf0e2824149f189],[0x101100b00700300d,0x1200a00e,21625347],[0x101000100400a00d,167956,0xefee13413e19c7,0xf0da2503c3a891,21616789],[0x101601002100e00d,0x1501401d001,0xf0c44141478141,21635474]])) (TN (
  TL [[0x100a00500100e009,0x100301100200f024,0x2c02500b00c],[0x1024007001009008,0x100602501300f015,241678,0x506a424141a089,0x4e84438141a08e],[0x100e010001009008,0x102e01203b026040,0x2502400f00a004,0x4fda32c141c88b,0xfa6040141d10b,0x4fda340141c890,0x4fda35c141d910,0x4e82768141e117,21096923],[0x100a00100d00e009,0x102500f00b01d015,59,0x4fd223003ec80c,0x4fd224403eb811,0x507e444141f0d1,21096858],[0x100f01001500e00d,77857,21105042],[0x100d02400800e006,0x101101600100f007,0x3b004012040003,0x4f6423c13d908a,0x508435c3b0a90f,43482],[0x100e007008009006,0x102500100f010024,86018,0x503a240140e88b,62015760],[0x100300c02100900e,147457,0x508464c13a0983]]) (
  TL [[0x100200800300600f,0x10005009,0x4e8480413b0981,0x53e681c14f9187],[0x100200e008003006,0x2102203b00f005,0x549a70403ec941,0xfb251c03ef946,0xfb253015271c7,64121047],[0x101400100e010009,3,0x549e25c03ec80e,22184215],[0xd00e006003009,0xf4aa8083d28982,22186381],[0x102600900d007003,0x4b00e020,64125071],[0x1402901000900d,0xf4b22443c10a0a,64153880],[0x100a00700900e006,3,0xf3cc8103d31203,0x544e83015019cc,22190606],[0x100600400800900e,0x102b016005010044,12306,0xf4ca80403eb1c1,0xf3d284403eb191]]))) (TN (TN (
  TL [[0x102602100f00e009,151584,0xec5275813ea0cf],[0x103f00f02100e009,0x2601500a,0x4faa33013ba880,0xec5a53c13eb0cd,20873620],[0x100100e015009008,0x2b00f01f004,0xec6445013eb90a,0xec6a4743b1611c],[0x100100902400e008,0x1003011005006007,0x2b03a004012,0x4f6423413d9088,0x4f6423813ec90d,0x4fb47443b1c90e],[0x103f03b02b005009,0xc01200a,0x4fb611413c0880,0x4fba72c13ee0cb,0x4f8613813ef1cc,0xec8253c3b200ce,62011538],[0x100700100900e008,0x100500f026006024,0xb00401f003018,0x40460000c9d1],[0x1008007005006009,0x100201600e001024,0x2503a012,0xec9243813f110d],[0x102700700e006009,0x1024001016003020,0x1203700f02a02b,0x4f6460813b10c1,0x4f6460c3b1ca02,0x4ec631c13eca03,0x4c55400081d4,0x8656c00069d5]]) (
  TL [[0x103100d02b00e007,0x101201a005009016,0x1900b02f,0xf1444181494884,0xef0622403f6808,0xf2de24c3c9020e,0xf2cc4643cb9913],[0x102f02900800900e,0x100300b007010016,13,0xf248854044f981],[0x102901901800900d,0x1002008010022001,0x400300a00c00e,0x53a445414e8914],[0x100b00900e00800d,0xa01600f007003,0xf2ea48014e991e],[0x100902900e00d008,0x1503b007,0xf0da2100505141,0xf0062203c62985,0xf2a24643c80212,0xf2fa4683cbc8da],[0x1009016012007008,0x100502b01402e003,0xf00d03e00400e,0xf30224c149d884,63711507],[0x101d00f01500e00d,0x1005007026023009,0x301102800a,0xf31245414eb0d5,0x53ae6683c7a999],[0x100800d007006004,2,0xf31a47c3ca491c]])) (TN (
  TL [[0x1021002010003001,62,21354573],[0x100d016009007003,0x3e00c021,0x517a710145f0c1,0x517c714145f8c5],[0x100a002044042009,0x101100f014013001,0xb00c003,0xeee26101460040,0x518451c1460946,0xef625203bd6987,0x51885281461949,0x518c538146294c,0xef6a344146294f,0x518c5501464153],[0x100504500a00900d,0xf01003700100c,0x519641413e19c1],[0x101200500a00d009,0x1004100c,0x519a7041466141,0x519631414671c3,0x515252c1446987,0xef72344146784e,21397650],[0x100e016010009008,0x2a04100a023,0xef5c80414159c1,0x51986441447189],[0x100800900e00d010,0x102302100f00a005,0x1f045016,0xef6480403e99c1,0x102427803f98d1],[0x100a00e01f023009,0x1600d003,0xee288143bdb201,0x51a284c1468211,4231509]]) (
  TL [[0x104400800400e00a,0x3400f02b009016,0x553c20813cc081,0xf62e83c3d8d20e,0xf63a84c3d90a12],[0x100f020008004009,0x1100a002013015,0xf64c7301494148],[0x101504400800f004,0x1302101e,0xf64c6043b28940,0xf65a20c3d94843,0xf6223403c20987],[0x2100300a002001],[0x100202900800e004,0xb005015006010,0xf6324503d91113],[0x105202201500900d,83,0xf63e4543d8208c],[0x103002101300f00e,0x100301103b001015,0xa00200c,22323523],[0x102005301300f00d,8213,0xf0906043b2a940,0xf16261c1551047,0xf66e2203d99848,0xf6761403d44049,0xf6821483d9f0d0,22354130]])))) (TN (TN (TN (TN (
  TL [[0x100d002007008001,65542,0xebba1483aec851,61802706],[0x100200d007008006,0xb00400300f,0x4e784143af2a02,0xebbe4483aec90c],[0x100a02900d009008,6,0xebda8083af49c2,0xebe22643af110c],[0x100a002008007006,0xb005004003001],[0x1011010007006008,61451,0x4e6471813c81c4],[0x1200f00c008004],[0x100a00c00f008004,0x1005001002012013,3,0x4f201083ac2940,0x4e6e51413cd943,0x4e6452813c8148,61843795],[0x102d02e007006008,0xf00b011009]]) (
  TL [[0x101a00f007006009,0x101002b008002015,18,62556436],[0x101900900b00e007,0x101002b00d00f015,0x300a012022,0xf90a4181577886,0x55e023003f6808,0x4fcc4541577895],[0x101301500b00e009,0x103003b02802000f,0x2d03102b,0xedc280003ec800,0x4e7e20c03ec803,0x4e6422003ec808,0xfb20483e181cf,0x4e64348139f892,0x15245643ab0912,65104283],[0x1700f00900e00b,0x4e6480803ec982,0xfb276003ec989,4114851],[0x100e00700b006009,0x100a003002001010,0xd00f021,0xeac2808139f982,0xf87266c139f988],[0x100d00b00e007009,0x1023003031013015,0x2d05303800f,0xf91a4103e44884,0x55ea22803f6808,0xf9262483c2420f,0xf53a24c3e4b912,0xf86266c3ce8913],[0x101002d01500b009,0xa039008,0x113e52403f2049,0xf93444c157b1ce,62400788],[0xc00e009,0xf3fc8443d4fa10,0xf87a8583e48a15]])) (
  TL [[0x1500a008009,0x52b810c14c3982,0x523e61c3c22986,0xf1f273c147f948,63461522],[86026,0x4fa05003ad0840,0x52ca10814cd141,0xf21a51414c0142,0x520a5183bd3846,0xf22e2303c88949],[0x1500400a008009,0xf1b42143c1c843,0xf2325183c75105,0xf14e21c3c8e986,0xf2425303c62948,0xf2122483c7e9cf,63482130],[0x1201400500a,0x519410413e8940,0x524251414c5141],[0x101900b01500e00d,0x102b00502d01000f,9,0xf0e441814cf086,0x533c25403f6808,61595925],[0x100400300a008009,0x1e01600e,0x5340848146ca0e],[0x29006009008004,63514904],[0x100a021003002001,53264,0x534e72814d31c9,0x535213814d404d]])) (TN (
  TL [[0x100600d007001009,0x100a00802601d01a,73730,0xeea24543ba6911],[0x101400a00e003001,53250,0xeeaa348143284d],[0x100901003700a00d,0x304d00100e],[0x100902d01c00d008,0x101503b01001d00e,0x1200b00a005001,0x50d44541434911,0x86680001998],[0x503702800e00a,0xeeb25043aca840,0xeeac2143bae981,0xeec873c3ba5887],[0x100a01200d008004,0x100201500b02d001,20,0x50da4443bb0910,21197077],[0x100f015020005009,0x101100200a00b013,176140,0x50e031014378c3,0x4f965241438948],[0x100b00f015013001,33,0x50e650c1439142,0x50ea11c143a046,0x50ee530143b04c]]) (
  TL [[0x100400a00900e00d,0x301000b008006,0x542e80c3d58a02],[0x100403900e00d009,0x100600a01001f008,64,0xf54a7083cdd9c1,0xf40a80c3d5aa02,0xf4fa2383c1c98b,0xf5824640406011],[0x101000d00e006003,0x100803e04301d005,0x2002600a00f,0xf58e80414f7181,0xf592364153b0c5],[0x101000e007009003,0x1d01800a00d,0xf5922443d66a09],[0x1012014020010009,38,0xef2231c3ae48c6,0x54ce52c153b8ca,64391636],[0x20011012014,0xf5125143d3d845,0x50981203d6b846,0xf5b21243c50948,0xf59a52c3d5e84b,0xf5c27383d6e84d],[0xa01400e00d,0xf46c8083d079c2,0xf5a26203c00947,0xf4fe12c3d70a08,0xf5ca1383c5298d,0xf5822403d7488e,64448593],[0x101004c00400800d,0x1f04300a,0xf5e680403ed9c1,0x101827003ea9c2,0xf5ca478041f89d]]))) (TN (TN (
  TL [[0x2102001300f00a,0x4fc610813b3040,21006406],[0x2102001300f00a,0x4fcc10813c7040,21008454],[0x101400900800e004,0x201500b012006,62187797],[0x102100c02000e009,69647],[0x100700f00800e009,0x2500d012029,0xed4445003eb8d4],[0x102400700d009001,0x100e02601002b006,0x202703f02c025,0xec4282413e9203,0x674c001e0d3,0x8635400208d4],[0x100102502400e009,0x3f02c01600502b,0xfc80040409840,0xfc85400403007,0x4f6434803fb951,0xecf435013d90d3,0xecf83543b4a9d4,0x110056c3b4b9d5],[0x100700d006008024,0xf004012025,0x4f6422813ec084,0xfee04403f2010,0xed4e35c3b528d5,0xed563683b548d9,4137051]]) (
  TL [[0x1012014005008009,0xc03000a,0x53fe20814c5181,0xf3b411413ee982,0xf3ba6241490987,0xf3aa3443cf08ce],[0x1014010012003001,13,0xf3c07143cd39c1,22020174],[0x100800e044006003,0xd02b00101f,0xf35680413d91c1,0xf34680813d91c2,0x102651c3ced9c6,0x10a2544042314c],[0x101003900600300e,0xd02b001,0xf3c88183cec202],[0x100a00401000e001,0x100704b00604300d,69671,0x4fc880813e19c1,0x54062541432890,63908118],[0x100601a00100d009,0x102602201001d007,0x301100b00a008,0xfa41303cf5887,0x540c34013ed18c,0xf3da44414ff0d1,0xf3e245414ff0d5,0x8668000909a],[0x104304400d007003,0x1200f005,0x54107041503941,0x541471015048c4,0x4f6451815059c5,0xf3d25343c14949,22044881],[0x101401000a003001,0xd043002,0xf3ea348143184d]])) (TN (
  TL [[0x101000700d001019,0x102601f018031009,0x1200e008022006,0x4fcc45000051d3,0x666013f3115,8602],[0x100502001f006003,0x101002200f008023,53262,0x51ca60403eb141,0x51ce80414761c1,0x4f0c60803eb142,0x51da80814761c2,0x106e51814770c5,0x106e54403eb150,0x106e55403eb154,0xefea56c3bf88d9],[0x100e00101900800d,0x101c016028010009,98339,0x106e2401478201,0xeffa4743bfc919],[0x102001f00e006003,11,0x51e670414360c1,0x51e831413f31c3,0x503e54c14361c5,21471444],[0x1020018007003009,0xe012010,0xefe22383bb2908,0x51e84600419011,62917083],[0x101f00100400900d,0x100302300e019008,98320,0xefea24003ea9c1,0xf00a474140f91c,62916894],[0x101400100d008004,86039,0xf018450147a906,0x51f02583c06915,21483798],[0x101500f004008009,0x302e001020,21485703]]) (
  TL [[0x100d01b029008004,0x101401200500601f,0x1800201500b,0xf6324543dbe911],[0x100d003002008006,0x104102204d044005,274448,0x4fb06040409941,0xecc280413d91c1,0x4f647080409942,0x4fb061c0409947,0x10265203aea908,0xf7063643dc08d8,4337755],[0x101e00200300600d,339982,0xf710808155d9c2,0xf71a8203dc49c8,0xf70223c041994d,0x10f0540042b850,0xf72235c042b954,64792793],[0x100d008009007003,0x53047004,0xf6d67040444941,0x514070c03ec143,0xf6ec8143db6985,0xf73a5383dcc9c9,0xf70623c3dd098e,0xf7223543d74090,22112474],[0x1008003002009006,0x100103b04100d004,118855,0xf31a6100444941,0xf6e26143c97204,0xf74a6283dbd205,0x545a63c3dd4a0a,0xee424583dca8d5],[0x100b00300200600d,0x4101700e043,0xf7008183d8e204,0x545a35c03f9010],[0x100701002400d001,0x100303c002027025,0x6043041,0xf75e714141b203,0xf1ba8243dd99c6,0xfbe03c03fb80e,0xfbe04403f9010,0xfbe04c03fb812,0xfbe05403f9014,0xfee06003fb857,0xf7723643dda859],[0x1025024020005009,0x100a00c01100f002,155659,0x55825281560149,20887892]]))))))
noncomputable def s25_h9 (i : Nat) : List Nat := s25_hT9.get [] i
noncomputable def s25_chk9 (j : Nat) : Bool := stOKF false s25_T s25_t 8 483 s25_st8 (s25_st9 j) (s25_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_0 : sp s25_chk9 12 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_1 : sp s25_chk9 12 12 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_2 : sp s25_chk9 12 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_3 : sp s25_chk9 12 36 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_4 : sp s25_chk9 12 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_5 : sp s25_chk9 12 60 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_6 : sp s25_chk9 12 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_7 : sp s25_chk9 12 84 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_8 : sp s25_chk9 12 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_9 : sp s25_chk9 12 108 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_10 : sp s25_chk9 12 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_11 : sp s25_chk9 12 132 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_12 : sp s25_chk9 12 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_13 : sp s25_chk9 12 156 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_14 : sp s25_chk9 12 168 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_15 : sp s25_chk9 12 180 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_16 : sp s25_chk9 12 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_17 : sp s25_chk9 12 204 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_18 : sp s25_chk9 12 216 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_19 : sp s25_chk9 12 228 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_20 : sp s25_chk9 12 240 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_21 : sp s25_chk9 12 252 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_22 : sp s25_chk9 12 264 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_23 : sp s25_chk9 12 276 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_24 : sp s25_chk9 12 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_25 : sp s25_chk9 12 300 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_26 : sp s25_chk9 12 312 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_27 : sp s25_chk9 12 324 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_28 : sp s25_chk9 12 336 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_29 : sp s25_chk9 12 348 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_30 : sp s25_chk9 12 360 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_31 : sp s25_chk9 12 372 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_32 : sp s25_chk9 12 384 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_33 : sp s25_chk9 12 396 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_34 : sp s25_chk9 12 408 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_35 : sp s25_chk9 12 420 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_36 : sp s25_chk9 12 432 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_37 : sp s25_chk9 12 444 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_38 : sp s25_chk9 12 456 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_39 : sp s25_chk9 12 468 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_40 : sp s25_chk9 12 480 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_41 : sp s25_chk9 12 492 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_42 : sp s25_chk9 12 504 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_43 : sp s25_chk9 12 516 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_44 : sp s25_chk9 12 528 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_45 : sp s25_chk9 12 540 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_46 : sp s25_chk9 12 552 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_47 : sp s25_chk9 12 564 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_48 : sp s25_chk9 12 576 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C9_49 : sp s25_chk9 7 588 := span_ok (by decide +kernel)
theorem s25_C9 : sp s25_chk9 595 0 := (range_split s25_C9_0 (range_split s25_C9_1 (range_split s25_C9_2 (range_split s25_C9_3 (range_split s25_C9_4 (range_split s25_C9_5 (range_split s25_C9_6 (range_split s25_C9_7 (range_split s25_C9_8 (range_split s25_C9_9 (range_split s25_C9_10 (range_split s25_C9_11 (range_split s25_C9_12 (range_split s25_C9_13 (range_split s25_C9_14 (range_split s25_C9_15 (range_split s25_C9_16 (range_split s25_C9_17 (range_split s25_C9_18 (range_split s25_C9_19 (range_split s25_C9_20 (range_split s25_C9_21 (range_split s25_C9_22 (range_split s25_C9_23 (range_split s25_C9_24 (range_split s25_C9_25 (range_split s25_C9_26 (range_split s25_C9_27 (range_split s25_C9_28 (range_split s25_C9_29 (range_split s25_C9_30 (range_split s25_C9_31 (range_split s25_C9_32 (range_split s25_C9_33 (range_split s25_C9_34 (range_split s25_C9_35 (range_split s25_C9_36 (range_split s25_C9_37 (range_split s25_C9_38 (range_split s25_C9_39 (range_split s25_C9_40 (range_split s25_C9_41 (range_split s25_C9_42 (range_split s25_C9_43 (range_split s25_C9_44 (range_split s25_C9_45 (range_split s25_C9_46 (range_split s25_C9_47 (range_split s25_C9_48 s25_C9_49)))))))))))))))))))))))))))))))))))))))))))))))))
theorem s25_I9 : LevelNF false s25_T 9 595 s25_st9 := levelStepF s25_B s25_W s25_I8 s25_C9
noncomputable def s25_stT10 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x3002001006120,0x14005004),(0x4003002001120,81925),(0x99003002001006,0x14005004),(0x4099003002001,81925),(0x300d002001006,0x14005004),(0x3002001007006,0x14005004),(0x61003002001006,0x14005004),(0x3002001063006,0x14005004)]) (
  TL [(0x400309b002001,0x39014005),(0x4003002001095,0x1400500b),(0x4003002001095,81925),(0x400309d002001,0x1400500b),(0x4003012002001,0x1400500b),(0x4003012002001,233477),(0x4003162002001,0x39014005),(0x4003162002001,81925)])) (
  TL [(0x40030020010b1,81925),(0x4003002001063,0xb2014005),(0x4061003002001,0x140af005),(0x4061003002001,0xb2014005),(0x5004003002001,233650),(0x6100309d002001,0x14005004),(0x61003012002001,0x14005004),(0x4003198002001,81925)])) (TN (
  TL [(0x4003002001007,0x1400513f),(0x4146003002001,81925),(0x40030020011df,81925),(0x4003002001007,0x14140005),(0x4143003002001,81925),(0x40030020011e0,81925),(0x41e1003002001,81925),(0x61003002001007,0x14005004)]) (
  TL [(0xc003002001063,81925),(0x30020010ba063,0x14005004),(0x4003002001063,0x79014005),(0x3002008001063,0x14005004),(0x9003002001063,0x14005004),(0x4003002001063,0x140af005),(0x4003002001063,0x1400500b),(0x4003002001063,0x1409e005)]))) (TN (TN (TN (
  TL [(0x6100300d002001,0x14005004),(0x300d002001063,0x14005004),(0x900300d002001,0x14005004),(0x300d0a2002001,0x14005004),(0x40030a2002001,81925),(0x1a100300d002001,0x14005004),(0x41a1003002001,81925),(0x309b00d002001,0x14005004)]) (
  TL [(0x400309d002001,0xab014005),(0x40030020010c8,0x1409e005),(0x40030020010c8,81925),(0x40030020010ca,0xab014005),(0x40030020010ca,81925),(0x4003012002001,0x1409e005),(0x40031ea002001,81925),(0x43003012002001,0x14005004)])) (
  TL [(0x5004003002001,82404),(0x4003012002001,0x1400500a),(0x400309d002001,0x1400500a),(0x400309b002001,0x140ad005),(0x4061003002001,0x39014005),(0x306d002001063,0x14005004),(0x40030bc002001,81925),(0x6e003002001063,0x14005004)])) (TN (
  TL [(0x4003002001007,0x1400500a),(0x300205f001007,0x14005004),(0x4003002001007,0x140af005),(0x4003002001007,0xb2014005),(0x4003002001007,0x1400500b),(0x4003002001007,0x1409e005),(0x4b003002001007,0x14005004),(0x4003002001007,0x140a0005)]) (
  TL [(0x4009003002001,0x140af005),(0x900309d002001,0x14005004),(0x9003012002001,0x14005004),(0x40031e6002001,81925),(0x40030ee002001,0x140af005),(0x40030ee002001,81925),(0x5004003002001,82407),(0x40030ef002001,0x79014005)])))) (TN (TN (TN (TN (
  TL [(0x9003002001006,0x14005004),(0x309b002001006,0x14005004),(0x4003002001006,0x1400500b),(0x309d002001006,0x14005004),(0x4003002001006,0x1409e005),(0x3012002001006,0x14005004),(0x4003002001006,0x140a0005),(0x300d002001007,0x14005004)]) (
  TL [(0x5004003002001,82331),(0xb004003002001,0x39014005),(0x3d00309d002001,0x14005004),(0x403d003002001,81925),(0xc600309d002001,0x14005004),(0x40c6003002001,81925),(0x1e9004003002001,81925),(0x400309d002001,0x1409e005)])) (
  TL [(0x1e2004003002001,81925),(0x4003157002001,0x140ad005),(0x4003157002001,81925),(0x5004003002001,82403),(0x4003016002001,0xb2014005),(0x5004016002001,729108),(0x4003016002001,81925),(0x5004016002001,20)])) (TN (
  TL [(0x4061002001007,81925),(0x3002001063007,0x14005004),(0x4003002001007,0x1400500c),(0x30020010b0007,0x14005004),(0x4003002001007,0x140ad005),(0x4003002001007,0x79014005),(0x9003002001007,0x14005004),(0x3002055001007,0x14005004)]) (
  TL [(0x3012002001063,0x14005004),(0x4003002001063,0x179014005),(0x4b003002001063,81925),(0x4003002001063,0xab014005),(0x4003002001063,0x39014005),(0x90030020010bd,0x14005004),(0x40030020010bd,81925),(0x4009003002001,0x79014005)]))) (TN (TN (TN (
  TL [(0x400300d002001,0x1400500b),(0x309d00d002001,0x14005004),(0x400300d002001,0x1409e005),(0x301200d002001,0x14005004),(0x400300d002001,0x140a0005),(0x30ac002001007,0x14005004),(0x40030ac002001,81925),(0x40030020011de,81925)]) (
  TL [(0x4043003002001,81925),(0x4003012002001,0x14005128),(0x18b004003002001,81925),(0x4b003012002001,0x14005004),(0x4003012002001,0x140a0005),(0x40030020011dc,81925),(0x40031eb002001,81925)])) (
  TL [(0x406e002001063,81925),(0x406e003002001,81925),(0x5004003002001,41),(0x419d003002001,81925),(0x40030020011e5,81925),(0x4003002001063,0x1ad014005),(0x414a003002001,81925),(0x4003002001063,0x1400500c)])) (TN (
  TL [(0x4003002001007,0xab014005),(0x4003002001007,0x39014005),(0x61003002001063,0x14005004),(0x4061003002001,0x140ad005),(0x4003002001063,0x140ad005),(0x4061003002001,0x79014005),(0x4003002001063,0x1400500a),(0x40030020010b1,0x1400500a)]) (
  TL [(0x40030ef002001,81925),(0x4003012002001,0x1400500c),(0x400309d002001,0x1400500c),(0x400309b002001,0x140af005),(0x4009003002001,0x39014005),(0x4161003002001,81925),(0x4003199002001,81925),(0x5004003002001,82408)]))))
noncomputable def s25_st10 (i : Nat) : List Nat := getW swAt (s25_stT10.get (0,0) i)
noncomputable def s25_hT10 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x100f008007005001,13,0xea6c8103a999c4,0xea7e8143a9d1c5,0xea82818138d1c6,0xea8a824138d9c9,0x4e4272c138e9ca,0xea9216413911cc],[0x100501500f013001,12298,0xeaa68103aa7203,0x4e525183aaaa05,0x4e585241395148,0x4e5a534139594c,0x4e5c5483aac852],[0x1005006008007001,3,0xea8a408138d8c2,0x4e24314138b8c4,0x4e623183aae9c5,0xeac27181399146,0x4e6c624139a947,0x4e70638139b94c,0xead074c1399151,0x4e641543ab61d4,0x4e7235813999d5,0xeadc35c139d1d6,0x4e64160139d9d7,0x4e7c7603aba0d8,0x4e7e1683abb859,20549723],[0x15014003002,0xeaf2500139c040,0xeb022083abe881,0xeb0a51013a3844,0xeb1a5143ac5045,0xeb2e21c3ac9886,0x4ea452413a3849,0xeb32528139884a,0xeb3a5501398854],[0x21005020001,0x4e6a50c13948c3,0x4e4c3103abc9c3,0xeaf671013aa944,0x4eae51413ab0c5,0x4eb03183abd1c5,0xeaf871813ac946,0x4eb4328139b1c9,0x4eb833013ad9cb,0x4ebc73c13ae8ce,0x4ec074413af8d0,0xeb42348139a852,0x4eaa14c13b21d2,0x4eca74c3ad18d3,0xeb4435013ab854,0x4eb215413b31d4,0x4ece7543ad20d5,0xeb4a55813aa856,0xeb5a55c3ad4857,0x4ed05603ad8858,0x4ed25643ad9059,0xeb5e5683ad585a,0xeb4c56c13ac85b],[0x100600d00700f001,0x10003002013,0xeafa80c3ac0a00,0x4e6871813b51c5,0xeb6e72813b59c8,0x4e347303add1cb,0x4e8c15013b0853,61728857],[0x1020006007001008,0x5015003002013,0x4e4831413938c4,0x4e7a5183ac31c5,0x4e6c71c3ace1c6,0x4e7a54413b218e,0x4e7a1543ae21d3,0x4ede7583ae38d6,0x4ee075c3ae50d7,0x4ee2260139e858,0xeba84603ae80d8,0xebae16413bb9d8,0x4ef016c139f85a],[0x1011003007006001,0x1400d010012,0xeb228103acaa00,0x4ef27183ac49c5,0xebb282013bd1c8,0xebc88243aee9c9,0xebd073013c19cb,0xebd214813ad1cd,0xebda16013c3855,61835481]]) (
  TL [[0x101d01201501400f,10,0xee425003b02840,0xf4166103e76981,0xf9fc2183e7d046,0xf9de61c14ed186,0xf9f81303d0498b,0x55666303e8008c],[0x101400d003006002,21,0xfa0250413cb8c1,0xfa125143e839c1,0xfa287183e871c5,0x4fb051c3b068c7,0xfa2a23c3d5694b,0xf99a5403e18050,0xfa323543c80051,0xfa423643e8e8d7,0xf9f216c3e928da],[0x100a014002003001,86035,0xfa525043b048c1,0xf69a6083e979c1,0xfa625103d10202,0xec223183e9a945,0xf40261c3b92946,0xf5625243d02a07,0xf7c612c3e6a94a,0xf8681343c6184c,0xf2081383e6894d,0xfa721403d5a94e,0xfa821483e9e851,0xfa9214c3ea28d2,0xfa9a5503e7e854],[0x100800301300f002,0xc014012004015,0xfaa26043b9a940,0xfaaa61c3e9c884,65689738],[0x101500301300f002,11,0xee725003b0a840,0xfa7a2103eac981,0xf5405143c77045,0xfa862283eb0187,0xf98052c3e0a04b,0xfacc35c3eb11d0,0xfada66c3eb60d9],[40981,0xee7a5003b0c840,0xf4525083eb8941,0xf98250c3e0a843,0xf4326103c63044,0xfa8c2143e8f045,0xfaf26183eba946,0xf90a51c3e15887,0xf5425203c79848,0xfa381283df4049,0xfada53c3ebe94c,0xfaca1483ec09cf,0xfb1214c3ec2892],[0x100f00401500800a,20,0xfb1a6043ba0940,0xf9ca50c3e1a843,0xfb2261c3e91086,0xfa502303d62949,0xfb324403ecb9ce,0xfb162583ece9d2,22462616],[0x301300a00f,0x4eba500156c840,0xf87210c3ed0981,0xf194110156d943,0x55ba1203ed2986,0x55bc1243d64948,0xfad61483ed49cf]])) (
  TL [[0x101300a014001003,21,0x4ef45043cc88c1,0x526c5103b419c1,0x4ef4518149b945,0xf12231c3b3a9c6,0xf32c328149b149,0xf22e12c149b94a,0xf2b01343c1d84c,0x526e138149c94d,0xf332140149d14e,0xf3421483cce851,0x526e1503cd2853,63785300],[0x101500a01000e00d,0x102100301d014001,73745,0x528660414a10c1,0x528a5083cd6a01,0xf36270814a1982,0x52a43103cdc202,0x52a631814a1985,0xf23252014aa186,0x52863303cdc989,0x4fcc6303cca90c,0xf0982403ca584d,0xf37a25414a2855,0xf38245414a18d5,0x52863603ce28d6,0x52da6683ce4999],[0x100a03402d008004,0x1013021020014002,86019,0x511010413e2140,0x51de10c3c26881,0x4f8811414b7044,0xf29c11814b7885,0xf37822814b8088,0x52ec1443ce71ce,0x52f005014bb9d2,0x52ec1543ce8914,0xf3b035414bd095,0x52f21583cee115,0xf3be25c14bc857,0x530476c14bc858],[0x102d02801c019015,0x300a021020002,0xecf2500139e840,0xf23210c1448081,0x53061183c3b044,0x530a12014c2086,0xf0ee1241485888,0x530c22c3c8e04a,0xf3ca3443cf21ce,0x52863483cf4911,0xf3dc14c14c71d2,0xf3d02503cf90d3,0x530a1543cf6114,0xf3f03543cfa895,0xf3fc1583cfc915,0xf3e62603cf7858,0x53142683cf0999,21762458],[10,0xed125003ae0840,0xf3c25043c5e841,0xf39e5083ce4842,0xf2d25183cb3846,0xf25651c3c41847,0xf4104283d0208a,0xf41a52c3d0484b,0xf42a4343d0888d,0xf43a4503d0d88f],[0x1013008003009002,0x400c02000f015,0xf34e22414ce987],[0x1015013003009002,0xb02000f,0xf44861c139e840,0x52ec52c3cd1889,0xf44c35c14cf9d0,64047515],[0x1500f013003,0x4fe45003ae2840,0x50e651014d0844,0x534652414d1049,64025100]])) (TN (
  TL [[0x100f00d013001003,21,0xef7c7143bc09c1,0x508e52c13d7947,0x5092140142408f,0xef8235c1425150,62793945],[0x15014003002,0xecca5003ada840,0xef9c5103be4882,0xefaa5143be9045,0xefbe21c3bed886,0xefd01283bf0949,0xefe03383bf614a,62884180],[0x100c00f014013001,0xa003012015,0x4eb05183bfa9c1],[0x100f013010001009,0x300200a015,0xef7c70c3bc29c1,0x500262c3bfc988,0x50b8538142d84e,0x50bc240142e98f,0xeffa2581418990,62916759],[0x15014003002,0xecd25003adc840,0xf0122083c02881,0xf01c1141430144,0xf02e21c3c08945,0xf0381281434149,0xf0483383c0e94a,62990676],[0x100b00f015013001,40963,0xf05a8043c161c1,0xf06e8103c19203,0x50e452013ac146,0x50e81301439949,0x50ea134143f94c,0x50ec148144014d,21215570],[0x1400f003015002,0x51045001440840,0x51085101441844,0x510c5241442849],[0x1009013003002001,61461,0x510e7143bca9c1,0x51105403c1c88e,21252311]]) (
  TL [[0x20014001003,0xf62a6083d6c941,0xf28a7243db6945,0xf72e130152604b,0xf1501383dcc94d,0xf73a1443cdc94e,0xf74a5503dd0853],[0x100300a00600e001,0x4b01400d007043,0x4fc27083dc4a00,0xf68c80c3d911c3,0x506c7203dc3206,0xf64272c3dc2a0a,0xf7522603da2a0b,64835801],[0x102001d01000100d,0x1201100300a015,0x53d6504152a0c1,0x53fc508152a9c1,0xf64a7081500982,0x54ac3103da6202,0x54ae5343dd784d,0x53d6144152c050,0x4fcc6443dda091,0x53fc15414ff054,0xf7723583dda895,21555610],[0x1001043044027003,0x12011005013,0xf77a60413d9141,0xf7828043ddf9c1,0x54c070813d9142,0xf65680c3d81983,0x54c471415308c5,0xf6fe7183db9946,0x53de61c1488947,0x4f645203af4848,0xf29252c152618a,0xf60263c3dd794c,0xf6e25403d94a0f,0x4fc63443dbe9d0,0x54bc64815319d1,0xf2965543dd6954,0xf78e3643de28d8,64899419],[0x101400100e006003,0x1201502101f,0x50f431413940c1,0xf70871815329c5,0xf29a52c3de6909,0x54bc234152b94c,0xf7aa3643de88d8,64932187],[0x100100a01001400e,0x11003021012,0x541a7083d70a01,0x51de5203d9f202,0x4fc662c3dcc989,0x54d01503dd684d,0x53da36c3dee894,21719515],[0x101200d006014003,1,0xf7207183d759c1,0xf7c223c13d9147,0xf7ca3541404851,22241498],[0x1001010014006003,73738,0x4fce51c3d7b9c1,0x54da1443df4890,22245595]]))) (TN (TN (TN (
  TL [[0x1026025024009020,0x1500201302b,0x4f7e224139b0c0,0x4f8852c3b3b909,0xecfa4343b3c94c,0xed0e33c3b4090e,0xed1874c13e70d0,0xed1c35c13e90d6,0xed304603b4a0d8,62179675],[0x100302002b00100e,0x12011021,0x4eb030c13930c1,0x4fa460c13d9143,0xed4880c3b4e9c3,0xed4c71413f08c5,0xed5871813ac0c6,0x4f6413813ad0c7,0xed5a34813d9052,0xed6235413f19d4,0x4f6455813f31d5,0x4fd056013f3957,0xed7256c3b5a8d9],[0x102502401602100e,0x1500300201303b,0x4e8251413b5883,0xed7a43413f4946,0x4fdc33c3b6090e,0x4fa435813f78d0,0xed983603b630d7,62286171],[0x1021020016026009,15,0x4e52204139a840,0x4fe421c13d9044,0x4eb033c13d904a,0xeda673c13d914f,0xedac74013fa0d0,0x4fec74413ac0d1,0xedb284813fb9d2,0xedba34c13d9053,0xedc235013fd9d3,0x4ffa75413fd9d4,0x4f6455813e90d6,0xedd23603b728d7,0x4ffe56813ff159,62351707],[0x300a01501300f,0x4fe45003ad0840,0xecfa6083b40981,0x500050c3b56843,0x500251013da844,0xed7a61c3b60986,0xed0a5203b37848,0x50045243b5a049,0x50065483b78852],[0x100302402000e009,37,0xedb243413fb8cd,0x500834013f30cf,0x4fa435814028d1,0xedf435c3b7b916,0xee083603b7f117,0xee1256c3b84118],[0x1014021020003002,21,0x501c11013b2040,0x50081241402845,0xee1e43c140784a,0xee304443b89110,0xee325501402854],[0x102002500f00e009,0x1011002021003013,73748,0x4eb020813aa840,0x4eb023413ac088,0x4fe423c13e908e,0x4fcc74414099d0,0x50287503b8e8d4,0x4eb07543b8f8d5,62458203]]) (
  TL [[0x100c01400f00a003,19,0xeeb25003b1a840,0xfbca2183ee6981,0xfbd62303eee987],[0x900a003006002,0x55d650413ce8c1,0xfbe22403ef69c1],[0x101400200300a001,86035,0xfbea5043b1c8c1,0xeeba5183efc9c1,0xf1f6130157604b,0xf1f8138157684d,0xfbfa14414dc850,0xfbd214c3eff052],[0xe00700a003,0xfc0670415770c1,0xfbe62443b1e8c7],[0x101301400a001003,21,0xfc0a5043b1d8c1,0xec823183f059c1,0xf7d612c3bb0946,0xf7d81343c6784c,0xfbca1403c6804e,0xfc1c1483f06851,65996883],[0x101300300a009002,21,0xfc226043b22840,0xfc3061c3efe885,66093195],[0xf00a013003,0x55e45001578840,0x55e81241579844],[0x100f00b015013009,0xa003002,0xeee8700139f840,0xfc3261c3dfc844,0xfc482243f10049,0xf1c6128140f189,0xf96a52c3d4694a,0xfc527403f129cf,0xfc5e1583ebc1d3,0xfc6c35c3f198d6,0xfae266c3f1c959]])) (
  TL [[0x2000a003,0xf51822413d7040],[0x102101300b00e003,86036,0x50fe2043aea840,0xf5226043d46941,0xf16c1143cce884,0xf38c2183cfe945,0x50fe21c14e8146,0xf0b62243c91888,0xf52a5403cb204b,0xf4388483d4d9d0,0xf5104643d3c0d9,0xf54266c3d4e95b],[0x100c03e012014003,0xf013021016,0xf54a60413c8040,0x53a85183ccc884,21932497],[0x100f026012014009,0x205202e02000a,0xf55661c13bc040,0x53b222c14ec04b,0xf416768140998b,21942747],[0x1019029015008004,0x101302001400200a,3,0xf0ba2043b4c940,0x50aa1103c92843,0xf55c1183c94984,0xf3562203d59086,0xf3c262c3b8c988,0x53046303d5c08c,0xf4522403d081ce,0xf4c825014d91d2,0xf5722543d3a114,0xf5824543d5e8d5,0xf5462583d4f856,0xf5962603d63858],[0x100301200101400e,17,0xf5a680c3d679c3,0x4fa46203d6b9c6,0xf5b26283c82949,0x4f6413814f594c,0x4f6414814a19d1,0x53da3543d6e8d2,0x53dc56014aa1d5],[0x100a014015013020,12290,0xebb630013df840,0x53e011014f7843,0xf5c67143cd79c4,0xeb2e21813df846,0xf5ca51c3bc8986,0xf21252014fa048,0x53ea52413af849,0x53de1303c9e94a,0xf5d253c14f804d,0xf5e21483d76950,0xf5ea54c14fc952,64473428],[0x12014001003,0xf5fa7183d679c1,0x53fc53013d9147,0xf60a2383d8188d,0x528a5441404851,0xf61a3603d848d5]])) (TN (
  TL [[0x100100d016007003,0xf01402103e013,0x50b851413958c1,0x50fe3183c0f1c5,0xf12242813959c6,0xf08a2383c3a94b,0x517a364145e050,63219993],[0x1005001045041009,0x100c01201300f00a,12290,0xf1348041416001,0x50807081415942,0xefa87101424944,0x516e61c143a8c6,0xf09262413a3048,0x5192544145c0cf,0xf13a7441465191,0x51525483c50a11,0x5056550145e153,0xf1525543c52994,0xf15a2641424956,0x519256c146915a],[0x100101400a016010,0x100202100f02a013,3,0x509450c13968c1,0x50ba6103beb9c3,0x506261413968c5,0x511052014400c6,0x51385243c26988,0x517413813dd98b,0xf14a23c141584f,0x50ba3501425152,0x509415c1425056,0x51ac76c3c58897],[0x100a01000f01500d,0x3016021001,0xefa070c3bd0a01,0x4f786301448188,0xf15213c145904e,0xf1722603c5a856,0x50582683c5e999,21410202],[0x100d013003006002,16863247,0xf04c7143bd29c1,0x508e52c13d7947,0x50921403c6088f,0xf18a35c1425150,63326425],[0x1013009003006002,0x100f00a010,0xf19a2403bd49c1],[0x100103c047003009,0x101101300f00a00c,2,0xef1a5043aac8c1,0xf1a260c3bd69c1,0xf1b480c3c6b1c3,0xefdc8103be0984,0xf0468143bfe985,0xeb7a11c143b0c6,0xf1ba6243c2c988,0x51702383c3488a,0xf1ca6383c7094e,0x50945403c56890,0xf18a64c3c5a951,0x51bc7603c74958,0xf1e276c3c7695b],[0x100a00d010007003,0x102a041013012001,15,0x506650413970c1,0x50ee31814219c1,0xf1ea24013de947]]) (
  TL [[0x101400802100400e,0x101303003b034016,0x1500300a002,0x55242141540082,0xf8d444c3e34910,0xf8e83543e36914,65247383],[0x101300800f003002,0x102101f016004015,12,0xf89220c3e3a981],[0x101501300300e002,45089,0xf8f26041399040,0x508a1143e26883,0x541e12c144f145,0xf90435c3e3e9d0,65284507],[0x1500f013003,0x553050013ca040,0x5002510154c844,0x5536524154d049],[0x102101600800400a,20,0x55386041396881,0x54d010c142e882,0xf87c214154e943,0xf74822814d1887,0xf91a7483e451ce,65308823],[0x301300a00f,0xed8a5003afa840,0xf7ba10c3e4a981,0x553e1103e2e943,0xf8d261c3e36986,0xf2fa5203c43848,0xf93273c1550049,65275986],[0x2100300a002,0xf93a21013c6840],[0x2001500a009,0x53fc10c139b840,0x55421241544987,0xf88823014e8149,0xf94a7483e521ce,65312920]])))) (TN (TN (TN (TN (
  TL [[0x1021008007006005,0x1015003002013,0x4f1431413940c4,0x4e6451813c59c5,0x4ec86243ac81c6,0x4e64154139b94c,0x4e74758139c8d6,0x4f1a75c3afb0d7,0xebf83601399058,0xebfe16413c71d8,0x4e6416c13c785a],[0x100300101100f007,0x5002013012,0x4f20514139c982,0x4f2451813c89c5,0x4eaa51c13c99c6,0x4ef052c13ca188,0x4e7263413ca94c,0x4f2454413c8150,0x4f2c7503b008d4,0x4f1c7543b018d5,61876571],[0x100200d007008006,0x1015003013001014,5,0xeacc60c3ab4182,0xec1241013cb8c4,0xeb3c714139d184,0xeb4a51c3ad01c6,0xec1a3283ae2188,0x4ede6283b0890a,0xec1e33c3ae118e,0x4e7463c3b0990f,0xec383543b0a855,0xec3435c3b0b857,0xec3a76413cc8d9,0xec3e76813cd0da,61878363],[0x101200100f00c008,0x500300201300a,0xec4a7083b10982,0x4f205103b14a02,0xeb5251c1399146,0x4f365283b16988,0xec62634139b94c,0x4e6454413c814f,0x4f3874c3b008d3,0x4ede7543b010d5,61974874],[0x1002010007008006,0x100301300100a014,20501,0xead66103ab6182,0xec7241413ce8c5,0xeb5a51c139d985,0xec7e34013b818b,0x4f1a6403b21910,0xec8c1583b22855,0xec3a65c13cf097,0x4f3e36c3b1b858,61927899],[0x101300a00100f00b,83898370,0xec926081399142,0xeca28083b269c2,0xea961101399143,0xeaea5103aad8c4,0xeab43143aa5045,0x4e645183abc145,0x4e7e5203ad8947,0x4e7a5243b2a988,0xebfa5283af684a,0xebb052c3adf04b,0x4e6e5303af908c,0xecb0634139914d,0x4e645383af988e,0xebaa53c3adf84f,0xec005403af8050,0xec0634c1399151,0x4f4e74c3b2c953,0xecb85503b010d4,0xec2a55813d41d4,0xec8a55c3b0e1d6,0xecc25643b2e859,0xec3056c3b2415a,61917595],[0x100301200d008007,0x1000501400100a,0x4f5660c13970c2,0x4f5861413d5984,0x4ed251c13d68c6,0x4f1c64013d718b,0xec3a650139c094,0x4f1c36c3b30855,61931995],[0x100f026016001009,0x3002020021,0x4eb031013948c1,0xecce71013d7944,0xecd471413ac0c5,0x4f6c71813ac0c6,0x4f5e14c13d784f,0x4f743503b368d3,0x4f7875413dd9d4,0x4f7a56413d7956,0xece256c13df15a]]) (
  TL [[50372610,0xee8a5003b0e840,0xfb662243ed6884],[0x100a01400400800d,0x3013002015,0xf4206043ba4940,0x536460c3ea6883,0xfa9c2183d07984,0xf41c620156f986,0x53566243ea7889,0xfaa02303d0698b,0xfada240157018c,0xfb024403eb80d0,0xfb524443ece8d1,0xfadc34c3eb7893,0xfb3e3543ec1113,0xfb3c2583ed5915,0xfb4025c3ed5116,0x55b02603ed6117,0xfb6a460156b0d8],[0x100f013008004009,0x100200a015012014,49155,0xfb7261c3ba79c0,0x50346243edf889],[0x100a015013014020,12290,0xeea67003b16840,0xfb8611c3e3a946,0xeeaa61c3ee3887,0xf8ec5243d52948,0xfaa25303d5314a,0xfb9a54c3ee494d,65704276],[0x101300800f00c004,0x101600a012015014,12290,0x4f2010c3edc981,0x503460c3ee8883],[0x100a015013014021,12290,0x533a5043b18840,0xfbb22083eea842,0xf98a50c3baa982,0xf98c5141571944,0x55c85343eaa94c,0xfaac5503eee953],[0x15012014003,0x503650013ce040,0x55ce5281573145],[0x100800900a003002,16403,0x53722143ee4981,0xfbc622c1572187]])) (
  TL [[0x15014020003002,0x534811013b7840,0xf45e22014d2845,0x52921243d19908,0x535812814bb949,0xf46c44814c714a,0x53640503d1e113],[0x102000400800a009,20,0xf2b210c1400881,0x536621c3c29084,0x50e622014da187,0xf32022c3cf6949,0xf48225c3d1f1ce,64104727],[0x301300a00f,0xed1a5003ae4840,0xf25a6083c98981,0xf2e250c3cae843,0xf49261814dc844,0xf3e25203c5d848,0xf44a1481416049],[0x2000300a002,0xf49e22413b8040,0xf4ae4403d29909,64143636],[0x2101600f01500a,0xf4b26041399040,0x528a10c3cf2982,0xf30c21814dd943,0xf4c073814a2849,0xf4862603d309d2],[0x1502100a,0xf4ca50413c7040,0x537850814a1842,0x528611c3cc5085,0xf4d252c3c2c089,64108689],[0x301300a00f,0xed225003ae6840,0xf3d26083d36981,0xf3aa50c3cde843,0xf2f861814de844,0xf0f61203cba987,0x537c1243c9a948,0xf4ee1483d389cf,63998356],[0x1501300a,0xed2a5003ae8840,0xf3821083d3c941,0xf12c10c3cec942,0xf0fe1183d3e945,0xf24011c3c9c946,0xf50e1303d40949,64006542]])) (TN (
  TL [[0x2020015003001,0xeff25103bc4941,0xf08212c3c1e8c8,0xf0921343c2384c,0x51205383c2694d,0xf0aa2443c28850,0xf0ba5503c2c852],[0x101003c027003001,0x4304100201300d,0x506c7083beea00,0xf01a7143beca04,0x512672014491c6,0x512e72c3c30a09,0xf07a8383c329cc,63129817],[0x101400d009001003,61478,0x505e50413950c1,0xf024714141b9c1,0x4e5471814390c6,0x51385403c3688f,63146201],[0x100a00d007009001,0x1041003002013006,270352,0x50707083c04a00,0xf00c8143bf31c4,0xf00a824144e9c8,62859724],[0x100a014010001009,0x300202000f026,0x4fda50413960c1,0x508e50c3bcc9c1,0x50e63183bf51c3,0x513e138144f14d,0x4fda1403c3a94e,0x4f76640141d090,0x508e15c1423952,0x500235c3c3c897,0xf1027683c3e917,21307867],[0x100f01500d001009,0x300201002000a,0xefc670c3bce9c1,0x4fd2144145284e,0x4f786441453091,0x514e2683c42898,21307802],[0x1015013003006002,0x102101600f,0x513c52c14541c5,0x515435c1454850],[0x104d04604103c003,0x501300f001,0x50606041455941,0xf11280414149c1,0x506c70813d7942,0xf036714142d945,0x516c718143a0c6,0x516e61c1456947,0x4f5e52013b0848,0x513e52c3c23989,0x5170340145294c,0x5156544145c9d0,0xf08a64c3c0c9d1,0x5164554145d154,63203675]]) (
  TL [[0x100102703900300e,0x101100f01300a00b,18,0xf5e67043aad8c1,0xf7e27083df6982,0xf61260c3dfaa02,0x54de3143d9a203,0xf7f25203af6847,0xf73a6283dfe988,0xf7522303cb094b,0x4fc623414ff14c,0xf78a2383e0098d,0xf8127503e02954,0xf81a3643df29d6,0xf82a66c3e0895b],[0x100a00d010006003,0x104301d01400f001,18,0x53dc50415398c1,0x54ea310153a1c1,0xf83224413f4147,65071318],[0x12011014,0xf6b48083d9b1c2,0xebe21183dafa03,0xf0d211c3b5a946,0xf8426203c90947,0xf7541283e12a08,0xf78e12c3ddc94a,0xf1601383dea94b,0xf81a1443ce294e,0xf8527503e0e951],[0x100d00e014007003,0x101000a012,0x54822443d779c1],[0x100a01001201400d,0x11003001,0xf6727083d7d9c1,0xed7251c3daa202,0xf74a6243c92948,0x523a6303cb298a,0xf7b25343de484d,0xf392640153c050,0xf8622443e16851,0xf82215014b6991,0xf86a1543e0a894,0xf8524583e1c895],[0x15021003006002,0x4f14314139c0c1,0x54f6714153d145,0x54f871813a0946,0x4e8253013a094b,0x4e8c1403dca88d,0xf87a35c1514051,0x4e8216c3e208d8,65153371],[0x100a014002003001,86035,0x4ed65043cc88c1,0x54fc5103b609c1,0x4ed6518153f945,0x54fc5243de68c8,0xf72212c153f94a,0xf7621343c3784c,0x54fe138154014d,0xf89214013b014e,0xf8a21483e26851,0x54fe1503e2a853,65194324],[0x103103001b01a015,0x302102000a,0x4fd2500139b840,0x54fe20813a0842,0x550a110152b843,0xf73621c3dcd085,0x550e1281543049,0x514c23013f484c,0x534e74815440d2,0xf8bc34c1543853,0x54f82541543855,0xf8c245415448d5,0x551e1603e33056,0x55202683e2f898,22317466]]))) (TN (TN (TN (
  TL [[0x1021014020025024,0x15002013,0x4f5e1083ad2840,0x4f6410c3b46182,0xee4a21013ec044,0xed345143b39045,0xeda05183b5d046,0x4f6412413d9048,0x4f641283b45189,0xed7812c3b9388a,0xece81303b6714b,0x4f641343b4e14c,0x4f6413c13d904e,0xee5a33c3b9488f,0xeddc1403b9890f,0xee347403b85150,0xee185443b78051,0xee6a1503b8e1d1,0xee803543b9c855,0xee7c35c3b9d857,0xee841643b9b858,0xee8a76413af8d9,0x4eb03683ba205a,0xee4416c3ba39da,62540123],[0x102001602b026009,0x102100a00f01300c,0x14003012002,0x4eb02083ad4840,0xeea68083ba79c2,0x4fe823413fa088,0xeeaa834140d1cd,0xedcc2403b7288e,0x503674c3b8e8d3,0x4fe87543b8f0d5,0xeeb25683b9a956,62501211],[0x102c020025024009,0x103f02100a014002,0x15003013,0x4fce10c3ad6840,0x50381183bae885,0xeec622c13f3849,0x4fce138140e04c,0xeed23403bb2890,0x50381443bb6910,0xee8a65c13e9097,0x4eb036c3bad858,62534107],[0x101300b02000e009,0x100300200f02100a,155669,0x4eb02083ad8840,0xeef08083bba1c2,0x4eb02203b5b086,0xeeea8203bb89c8,0x4eb02343b5b889,0xeef2834140f1cd,0xede633c3b7488e,0xedd82443b790d0,0x504074c3b8f8d3,0x50427503b8f0d4,0xee807583b9c956,0xee7856c3bbe959,62515611],[0x102c02001202502b,0x1403f02100a003,0x4f7a10813b4840,0x50461181411085,0x4e4c22c13ff048,0x4ffc134141204c,0x504a24014018cd,0x504c3441412051,0xee8a6501413894,0x4eb036c3bbe855,62538203],[0x101601500f013001,3,0xef0a7143bc09c4,0xef126241394988,0x4fda52c141794a,0x505614013d784f,0x506034c13d7853,0x50583501415854,0xef1a16414189d4,21076313],[0x100a014015013021,12290,0x4ed610413b5840,0xef226043ac0881,0x506c10c3bca942,0x5070110141b943,0xef3a5143bcc944,0x5080124141b048,0x506c1303bd09ca,0xef4a53c142004d,0xef5a1483bd4950,0xef6254c1421952,62761300],[0x101401300f003001,0x1201101500a,0x4eb05183bdd9c1]]) (
  TL [[0x100a014015013020,12290,0xeef07003b2a840,0xf1bc1103dfe843,0xf84c4143e11085,0xfc8011c3e3c946,0xeef261c3f22087,0xf5225203c73848,0xf9725243e02049,0xfab25303d1094a,0xfc225343ebe1cc,0xfc941403f2384f,0xf6c04443d40091,0xfca25483f27052,0xfaba5503f0a953],[0x1500e01300b003,0xfc4a6043b2c840,0xf1d41143f2a884,0xfc5861c3d4c145,0xf81012c3f2d88a,0xfb3884c157d9d0,0xfcc83643f2f0d7,65792411],[0x15014003002,0x5600500157f840,0x56045103f32883,0x56065143e05045,0xf8fc5243f35888,0xf538528158304a,0xfac25503f380ce],[0x100b00a00300e009,0x200f01101300c,0x50ec2043b2e840,0x54de20c3f27181,0xf81a2103f26983,0x560e21c3e07086,0xf81e2203f27987,0xfca06241584089,0x56126383e0808b,0xfce2838157d9ce,0xfcdc83c3f2f18f,0xfcde8403f2f990,0xfce08483f301d2,0xfad074c3eb3193,0xfcba6603ec3213,0xfaca66c3f36a18,0xfb0a86c3eb39db],[0x1300b01700a003,0xeefa5003b30840,0xfc72504143b881,0xfcea2143f28981,0x504c21c3e0f086,0xfca861c3f1e147,0xfcf022c3e0f888],[0x101401200a003001,19,0x50445183f3e1c1,0xf1f01383e0d84b,66299985],[0xf01201300a003,0x504e500139c040]])) (
  TL [[0x12011014001003,0xf6287143d699c1,0xf62a62013e9146,0xf63212c150094a,0x5286538150104e,64546897],[0x15014003002,0xed3a5003aee840,0xefba2083c30881,0xf6441141485144,0xf6562183d92945,0x541a5243d97887,0xf3625283c5004a,0xf66c3483d9a0ce,64604500],[40980,0xed425003af0840,0xf36a5043c50841,0xf6841103d9f942,0xf6925143da3845,0xf6a01203ca1946,0xf6aa12c3da8949,64673932],[0x1400f003015002,0xed4a500151d040,0x5478510151d844,0x547c524151e849,64684305],[0x100b01500f001014,0x2013012011,0xf6ca8043db19c1,0xf6d68103db6202,20627782],[0x101201400100d00e,0x11003010,0xf5fa7083d6b9c1,0xf21a5203d8a202,0x52466303db6989,0x52866403db984d,0x52a86441520891,64727189],[0x15014003002,0xed525003af2840,0x54865103dbc882,0xf7025143dbf045,0xf71621c3dc3886,0xf0d01281523949,0xf71a5503c8a14a],[0x101200d014001003,32,0x54947183d739c1,0x54961443dc988f,20984026]])) (TN (
  TL [[0x101500d010007003,0x1300a01400f001,0x4f7c51c3bd89c1,0xf1f2244146904f,21436570],[0x101401000f01500d,50335754,0xefe670c3bda9c1,0xf0ba6203b38947,0x51486303c4098a,0x519213c3c4684e,0xf1fa1443c5e990,0x51ac6443c80891,0xf1e22583c76856,21438616],[0x101502001f001003,18,0xf20a50413938c1,0x50f03143c859c1,0xf21a51814759c5,0xf07a4203c889c6,0x51de5403c8a88e,0xf2325443c56051,0xf23a46013f30d8,0xf24a56c3c908d9],[0x102d009008004020,0x102600201302e014,21,0x4e6c22c13ad888,0xf25a4403c951ce,0xf2624503c97113,0xf2784543c9c0d5,0xf27645c3c9b897,63523290],[0x1020012001014010,12298,0x52147083c9f9c1,0xf28a8243ca1202,0xf29a5343ca484d,0xf2aa2403ca8850,0x523014413f1990,0xf2ba2503cac854,0xf2ca7683cb0855,0x523a76c13f18db],[0x101a019015020009,0x100a01302d03102b,2,0x523c2203ca3105,0xf2d8738139b08c,0x52463483cb6911,0xf2f04503cb90d3,0xf2fe2603cbc915,20869274],[0x100d00e007014003,16912402,0x525836814959c6],[0x1402100d007003,0x525a514139c8c1,0x50fe3183cc11c5,0x525a52c14971c6,0xf086238143f8cc,0x50e21443caa050,0xf3124643cc28d9,0x50e216c3cc68da]]) (
  TL [[0x301500a01300f,0xed925003afc840,0xf2da6083cbc981,0xf8e250c3dda843,0xf9526183c39044,0xf3ba5203c59848,0xf95a73c3dea049,65378386],[0x102000b026009003,0x15014013,0x50e42043afe840,0xf7742183dce883,0xf97051c1553087,0xf7ae2203e5e187,0xf8ca52c3e2988a,0x555674014dd94c,0xf97a56c3e5a0d9,65407387],[0x100c026014009003,0xf013020,0xf98a61c13cd840,0x555c5303e2b88a,22378961],[0x100f01601201400e,0x100202105203400a,50401322,0xf99260413c8040,0x556421413e2045,0x556676c1409985],[0x101b029008015004,0x101302101400200a,3,0xf88a1083b66940,0xee326083e2c882,0x508a1103dec843,0xf99c1183ce6984,0x55226183e69086,0xf2d262c3dd3887,0xf90a2403e6c08c,0xf91c24c14d59d2,0xf9502503e4d113,0xf9b22543e58114,0xf9c24543e6e8d5,0xf9862583e5f856,0x55702603e73858],[0x15020014003,0xf9d621c13ca040,0xf5525283e64949,65497428],[0x101401300f00300c,0xa015011,0xee3a5003b00840,0xf9ee6183e78981],[0x1400a003,0x502850013cb040]]))))
noncomputable def s25_h10 (i : Nat) : List Nat := s25_hT10.get [] i
noncomputable def s25_chk10 (j : Nat) : Bool := stOKF false s25_T s25_t 9 595 s25_st9 (s25_st10 j) (s25_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_0 : sp s25_chk10 12 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_1 : sp s25_chk10 12 12 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_2 : sp s25_chk10 12 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_3 : sp s25_chk10 12 36 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_4 : sp s25_chk10 12 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_5 : sp s25_chk10 12 60 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_6 : sp s25_chk10 12 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_7 : sp s25_chk10 12 84 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_8 : sp s25_chk10 12 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_9 : sp s25_chk10 12 108 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_10 : sp s25_chk10 12 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_11 : sp s25_chk10 12 132 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_12 : sp s25_chk10 12 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C10_13 : sp s25_chk10 3 156 := span_ok (by decide +kernel)
theorem s25_C10 : sp s25_chk10 159 0 := (range_split s25_C10_0 (range_split s25_C10_1 (range_split s25_C10_2 (range_split s25_C10_3 (range_split s25_C10_4 (range_split s25_C10_5 (range_split s25_C10_6 (range_split s25_C10_7 (range_split s25_C10_8 (range_split s25_C10_9 (range_split s25_C10_10 (range_split s25_C10_11 (range_split s25_C10_12 s25_C10_13)))))))))))))
theorem s25_I10 : LevelNF false s25_T 10 159 s25_st10 := levelStepF s25_B s25_W s25_I9 s25_C10
noncomputable def s25_stT11 : BTree (Nat × Nat) := TN (
  TL [(0x4003002001006,81925),(0x400300d002001,81925),(0x4003002001007,81925),(0x4061003002001,81925),(0x4003002001063,81925),(0x4009003002001,81925),(0x400309b002001,81925),(0xb004003002001,81925)]) (
  TL [(0x400309d002001,81925),(0x5004003002001,82078),(0x4003012002001,81925),(0x5004003002001,82080)])
noncomputable def s25_st11 (i : Nat) : List Nat := getW swAt (s25_stT11.get (0,0) i)
noncomputable def s25_hT11 : BTree (List Nat) := TN (
  TL [[0,0xea6a3083a98842,0xea7a7083a9c942,0xea6e30c3a99843,0xea7e70c3a9d943,0xea6c3103a99044,0xea7c7103a9d144,0xea703143a9a045,0xea807143a9e145,0xea8a11c3aa0946,0xea9a1203aa4947,0xea8c1243aa9948,0xea9c1283aa5149,0xea9e12c3aaa14a,0xea8e1303aa894b,0xeaa01343aa594c,0xea901383aa914d,0xeaaa13c3aa614e,0xeaba1403aac94f,0xeaca1443ab0950,0xeacc1483ab5151,0xeabe14c3ab4952,0xeaac1503ab1953,61526356],[0,0xeada1083aa0840,0xeaea10c3ab8942,0xeadc1103abd943,0xeaec1143ab9144,0xeaee11c3abe145,0xeade1203abc947,0xeaf01243ab9948,0xeae01283abd149,0xeafa12c3aba14a,0xeb0a52c3ac08cb,0xeafe1303ac49cb,0xeb0e5303ac18cc,0xeafc1343ac59cc,0xeb0c5343ac10cd,0xeb001383ac51cd,0xeb105383ac20ce,0xeb1a13c3ac61ce,0xeb2a1403ac894f,0xeb3a1443acc950,0xeb3c1483ad1151,0xeb2e14c3ad0952,0xeb1c1503acd953,61641044],[86035,0xeb4a5043a9a8c1,0xeb5a30c3ad49c1,0xeb6e70c3ad8943,0xeb7a5103adc8c4,0xeb8a3143ae11c4,0xea8a1183ae61c5,0xeb9a51c3ab6946,0xebaa1203ae8987,0xebba1243aec948,0xebca5283af0949,0xebda1303af494b,0xebea1343af894c,0xebfa5383afc94d,0xec0a5403b0094f,0xec1a5483b04852,0xec2a5503b08953],[8195,0xeae25003aa4840,0xeba22043ae6841,0xebc41103b0c843,0xec441143b0e944,0xec561183b12945,0xec6621c3b17847,0xebe61203ac4987,0xec725243b1c049,0xec7a5283b0004a,0xec8a1343b221cc,0xec9e33c3b2484e,0xecac1403b289cf,0xecba7403b2d0d0,0xecd02443b32051,0xece04443b360d1,0xecee1483b391d1,0xecfc1503b3d853,62130516],[20,0xed0a5043a9b8c1,0xeb5a3083b459c1,0xed226083b46942,0xed388083b4a9c2,0xed3c7103ae30c4,0xed4a5143b508c5,0xea9a1183b561c5,0xebaa11c3aba946,0xed5a5203b0c947,0xec425243b58988,0xed725283b5a84a,0xed8252c3b5e84b,0xed8a5343b1494c,0xec6a5383afc04e,0xed9a5403b6494f,0xedaa5443b68851,0xedba54c3b6c8d2,62327124],[12290,0xeaf25003aa8840,0xedca1083af4841,0xeb126083b74882,0xebf41103b60843,0xed8c1143b1d144,0xed5e1183b76945,0xebb61203b59886,0xede25243b5e049,0xec505283af404a,0xedf21383b7a84d,0xeca673c3b7f8cf,0xee0c3403b81050,0xee201443b849d0,0xece67443b8a0d1,0xee3614c3b8b852,0xee425503b8f054],[0x15014013003,0xeb1a5003aaa840,0xee4a6043ad6881,0xee3e5143b3e944,0xee4e6183ad7886,0xecfe5283b8e949,0xee5a7343b948cd,0xee5e7383b958ce,62490964],[12290,0xeb225003aac840,0xec886043b00841,0xee6a10c3b64842,0xeca260c3b9c883,0xed045103b0b044,0xee485143b71045,0xec0611c3b65846,0xee6e1203b21187,0xeca66203b9d888,0xee445243b72049,0xed085283b0c04a,0xee821383b9e84d,0xee861403ba40ce,0xee7e1443ba30d0,0xee9c3483ba5052,0xee9814c3ba89d2,0xeea674c3ba80d3,0xeeaa5503b99054]]) (
  TL [[0x15014013,0xeb2a5003aae840,0xeeb25043adc881,0xec8a5083bae981,0xec8c5103b8c943,0xed462183b8d145,0xeeca6183bb0946,0xecf25203b7a947,0xecf45283b7b149,0xeed27303b948cc,0xeed47383b950ce,0xeeda5403b9e94f,0xee7c5503bb8953],[33595395,0xeb325003ab0840,0xed9a1083b02841,0xeeea1103b03043,0xecba6103bbc884,0xedbe1183b67045,0xedc01203b09847,0xef062243bbf849,0xec281283b84989,0xef0a1383bb684c,0xef162403bc304f,0xeee61443ba8990,0xeea47503bc60d4],[86035,0xeb3a5003ab2840,0xef1a5043ae2881,0xec925083bc8981,0xee2a50c3b68843,0xecf05103b05044,0xedf85143b6d085,0xef205183ae4086,0xedb621c3bca186,0xec161203b7c947,0xeda81243b3a948,0xec985283b8c149,0xef2a5303b958cc,0xee543343bcd9cc,0xef347343bcc14d,0xee9073c3ba094f,0xef3a1483bc2950,0xef1054c3bd0952,0xee8a6503ba2154],[0xa014003,0xeb425003ab4840,0xef4a2103b06841,0xedac1143b38984,0xef502243b6b846,0xec201283b3a189,0xeea26343bd488d,0xef583503bd084e,62562772]])
noncomputable def s25_h11 (i : Nat) : List Nat := s25_hT11.get [] i
noncomputable def s25_chk11 (j : Nat) : Bool := stOKF false s25_T s25_t 10 159 s25_st10 (s25_st11 j) (s25_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C11 : sp s25_chk11 12 0 := span_ok (by decide +kernel)
theorem s25_I11 : LevelNF false s25_T 11 12 s25_st11 := levelStepF s25_B s25_W s25_I10 s25_C11
noncomputable def s25_stT12 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,20)]
noncomputable def s25_st12 (i : Nat) : List Nat := getW swAt (s25_stT12.get (0,0) i)
noncomputable def s25_hT12 : BTree (List Nat) := 
  TL [[0,0xea6a5003a98840,0xea7a5043a9c841,0xea8e5083aa0842,0xea7c50c3a9d043,0xea905103aa1044,0xea8a5143aa1845,0xea7e5183a9d846,0xea8c51c3aa2047,0xea805203a9e048,0xea9a5243aa4849,0xeaaa5283aa884a,0xeabc52c3aac84b,0xeaba5303aad04c,0xeaae5343aa984d,0xea9c5383aa504e]]
noncomputable def s25_h12 (i : Nat) : List Nat := s25_hT12.get [] i
noncomputable def s25_chk12 (j : Nat) : Bool := stOKF false s25_T s25_t 11 12 s25_st11 (s25_st12 j) (s25_h12 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C12 : sp s25_chk12 1 0 := span_ok (by decide +kernel)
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
