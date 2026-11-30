import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79789__k13_aux
noncomputable section
open PEqualNP.CircuitLowerBounds
abbrev bCT := @Bool.cond_true
abbrev bCF := @Bool.cond_false
abbrev bAT := @Bool.and_eq_true
abbrev bOT := @Bool.or_eq_true
abbrev bNT := @Bool.not_eq_true'
abbrev bTA := @Bool.true_and
abbrev bAu := @Bool.and_true
abbrev bEq := @Nat.eq_of_beq_eq_true
abbrev bNC := @Bool.noConfusion
abbrev bNF := @Bool.not_false
abbrev bNTr := @Bool.not_true
abbrev bFO := @Bool.false_or
abbrev bOrT := @Bool.or_true
abbrev nLt := @Nat.blt_eq
abbrev nAd := @Nat.add_eq
abbrev lMC := @List.mem_cons
abbrev lMM := @List.mem_map
abbrev lMF := @List.mem_toFinset
abbrev lAT := @List.all_eq_true
abbrev lAn := @List.any_eq_true
abbrev fMI := @Finset.mem_insert
abbrev fMF := @Finset.mem_filter
abbrev lLM := @List.length_map
abbrev lLC := @List.length_cons
abbrev lNC := @List.nodup_cons
abbrev lMA := @List.mem_append
abbrev lTC := @List.toFinset_card_of_nodup
abbrev fMO := @Finset.mem_insert_of_mem
abbrev lMCO := @List.mem_cons_of_mem
abbrev lMMO := @List.mem_map_of_mem
abbrev bNTf := @Bool.not_eq_false'
abbrev bOEF := @Bool.or_eq_false_iff
abbrev bAEF := @Bool.and_eq_false_iff
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a≠zero∧a≠one
def allowed (u : Bool) (d : Nat) : Prop := d<2∨(u=true∧d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
lemma allowed_four {u d} (h : allowed u d) : d=0∨d=1∨(u=true∧d=2)∨(u=true∧d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0∨d=1∨d=2∨d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
lemma bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b=bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
lemma flip_flip {u d} (h : allowed u d) : allowed u (flipOp d)∧flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S=>S={target}∧proper target
  | k+1,S=>∃ (U : Finset Sig) (a b : Sig) (d : Nat),allowed u d∧S=insert a (insert b U) ∧
      proper a∧proper b∧a≠b ∧
      bin d a b∉insert a (insert b U)∧Live u target k (insert (bin d a b) U)
lemma Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
lemma Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a≠b)
    (hfresh : bin d a b∉insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
lemma Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig),Live u target k S → Prop}
    (stop : ∀ (hp : proper target),motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a≠b)
      (hfresh : bin d a b∉insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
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
lemma live_proper {u target k S} (h : Live u target k S) : ∀ a∈S,proper a := by
  induction h using Live.ind with
  | stop hp=>simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (fMO h)⟩
lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp=>simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b∉U := fun hm=>hf (fMO (fMO hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
lemma bit_zero (i) : bit i zero=false := by simp [bit,zero]
lemma bit_one (i) : bit i one=true := by unfold bit one;rw [BitVec.getLsbD_allOnes];simp
lemma bit_neg (i) (a : Sig) : bit i (neg a)=!(bit i a) := by simp [bit,neg,i.isLt]
lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a&&bit i b else if d=1 then bit i a||bit i b else
      if d=2 then bit i a&&!(bit i b) else !(bit i a)&&bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
lemma bit_ext {a b : Sig} (h : ∀ i,bit i a=bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u&&bit 0 a then neg a else a
lemma nrm_false (a : Sig) : nrm false a=a := rfl
lemma nrm_bit (a : Sig) : bit 0 (nrm true a)=false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
lemma nrm_id {u} {a : Sig} (h : bit 0 a=false) : nrm u a=a := by simp [nrm,h]
lemma neg_neg' (a : Sig) : neg (neg a)=a := by simp [neg]
lemma nrm_neg (a : Sig) : nrm true (neg a)=nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
lemma proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
lemma proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a||bit i b else bit i a&&bit i b) := by cases d <;> simp [prime,bit]
lemma nrm_prime (d : Bool) (a b : Sig) :
    ∃ e,e<4∧nrm true (prime d a b)=bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,bTA,Bool.false_and,bAu,Bool.and_false,bFO,
        Bool.or_false,Bool.true_or,bOrT,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (prime false) one
  | .or=>xs.foldr (prime true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g=>l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v∈w∨¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
lemma bin_laws (a : Sig) :
    bin 0 a one=a∧bin 1 a zero=a ∧
    bin 0 a zero=zero∧bin 1 a one=one ∧
    bin 0 a a=a∧bin 1 a a=a∧bin 2 a a=zero∧bin 3 a a=zero∧bin 2 a zero=a ∧
    bin 3 zero a=a∧bin 2 zero a=zero∧bin 3 a zero=zero∧bin 0 zero a=zero∧bin 1 zero a=a ∧
    bin 0 one a=a∧bin 1 one a=one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
lemma neg_laws : neg zero=one∧neg one=zero := by simp [neg,zero,one]
lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a=zero∨a=one∨a∈w∧proper a := by
  by_cases hz : a=zero
  · exact Or.inl hz
  by_cases ho : a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b,allowed u d∧a∈w∧b∈w∧proper a∧proper b∧a≠b∧z=bin d a b
lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a≠one∧b≠one) :
    represented w (bin d a b)∨witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h=>h.1 rfl)
  have ro : represented w one := Or.inr (fun h=>h.2 rfl)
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
lemma norm_ne_one (a : Sig) : nrm true a≠one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact bNC this
lemma prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b)∨witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b=bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨norm_ne_one a,norm_ne_one b⟩)
lemma repr_const {u w} {v : Sig} (h : v=zero∨v=one) : Repr u w v := by
  refine Or.inr fun hp=>?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none=>exact repr_const (Or.inl rfl)
  | some a=>exact Or.inl (lMMO (List.mem_of_getElem? h))
lemma repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not=>true
  | _=>false
lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g)∨(isNot g=false∧witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one)=v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil=>exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l=>simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil=>exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z∨(c=1∧witness u w z)) (sub : ∀ a∈S,a∈w++[z]) :
    ∃ k' S',k' ≤ k+c∧Live u target k' S'∧∀ a∈S',a∈w := by
  by_cases hm : z∈S
  · by_cases hw : z∈w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a∈w∨a=z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v∈U,v∈w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b∉insert a (insert b U) := by
          intro hh
          rcases fMI.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases fMI.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a≠z := fun hh=>hm (hh ▸ ha)
    simpa [hn] using sub a ha
lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono : u=false → ∀ g∈gs,isNot g=false)
    (hp : proper target) (hout : target∈(execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g=>!isNot g)∧Live u target k S∧∀ a∈S,a∈w.map (nrm u) := by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha=>legal a (by simp [ha]))
      (fun hu a ha=>mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu=>mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1∧witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false=bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bit_zero _).symm
  | some a=>rfl
lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g)=g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _)=(_&&_)
      rw [bit_prime];exact congrArg (fun x=>bit i (w.getD a zero)&&x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _)=(_||_)
      rw [bit_prime];exact congrArg (fun x=>bit i (w.getD a zero)||x) ih
  · cases l with
    | nil =>
      change bit i (neg zero)=!false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g=>l++[g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _=_
    rw [ih _ (fun a ha=>hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r=>!(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r=>a r||b r else fun r=>a r&&b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool,a=fun _=>b
def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v∈pool∨Constant v∨(u=true∧inv v∈pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a∈xs,Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b=>b=roots
  | p+1,c=>∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank∧Available u bank a ∧
      Available u bank b∧c=combine op a b :: bank
lemma Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
lemma Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
lemma Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b),motive p bank h →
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
  | 0,zs=>List.Perm [goal] zs
  | s+1,zs=>∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),allowed u op∧(a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
lemma Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
lemma Run.ind {R u} {goal : Wire R} {motive : ∀ s ws,Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a+mass xs := by
  simp [mass]
lemma mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
lemma inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
lemma inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
lemma cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a)↔Constant a := ⟨fun h=>inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x=>h (this.mp x))]
lemma avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
lemma both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
lemma from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a∨Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp [combine]⟩)
lemma available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (lMCO _) (Or.imp id (And.imp id (lMCO _)))
lemma extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next,Reach u roots q next∧Available u next (combine op a b) ∧
        (∀ v,Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a∨Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h=>h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h=>c (Or.inl h)
    have cb : ¬Constant b := fun h=>c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h=>available_cons _ h,
      by simp [cost,ca,cb]⟩
lemma comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y,comb d a b=combine op x y∧Available u bank x∧Available u bank y∧cost x=cost a∧cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
lemma extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next,Reach u roots q next∧Available u next (comb d a b) ∧
        (∀ v,Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
lemma mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x∈kept k a xs) :
    x=a∨x∈xs := by cases k <;> simp_all [kept]
lemma contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next∧Available u next goal∧q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases lMC.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact lMCO _ (lMC.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r=>a (rows r)
lemma restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
lemma restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b)=comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
lemma restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
lemma projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs,Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L+mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 64
def observe (a : Sig) : Wire Row := fun r=>bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma bit_table (f : Wire Row) (r : Row) : bit r (table f)=f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn];simp [r.isLt]
lemma table_observe (v : Sig) : table (observe v)=v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
lemma observe_table (f : Wire Row) : observe (table f)=f := by
  funext r
  exact bit_table f r
lemma obs_neg (a : Sig) : observe (neg a)=inv (observe a) := by
  funext r
  exact bit_neg _ _
lemma obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b)=comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
lemma map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f=kept d (f a) (l.map f) := by cases d <;> rfl
lemma kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a∉l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
lemma kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset=if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
lemma list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset=S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a∈U)
    let kb := decide (b∈U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset=(U.erase a).erase b := by simp [rest]
    have ar : a∉rest := by simp [rest]
    have br : b∉rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a∉mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset=U := by
      change (kept ka a (kept kb b rest)).toFinset=U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a∈U <;> by_cases bb : b∈U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b∉tail := by
      intro hz
      exact fresh (fMO (fMO (ht ▸ lMF.mpr hz)))
    have progress := ih (bin d a b::tail) (lNC.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma table_inv (f : Wire Row) : table (inv f)=neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
lemma table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g)=prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
lemma available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (lMMO (lMMO hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i=>(bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact lMMO (lMMO hm)
lemma reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a∈S,a∈(bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p+k∧Live u T l V∧∀ a∈V,a∈(roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
lemma nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u)=w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using lAT.mp h a ha)
  rw [e,List.map_id]
lemma reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S,k ≤ p∧Live u T k S∧∀ a∈S,a∈roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table=roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
lemma live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T≠bit s T) : ∃ a∈S,bit r a≠bit s a := by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases fMI.mp hv with rfl | hu
    · by_cases aeq : bit r a=bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,fMO (fMO hu),hd⟩
lemma raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v∈S,v∈roots) (r s : Row) (diff : bit r T≠bit s T)
    (isolated : ∀ v∈roots,v≠a → bit r v=bit s v) : a∈S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def rename (f : Row → Row) (a : Sig) := table fun r=>bit (f r) a
lemma bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a)=bit (f r) a := bit_table _ _
lemma observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a)=restrictRows f (observe a) := by funext r;exact bit_rename f a r
lemma rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b)=bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
lemma rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a=bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
lemma rename_constants (f : Row → Row) : rename f zero=zero∧rename f one=one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
lemma live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b)∉(insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
lemma mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T=true) (negRow : bit s T=false) :
    ∃ a∈S,bit r a=true∧bit s a=false := by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases fMI.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact bNC h
      · exact bNC h
    · exact ⟨v,fMO (fMO hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
lemma reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h=>bNC h.1))
  induction h using Reach.ind with
  | start=>exact Reach.start
  | two op h ha hb ih=>exact Reach.two op ih (up ha) (up hb)
lemma lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha=>h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h=>bNC h.1)))
  · exact h
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k,k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T≠bit s T∧∀ v∈roots,v≠a → bit r v=bit s v
lemma lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a∈roots,Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset=S := by
    ext a
    rw [lMF]
    refine ⟨fun hm=>?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
lemma mass_append {R} (a b : List (Wire R)) : mass (a++b)=mass a+mass b := by
  simp [mass]
lemma mass_constants {R} (xs : List (Wire R)) (hc : ∀ x∈xs,Constant x) :
    mass xs=xs.length := by
  induction xs with
  | nil=>simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,lLC,cost,if_pos ha,ih (fun x hx=>hc x (by simp [hx]))]
    omega
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset=l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
lemma enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T∉ws)
    (twoStep : ∀ a∈ws,∀ b∈ws,∀ d,allowed u d → ∀ ka kb,a≠b → bin d a b∉ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset=S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T∈ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (lMF.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a∈ws := lMF.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b∈ws := lMF.mp (he.symm ▸ fMO (Finset.mem_insert_self _ _))
    have fresh : bin d a b∉ws := fun h=>hf (he ▸ lMF.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a∈U)
    let kb := decide (b∈U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset=(ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset=U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a∈U <;> by_cases bb : b∈U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a∉rest := fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b∉rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a∉kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine lNC.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (fMO (fMO (ke ▸ lMF.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset=insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset=_
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←lTC nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width×BitVec width) : Prop :=
  (∀ i,bit (pos i) T=true∧bit (negRow i) T=false) ∧
  ∀ w i,(asig w).1.getLsbD i.val=bit (pos i) w ∧
    (asig w).2.getLsbD i.val=bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n×BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n×BitVec n) : List Sig → BitVec n
  | []=>0
  | a::ws=>column oriented (sig a) ||| covered oriented sig ws
lemma covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n×BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val=true ↔
    ∃ a∈ws,(column oriented (sig a)).getLsbD i.val=true := by
  induction ws with
  | nil=>simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,bOT,ih,lMC,exists_eq_or_imp]
lemma cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws=BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes];simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T≠bit (s i) T by simp [yes,no])
    refine ⟨a,lMF.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,lMF.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      bTA,(correct.2 a i).1,(correct.2 a i).2,hp,hn,bNF,Bool.and_self]
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) d=true) ∧
    (∀ a∈raw,Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero||m == d||(pool.map (masked d)).any (fun v=>v==m) ||
    (u&&(let c := masked d (neg a);(pool.map (masked d)).any (fun v=>v==c)))
lemma masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r,bit (f r) d=true)
    (eq : masked d a=masked d b) :
    restrictRows f (observe a)=restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a=bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val=true from dom r,
    bAu] using h
lemma masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r,bit (f r) d=true)
    (eq : masked d a=zero) : restrictRows f (observe a)=fun _=>false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a=false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val=true from dom r,
    bAu] using he
lemma masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r,bit (f r) d=true)
    (eq : masked d a=d) : restrictRows f (observe a)=fun _=>true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a=true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val=true from dom r,
    bAu] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a∈pool,Available u bank (restrictRows f (observe a))
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0=>0xaaaaaaaaaaaaaaaa
  | 1=>0xcccccccccccccccc
  | 2=>0xf0f0f0f0f0f0f0f0
  | 3=>0xff00ff00ff00ff00
  | 4=>0xffff0000ffff0000
  | _=>0xffffffff00000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
lemma bit_W (r : Row) (a : Nat) : bit r (W a)=a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
lemma tb_land (a b i : Nat) : (Nat.land a b).testBit i=(a.testBit i&&b.testBit i) := Nat.testBit_and ..
lemma tb_lor (a b i : Nat) : (Nat.lor a b).testBit i=(a.testBit i||b.testBit i) := Nat.testBit_or ..
lemma tb_xor (a b i : Nat) : (Nat.xor a b).testBit i=(a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a≠b) : Nat.beq a b=false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (bEq e) h
lemma W_nb (o a b : Nat) : W (nb o a b)=bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o=0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o=1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o=2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val=_
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val=_
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma bin_four (u : Bool) (o : Nat) (h : (u||Nat.blt o 2)=true) : ∃ e,allowed u e∧∀ a b,bin o a b=bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩
    simpa only [bFO,nLt] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b=>?_⟩
      have h0 : o≠0 := by omega
      have h1 : o≠1 := by omega
      have h2 : o≠2 := by omega
      simp [bin,h0,h1,h2]
lemma W_full : W full=one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
lemma W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a=W b) : a=b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i=>W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat×Nat×List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1∧∀ v∈s.2.2,v∈R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat×Nat×Nat)) : Bool :=
  decide (T < 2^64)&&!(T.testBit 0)&&(E.map Prod.fst == R)&&!R.isEmpty&&decide (rootsW R).Nodup &&
  R.all (fun i=>!((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64)&&decide (e.2.2 < 64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1||(xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64∧plainWord (W T)=true∧(rootsW R).Nodup∧(rootsW R).all plainWord=true ∧
  (∀ a∈rootsW R,Essential (W T) (rootsW R) a)∧proper (W T)
lemma BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
lemma BaseP.plain {T R} (h : BaseP T R) : plainWord (W T)=true := h.2.1
lemma BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
lemma BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord=true := h.2.2.2.1
lemma BaseP.ess {T R} (h : BaseP T R) : ∀ a∈rootsW R,Essential (W T) (rootsW R) a := h.2.2.2.2.1
lemma BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
lemma baseOK_ok {T R E} (h : baseOK T R E=true) : BaseP T R := by
  simp only [baseOK,bAT,decide_eq_true_eq,beq_iff_eq,bNT,lAT] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a∈rootsW R,Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := lMM.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := lMM.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := lMM.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [bOT,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T)=false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [lAT]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := lMM.mp ha
    have : bit 0 (W (xN i))=false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil=>simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
lemma lowOf {u T R E K} (hB : baseOK T R E=true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
lemma lowCount {u T R E K} (hB : baseOK T R E=true) (h : K+2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [lTC b.nodup,rootsW,lLM] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_=>w
  | v::vs,w,r=>rowOf vs (w+((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v=>R.contains v) &&
  (List.range 64).all (fun r=>let q := rowOf vs w r
    Nat.blt q 64&&d.testBit q&&(T.testBit q == G.testBit r)) &&
  R.all (fun i=>(List.range 64).all (fun r=>!((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r=>(xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j=>(List.range 64).all (fun r=>(xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
lemma mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E=true) (hB' : baseOK G R' E'=true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w=true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,bAT,lAT,List.mem_range,bOT,beq_iff_eq,
    bNT,lAn,nLt,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r=>⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a)=a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T))=observe (W G) := by
    funext r
    change bit (f r) (W T)=bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := lMM.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r=>?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r=>?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i)))=observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (lMMO (lMMO hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u||Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0||Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x=>Nat.beq x m||Nat.beq x dm)
    else P.any (Nat.beq m)
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0||Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | []=>0
  | v::l=>Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat×Nat×Nat) → List Nat
  | []=>P
  | c::cs=>mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v=>Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v∈P,Available u bank (RF f v)
lemma rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r=v.testBit (f r).val := bit_W _ _
lemma rf_land {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (v : Nat) :
    RF f (Nat.land v d)=RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val=(v.testBit (f r).val&&d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,bAu]
lemma rf_zero {f : Row → Row} : RF f 0=fun _=>false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
lemma rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) : RF f d=fun _=>true := by
  funext r
  exact dom r
lemma rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (m : Nat) :
    RF f (Nat.xor d m)=inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r=!(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val=((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
lemma cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [bOT] at h
      rcases h with h | h
      · rw [bEq h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [bEq h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
lemma av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v=true) : Available u bank (RF f v) := by
  unfold av at h
  simp only [bOT] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [bEq h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [bEq h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [bCF] at h
      obtain ⟨x,hx,he⟩ := lAn.mp h
      rw [bEq he]
      exact hP x hx
    · rw [bCT] at h
      obtain ⟨x,hx,he⟩ := lAn.mp h
      simp only [bOT] at he
      rcases he with he | he
      · rw [←bEq he]
        exact hP x hx
      · have e := hP x hx
        rw [bEq he,rf_xor dom] at e
        have e' := avail_inv rfl e
        rwa [inv_inv'] at e'
lemma pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o=true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next,Reach u roots (p+1) next∧PS u f next P∧Available u next (RF f (nb o a b)) ∧
      ∀ v,Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b)=comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>available_cons _ (hP v hv),?_,fun v hv=>available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
lemma getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
lemma mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat×Nat×Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p+cs.length) next∧PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p+1) next∧PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases lMA.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [lLC,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
abbrev CutV := Nat×Nat×Nat×List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2)&&keepB u c.1 c.2.2.2 ka a&&keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a&&av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat×Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1)||Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat×Nat) : Bool :=
  same u p z&&(!ka||same u p a)&&(!kb||same u p b)&&rest.all (same u p)
def sepOK (T : Nat) (p : Nat×Nat) : Bool := Nat.blt p.1 64&&Nat.blt p.2 64&&T.testBit p.1&&!(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
lemma sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil=>simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
lemma mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a+mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
lemma kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1)=true) ∧
    ¬Constant (restrictRows f (observe (W T)))∧Reach u (roots.map observe) c.2.2.1 bank∧PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
lemma cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o=true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c=true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,bAT,lAT] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank',Reach u (roots.map observe) q bank'∧PS u f bank' c.2.2.2∧Available u bank' (RF f (nb o a b)) ∧
      k+q < c.2.1+((sumc c.1 rest+cn c.1 (nb o a b))+(keepC c.1 ka a+keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,bAT,bAT,nLt] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,nLt] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases lMC.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v∈kept kb (RF f b) (rest.map (RF f)),Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := lMM.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases lMC.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := lMM.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases lMC.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega
lemma kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v∈kidW rest a b z ka kb) :
    ∃ x,v=W x∧(x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x∈rest) := by
  rcases lMC.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v∈kept kb (W b) (rest.map W),∃ x,v=W x∧((kb=true∧x=b)∨x∈rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := lMM.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases lMC.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := lMM.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases lMC.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
lemma sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p=true)
    (h : sepEval u rest a b (nb o a b) ka kb p=true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,bAT,nLt,bNT] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,bAT,bOT,bNT,lAT] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v∈kidW rest a b (nb o a b) ka kb,∃ x,v=W x∧same u p x=true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q;exact h2.resolve_left (by simp)
    · subst q;exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W];exact t1) (by rw [bit_W];exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (lMF.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,bOT,bNT] at hx
    rcases hx with hx | hx
    · rw [hx] at hp;exact bNC hp
    · rw [hx] at hn;exact bNC hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2];simp)
    obtain ⟨x,rfl,hx⟩ := all v (lMF.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx
def posOK (T : Nat) (pm : Nat×Nat) : Bool :=
  Nat.blt pm.1 64&&T.testBit pm.1&&Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
lemma testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0=!(w.testBit p) := by
  have hsh : ∀ k,(Nat.shiftLeft 1 p).testBit k=decide (k=p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k=(decide (p ≤ k)&&(1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h,decide_true,bTA]
      cases hk : k - p with
      | zero=>simp [show k=p by omega]
      | succ m =>
        have hne : k≠p := by omega
        simp only [hne,decide_false]
        have : (1 : Nat) < 2 ^ (m+1) := by
          have : 2 ≤ 2 ^ (m+1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k≠p := by omega
      simp [h,hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p)=0 by rw [h0];rfl
    apply Nat.eq_of_testBit_eq;intro k
    rw [tb_land,hsh,Nat.zero_testBit]
    by_cases hk : k=p
    · subst hk;simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p)≠0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (bEq he) hne
    intro h0
    have := congrArg (fun x=>x.testBit p) h0
    simp [tb_land,hsh,hw] at this
def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | []=>acc
  | w :: ws=>bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
lemma full_testBit (n : Nat) : full.testBit n=decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64,full.testBit r.val=true := by decide +kernel
    simp [h,this ⟨n,h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h,this]
lemma sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 64)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n=true) : acc.testBit n=true∧same ub (p,n) w=true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [bCF] at h
    cases hw : w.testBit p
    · rw [hw,bNF,bCT] at h
      exact ⟨h,by simp [same,hw]⟩
    · rw [hw,bNTr,bCF,tb_land,bAT] at h
      exact ⟨h.1,by simp [same,h.2]⟩
  · simp only [bCT,tb_land,bAT] at h
    refine ⟨h.1,?_⟩
    cases hw : w.testBit p
    · rw [hw,bNF,bCT,tb_xor,full_testBit,decide_eq_true hn,Bool.true_xor,bNT] at h
      simp [same,hw,h.2]
    · rw [hw,bNTr,bCF] at h
      simp [same,hw,h.2]
lemma sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub pm acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
lemma sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    sepFold ub pm acc l < 2 ^ 64 := by
  induction l generalizing acc with
  | nil=>exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 64
lemma sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n=true) :
    acc.testBit n=true∧l.all (same ub (p,n))=true := by
  induction l generalizing acc with
  | nil=>exact ⟨h,rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz,bCF] at h
      obtain ⟨h1,h2⟩ := ih _ h
      obtain ⟨ha,hw⟩ := sepStep_bit hn h1
      exact ⟨ha,by simp [hw,h2]⟩
    · rw [hz,bCT,Nat.zero_testBit] at h
      exact bNC h
def sepPair (u : Bool) (T : Nat) (posRows : List (Nat×Nat)) (rest : List Nat) : List (Nat×Nat×Nat) :=
  posRows.filterMap fun pm =>
    let m := sepFold u pm.2 (Nat.xor full T) rest
    bif Nat.beq m 0 then none else some (pm.1,pm.2,m)
def sepFast (u : Bool) (pm m a b z : Nat) (ka kb : Bool) : Bool :=
  let m0 := sepStep u pm m z
  bif Nat.beq m0 0 then false else
    let m1 := bif ka then sepStep u pm m0 a else m0
    bif Nat.beq m1 0 then false else
      let m2 := bif kb then sepStep u pm m1 b else m1
      !(Nat.beq m2 0)
lemma sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
    (hpos : posRows.all (posOK T)=true)
    (h : (sepPair u T posRows rest).any (fun r=>sepFast u r.2.1 r.2.2 a b (nb o a b) ka kb)=true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p,pm,m⟩,hmem,hf⟩ := lAn.mp h
  simp only [sepPair,List.mem_filterMap] at hmem
  obtain ⟨⟨p',pm'⟩,hp',hfm⟩ := hmem
  cases hm0 : Nat.beq (sepFold u pm' (Nat.xor full T) rest) 0
  · rw [hm0,bCF] at hfm
    have heq := Option.some.inj hfm
    have hp_eq : p'=p := (Prod.mk.inj heq).1
    have hpm_eq1 : pm'=pm := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hm_eq : sepFold u pm' (Nat.xor full T) rest=m := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq;subst hpm_eq1;subst hm_eq
    have hp_ok := lAT.mp hpos (p',pm') hp'
    simp only [posOK,bAT,nLt] at hp_ok
    obtain ⟨⟨hp1,hp2⟩,hpm_eq⟩ := hp_ok
    have hpm_sh := bEq hpm_eq
    subst hpm_sh
    dsimp only [sepFast] at hf
    cases h0z : Nat.beq (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
    · rw [h0z,bCF] at hf
      cases h1z : Nat.beq (bif ka then sepStep u (Nat.shiftLeft 1 p') (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
      · rw [h1z,bCF] at hf
        let mBase := sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest
        let m0 := sepStep u (Nat.shiftLeft 1 p') mBase (nb o a b)
        let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p') m0 a else m0
        let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p') m1 b else m1
        have hnz : m2≠0 := by intro hz;change !(Nat.beq m2 0)=true at hf;rw [hz,Nat.beq_refl] at hf;exact bNC hf
        have hex : ∃ n,m2.testBit n=true := by
          by_contra hnone;apply hnz;apply Nat.eq_of_testBit_eq;intro n
          rw [Nat.zero_testBit]
          cases hb : m2.testBit n
          · rfl
          · exact False.elim (hnone ⟨n,hb⟩)
        obtain ⟨n,hn_bit⟩ := hex
        have hlt_m : m2 < 2 ^ 64 := by
          have hb0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 64 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 64 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 64 := by cases ka <;> [exact hb2;exact sepStep_le hb2]
          cases kb <;> [exact hb3;exact sepStep_le hb3]
        have hn128 : n < 64 := by
          by_contra hge
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hn_bit;exact bNC hn_bit
        have ⟨hm1,hb_ok⟩ : m1.testBit n=true∧(!kb||same u (p',n) b)=true := by
          cases kb
          · exact ⟨hn_bit,by simp⟩
          · obtain ⟨h1,h2⟩ := sepStep_bit hn128 hn_bit;exact ⟨h1,by simp [h2]⟩
        have ⟨hm0,ha_ok⟩ : m0.testBit n=true∧(!ka||same u (p',n) a)=true := by
          cases ka
          · exact ⟨hm1,by simp⟩
          · obtain ⟨h1,h2⟩ := sepStep_bit hn128 hm1;exact ⟨h1,by simp [h2]⟩
        obtain ⟨hmB,hz_ok⟩ := sepStep_bit hn128 hm0
        obtain ⟨hxt,hrest⟩ := sepFold_bit hn128 rest _ hmB
        rw [tb_xor,full_testBit,decide_eq_true hn128,Bool.true_xor,bNT] at hxt
        have hsepOK : sepOK T (p',n)=true := by simp [sepOK,nLt,hp1,hn128,hp2,hxt]
        have hsepEv : sepEval u rest a b (nb o a b) ka kb (p',n)=true := by
          simp [sepEval,hz_ok,ha_ok,hb_ok,hrest]
        exact sep_sound hsepOK hsepEv
      · rw [h1z,bCT] at hf;cases hf
    · rw [h0z,bCT] at hf;cases hf
  · rw [hm0,bCT] at hfm;cases hfm
def anyR {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec false (fun x _ ih=>bif p x then true else ih) l
def allR {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun x _ ih=>bif p x then ih else false) l
def mapR {α β : Type} (f : α → β) (l : List α) : List β :=
  List.rec [] (fun x _ ih=>f x :: ih) l
def filterMapR {α β : Type} (f : α → Option β) (l : List α) : List β :=
  List.rec [] (fun x _ ih=>match f x with | none=>ih | some y=>y :: ih) l
def filterR {α : Type} (p : α → Bool) (l : List α) : List α :=
  List.rec [] (fun x _ ih=>bif p x then x :: ih else ih) l
def lenR {α : Type} (l : List α) : Nat :=
  List.rec 0 (fun _ _ ih=>Nat.add ih 1) l
lemma anyR_eq {α : Type} (p : α → Bool) (l : List α) : anyR p l=l.any p := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [anyR,List.any_cons,←ih];cases p x <;> rfl
lemma allR_eq {α : Type} (p : α → Bool) (l : List α) : allR p l=l.all p := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [allR,List.all_cons,←ih];cases p x <;> rfl
lemma mapR_eq {α β : Type} (f : α → β) (l : List α) : mapR f l=l.map f := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [mapR,List.map_cons,←ih]
lemma filterMapR_eq {α β : Type} (f : α → Option β) (l : List α) : filterMapR f l=l.filterMap f := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [filterMapR,List.filterMap_cons,←ih];cases f x <;> rfl
lemma filterR_eq {α : Type} (p : α → Bool) (l : List α) : filterR p l=l.filter p := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [filterR,List.filter_cons,←ih];cases p x <;> rfl
lemma lenR_eq {α : Type} (l : List α) : lenR l=l.length := by
  induction l with | nil=>rfl | cons x xs ih=>simp only [lenR,lLC,←ih]
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n,bit p T=true → bit n T=false → ∃ v,owns v p n) ∧
  (∀ v p n,owns v p n → v∈S∧bit p v=true∧bit n v=false) ∧
  (∀ v w p n,owns v p n → owns w p n → v=w) ∧
  (∀ v p n p' n',owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
lemma KWRooms.total {S T} (H : KWRooms S T) : ∀ p n,bit p T=true → bit n T=false → ∃ v,H.owns v p n := H.2.1
lemma KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v∈S∧bit p v=true∧bit n v=false := H.2.2.1 v p n
lemma KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v=w := H.2.2.2.1 v w p n
lemma KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
lemma kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n=>v=T∧bit p T=true∧bit n T=false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
lemma kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0∨d=1) (hab : a≠b) (ha : a∉U) (hb : b∉U)
    (hz : bin d a b∉U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n=>(v∈U∧H.owns v p n) ∨
    (H.owns z p n∧v=(if d=0 then (if bit n a=false then a else b) else (if bit p a=true then a else b)))
  have pickU : ∀ (p n : Row),(if d=0 then (if bit n a=false then a else b) else (if bit p a=true then a else b))∉U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases fMI.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v=z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨fMO (fMO hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b)=true at hp
      change bit n (bin d a b)=false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z∈U by rw [←H.unique hv hw];exact vU) hz
    · exact absurd (show z∈U by rw [←H.unique hw hv];exact wU) hz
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
lemma kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b∉U := fun h=>hfresh (fMO (fMO h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a∉U := by
      intro h
      rw [Finset.insert_eq_of_mem (fMO h : a∈insert b U)] at tight
      omega
    have hb : b∉U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0∨d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact bNC h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64&&Nat.blt n 64&&allR (fun x=>!(Nat.testBit x p)||Nat.testBit x n||Nat.beq x a) l
abbrev KwD := Nat×Nat×Nat×Nat×Nat×Nat
def findW (l : List Nat) (pm nm : Nat) : Nat :=
  List.rec 0 (fun x _ ih=>bif !(Nat.beq (Nat.land x pm) 0)&&Nat.beq (Nat.land x nm) 0 then x else ih) l
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1&&T.testBit q.2.2.2.1&&T.testBit q.2.2.2.2.2&&!(T.testBit q.2.1)&&!(T.testBit q.2.2.1)&&!(T.testBit q.2.2.2.2.1)&&Nat.blt q.2.1 64&&Nat.blt q.2.2.1 64&&Nat.blt q.2.2.2.2.1 64
def only2F (pm nam pam nm a : Nat) (l : List Nat) : Bool :=
  List.rec true (fun x _ ih=>(Nat.beq x a||((Nat.beq (Nat.land x pm) 0||!(Nat.beq (Nat.land x nam) 0))&&(Nat.beq (Nat.land x pam) 0||!(Nat.beq (Nat.land x nm) 0))))&&ih) l
def onlyEdgeLoop (pm nm nam pam nbm pbm a b : Nat) (l : List Nat) : Bool :=
  let nanb := Nat.lor nam nbm;let papb := Nat.lor pam pbm
  List.rec true (fun x _ ih=>
    (bif Nat.beq x a then
      (Nat.beq (Nat.land x pm) 0||!(Nat.beq (Nat.land x nbm) 0))&&(Nat.beq (Nat.land x pbm) 0||!(Nat.beq (Nat.land x nm) 0))
     else bif Nat.beq x b then
      (Nat.beq (Nat.land x pm) 0||!(Nat.beq (Nat.land x nam) 0))&&(Nat.beq (Nat.land x pam) 0||!(Nat.beq (Nat.land x nm) 0))
     else
      (Nat.beq (Nat.land x pm) 0||Nat.beq (Nat.land x nanb) nanb)&&(!(Nat.beq (Nat.land x nm) 0)||Nat.beq (Nat.land x papb) 0))&&ih) l
def onlyEdgeAB (q : KwD) (a b : Nat) (l : List Nat) : Bool :=
  !(Nat.beq a b)&&onlyEdgeLoop (Nat.shiftLeft 1 q.1) (Nat.shiftLeft 1 q.2.1) (Nat.shiftLeft 1 q.2.2.1) (Nat.shiftLeft 1 q.2.2.2.1) (Nat.shiftLeft 1 q.2.2.2.2.1) (Nat.shiftLeft 1 q.2.2.2.2.2) a b l
lemma tb_lt64 {T p : Nat} (hT : T < 2^64) (hp : T.testBit p=true) : p < 64 := by
  by_contra hge
  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hT (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
  rw [this] at hp;exact bNC hp
lemma land_lor_eq_tb {x a b : Nat} (h : Nat.beq (Nat.land x (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b))) (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b))=true) :
    x.testBit a=true∧x.testBit b=true := by
  have he := bEq h
  have h1 := congrArg (fun v=>v.testBit a) he
  have h2 := congrArg (fun v=>v.testBit b) he
  simp [tb_land,Nat.testBit_or,Nat.testBit_shiftLeft] at h1 h2
  exact ⟨h1,h2⟩
lemma land_lor_zero_tb {x a b : Nat} (h : Nat.beq (Nat.land x (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b))) 0=true) :
    x.testBit a=false∧x.testBit b=false := by
  have he := bEq h
  have h1 := congrArg (fun v=>v.testBit a) he
  have h2 := congrArg (fun v=>v.testBit b) he
  simp [tb_land,Nat.testBit_or,Nat.testBit_shiftLeft] at h1 h2
  exact ⟨h1,h2⟩
lemma only2F_ok {p na pa n a : Nat} {l : List Nat} (hp : p < 64) (hna : na < 64) (hpa : pa < 64) (hn : n < 64)
    (h : only2F (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 na) (Nat.shiftLeft 1 pa) (Nat.shiftLeft 1 n) a l=true) :
    only l p na a=true∧only l pa n a=true := by
  suffices hs : ∀ x∈l,(!(x.testBit p)||x.testBit na||Nat.beq x a)=true∧(!(x.testBit pa)||x.testBit n||Nat.beq x a)=true by
    refine ⟨?_,?_⟩ <;> simp only [only,allR_eq,bAT,nLt,lAT]
    · exact ⟨⟨hp,hna⟩,fun x hx=>(hs x hx).1⟩
    · exact ⟨⟨hpa,hn⟩,fun x hx=>(hs x hx).2⟩
  induction l with
  | nil=>intro x hx;cases hx
  | cons y ys ih =>
    change ((Nat.beq y a||((Nat.beq (Nat.land y (Nat.shiftLeft 1 p)) 0||!(Nat.beq (Nat.land y (Nat.shiftLeft 1 na)) 0))&&(Nat.beq (Nat.land y (Nat.shiftLeft 1 pa)) 0||!(Nat.beq (Nat.land y (Nat.shiftLeft 1 n)) 0))))&&only2F _ _ _ _ a ys)=true at h
    rw [bAT] at h
    intro x hx;rcases lMC.mp hx with rfl | hx
    · have h1 := h.1
      rw [testBit_land_shl1,testBit_land_shl1,testBit_land_shl1,testBit_land_shl1,Bool.not_not,Bool.not_not] at h1
      rcases bOT _ _ |>.mp h1 with hb | hb
      · simp [hb]
      · rw [bAT] at hb;simp [hb.1,hb.2]
    · exact ih h.2 x hx
lemma onlyEdgeAB_ok {q : KwD} {a b : Nat} {l : List Nat}
    (hp : q.1 < 64) (hn : q.2.1 < 64) (hna : q.2.2.1 < 64) (hpa : q.2.2.2.1 < 64) (hnb : q.2.2.2.2.1 < 64) (hpb : q.2.2.2.2.2 < 64)
    (h : onlyEdgeAB q a b l=true) :
    only l q.1 q.2.2.1 a=true∧only l q.2.2.2.1 q.2.1 a=true∧only l q.1 q.2.2.2.2.1 b=true∧only l q.2.2.2.2.2 q.2.1 b=true∧!(Nat.beq a b)=true := by
  unfold onlyEdgeAB at h;rw [bAT] at h
  suffices hs : ∀ x∈l,(!(x.testBit q.1)||x.testBit q.2.2.1||Nat.beq x a)=true∧(!(x.testBit q.2.2.2.1)||x.testBit q.2.1||Nat.beq x a)=true ∧
      (!(x.testBit q.1)||x.testBit q.2.2.2.2.1||Nat.beq x b)=true∧(!(x.testBit q.2.2.2.2.2)||x.testBit q.2.1||Nat.beq x b)=true by
    refine ⟨?_,?_,?_,?_,h.1⟩ <;> simp only [only,allR_eq,bAT,nLt,lAT]
    · exact ⟨⟨hp,hna⟩,fun x hx=>(hs x hx).1⟩
    · exact ⟨⟨hpa,hn⟩,fun x hx=>(hs x hx).2.1⟩
    · exact ⟨⟨hp,hnb⟩,fun x hx=>(hs x hx).2.2.1⟩
    · exact ⟨⟨hpb,hn⟩,fun x hx=>(hs x hx).2.2.2⟩
  have hrec : onlyEdgeLoop (Nat.shiftLeft 1 q.1) (Nat.shiftLeft 1 q.2.1) (Nat.shiftLeft 1 q.2.2.1) (Nat.shiftLeft 1 q.2.2.2.1) (Nat.shiftLeft 1 q.2.2.2.2.1) (Nat.shiftLeft 1 q.2.2.2.2.2) a b l=true := h.2
  clear h
  revert hrec
  induction l with
  | nil=>intro _ x hx;cases hx
  | cons y ys ih =>
    intro hrec
    change ((bif Nat.beq y a then
      (Nat.beq (Nat.land y (Nat.shiftLeft 1 q.1)) 0||!(Nat.beq (Nat.land y (Nat.shiftLeft 1 q.2.2.2.2.1)) 0))&&(Nat.beq (Nat.land y (Nat.shiftLeft 1 q.2.2.2.2.2)) 0||!(Nat.beq (Nat.land y (Nat.shiftLeft 1 q.2.1)) 0))
     else bif Nat.beq y b then
      (Nat.beq (Nat.land y (Nat.shiftLeft 1 q.1)) 0||!(Nat.beq (Nat.land y (Nat.shiftLeft 1 q.2.2.1)) 0))&&(Nat.beq (Nat.land y (Nat.shiftLeft 1 q.2.2.2.1)) 0||!(Nat.beq (Nat.land y (Nat.shiftLeft 1 q.2.1)) 0))
     else
      (Nat.beq (Nat.land y (Nat.shiftLeft 1 q.1)) 0||Nat.beq (Nat.land y (Nat.lor (Nat.shiftLeft 1 q.2.2.1) (Nat.shiftLeft 1 q.2.2.2.2.1))) (Nat.lor (Nat.shiftLeft 1 q.2.2.1) (Nat.shiftLeft 1 q.2.2.2.2.1)))&&(!(Nat.beq (Nat.land y (Nat.shiftLeft 1 q.2.1)) 0)||Nat.beq (Nat.land y (Nat.lor (Nat.shiftLeft 1 q.2.2.2.1) (Nat.shiftLeft 1 q.2.2.2.2.2))) 0))&&onlyEdgeLoop _ _ _ _ _ _ a b ys)=true at hrec
    rw [bAT] at hrec
    intro x hx;rcases lMC.mp hx with rfl | hx
    · have hc := hrec.1
      cases ha : Nat.beq x a
      · rw [ha,bCF] at hc
        cases hb : Nat.beq x b
        · rw [hb,bCF,bAT] at hc
          obtain ⟨h1,h2⟩ := hc
          rw [testBit_land_shl1] at h1 h2;rw [Bool.not_not] at h2
          have hp1 : (!(x.testBit q.1)||x.testBit q.2.2.1)=true∧(!(x.testBit q.1)||x.testBit q.2.2.2.2.1)=true := by
            rcases bOT _ _ |>.mp h1 with h | h
            · simp [h]
            · obtain ⟨t1,t2⟩ := land_lor_eq_tb h;simp [t1,t2]
          have hn1 : (!(x.testBit q.2.2.2.1)||x.testBit q.2.1)=true∧(!(x.testBit q.2.2.2.2.2)||x.testBit q.2.1)=true := by
            rcases bOT _ _ |>.mp h2 with h | h
            · simp [h]
            · obtain ⟨t1,t2⟩ := land_lor_zero_tb h;simp [t1,t2]
          exact ⟨by simp [hp1.1],by simp [hn1.1],by simp [hp1.2],by simp [hn1.2]⟩
        · rw [hb,bCT,bAT] at hc
          rw [testBit_land_shl1,testBit_land_shl1,testBit_land_shl1,testBit_land_shl1,Bool.not_not,Bool.not_not] at hc
          exact ⟨by simp [hc.1],by simp [hc.2],by simp [hb],by simp [hb]⟩
      · rw [ha,bCT,bAT] at hc
        rw [testBit_land_shl1,testBit_land_shl1,testBit_land_shl1,testBit_land_shl1,Bool.not_not,Bool.not_not] at hc
        exact ⟨by simp [ha],by simp [ha],by simp [hc.1],by simp [hc.2]⟩
    · exact ih hrec.2 x hx
def kwList (l : List Nat) (q : KwD) : Bool :=
  let pm := Nat.shiftLeft 1 q.1;let nam := Nat.shiftLeft 1 q.2.2.1
  let a := findW l pm nam
  bif Nat.beq q.1 q.2.2.2.2.2&&Nat.beq q.2.1 q.2.2.2.2.1 then
    let nm := Nat.shiftLeft 1 q.2.1
    only2F pm nam (Nat.shiftLeft 1 q.2.2.2.1) nm a l&&(Nat.beq (Nat.land a pm) 0||!(Nat.beq (Nat.land a nm) 0))
  else
    let b := findW l pm (Nat.shiftLeft 1 q.2.2.2.2.1)
    onlyEdgeAB q a b l
lemma only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a=true) (tp : T.testBit p=true) (tn : T.testBit n=false) :
    ∃ (hp : p < 64) (hn : n < 64),H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,allR_eq,bAT,nLt,lAT,bOT,bNT] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W];exact tp) (by rw [bit_W];exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := lMM.mp (lMF.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1;exact bNC h1
  · rw [h] at h2;exact bNC h2
  · rw [bEq h] at hv
    exact hv
lemma findW_lt {l : List Nat} (lt : ∀ x∈l,x < 2^64) (pm nm : Nat) : findW l pm nm < 2^64 := by
  induction l with
  | nil=>exact Nat.two_pow_pos 64
  | cons x xs ih =>
    change (bif !(Nat.beq (Nat.land x pm) 0)&&Nat.beq (Nat.land x nm) 0 then x else findW xs pm nm) < 2^64
    cases (!(Nat.beq (Nat.land x pm) 0)&&Nat.beq (Nat.land x nm) 0)
    · exact ih (fun y hy=>lt y (by simp [hy]))
    · exact lt x (by simp)
lemma kw_sound {T k : Nat} {l : List Nat} (hTlt : T < 2^64) (nd : (l.map W).Nodup) (size : l.length=k+1) (lt : ∀ x∈l,x < 2^64) (q : KwD)
    (hT : kwOK T q=true) (h : kwList l q=true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [lTC nd,lLM] at lb
  obtain ⟨H⟩ := kwTight run (by rw [lTC nd,lLM];omega)
  simp only [kwOK,bAT,bNT,nLt] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩,hn⟩,hna⟩,hnb⟩ := hT
  have hp := tb_lt64 hTlt t1;have hpa := tb_lt64 hTlt t2;have hpb := tb_lt64 hTlt t3
  unfold kwList at h;dsimp only at h
  cases hc : (Nat.beq q.1 q.2.2.2.2.2&&Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,bCF] at h
    obtain ⟨h1,h2,h4,h5,h6⟩ := onlyEdgeAB_ok hp hn hna hpa hnb hpb h
    obtain ⟨_,_,o1⟩ := only_own H h1 t1 t5;obtain ⟨_,_,o2⟩ := only_own H h2 t2 t4
    obtain ⟨_,_,o3⟩ := only_own H h4 t1 t6;obtain ⟨_,_,o4⟩ := only_own H h5 t3 t4
    have := W_inj (findW_lt lt _ _) (findW_lt lt _ _) (H.unique (H.rect o1 o2) (H.rect o3 o4))
    rw [this,Nat.beq_refl] at h6;exact bNC h6
  · rw [hc,bCT,bAT] at h
    obtain ⟨h1,h2⟩ := only2F_ok hp hna hpa hn h.1
    obtain ⟨_,_,o1⟩ := only_own H h1 t1 t5;obtain ⟨_,_,o2⟩ := only_own H h2 t2 t4
    have v := (H.valid (H.rect o1 o2)).2;rw [bit_W,bit_W] at v
    have h3 := h.2;rw [testBit_land_shl1,testBit_land_shl1,Bool.not_not,v.1,v.2] at h3;exact bNC h3
def KWIndep (S : Finset Sig) (T : Sig) (P : Finset Sig) : Prop :=
  ∃ own : Sig → Row → Row → Prop,
    (∀ v p n,own v p n → v∈P∧bit p v=true∧bit n v=false) ∧
    (∀ v w p n,own v p n → own w p n → v=w) ∧
    (∀ v p n p' n',own v p n → own v p' n' → own v p n') ∧
    (∀ v∈P,∀ p n,bit p T=true → bit n T=false →
      bit p v=true → bit n v=false →
      (∀ u∈S,u≠v → ¬(bit p u=true∧bit n u=false)) → own v p n)
def KWCover (m : Nat) (S : Finset Sig) (T : Sig) : Prop :=
  ∃ col : Sig → Fin m,∀ c : Fin m,KWIndep S T (S.filter fun v=>col v=c)
lemma kwIndep_singleton (S : Finset Sig) (T a : Sig) : KWIndep S T {a} := by
  refine ⟨fun v p n=>v=a∧bit p a=true∧bit n a=false,?_,?_,?_,?_⟩
  · rintro v p n ⟨rfl,hp,hn⟩;exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩;rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn'⟩;exact ⟨rfl,hp,hn'⟩
  · intro v hv p n _ _ hp hn _;rw [Finset.mem_singleton.mp hv] at *;exact ⟨rfl,hp,hn⟩
lemma mono_bin_no_sep {d : Nat} (d01 : d=0∨d=1) {a b : Sig} {p n : Row}
    (ha : ¬(bit p a=true∧bit n a=false)) (hb : ¬(bit p b=true∧bit n b=false)) :
    ¬(bit p (bin d a b)=true∧bit n (bin d a b)=false) := by
  rw [bit_bin,bit_bin]
  rcases d01 with rfl | rfl <;>
    cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
lemma kwIndep_drop {T a b : Sig} {U P : Finset Sig} {d : Nat} (d01 : d=0∨d=1)
    (haP : a∉P) (hbP : b∉P)
    (h : KWIndep (insert (bin d a b) U) T P) :
    KWIndep (insert a (insert b U)) T P := by
  obtain ⟨own,hval,huniq,hrect,hcov⟩ := h
  refine ⟨own,hval,huniq,hrect,?_⟩
  intro v hv p n hpT hnT hpv hnv honly
  apply hcov v hv p n hpT hnT hpv hnv
  intro u hu huv
  rcases fMI.mp hu with rfl | huU
  · apply mono_bin_no_sep d01
    · exact honly a (by simp) (fun h=>haP (h ▸ hv))
    · exact honly b (by simp) (fun h=>hbP (h ▸ hv))
  · exact honly u (fMO (fMO huU)) huv
lemma kwIndep_subset {S P Q : Finset Sig} {T : Sig} (hQP : Q⊆P) (h : KWIndep S T P) : KWIndep S T Q := by
  obtain ⟨own,hval,huniq,hrect,hcov⟩ := h
  refine ⟨fun v p n=>v∈Q∧own v p n,?_,?_,?_,?_⟩
  · rintro v p n ⟨hvQ,ho⟩;exact ⟨hvQ,(hval v p n ho).2⟩
  · rintro v w p n ⟨_,ho1⟩ ⟨_,ho2⟩;exact huniq v w p n ho1 ho2
  · rintro v p n p' n' ⟨hvQ,ho1⟩ ⟨_,ho2⟩;exact ⟨hvQ,hrect v p n p' n' ho1 ho2⟩
  · intro v hvQ p n hpT hnT hpv hnv honly;exact ⟨hvQ,hcov v (hQP hvQ) p n hpT hnT hpv hnv honly⟩
lemma kwIndep_fork2 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d=0∨d=1)
    (hab : a≠b) (haU : a∉U) (hbU : b∉U)
    (hP' : P'⊆insert (bin d a b) U) (hzP' : bin d a b∈P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert a (insert b (P'.erase (bin d a b)))) := by
  classical
  obtain ⟨own',hval',huniq',hrect',hcov'⟩ := h
  have hPU : P'.erase (bin d a b)⊆U := by
    intro v hv;obtain ⟨hnz,hvP⟩ := Finset.mem_erase.mp hv
    exact (fMI.mp (hP' hvP)).resolve_left hnz
  let pick : Row → Row → Sig := fun p n=>if d=0 then (if bit n a=false then a else b) else (if bit p a=true then a else b)
  have pick_not : ∀ p n,pick p n∉P'.erase (bin d a b) := by
    intro p n hm;have := hPU hm;simp only [pick] at this
    split at this <;> split at this <;> contradiction
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v∈P'.erase (bin d a b)∧own' v p n)∨(own' (bin d a b) p n∧v=pick p n)
  refine ⟨own,?_,?_,?_,?_⟩
  · intro v p n ho
    rcases ho with ⟨hv,ho⟩ | ⟨ho,rfl⟩
    · exact ⟨fMO (fMO hv),(hval' v p n ho).2⟩
    · obtain ⟨_,hpz,hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨by simp only [pick];split <;> split <;> simp,?_⟩
      simp only [pick]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa,na,pb,nb'] at hpz hnz ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,rfl⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,rfl⟩
    · exact huniq' v w p n ho1 ho2
    · exact absurd (huniq' v (bin d a b) p n ho1 ho2 ▸ hv) (Finset.notMem_erase (bin d a b) P')
    · exact absurd (huniq' (bin d a b) w p n ho1 ho2 ▸ hw) (Finset.notMem_erase (bin d a b) P')
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,e1⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,e2⟩
    · exact Or.inl ⟨hv,hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) (pick_not p' n')
    · exact absurd (e1 ▸ hw) (pick_not p n)
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2,?_⟩
      simp only [pick] at e1 e2 ⊢
      by_cases hd0 : d=0
      · rw [if_pos hd0] at e2 ⊢;exact e2
      · rw [if_neg hd0] at e1 ⊢;exact e1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases fMI.mp hv with hva | hv1
    · subst v;have hnoU : ∀ u∈U,¬(bit p u=true∧bit n u=false) := fun u hu =>
        honly u (fMO (fMO hu)) (fun h=>haU (h ▸ hu))
      obtain ⟨w,hw,hpw,hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w=bin d a b := (fMI.mp hw).resolve_right (fun hu=>hnoU w hu ⟨hpw,hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz=>hnoU u ((fMI.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz,?_⟩
      simp only [pick];rcases d01 with rfl | rfl <;> simp [hpv,hnv]
    · rcases fMI.mp hv1 with hvb | hv2
      · subst v;have hnoU : ∀ u∈U,¬(bit p u=true∧bit n u=false) := fun u hu =>
          honly u (fMO (fMO hu)) (fun h=>hbU (h ▸ hu))
        have hnoa : ¬(bit p a=true∧bit n a=false) := honly a (by simp) hab
        obtain ⟨w,hw,hpw,hnw⟩ := mono_row_difference tail rfl hpT hnT
        have hwz : w=bin d a b := (fMI.mp hw).resolve_right (fun hu=>hnoU w hu ⟨hpw,hnw⟩)
        subst hwz
        have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
          (fun u hu huz=>hnoU u ((fMI.mp hu).resolve_left huz))
        refine Or.inr ⟨hoz,?_⟩
        rw [bit_bin] at hpw hnw
        simp only [pick]
        rcases d01 with rfl | rfl <;>
          cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa,na,pb,nb'] at hpw hnw hnoa ⊢
      · refine Or.inl ⟨hv2,?_⟩
        have hvU : v∈U := hPU hv2
        apply hcov' v (Finset.mem_of_mem_erase hv2) p n hpT hnT hpv hnv
        intro u hu huv
        rcases fMI.mp hu with rfl | huU
        · exact mono_bin_no_sep d01 (honly a (by simp) (fun h=>haU (h ▸ hvU))) (honly b (by simp) (fun h=>hbU (h ▸ hvU)))
        · exact honly u (fMO (fMO huU)) huv
lemma kwIndep_fork1 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d=0∨d=1)
    (hab : a≠b) (hbU : b∉U)
    (hP' : P'⊆insert (bin d a b) U) (hzP' : bin d a b∈P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert b ((P'.erase (bin d a b)).erase a)) := by
  classical
  obtain ⟨own',hval',huniq',hrect',hcov'⟩ := h
  let Q := (P'.erase (bin d a b)).erase a
  have hQU : Q⊆U := by
    intro v hv
    obtain ⟨hnz,hvP⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
    exact (fMI.mp (hP' hvP)).resolve_left hnz
  have hbQ : b∉Q := fun hb=>hbU (hQU hb)
  let pickB : Row → Row → Prop := fun p n=>if d=0 then bit n a=true else bit p a=false
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v∈Q∧own' v p n)∨(own' (bin d a b) p n∧v=b∧pickB p n)
  refine ⟨own,?_,?_,?_,?_⟩
  · intro v p n ho
    rcases ho with ⟨hv,ho⟩ | ⟨ho,hveq,hpb⟩
    · exact ⟨fMO hv,(hval' v p n ho).2⟩
    · subst v
      obtain ⟨_,hpz,hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨Finset.mem_insert_self _ _,?_⟩
      simp only [pickB] at hpb
      rcases d01 with h0 | h1
      · rw [h0] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa,na,pb,nb'] at hpz hnz hpb ⊢
      · rw [h1] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa,na,pb,nb'] at hpz hnz hpb ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,hv,_⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,hw,_⟩
    · exact huniq' v w p n ho1 ho2
    · have hv' : v∈P'.erase (bin d a b) := Finset.mem_of_mem_erase hv
      rw [huniq' v (bin d a b) p n ho1 ho2] at hv';exact absurd hv' (Finset.notMem_erase (bin d a b) P')
    · have hw' : w∈P'.erase (bin d a b) := Finset.mem_of_mem_erase hw
      rw [←huniq' (bin d a b) w p n ho1 ho2] at hw';exact absurd hw' (Finset.notMem_erase (bin d a b) P')
    · rw [hv,hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,e1,hpb1⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,e2,hpb2⟩
    · exact Or.inl ⟨hv,hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) hbQ
    · exact absurd (e1 ▸ hw) hbQ
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2,e1,?_⟩
      simp only [pickB] at hpb1 hpb2 ⊢
      by_cases hd0 : d=0
      · rw [if_pos hd0] at hpb2 ⊢;exact hpb2
      · rw [if_neg hd0] at hpb1 ⊢;exact hpb1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases fMI.mp hv with hvb | hvQ
    · subst v;have hnoU : ∀ u∈U,¬(bit p u=true∧bit n u=false) := fun u hu =>
        honly u (fMO (fMO hu)) (fun h=>hbU (h ▸ hu))
      have hnoa : ¬(bit p a=true∧bit n a=false) := honly a (by simp) hab
      obtain ⟨w,hw,hpw,hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w=bin d a b := (fMI.mp hw).resolve_right (fun hu=>hnoU w hu ⟨hpw,hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz=>hnoU u ((fMI.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz,rfl,?_⟩
      rw [bit_bin] at hpw hnw
      simp only [pickB]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa,na,pb,nb'] at hpw hnw hnoa ⊢
    · refine Or.inl ⟨hvQ,?_⟩
      have hvU : v∈U := hQU hvQ
      have hva : v≠a := (Finset.mem_erase.mp hvQ).1
      apply hcov' v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvQ)) p n hpT hnT hpv hnv
      intro u hu huv
      rcases fMI.mp hu with rfl | huU
      · exact mono_bin_no_sep d01 (honly a (by simp) hva.symm) (honly b (by simp) (fun h=>hbU (h ▸ hvU)))
      · exact honly u (fMO (fMO huU)) huv
lemma kwCover_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) :
    KWCover (k+2 - S.card) S T := by
  classical
  induction run using Live.ind with
  | stop hp =>
    refine ⟨fun _=>⟨0,by simp⟩,fun c=>?_⟩
    have hc0 : c.val=0 := by have := c.isLt;simp at this;omega
    have hfilt : ({T} : Finset Sig).filter (fun _=>(⟨0,by simp⟩ : Fin (0+2 - ({T} : Finset Sig).card))=c)={T} := by
      ext v;simp [Fin.ext_iff,hc0]
    rw [hfilt];exact kwIndep_singleton {T} T T
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    have hzU : bin d a b∉U := fun h=>hfresh (fMO (fMO h))
    have d01 : d=0∨d=1 := by rcases hd with h | ⟨h,_⟩;omega;exact bNC h
    have hcard' : (insert (bin d a b) U).card=U.card+1 := Finset.card_insert_of_notMem hzU
    have hsz : (insert (bin d a b) U).card ≤ k+1 := live_size tail
    obtain ⟨col',hcol'⟩ := ih
    have hm'_eq : k+2 - (insert (bin d a b) U).card=k+1 - U.card := by omega
    by_cases haU : a∈U <;> by_cases hbU : b∈U
    · have hS : insert a (insert b U)=U := by rw [Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU]
      have hcardS : (insert a (insert b U)).card=U.card := by rw [hS]
      let col : Sig → Fin ((k+1)+2 - (insert a (insert b U)).card) := fun v =>
        if v=a then ⟨k+2 - (insert (bin d a b) U).card,by omega⟩
        else if v=b then ⟨k+2 - (insert (bin d a b) U).card+1,by omega⟩
        else ⟨(col' v).val,by have := (col' v).isLt;omega⟩
      refine ⟨col,fun c=>?_⟩
      by_cases hca : c.val=k+2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v=>col v=c)={a} := by
          ext v;simp only [fMF,Finset.mem_singleton,col,Fin.ext_iff,hca]
          constructor
          · rintro ⟨_,hv⟩;split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv;omega
            · dsimp at hv;have := (col' v).isLt;omega
          · rintro rfl;simp
        rw [hfilt];exact kwIndep_singleton _ T a
      · by_cases hcb : c.val=k+2 - (insert (bin d a b) U).card+1
        · have hfilt : (insert a (insert b U)).filter (fun v=>col v=c)={b} := by
            ext v;simp only [fMF,Finset.mem_singleton,col,Fin.ext_iff,hcb]
            constructor
            · rintro ⟨_,hv⟩;split_ifs at hv with h1 h2
              · dsimp at hv;omega
              · exact h2
              · dsimp at hv;have := (col' v).isLt;omega
            · rintro rfl;simp [hab.symm]
          rw [hfilt];exact kwIndep_singleton _ T b
        · have hclt : c.val < k+2 - (insert (bin d a b) U).card := by have := c.isLt;omega
          let c' : Fin (k+2 - (insert (bin d a b) U).card) := ⟨c.val,hclt⟩
          let P := (insert a (insert b U)).filter (fun v=>col v=c)
          have hPsub : P⊆(insert (bin d a b) U).filter (fun v=>col' v=c') := by
            intro v hv;simp only [P,fMF,col,Fin.ext_iff,c'] at hv ⊢
            obtain ⟨hvS,hvcol⟩ := hv
            have hva : v≠a := by rintro rfl;simp at hvcol;exact hca hvcol.symm
            have hvb : v≠b := by rintro rfl;simp [hab.symm] at hvcol;exact hcb hvcol.symm
            simp only [hva,hvb,↓reduceIte] at hvcol
            exact ⟨fMO (hS ▸ hvS),hvcol⟩
          have haP : a∉P := by intro hm;simp only [P,fMF,col,↓reduceIte,Fin.ext_iff] at hm;exact hca hm.2.symm
          have hbP : b∉P := by intro hm;simp only [P,fMF,col,hab.symm,↓reduceIte,Fin.ext_iff] at hm;exact hcb hm.2.symm
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card=U.card+1 := by
        rw [Finset.insert_eq_of_mem (fMO haU),Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k+1)+2 - (insert a (insert b U)).card) := fun v =>
        if v=a then ⟨k+2 - (insert (bin d a b) U).card,by omega⟩
        else if v=b then ⟨(col' (bin d a b)).val,by have := (col' (bin d a b)).isLt;omega⟩
        else ⟨(col' v).val,by have := (col' v).isLt;omega⟩
      refine ⟨col,fun c=>?_⟩
      by_cases hca : c.val=k+2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v=>col v=c)={a} := by
          ext v;simp only [fMF,Finset.mem_singleton,col,Fin.ext_iff,hca]
          constructor
          · rintro ⟨_,hv⟩;split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv;have := (col' (bin d a b)).isLt;omega
            · dsimp at hv;have := (col' v).isLt;omega
          · rintro rfl;simp
        rw [hfilt];exact kwIndep_singleton _ T a
      · have hclt : c.val < k+2 - (insert (bin d a b) U).card := by have := c.isLt;omega
        let c' : Fin (k+2 - (insert (bin d a b) U).card) := ⟨c.val,hclt⟩
        by_cases hcz : col' (bin d a b)=c'
        · have hczv : (col' (bin d a b)).val=c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v=>col v=c) =
              insert b ((((insert (bin d a b) U).filter (fun v=>col' v=c')).erase (bin d a b)).erase a) := by
            ext v
            simp only [fMF,fMI,Finset.mem_erase,col,Fin.ext_iff,c']
            constructor
            · rintro ⟨hvS,hvcol⟩
              by_cases hva : v=a
              · subst hva;simp at hvcol;exact absurd hvcol.symm hca
              · by_cases hvb : v=b
                · exact Or.inl hvb
                · simp only [hva,hvb,↓reduceIte] at hvcol
                  have hvU : v∈U := by rcases hvS with rfl | rfl | h;exact absurd rfl hva;exact absurd rfl hvb;exact h
                  exact Or.inr ⟨hva,fun h=>hzU (h ▸ hvU),Or.inr hvU,hvcol⟩
            · rintro (rfl | ⟨hva,hvz,hv',hvcol⟩)
              · exact ⟨Or.inr (Or.inl rfl),by simp [hab.symm,hczv]⟩
              · have hvU : v∈U := hv'.resolve_left hvz
                have hvb : v≠b := fun h=>hbU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU),by simp [hva,hvb,hvcol]⟩
          rw [hfilt]
          exact kwIndep_fork1 d01 hab hbU (Finset.filter_subset _ _) (fMF.mpr ⟨by simp,hcz⟩) tail (hcol' c')
        · let P := (insert a (insert b U)).filter (fun v=>col v=c)
          have hPsub : P⊆(insert (bin d a b) U).filter (fun v=>col' v=c') := by
            intro v hv;simp only [P,fMF,col,Fin.ext_iff,c'] at hv ⊢
            obtain ⟨hvS,hvcol⟩ := hv
            have hva : v≠a := by rintro rfl;simp at hvcol;exact hca hvcol.symm
            have hvb : v≠b := by rintro rfl;simp [hab.symm] at hvcol;exact hcz (Fin.ext hvcol)
            simp only [hva,hvb,↓reduceIte] at hvcol
            have hvU : v∈U := by rcases fMI.mp hvS with rfl | h;exact absurd rfl hva;exact (fMI.mp h).resolve_left hvb
            exact ⟨fMO hvU,hvcol⟩
          have haP : a∉P := by intro hm;simp only [P,fMF,col,↓reduceIte,Fin.ext_iff] at hm;exact hca hm.2.symm
          have hbP : b∉P := by intro hm;simp only [P,fMF,col,hab.symm,↓reduceIte,Fin.ext_iff] at hm;exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcomm : bin d a b=bin d b a := by rcases d01 with rfl | rfl <;> simp [bin,BitVec.and_comm,BitVec.or_comm]
      have hcardS : (insert a (insert b U)).card=U.card+1 := by
        rw [Finset.insert_eq_of_mem hbU,Finset.card_insert_of_notMem haU]
      let col : Sig → Fin ((k+1)+2 - (insert a (insert b U)).card) := fun v =>
        if v=b then ⟨k+2 - (insert (bin d a b) U).card,by omega⟩
        else if v=a then ⟨(col' (bin d a b)).val,by have := (col' (bin d a b)).isLt;omega⟩
        else ⟨(col' v).val,by have := (col' v).isLt;omega⟩
      refine ⟨col,fun c=>?_⟩
      by_cases hcb : c.val=k+2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v=>col v=c)={b} := by
          ext v;simp only [fMF,Finset.mem_singleton,col,Fin.ext_iff,hcb]
          constructor
          · rintro ⟨_,hv⟩;split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv;have := (col' (bin d a b)).isLt;omega
            · dsimp at hv;have := (col' v).isLt;omega
          · rintro rfl;simp
        rw [hfilt];exact kwIndep_singleton _ T b
      · have hclt : c.val < k+2 - (insert (bin d a b) U).card := by have := c.isLt;omega
        let c' : Fin (k+2 - (insert (bin d a b) U).card) := ⟨c.val,hclt⟩
        by_cases hcz : col' (bin d a b)=c'
        · have hczv : (col' (bin d a b)).val=c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v=>col v=c) =
              insert a ((((insert (bin d a b) U).filter (fun v=>col' v=c')).erase (bin d a b)).erase b) := by
            ext v
            simp only [fMF,fMI,Finset.mem_erase,col,Fin.ext_iff,c']
            constructor
            · rintro ⟨hvS,hvcol⟩
              by_cases hvb : v=b
              · subst hvb;simp at hvcol;exact absurd hvcol.symm hcb
              · by_cases hva : v=a
                · exact Or.inl hva
                · simp only [hvb,hva,↓reduceIte] at hvcol
                  have hvU : v∈U := by rcases hvS with rfl | rfl | h;exact absurd rfl hva;exact absurd rfl hvb;exact h
                  exact Or.inr ⟨hvb,fun h=>hzU (h ▸ hvU),Or.inr hvU,hvcol⟩
            · rintro (rfl | ⟨hvb,hvz,hv',hvcol⟩)
              · exact ⟨Or.inl rfl,by simp [hab,hczv]⟩
              · have hvU : v∈U := hv'.resolve_left hvz
                have hva : v≠a := fun h=>haU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU),by simp [hvb,hva,hvcol]⟩
          rw [hfilt,Finset.insert_comm a b U]
          have hmem' : bin d b a∈(insert (bin d b a) U).filter (fun v=>col' v=c') := by
            rw [←hcomm];exact fMF.mpr ⟨by simp,hcz⟩
          have htail' : Live false T k (insert (bin d b a) U) := by rw [←hcomm];exact tail
          have hcc' : KWIndep (insert (bin d b a) U) T ((insert (bin d b a) U).filter (fun v=>col' v=c')) := by
            rw [←hcomm];exact hcol' c'
          have h1 := kwIndep_fork1 d01 hab.symm haU (Finset.filter_subset _ _) hmem' htail' hcc'
          rw [←hcomm] at h1;exact h1
        · let P := (insert a (insert b U)).filter (fun v=>col v=c)
          have hPsub : P⊆(insert (bin d a b) U).filter (fun v=>col' v=c') := by
            intro v hv;simp only [P,fMF,col,Fin.ext_iff,c'] at hv ⊢
            obtain ⟨hvS,hvcol⟩ := hv
            have hvb : v≠b := by rintro rfl;simp at hvcol;exact hcb hvcol.symm
            have hva : v≠a := by rintro rfl;simp [hab] at hvcol;exact hcz (Fin.ext hvcol)
            simp only [hvb,hva,↓reduceIte] at hvcol
            have hvU : v∈U := by rcases fMI.mp hvS with rfl | h;exact absurd rfl hva;exact (fMI.mp h).resolve_left hvb
            exact ⟨fMO hvU,hvcol⟩
          have hbP : b∉P := by intro hm;simp only [P,fMF,col,↓reduceIte,Fin.ext_iff] at hm;exact hcb hm.2.symm
          have haP : a∉P := by intro hm;simp only [P,fMF,col,hab,↓reduceIte,Fin.ext_iff] at hm;exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card=U.card+2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab,haU]),Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k+1)+2 - (insert a (insert b U)).card) := fun v =>
        if v=a∨v=b then ⟨(col' (bin d a b)).val,by have := (col' (bin d a b)).isLt;omega⟩
        else ⟨(col' v).val,by have := (col' v).isLt;omega⟩
      refine ⟨col,fun c=>?_⟩
      let c' : Fin (k+2 - (insert (bin d a b) U).card) := ⟨c.val,by have := c.isLt;omega⟩
      by_cases hcz : col' (bin d a b)=c'
      · have hczv : (col' (bin d a b)).val=c.val := Fin.ext_iff.mp hcz
        have hfilt : (insert a (insert b U)).filter (fun v=>col v=c) =
            insert a (insert b (((insert (bin d a b) U).filter (fun v=>col' v=c')).erase (bin d a b))) := by
          ext v
          simp only [fMF,fMI,Finset.mem_erase,col,Fin.ext_iff,c']
          constructor
          · rintro ⟨hvS,hvcol⟩
            by_cases hva : v=a
            · exact Or.inl hva
            · by_cases hvb : v=b
              · exact Or.inr (Or.inl hvb)
              · simp only [hva,hvb,or_self,↓reduceIte] at hvcol
                have hvU : v∈U := by rcases hvS with rfl | rfl | h;exact absurd rfl hva;exact absurd rfl hvb;exact h
                exact Or.inr (Or.inr ⟨fun h=>hzU (h ▸ hvU),Or.inr hvU,hvcol⟩)
          · rintro (rfl | rfl | ⟨hvz,hv',hvcol⟩)
            · exact ⟨Or.inl rfl,by simp [hczv]⟩
            · exact ⟨Or.inr (Or.inl rfl),by simp [hczv]⟩
            · have hvU : v∈U := hv'.resolve_left hvz
              have hva : v≠a := fun h=>haU (h ▸ hvU)
              have hvb : v≠b := fun h=>hbU (h ▸ hvU)
              exact ⟨Or.inr (Or.inr hvU),by simp [hva,hvb,hvcol]⟩
        rw [hfilt]
        exact kwIndep_fork2 d01 hab haU hbU (Finset.filter_subset _ _) (fMF.mpr ⟨by simp,hcz⟩) tail (hcol' c')
      · let P := (insert a (insert b U)).filter (fun v=>col v=c)
        have haP : a∉P := by intro hm;simp only [P,fMF,col,true_or,↓reduceIte,Fin.ext_iff] at hm;exact hcz (Fin.ext hm.2)
        have hbP : b∉P := by intro hm;simp only [P,fMF,col,or_true,↓reduceIte,Fin.ext_iff] at hm;exact hcz (Fin.ext hm.2)
        have hPU : P⊆U := by
          intro v hv;have hvS := (fMF.mp hv).1
          exact ((fMI.mp hvS).resolve_left (fun h=>haP (h ▸ hv)) |> fMI.mp).resolve_left (fun h=>hbP (h ▸ hv))
        have hPsub : P⊆(insert (bin d a b) U).filter (fun v=>col' v=c') := by
          intro v hv
          have hvU := hPU hv
          have hva : v≠a := fun h=>haU (h ▸ hvU)
          have hvb : v≠b := fun h=>hbU (h ▸ hvU)
          have hvcol := (fMF.mp hv).2
          simp only [col,hva,hvb,or_self,↓reduceIte,Fin.ext_iff] at hvcol
          exact fMF.mpr ⟨fMO hvU,Fin.ext hvcol⟩
        exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
lemma only_in_live {l : List Nat} {T k p n a : Nat}
    (run : Live false (W T) k (l.map W).toFinset)
    (h : only l p n a=true) (tp : T.testBit p=true) (tn : T.testBit n=false) :
    ∃ (hp : p < 64) (hn : n < 64),a∈l∧W a∈(l.map W).toFinset ∧
      bit ⟨p,hp⟩ (W a)=true∧bit ⟨n,hn⟩ (W a)=false ∧
      ∀ u∈(l.map W).toFinset,u≠W a → ¬(bit ⟨p,hp⟩ u=true∧bit ⟨n,hn⟩ u=false) := by
  simp only [only,allR_eq,bAT,nLt,lAT,bOT,bNT] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  obtain ⟨v,hv,hpv,hnv⟩ := mono_row_difference run rfl (r := ⟨p,hp⟩) (s := ⟨n,hn⟩) (by rw [bit_W];exact tp) (by rw [bit_W];exact tn)
  obtain ⟨x,hx,rfl⟩ := lMM.mp (lMF.mp hv);rw [bit_W] at hpv hnv
  have hxa : x=a := by
    rcases hl x hx with (h | h) | h
    · rw [h] at hpv;cases hpv
    · rw [h] at hnv;cases hnv
    · exact bEq h
  subst hxa
  refine ⟨hp,hn,hx,hv,by rw [bit_W];exact hpv,by rw [bit_W];exact hnv,fun u hu hne ⟨hpu,hnu⟩=>?_⟩
  obtain ⟨y,hy,rfl⟩ := lMM.mp (lMF.mp hu);rw [bit_W] at hpu hnu
  rcases hl y hy with (h | h) | h
  · rw [h] at hpu;cases hpu
  · rw [h] at hnu;cases hnu
  · exact hne (by rw [bEq h])
lemma onlyEdgeAB_diff {T k m : Nat} {l : List Nat} (hTlt : T < 2^64) (lt : ∀ x∈l,x < 2^64)
    (run : Live false (W T) k (l.map W).toFinset)
    {col : Sig → Fin m} (hcol : ∀ c : Fin m,KWIndep (l.map W).toFinset (W T) ((l.map W).toFinset.filter fun v=>col v=c))
    {q : KwD} (hT : kwOK T q=true) {a b : Nat} (he : onlyEdgeAB q a b l=true) :
    col (W a)≠col (W b) := by
  simp only [kwOK,bAT,bNT,nLt] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩,hn⟩,hna⟩,hnb⟩ := hT
  have hp := tb_lt64 hTlt t1;have hpa := tb_lt64 hTlt t2;have hpb := tb_lt64 hTlt t3
  obtain ⟨h1,h2,h3,h4,hne⟩ := onlyEdgeAB_ok hp hn hna hpa hnb hpb he
  obtain ⟨hp',hna',haL,haM,hpa1,hna1,ho1⟩ := only_in_live run h1 t1 t5
  obtain ⟨hpa',hn',_,_,hpa2,hna2,ho2⟩ := only_in_live run h2 t2 t4
  obtain ⟨_,hnb',hbL,hbM,hpb1,hnb1,ho3⟩ := only_in_live run h3 t1 t6
  obtain ⟨hpb',_,_,_,hpb2,hnb2,ho4⟩ := only_in_live run h4 t3 t4
  intro hceq;let c := col (W a);obtain ⟨own,_,huniq,hrect,hcov⟩ := hcol c
  have haP : W a∈(l.map W).toFinset.filter (fun v=>col v=c) := fMF.mpr ⟨haM,rfl⟩
  have hbP : W b∈(l.map W).toFinset.filter (fun v=>col v=c) := fMF.mpr ⟨hbM,hceq.symm⟩
  have oa := hrect _ _ _ _ _ (hcov _ haP ⟨q.1,hp'⟩ ⟨q.2.2.1,hna'⟩ (by rw [bit_W];exact t1) (by rw [bit_W];exact t5) hpa1 hna1 ho1)
    (hcov _ haP ⟨q.2.2.2.1,hpa'⟩ ⟨q.2.1,hn'⟩ (by rw [bit_W];exact t2) (by rw [bit_W];exact t4) hpa2 hna2 ho2)
  have ob := hrect _ _ _ _ _ (hcov _ hbP ⟨q.1,hp'⟩ ⟨q.2.2.2.2.1,hnb'⟩ (by rw [bit_W];exact t1) (by rw [bit_W];exact t6) hpb1 hnb1 ho3)
    (hcov _ hbP ⟨q.2.2.2.2.2,hpb'⟩ ⟨q.2.1,hn'⟩ (by rw [bit_W];exact t3) (by rw [bit_W];exact t4) hpb2 hnb2 ho4)
  have heq := W_inj (lt a haL) (lt b hbL) (huniq _ _ _ _ oa ob)
  rw [heq,Nat.beq_refl] at hne;exact bNC hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0;let pm0 := Nat.shiftLeft 1 q0.1
  let a := findW l pm0 (Nat.shiftLeft 1 q0.2.2.1);let b := findW l pm0 (Nat.shiftLeft 1 q0.2.2.2.2.1)
  onlyEdgeAB q0 a b l &&
    let q1 := kwAt e1;let c := findW l (Nat.shiftLeft 1 q1.1) (Nat.shiftLeft 1 q1.2.2.2.2.1)
    onlyEdgeAB q1 b c l&&onlyEdgeAB (kwAt e2) c a l
lemma kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (hTlt : T < 2^64) (nd : (l.map W).Nodup) (size : l.length=k) (lt : ∀ x∈l,x < 2^64)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0)=true) (h1 : kwOK T (kwAt e1)=true) (h2 : kwOK T (kwAt e2)=true)
    (h : kwK3 kwAt l e0 e1 e2=true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card=k := by rw [lTC nd,lLM,size]
  have hle : k'+2 - (l.map W).toFinset.card ≤ 2 := by omega
  obtain ⟨col,hcol⟩ := kwCover_live run
  simp only [kwK3,bAT] at h
  obtain ⟨r0,r1,r2⟩ := h
  have d0 := onlyEdgeAB_diff hTlt lt run hcol h0 r0
  have d1 := onlyEdgeAB_diff hTlt lt run hcol h1 r1
  have d2 := onlyEdgeAB_diff hTlt lt run hcol h2 r2
  have ca := (col (W (findW l (Nat.shiftLeft 1 (kwAt e0).1) (Nat.shiftLeft 1 (kwAt e0).2.2.1)))).isLt
  have cb := (col (W (findW l (Nat.shiftLeft 1 (kwAt e0).1) (Nat.shiftLeft 1 (kwAt e0).2.2.2.2.1)))).isLt
  have cc := (col (W (findW l (Nat.shiftLeft 1 (kwAt e1).1) (Nat.shiftLeft 1 (kwAt e1).2.2.2.2.1)))).isLt
  have n0 : (col (W _)).val≠(col (W _)).val := fun e=>d0 (Fin.ext e)
  have n1 : (col (W _)).val≠(col (W _)).val := fun e=>d1 (Fin.ext e)
  have n2 : (col (W _)).val≠(col (W _)).val := fun e=>d2 (Fin.ext e)
  omega
def kwK4 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 e3 e4 e5 : Nat) : Bool :=
  let q0 := kwAt e0;let pm0 := Nat.shiftLeft 1 q0.1
  let a := findW l pm0 (Nat.shiftLeft 1 q0.2.2.1);let b := findW l pm0 (Nat.shiftLeft 1 q0.2.2.2.2.1)
  onlyEdgeAB q0 a b l &&
    let q1 := kwAt e1;let c := findW l (Nat.shiftLeft 1 q1.1) (Nat.shiftLeft 1 q1.2.2.2.2.1)
    onlyEdgeAB q1 a c l &&
      let q2 := kwAt e2;let d := findW l (Nat.shiftLeft 1 q2.1) (Nat.shiftLeft 1 q2.2.2.2.2.1)
      onlyEdgeAB q2 a d l&&onlyEdgeAB (kwAt e3) b c l&&onlyEdgeAB (kwAt e4) b d l&&onlyEdgeAB (kwAt e5) c d l
lemma kwK4_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (hTlt : T < 2^64) (nd : (l.map W).Nodup) (size : l.length+1=k) (lt : ∀ x∈l,x < 2^64)
    {e0 e1 e2 e3 e4 e5 : Nat}
    (h0 : kwOK T (kwAt e0)=true) (h1 : kwOK T (kwAt e1)=true) (h2 : kwOK T (kwAt e2)=true)
    (h3 : kwOK T (kwAt e3)=true) (h4 : kwOK T (kwAt e4)=true) (h5 : kwOK T (kwAt e5)=true)
    (h : kwK4 kwAt l e0 e1 e2 e3 e4 e5=true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card+1=k := by rw [lTC nd,lLM,size]
  have hle : k'+2 - (l.map W).toFinset.card ≤ 3 := by omega
  obtain ⟨col,hcol⟩ := kwCover_live run
  simp only [kwK4,bAT] at h
  obtain ⟨r0,r1,⟨⟨⟨r2,r3⟩,r4⟩,r5⟩⟩ := h
  have d0 := onlyEdgeAB_diff hTlt lt run hcol h0 r0
  have d1 := onlyEdgeAB_diff hTlt lt run hcol h1 r1
  have d2 := onlyEdgeAB_diff hTlt lt run hcol h2 r2
  have d3 := onlyEdgeAB_diff hTlt lt run hcol h3 r3
  have d4 := onlyEdgeAB_diff hTlt lt run hcol h4 r4
  have d5 := onlyEdgeAB_diff hTlt lt run hcol h5 r5
  have ca := (col (W (findW l (Nat.shiftLeft 1 (kwAt e0).1) (Nat.shiftLeft 1 (kwAt e0).2.2.1)))).isLt
  have cb := (col (W (findW l (Nat.shiftLeft 1 (kwAt e0).1) (Nat.shiftLeft 1 (kwAt e0).2.2.2.2.1)))).isLt
  have cc := (col (W (findW l (Nat.shiftLeft 1 (kwAt e1).1) (Nat.shiftLeft 1 (kwAt e1).2.2.2.2.1)))).isLt
  have cd := (col (W (findW l (Nat.shiftLeft 1 (kwAt e2).1) (Nat.shiftLeft 1 (kwAt e2).2.2.2.2.1)))).isLt
  have nab : (col (W _)).val≠(col (W _)).val := fun e=>d0 (Fin.ext e)
  have nac : (col (W _)).val≠(col (W _)).val := fun e=>d1 (Fin.ext e)
  have nad : (col (W _)).val≠(col (W _)).val := fun e=>d2 (Fin.ext e)
  have nbc : (col (W _)).val≠(col (W _)).val := fun e=>d3 (Fin.ext e)
  have nbd : (col (W _)).val≠(col (W _)).val := fun e=>d4 (Fin.ext e)
  have ncd : (col (W _)).val≠(col (W _)).val := fun e=>d5 (Fin.ext e)
  omega
def KWOwnU (S : Finset Sig) (T : Sig) (pol : Sig → Bool) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n,bit p T=true → bit n T=false → ∃ v,owns v p n) ∧
  (∀ v p n,owns v p n → v∈S∧bit p v=pol v∧bit n v=!(pol v)) ∧
  (∀ v w p n,owns v p n → owns w p n → v=w) ∧
  (∀ v p n p' n',owns v p n → owns v p' n' → owns v p n')
def KWRoomsU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ pol owns,KWOwnU S T pol owns
def uPolA (d : Nat) (pz : Bool) : Bool := if d=3 then !pz else pz
def uPolB (d : Nat) (pz : Bool) : Bool := if d=2 then !pz else pz
def uPickA (d : Nat) (pz : Bool) (a : Sig) (p n : Row) : Prop :=
  if d=0 then (if pz then bit n a=false else bit p a=false)
  else if d=1 then (if pz then bit p a=true else bit n a=true)
  else if d=2 then (if pz then bit n a=false else bit p a=false)
  else (if pz then bit n a=true else bit p a=true)
lemma uPickA_valid {d : Nat} (hd : d < 4) (pz : Bool) (a b : Sig) (p n : Row)
    (hpz : bit p (bin d a b)=pz) (hnz : bit n (bin d a b)=!pz) :
    (uPickA d pz a p n → bit p a=uPolA d pz∧bit n a=!(uPolA d pz)) ∧
    (¬uPickA d pz a p n → bit p b=uPolB d pz∧bit n b=!(uPolB d pz)) := by
  rw [bit_bin] at hpz hnz
  have h4 : d=0∨d=1∨d=2∨d=3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
    simp [uPickA,uPolA,uPolB,pa,na,pb,nb'] at hpz hnz ⊢
lemma uPickA_rect {d : Nat} (pz : Bool) (a : Sig) (p n p' n' : Row) :
    (uPickA d pz a p n → uPickA d pz a p' n' → uPickA d pz a p n') ∧
    (¬uPickA d pz a p n → ¬uPickA d pz a p' n' → ¬uPickA d pz a p n') := by
  unfold uPickA
  split_ifs <;> exact ⟨fun h1 h2=>by assumption,fun h1 h2=>by assumption⟩
lemma kwLeafU (T : Sig) : KWRoomsU {T} T := by
  refine ⟨fun _=>true,fun v p n=>v=T∧bit p T=true∧bit n T=false,?_,?_,?_,?_⟩
  · intro p n hp hn;exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩;exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩;rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn'⟩;exact ⟨rfl,hp,hn'⟩
lemma kwForkU {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 4)
    (hab : a≠b) (ha : a∉U) (hb : b∉U) (hz : bin d a b∉U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWRoomsU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol',own',htot',hval',huniq',hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  let pol : Sig → Bool := fun v=>if v=a then uPolA d pz else if v=b then uPolB d pz else pol' v
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v∈U∧own' v p n) ∨
    (own' z p n∧((v=a∧uPickA d pz a p n)∨(v=b∧¬uPickA d pz a p n)))
  refine ⟨pol,own,?_,?_,?_,?_⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := htot' p n hp hn
    rcases fMI.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · exact ⟨a,Or.inr ⟨hv,Or.inl ⟨rfl,hpa⟩⟩⟩
      · exact ⟨b,Or.inr ⟨hv,Or.inr ⟨rfl,hpa⟩⟩⟩
    · exact ⟨v,Or.inl ⟨hvU,hv⟩⟩
  · intro v p n ho
    rcases ho with ⟨hvU,ho⟩ | ⟨ho,⟨hveq,hpa⟩ | ⟨hveq,hpa⟩⟩
    · have hva : v≠a := fun h=>ha (h ▸ hvU)
      have hvb : v≠b := fun h=>hb (h ▸ hvU)
      obtain ⟨_,hpv,hnv⟩ := hval' v p n ho
      exact ⟨fMO (fMO hvU),by simp [pol,hva,hvb,hpv,hnv]⟩
    · subst v
      obtain ⟨_,hpz,hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
      exact ⟨by simp,by simp [pol,hv.1,hv.2]⟩
    · subst v
      obtain ⟨_,hpz,hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hpa
      exact ⟨by simp,by simp [pol,hab.symm,hv.1,hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hvU,ho1⟩ | ⟨ho1,⟨hv,hpa1⟩ | ⟨hv,hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU,ho2⟩ | ⟨ho2,⟨hw,hpa2⟩ | ⟨hw,hpa2⟩⟩
    · exact huniq' v w p n ho1 ho2
    · have e := huniq' v z p n ho1 ho2;rw [e] at hvU;exact absurd hvU hz
    · have e := huniq' v z p n ho1 ho2;rw [e] at hvU;exact absurd hvU hz
    · have e := huniq' z w p n ho1 ho2;rw [←e] at hwU;exact absurd hwU hz
    · rw [hv,hw]
    · exact absurd hpa1 hpa2
    · have e := huniq' z w p n ho1 ho2;rw [←e] at hwU;exact absurd hwU hz
    · exact absurd hpa2 hpa1
    · rw [hv,hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hvU,ho1⟩ | ⟨ho1,⟨e1,hpa1⟩ | ⟨e1,hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU,ho2⟩ | ⟨ho2,⟨e2,hpa2⟩ | ⟨e2,hpa2⟩⟩
    · exact Or.inl ⟨hvU,hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hvU) ha
    · exact absurd (e2 ▸ hvU) hb
    · exact absurd (e1 ▸ hwU) ha
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2,Or.inl ⟨e1,(uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
    · exact absurd (e1.symm.trans e2) hab
    · exact absurd (e1 ▸ hwU) hb
    · exact absurd (e1.symm.trans e2) hab.symm
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2,Or.inr ⟨e1,(uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
lemma kwTightU {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (tight : S.card=k+1) :
    KWRoomsU S T := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeafU T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b∉U := fun h=>hfresh (fMO (fMO h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a∉U := by intro h;rw [Finset.insert_eq_of_mem (fMO h : a∈insert b U)] at tight;omega
    have hb : b∉U := by intro h;rw [Finset.insert_eq_of_mem h] at tight le1;omega
    have eq : (insert (bin d a b) U).card=k+1 := by rw [Finset.card_insert_of_notMem fresh];omega
    have hd4 : d < 4 := by rcases hd with h | ⟨_,h⟩ <;> omega
    exact kwForkU hd4 hab ha hb fresh (ih tail eq)
def KWSplitU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ (A : Finset Sig) (g : Sig),A⊆S∧KWRoomsU A g ∧
    ∃ (pol0 : Sig → Bool) (own0 : Sig → Row → Row → Prop),
      (∀ v p n,own0 v p n → v∈S \ A∧bit p v=pol0 v∧bit n v=!(pol0 v)) ∧
      (∀ v w p n,own0 v p n → own0 w p n → v=w) ∧
      (∀ v p n p' n',own0 v p n → own0 v p' n' → own0 v p n') ∧
      (∀ p n,bit p T=true → bit n T=false → (∃ v,own0 v p n)∨bit p g≠bit n g)
lemma kwSplitU_keep {T a b : Sig} {U : Finset Sig} {d : Nat} (hd : d < 4)
    (hab : a≠b) (haU : a∈U) (hbU : b∉U) (hzU : bin d a b∉U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWSplitU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol',own',htot',hval',huniq',hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  have hS : insert a (insert b U)=insert b U := Finset.insert_eq_of_mem (fMO haU)
  refine ⟨{a},a,by simp,kwLeafU a,fun v=>if v=b then uPolB d pz else pol' v,
    fun v p n=>(v∈U.erase a∧own' v p n)∨(own' z p n∧v=b∧¬uPickA d pz a p n),?_,?_,?_,?_⟩
  · intro v p n ho
    rcases ho with ⟨hv,ho⟩ | ⟨ho,hveq,hnb⟩
    · obtain ⟨hva,hvU⟩ := Finset.mem_erase.mp hv
      have hvb : v≠b := fun h=>hbU (h ▸ hvU)
      obtain ⟨_,hpv,hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_sdiff.mpr ⟨fMO (fMO hvU),by simp [hva]⟩,by simp [hvb,hpv,hnv]⟩
    · subst v
      obtain ⟨_,hpz,hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hnb
      exact ⟨Finset.mem_sdiff.mpr ⟨by simp,by simp [hab.symm]⟩,by simp [hv.1,hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,hv,_⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,hw,_⟩
    · exact huniq' v w p n ho1 ho2
    · have hvU : v∈U := Finset.mem_of_mem_erase hv;rw [huniq' v z p n ho1 ho2] at hvU;exact absurd hvU hzU
    · have hwU : w∈U := Finset.mem_of_mem_erase hw;rw [←huniq' z w p n ho1 ho2] at hwU;exact absurd hwU hzU
    · rw [hv,hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,rfl,hnb1⟩ <;> rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,e2,hnb2⟩
    · exact Or.inl ⟨hv,hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ Finset.mem_of_mem_erase hv) hbU
    · exact absurd (Finset.mem_of_mem_erase hw) hbU
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2,rfl,(uPickA_rect pz a p n p' n').2 hnb1 hnb2⟩
  · intro p n hpT hnT
    obtain ⟨v,hv⟩ := htot' p n hpT hnT
    rcases fMI.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · right;obtain ⟨_,hpz,hnz⟩ := hval' z p n hv
        have ha1 := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
        rw [ha1.1,ha1.2];cases uPolA d pz <;> simp
      · left;exact ⟨b,Or.inr ⟨hv,rfl,hpa⟩⟩
    · by_cases hva : v=a
      · subst hva;right;obtain ⟨_,hpv,hnv⟩ := hval' v p n hv
        rw [hpv,hnv];cases pol' v <;> simp
      · left;exact ⟨v,Or.inl ⟨Finset.mem_erase.mpr ⟨hva,hvU⟩,hv⟩⟩
lemma kwSplitU_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (hcard : S.card=k) :
    KWSplitU S T := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    simp at hcard
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have hzU : bin d a b∉U := fun h=>hfresh (fMO (fMO h))
    have hd4 : d < 4 := by rcases hd with h | ⟨_,h⟩ <;> omega
    have hcard' : (insert (bin d a b) U).card=U.card+1 := Finset.card_insert_of_notMem hzU
    have li := live_size tail
    by_cases haU : a∈U
    · by_cases hbU : b∈U
      · rw [Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU] at hcard;omega
      · rw [Finset.insert_eq_of_mem (fMO haU),Finset.card_insert_of_notMem hbU] at hcard
        exact kwSplitU_keep hd4 hab haU hbU hzU (kwTightU tail (by omega))
    · by_cases hbU : b∈U
      · rw [Finset.insert_eq_of_mem hbU,Finset.card_insert_of_notMem haU] at hcard
        have hfl := flip_flip hd
        have hfl4 : flipOp d < 4 := by rcases hfl.1 with h | ⟨_,h⟩ <;> omega
        have hbf : bin d a b=bin (flipOp d) b a := bin_flip hd a b
        have hzU' : bin (flipOp d) b a∉U := by rw [←hbf];exact hzU
        have htail' : Live true T k (insert (bin (flipOp d) b a) U) := by rw [←hbf];exact tail
        have hcard'' : (insert (bin (flipOp d) b a) U).card=k+1 := by rw [←hbf];omega
        rw [Finset.insert_comm a b U]
        exact kwSplitU_keep hfl4 hab.symm hbU haU hzU' (kwTightU htail' hcard'')
      · rw [Finset.card_insert_of_notMem (by simp [hab,haU]),Finset.card_insert_of_notMem hbU] at hcard
        obtain ⟨A,g,hAS',hAg,pol0,own0,hval0,huniq0,hrect0,hcov0⟩ := ih tail (by omega)
        set z := bin d a b
        by_cases hzA : z∈A
        · let A' := insert a (insert b (A.erase z))
          have hAEU : A.erase z⊆U := by
            intro v hv;obtain ⟨hvz,hvA⟩ := Finset.mem_erase.mp hv
            exact (fMI.mp (hAS' hvA)).resolve_left hvz
          have hAeq : insert z (A.erase z)=A := Finset.insert_erase hzA
          have hAg0 : KWRoomsU (insert (bin d a b) (A.erase z)) g := by change KWRoomsU (insert z (A.erase z)) g;rw [hAeq];exact hAg
          have hAg' : KWRoomsU A' g := kwForkU hd4 hab (fun h=>haU (hAEU h)) (fun h=>hbU (hAEU h))
            (Finset.notMem_erase z A) hAg0
          have hsdiff : insert a (insert b U) \ A'=insert z U \ A := by
            ext v;simp only [A',Finset.mem_sdiff,fMI,Finset.mem_erase,not_or]
            constructor
            · rintro ⟨rfl | rfl | hvU,hva,hvb,hvA⟩
              · exact absurd rfl hva
              · exact absurd rfl hvb
              · exact ⟨Or.inr hvU,fun h=>hvA ⟨fun e=>hzU (e ▸ hvU),h⟩⟩
            · rintro ⟨rfl | hvU,hvA⟩
              · exact absurd hzA hvA
              · exact ⟨Or.inr (Or.inr hvU),fun e=>haU (e ▸ hvU),fun e=>hbU (e ▸ hvU),fun h=>hvA h.2⟩
          refine ⟨A',g,?_,hAg',pol0,own0,?_,huniq0,hrect0,hcov0⟩
          · intro v hv;rcases fMI.mp hv with rfl | hv1;simp
            rcases fMI.mp hv1 with rfl | hv2;simp
            exact fMO (fMO (hAEU hv2))
          · intro v p n ho;rw [hsdiff];exact hval0 v p n ho
        · have hAU : A⊆U := fun v hv=>(fMI.mp (hAS' hv)).resolve_left (fun e=>hzA (e ▸ hv))
          have haA : a∉A := fun h=>haU (hAU h)
          have hbA : b∉A := fun h=>hbU (hAU h)
          let pz := pol0 z
          let pol : Sig → Bool := fun v=>if v=a then uPolA d pz else if v=b then uPolB d pz else pol0 v
          let own : Sig → Row → Row → Prop := fun v p n =>
            (v∈U \ A∧own0 v p n) ∨
            (own0 z p n∧((v=a∧uPickA d pz a p n)∨(v=b∧¬uPickA d pz a p n)))
          refine ⟨A,g,fun v hv=>fMO (fMO (hAU hv)),hAg,
            pol,own,?_,?_,?_,?_⟩
          · intro v p n ho
            rcases ho with ⟨hvUA,ho⟩ | ⟨ho,⟨hveq,hpa⟩ | ⟨hveq,hpa⟩⟩
            · obtain ⟨hvU,hvA⟩ := Finset.mem_sdiff.mp hvUA
              have hva : v≠a := fun h=>haU (h ▸ hvU)
              have hvb : v≠b := fun h=>hbU (h ▸ hvU)
              obtain ⟨_,hpv,hnv⟩ := hval0 v p n ho
              exact ⟨Finset.mem_sdiff.mpr ⟨fMO (fMO hvU),hvA⟩,by simp [pol,hva,hvb,hpv,hnv]⟩
            · subst v
              obtain ⟨_,hpz,hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).1 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp,haA⟩,by simp [pol,hv.1,hv.2]⟩
            · subst v
              obtain ⟨_,hpz,hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).2 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp,hbA⟩,by simp [pol,hab.symm,hv.1,hv.2]⟩
          · intro v w p n h1 h2
            rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,⟨hv,hpa1⟩ | ⟨hv,hpa1⟩⟩ <;>
              rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,⟨hw,hpa2⟩ | ⟨hw,hpa2⟩⟩
            · exact huniq0 v w p n ho1 ho2
            · have hvU : v∈U := (Finset.mem_sdiff.mp hv).1;rw [huniq0 v z p n ho1 ho2] at hvU;exact absurd hvU hzU
            · have hvU : v∈U := (Finset.mem_sdiff.mp hv).1;rw [huniq0 v z p n ho1 ho2] at hvU;exact absurd hvU hzU
            · have hwU : w∈U := (Finset.mem_sdiff.mp hw).1;rw [←huniq0 z w p n ho1 ho2] at hwU;exact absurd hwU hzU
            · rw [hv,hw]
            · exact absurd hpa1 hpa2
            · have hwU : w∈U := (Finset.mem_sdiff.mp hw).1;rw [←huniq0 z w p n ho1 ho2] at hwU;exact absurd hwU hzU
            · exact absurd hpa2 hpa1
            · rw [hv,hw]
          · intro v p n p' n' h1 h2
            rcases h1 with ⟨hv,ho1⟩ | ⟨ho1,⟨e1,hpa1⟩ | ⟨e1,hpa1⟩⟩ <;>
              rcases h2 with ⟨hw,ho2⟩ | ⟨ho2,⟨e2,hpa2⟩ | ⟨e2,hpa2⟩⟩
            · exact Or.inl ⟨hv,hrect0 v p n p' n' ho1 ho2⟩
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) haU
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) hbU
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) haU
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2,Or.inl ⟨e1,(uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
            · exact absurd (e1.symm.trans e2) hab
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) hbU
            · exact absurd (e1.symm.trans e2) hab.symm
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2,Or.inr ⟨e1,(uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
          · intro p n hpT hnT
            rcases hcov0 p n hpT hnT with ⟨v,hv⟩ | hg
            · obtain ⟨hvSA,_,_⟩ := hval0 v p n hv
              obtain ⟨hvS',hvA⟩ := Finset.mem_sdiff.mp hvSA
              rcases fMI.mp hvS' with rfl | hvU
              · by_cases hpa : uPickA d pz a p n
                · exact Or.inl ⟨a,Or.inr ⟨hv,Or.inl ⟨rfl,hpa⟩⟩⟩
                · exact Or.inl ⟨b,Or.inr ⟨hv,Or.inr ⟨rfl,hpa⟩⟩⟩
              · exact Or.inl ⟨v,Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvU,hvA⟩,hv⟩⟩
            · exact Or.inr hg
def onlyU (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64&&Nat.blt n 64&&allR (fun x=>(Nat.testBit x p == Nat.testBit x n)||Nat.beq x a) l
def findWU (l : List Nat) (p n : Nat) : Nat := List.rec 0 (fun x _ ih=>bif Nat.testBit x p != Nat.testBit x n then x else ih) l
def kwPolU (l : List Nat) (q : KwD) : Option Nat :=
  let a := findWU l q.1 q.2.2.1
  bif onlyU l q.1 q.2.2.1 a&&onlyU l q.2.2.2.1 q.2.1 a&&(Nat.testBit a q.1 != Nat.testBit a q.2.2.2.1) then
    some a
  else none
def kwEdgeU (l : List Nat) (q : KwD) : Option (Nat×Nat) :=
  let a := findWU l q.1 q.2.2.1
  let b := findWU l q.1 q.2.2.2.2.1
  bif onlyU l q.1 q.2.2.1 a&&onlyU l q.2.2.2.1 q.2.1 a&&(Nat.testBit a q.1 == Nat.testBit a q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 b&&onlyU l q.2.2.2.2.2 q.2.1 b&&(Nat.testBit b q.1 == Nat.testBit b q.2.2.2.2.2) &&
      !(Nat.beq a b) then
    some (a,b)
  else none
def kwListU (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.1 q.2.2.2.2.2&&Nat.beq q.2.1 q.2.2.2.2.1 then (kwPolU l q).isSome
  else (kwEdgeU l q).isSome
lemma onlyU_own {l : List Nat} {T p n a : Nat} {pol : Sig → Bool} {own : Sig → Row → Row → Prop}
    (H : KWOwnU (l.map W).toFinset (W T) pol own)
    (h : onlyU l p n a=true) (tp : T.testBit p=true) (tn : T.testBit n=false) :
    ∃ (hp : p < 64) (hn : n < 64),own (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [onlyU,allR_eq,bAT,nLt,lAT,bOT,beq_iff_eq] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.1 ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W];exact tp) (by rw [bit_W];exact tn)
  obtain ⟨hm,h1,h2⟩ := H.2.1 v _ _ hv
  obtain ⟨x,hx,rfl⟩ := lMM.mp (lMF.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with heq | hxa
  · rw [h1,h2] at heq;cases pol (W x) <;> simp at heq
  · rw [bEq hxa] at hv;exact hv
lemma findWU_lt {l : List Nat} (lt : ∀ x∈l,x < 2^64) (p n : Nat) : findWU l p n < 2^64 := by
  revert lt;induction l with
  | nil=>intro _;exact Nat.two_pow_pos 64
  | cons x xs ih =>
    intro lt
    change (bif x.testBit p != x.testBit n then x else findWU xs p n) < 2^64
    cases (x.testBit p != x.testBit n)
    · exact ih (fun y hy=>lt y (by simp [hy]))
    · exact lt x (by simp)

lemma kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length=k+1)
    (lt : ∀ x∈l,x < 2^64) (q : KwD) (hT : kwOK T q=true) (h : kwListU l q=true) :
    Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [lTC nd,lLM] at lb
  obtain ⟨pol,own,H⟩ := kwTightU run (by rw [lTC nd,lLM];omega)
  simp only [kwOK,bAT,bNT] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩,_⟩,_⟩,_⟩ := hT
  dsimp only [kwListU] at h
  cases hsent : (Nat.beq q.1 q.2.2.2.2.2&&Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hsent,bCF] at h
    dsimp only [kwEdgeU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1)&&onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
        onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1)&&onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
        !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
    · rw [hchk,bCF] at h;cases h
    · simp only [bAT,bNT] at hchk
      obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,h3⟩,h4⟩,_⟩,hne⟩ := hchk
      obtain ⟨_,_,oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨_,_,oa2⟩ := onlyU_own H h2 t2 t4
      obtain ⟨_,_,ob1⟩ := onlyU_own H h3 t1 t6
      obtain ⟨_,_,ob2⟩ := onlyU_own H h4 t3 t4
      have ee := H.2.2.1 _ _ _ _ (H.2.2.2 _ _ _ _ _ oa1 oa2) (H.2.2.2 _ _ _ _ _ ob1 ob2)
      have heq := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [heq,Nat.beq_refl] at hne;exact bNC hne
  · rw [hsent,bCT] at h
    dsimp only [kwPolU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1)&&onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
    · rw [hchk,bCF] at h;cases h
    · simp only [bAT,bne_iff_ne] at hchk
      obtain ⟨⟨h1,h2⟩,hdiff⟩ := hchk
      obtain ⟨hp1,_,oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨hp2,_,oa2⟩ := onlyU_own H h2 t2 t4
      have v1 := (H.2.1 _ _ _ oa1).2.1
      have v2 := (H.2.1 _ _ _ oa2).2.1
      rw [bit_W] at v1 v2
      exact hdiff (v1.trans v2.symm)
lemma onlyU_split {l : List Nat} {T p n a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A⊆(l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n,own0 v p n → v∈(l.map W).toFinset \ A∧bit p v=pol0 v∧bit n v=!(pol0 v))
    (hcov0 : ∀ p n,bit p (W T)=true → bit n (W T)=false → (∃ v,own0 v p n)∨bit p g≠bit n g)
    (h : onlyU l p n a=true) (tp : T.testBit p=true) (tn : T.testBit n=false) :
    ∃ (hp : p < 64) (hn : n < 64),
      (W a∈(l.map W).toFinset \ A∧own0 (W a) ⟨p,hp⟩ ⟨n,hn⟩) ∨
      (W a∈A∧((bit ⟨p,hp⟩ g=true∧bit ⟨n,hn⟩ g=false∧ownA (W a) ⟨p,hp⟩ ⟨n,hn⟩) ∨
                  (bit ⟨p,hp⟩ g=false∧bit ⟨n,hn⟩ g=true∧ownA (W a) ⟨n,hn⟩ ⟨p,hp⟩))) := by
  simp only [onlyU,allR_eq,bAT,nLt,lAT,bOT,beq_iff_eq] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  have huniq : ∀ v∈(l.map W).toFinset,bit ⟨p,hp⟩ v≠bit ⟨n,hn⟩ v → v=W a := by
    intro v hv hne
    obtain ⟨x,hx,rfl⟩ := lMM.mp (lMF.mp hv)
    rw [bit_W,bit_W] at hne
    rcases hl x hx with heq | hxa
    · exact absurd heq hne
    · rw [bEq hxa]
  rcases hcov0 ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W];exact tp) (by rw [bit_W];exact tn) with ⟨v,hv⟩ | hg
  · obtain ⟨hvSA,h1,h2⟩ := hval0 v _ _ hv
    have hne : bit ⟨p,hp⟩ v≠bit ⟨n,hn⟩ v := by rw [h1,h2];cases pol0 v <;> simp
    have hva : v=W a := huniq v (Finset.mem_sdiff.mp hvSA).1 hne
    subst hva;exact Or.inl ⟨hvSA,hv⟩
  · cases hpg : bit ⟨p,hp⟩ g <;> cases hng : bit ⟨n,hn⟩ g
    · exact absurd (hpg.trans hng.symm) hg
    · obtain ⟨v,hv⟩ := hAg.1 ⟨n,hn⟩ ⟨p,hp⟩ hng hpg
      obtain ⟨hvA,h1,h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p,hp⟩ v≠bit ⟨n,hn⟩ v := by rw [h1,h2];cases polA v <;> simp
      have hva : v=W a := huniq v (hAS hvA) hne
      subst hva;exact Or.inr ⟨hvA,Or.inr ⟨rfl,rfl,hv⟩⟩
    · obtain ⟨v,hv⟩ := hAg.1 ⟨p,hp⟩ ⟨n,hn⟩ hpg hng
      obtain ⟨hvA,h1,h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p,hp⟩ v≠bit ⟨n,hn⟩ v := by rw [h1,h2];cases polA v <;> simp
      have hva : v=W a := huniq v (hAS hvA) hne
      subst hva;exact Or.inr ⟨hvA,Or.inl ⟨rfl,rfl,hv⟩⟩
    · exact absurd (hpg.trans hng.symm) hg
lemma kwPolU_in_A {l : List Nat} {T a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A⊆(l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n,own0 v p n → v∈(l.map W).toFinset \ A∧bit p v=pol0 v∧bit n v=!(pol0 v))
    (hcov0 : ∀ p n,bit p (W T)=true → bit n (W T)=false → (∃ v,own0 v p n)∨bit p g≠bit n g)
    {q : KwD} (hT : kwOK T q=true) (hp : kwPolU l q=some a) : W a∈A := by
  simp only [kwOK,bAT,bNT] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1,t2⟩,_⟩,t4⟩,t5⟩,_⟩,_⟩,_⟩,_⟩ := hT
  dsimp only [kwPolU] at hp
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1)&&onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
  · rw [hchk,bCF] at hp;cases hp
  · rw [hchk,bCT] at hp
    have ha_eq : a=findWU l q.1 q.2.2.1 := (Option.some.inj hp).symm
    subst ha_eq
    simp only [bAT,bne_iff_ne] at hchk
    obtain ⟨⟨h1,h2⟩,hdiff⟩ := hchk
    obtain ⟨hp1,_,r1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hp2,_,r2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    rcases r1 with ⟨hSA1,ho1⟩ | ⟨hA1,_⟩
    · rcases r2 with ⟨_,ho2⟩ | ⟨hA2,_⟩
      · have v1 := (hval0 _ _ _ ho1).2.1
        have v2 := (hval0 _ _ _ ho2).2.1
        rw [bit_W] at v1 v2
        exact False.elim (hdiff (v1.trans v2.symm))
      · exact hA2
    · exact hA1
lemma kwEdgeU_diff {l : List Nat} {T a b : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (lt : ∀ x∈l,x < 2^64)
    (hAS : A⊆(l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n,own0 v p n → v∈(l.map W).toFinset \ A∧bit p v=pol0 v∧bit n v=!(pol0 v))
    (huniq0 : ∀ v w p n,own0 v p n → own0 w p n → v=w)
    (hrect0 : ∀ v p n p' n',own0 v p n → own0 v p' n' → own0 v p n')
    (hcov0 : ∀ p n,bit p (W T)=true → bit n (W T)=false → (∃ v,own0 v p n)∨bit p g≠bit n g)
    {q : KwD} (hT : kwOK T q=true) (he : kwEdgeU l q=some (a,b)) :
    (W a∈A)↔(W b∉A) := by
  simp only [kwOK,bAT,bNT] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩,_⟩,_⟩,_⟩ := hT
  dsimp only [kwEdgeU] at he
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1)&&onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1)&&onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
      !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
  · rw [hchk,bCF] at he;cases he
  · rw [hchk,bCT] at he
    have ha_eq : a=findWU l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b=findWU l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq;subst hb_eq
    simp only [bAT,beq_iff_eq,bNT] at hchk
    obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,hpa_eq⟩,h3⟩,h4⟩,hpb_eq⟩,hne⟩ := hchk
    have hWne : W (findWU l q.1 q.2.2.1)≠W (findWU l q.1 q.2.2.2.2.1) := by
      intro ee;have := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [this,Nat.beq_refl] at hne;exact bNC hne
    obtain ⟨hp,hna,ra1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hpa,hn,ra2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    obtain ⟨_,hnb,rb1⟩ := onlyU_split hAS hAg hval0 hcov0 h3 t1 t6
    obtain ⟨hpb,_,rb2⟩ := onlyU_split hAS hAg hval0 hcov0 h4 t3 t4
    have hA_claim : ∀ (x : Nat) (hxA : W x∈A) (hxe : Nat.testBit x q.1=Nat.testBit x q.2.2.2.1)
        (r1 : (bit ⟨q.1,hp⟩ g=true∧bit ⟨q.2.2.1,hna⟩ g=false∧ownA (W x) ⟨q.1,hp⟩ ⟨q.2.2.1,hna⟩) ∨
              (bit ⟨q.1,hp⟩ g=false∧bit ⟨q.2.2.1,hna⟩ g=true∧ownA (W x) ⟨q.2.2.1,hna⟩ ⟨q.1,hp⟩))
        (r2 : (bit ⟨q.2.2.2.1,hpa⟩ g=true∧bit ⟨q.2.1,hn⟩ g=false∧ownA (W x) ⟨q.2.2.2.1,hpa⟩ ⟨q.2.1,hn⟩) ∨
              (bit ⟨q.2.2.2.1,hpa⟩ g=false∧bit ⟨q.2.1,hn⟩ g=true∧ownA (W x) ⟨q.2.1,hn⟩ ⟨q.2.2.2.1,hpa⟩)),
        (bit ⟨q.1,hp⟩ g=true∧ownA (W x) ⟨q.1,hp⟩ ⟨q.2.1,hn⟩) ∨
        (bit ⟨q.1,hp⟩ g=false∧ownA (W x) ⟨q.2.1,hn⟩ ⟨q.1,hp⟩) := by
      intro x _ hxe r1 r2
      rcases r1 with ⟨hpg,_,o1⟩ | ⟨hpg,_,o1⟩ <;> rcases r2 with ⟨_,_,o2⟩ | ⟨_,_,o2⟩
      · exact Or.inl ⟨hpg,hAg.2.2.2 _ _ _ _ _ o1 o2⟩
      · have v1 := (hAg.2.1 _ _ _ o1).2.1;have v2 := (hAg.2.1 _ _ _ o2).2.2
        rw [bit_W] at v1 v2;rw [hxe,v2] at v1;cases polA (W x) <;> simp at v1
      · have v1 := (hAg.2.1 _ _ _ o1).2.2;have v2 := (hAg.2.1 _ _ _ o2).2.1
        rw [bit_W] at v1 v2;rw [hxe,v2] at v1;cases polA (W x) <;> simp at v1
      · exact Or.inr ⟨hpg,hAg.2.2.2 _ _ _ _ _ o2 o1⟩
    constructor
    · intro haA hbA
      rcases ra1 with ⟨hSA,_⟩ | ⟨_,ra1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases ra2 with ⟨hSA,_⟩ | ⟨_,ra2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases rb1 with ⟨hSA,_⟩ | ⟨_,rb1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      rcases rb2 with ⟨hSA,_⟩ | ⟨_,rb2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      have ha_o := hA_claim _ haA hpa_eq ra1' ra2'
      have hb_o : (bit ⟨q.1,hp⟩ g=true∧ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.1,hp⟩ ⟨q.2.1,hn⟩) ∨
                  (bit ⟨q.1,hp⟩ g=false∧ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.2.1,hn⟩ ⟨q.1,hp⟩) := by
        rcases rb1' with ⟨hpg,_,o1⟩ | ⟨hpg,_,o1⟩ <;> rcases rb2' with ⟨_,_,o2⟩ | ⟨_,_,o2⟩
        · exact Or.inl ⟨hpg,hAg.2.2.2 _ _ _ _ _ o1 o2⟩
        · have v1 := (hAg.2.1 _ _ _ o1).2.1;have v2 := (hAg.2.1 _ _ _ o2).2.2
          rw [bit_W] at v1 v2;rw [hpb_eq,v2] at v1;cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · have v1 := (hAg.2.1 _ _ _ o1).2.2;have v2 := (hAg.2.1 _ _ _ o2).2.1
          rw [bit_W] at v1 v2;rw [hpb_eq,v2] at v1;cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · exact Or.inr ⟨hpg,hAg.2.2.2 _ _ _ _ _ o2 o1⟩
      rcases ha_o with ⟨hg1,oa⟩ | ⟨hg1,oa⟩ <;> rcases hb_o with ⟨hg2,ob⟩ | ⟨hg2,ob⟩
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
      · rw [hg1] at hg2;cases hg2
      · rw [hg1] at hg2;cases hg2
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
    · intro hbNA
      by_contra haNA
      rcases ra1 with ⟨_,oa1⟩ | ⟨hA,_⟩
      · rcases ra2 with ⟨_,oa2⟩ | ⟨hA,_⟩
        · rcases rb1 with ⟨_,ob1⟩ | ⟨hA,_⟩
          · rcases rb2 with ⟨_,ob2⟩ | ⟨hA,_⟩
            · exact hWne (huniq0 _ _ _ _ (hrect0 _ _ _ _ _ oa1 oa2) (hrect0 _ _ _ _ _ ob1 ob2))
            · exact hbNA hA
          · exact hbNA hA
        · exact haNA hA
      · exact haNA hA
def kwU1 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0
  bif Nat.beq q0.1 q0.2.2.2.2.2&&Nat.beq q0.2.1 q0.2.2.2.2.1 then
    match kwPolU l q0,kwPolU l (kwAt e1),kwEdgeU l (kwAt e2) with
    | some a,some b,some (a',b')=>Nat.beq a a'&&Nat.beq b b'
    | _,_,_=>false
  else
    match kwEdgeU l q0,kwEdgeU l (kwAt e1),kwEdgeU l (kwAt e2) with
    | some (a,b),some (b',c),some (c',a')=>Nat.beq b b'&&Nat.beq c c'&&Nat.beq a a'
    | _,_,_=>false
lemma kwU1_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length=k) (lt : ∀ x∈l,x < 2^64)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0)=true) (h1 : kwOK T (kwAt e1)=true) (h2 : kwOK T (kwAt e2)=true)
    (h : kwU1 kwAt l e0 e1 e2=true) : Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  have hcard : (l.map W).toFinset.card=k := by rw [lTC nd,lLM,size]
  have hk_cases : k'+1=k∨k'=k := by omega
  rcases hk_cases with htight | heq
  ·
    obtain ⟨pol,own,H⟩ := kwTightU run (by omega)
    have hKWS : KWSplitU (l.map W).toFinset (W T) := by
      refine ⟨∅,zero,Finset.empty_subset _,⟨fun _=>true,fun _ _ _=>False,?_,?_,?_,?_⟩,
        pol,own,?_,H.2.2.1,H.2.2.2,?_⟩
      · intro p n hp _;rw [bit_zero] at hp;cases hp
      · intro _ _ _ h;exact False.elim h
      · intro _ _ _ _ h;exact False.elim h
      · intro _ _ _ _ _ h;exact False.elim h
      · intro v p n ho;obtain ⟨hv,h1,h2⟩ := H.2.1 v p n ho;exact ⟨by simp [hv],h1,h2⟩
      · intro p n hp hn;exact Or.inl (H.1 p n hp hn)
    obtain ⟨A,g,hAS,⟨polA,ownA,hAg⟩,pol0,own0,hval0,huniq0,hrect0,hcov0⟩ := hKWS
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2&&Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent,bCF] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none=>rw [r0] at h;cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none=>rw [r0,r1] at h;cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h;simp only [bAT] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←bEq h.1.1] at d1
        rw [←bEq h.1.2,←bEq h.2] at d2
        tauto
    · rw [hsent,bCT] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none=>rw [r0] at h;cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none=>rw [r0,r1] at h;cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h;simp only [bAT] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←bEq h.1,←bEq h.2] at de
        tauto
  · obtain ⟨A,g,hAS,⟨polA,ownA,hAg⟩,pol0,own0,hval0,huniq0,hrect0,hcov0⟩ := kwSplitU_live run (by omega)
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2&&Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent,bCF] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none=>rw [r0] at h;cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none=>rw [r0,r1] at h;cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h;simp only [bAT] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←bEq h.1.1] at d1
        rw [←bEq h.1.2,←bEq h.2] at d2
        tauto
    · rw [hsent,bCT] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none=>rw [r0] at h;cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none=>rw [r0,r1] at h;cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none=>rw [r0,r1,r2] at h;cases h
      | some p2 =>
        rw [r0,r1,r2] at h;simp only [bAT] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←bEq h.1,←bEq h.2] at de
        tauto
def hiM : Nat → Nat
  | 0=>0x2222222222222222
  | 1=>0x0c0c0c0c0c0c0c0c
  | 2=>0x00f000f000f000f0
  | 3=>0x0000ff000000ff00
  | _=>0x00000000ffff0000
def loM : Nat → Nat
  | 0=>0x4444444444444444
  | 1=>0x3030303030303030
  | 2=>0x0f000f000f000f00
  | 3=>0x00ff000000ff0000
  | _=>0x0000ffff00000000
def keM : Nat → Nat
  | 0=>0x9999999999999999
  | 1=>0xc3c3c3c3c3c3c3c3
  | 2=>0xf00ff00ff00ff00f
  | 3=>0xff0000ffff0000ff
  | _=>0xffff00000000ffff
def shM : Nat → Nat
  | 0=>1
  | 1=>2
  | 2=>4
  | 3=>8
  | _=>16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val+shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val=true∧(sig i r).val=r.val∧(decide (shM i ≤ r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i+r.val)=false) ∨
  ((keM i).testBit r.val=false∧shM i ≤ r.val∧(sig i r).val=r.val - shM i∧(hiM i).testBit (r.val - shM i)=true∧(loM i).testBit (shM i+r.val)=false) ∨
  ((keM i).testBit r.val=false∧(sig i r).val=shM i+r.val∧(decide (shM i ≤ r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i+r.val)=true)
lemma swap_facts : ∀ (i : Fin 5) (r : Row),swapFacts i.val r∧sig i.val (sig i.val r)=r := by
  unfold swapFacts
  decide +kernel
lemma swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v)=rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val=(((v.testBit r.val&&(keM i).testBit r.val) ||
      (decide (shM i ≤ r.val)&&(v.testBit (r.val - shM i)&&(hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i+r.val)&&(loM i).testBit (shM i+r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val=(decide (shM i ≤ r.val)&&(Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val=(Nat.land v (loM i)).testBit (shM i+r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val=r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,bTA] at h3
      rw [h3];simp
  · change (sig i r).val=r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val=shM i+r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,bTA] at h3
      rw [h3];simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i=>swapN i v) v
def sigN : List Nat → Row → Row
  | [],r=>r
  | i::l,r=>sig i (sigN l r)
lemma rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a)=rename (fun r=>g (f r)) a := by
  apply bit_ext;intro r;rw [bit_rename,bit_rename,bit_rename]
lemma permN_ok (l : List Nat) (hl : l.all (fun i=>Nat.blt i 5)=true) :
    (∀ v,W (permN l v)=rename (sigN l) (W v))∧Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v=>?_,fun r=>⟨r,rfl⟩⟩
    apply bit_ext;intro r;rw [bit_rename];rfl
  | cons i l ih =>
    simp only [List.all_cons,bAT,nLt] at hl
    obtain ⟨ihW,ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r=>⟨sig i r,(swap_facts ⟨i,hl.1⟩ r).2⟩
    refine ⟨fun v=>?_,fun r=>by obtain ⟨r1,hr1⟩ := hsi r;obtain ⟨r2,hr2⟩ := ihS r1;exact ⟨r2,by simp [sigN,hr2,hr1]⟩⟩
    change W (permN l (swapN i v))=rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v),swap_ok i hl.1 v,rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i=>Nat.blt i 5)&&Nat.beq (permN l T) T
lemma perm_sound {u T k} (l : List Nat) (hT : symOK T l=true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK,bAT] at hT
  obtain ⟨hW,onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T,bEq hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset=(s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [lMF,lMM,Finset.mem_image,exists_exists_and_eq_and,hW]
  rw [this]
  exact r2
def picks : List Nat → List (Nat×List Nat)
  | []=>[]
  | x::xs=>(x,xs) :: (picks xs).map fun p=>(p.1,x::p.2)
def pairs : List Nat → List (Nat×Nat×List Nat)
  | []=>[]
  | x::xs=>((picks xs).map fun p=>(x,p.1,p.2)) ++ (pairs xs).map fun p=>(p.1,p.2.1,x::p.2.2)
lemma picks_ok {l : List Nat} {a : Nat} (h : a∈l) : ∃ p∈picks l,p.1=a∧(a::p.2).Perm l := by
  induction l with
  | nil=>cases h
  | cons x xs ih =>
    rcases lMC.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,lMC,lMM]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
lemma pairs_ok {l : List Nat} {a b : Nat} (ha : a∈l) (hb : b∈l) (hab : a≠b) :
    ∃ p∈pairs l,(p.1::p.2.1::p.2.2).Perm l∧((p.1=a∧p.2.1=b)∨(p.1=b∧p.2.1=a)) := by
  induction l with
  | nil=>cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c∈xs) : ∃ p∈pairs (x::xs),(p.1::p.2.1::p.2.2).Perm (x::xs)∧p.1=x∧p.2.1=c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,lMA,lMM]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases lMC.mp ha with rfl | ha2
    · rcases lMC.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases lMC.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,lMA,lMM]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x=>Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[]=>true
  | x::xs,y::ys=>Nat.beq x y&&beqL xs ys
  | _,_=>false
lemma beqL_ok {a b : List Nat} (h : beqL a b=true) : a=b := by
  induction a generalizing b with
  | nil=>cases b with
    | nil=>rfl
    | cons=>simp [beqL] at h
  | cons x xs ih=>cases b with
    | nil=>simp [beqL] at h
    | cons y ys =>
      simp only [beqL,bAT] at h
      rw [bEq h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | []=>[z]
  | x::xs=>bif Nat.ble z x then z::x::xs else x :: ins z xs
lemma mem_ins {z v : Nat} {l : List Nat} : v∈ins z l↔v=z∨v∈l := by
  induction l with
  | nil=>simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,lMC,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
lemma kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset=(kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def bl (b : Bool) : Nat := bif b then 1 else 0
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0,_=>true
  | m+1,i=>f i&&span f m (i+1)
lemma span_ok {f : Nat → Bool} : ∀ {m lo : Nat},span f m lo=true → ∀ i,lo ≤ i → i < lo+m → f i=true
  | 0,_,_,_,h1,h2=>by omega
  | m+1,lo,h,i,h1,h2=>by
    simp only [span,bAT] at h
    by_cases he : i=lo
    · subst he;exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j,lo ≤ j → j < lo+m → f j=true
abbrev D {f m lo} (h : span f m lo=true) : sp f m lo := span_ok h
abbrev ms := @mkSlice
lemma range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i,a ≤ i → i < b → P i) (h2 : ∀ i,b ≤ i → i < c → P i) :
    ∀ i,a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc
abbrev rs := @range_split
def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat×List (Nat×Nat×Nat)) : CutV :=
  let s := zAt c.1
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List (Nat×Nat)
  nKws : Nat
  kwAt : Nat → KwD
  nKcs : Nat
  kcAt : Nat → List Nat
  nPerms : Nat
  permAt : Nat → List Nat
def sortN (l : List Nat) : List Nat := l.foldr ins []
lemma mem_sortN {v : Nat} {l : List Nat} : v∈sortN l↔v∈l := by
  induction l with
  | nil=>simp [sortN]
  | cons x xs ih =>
    change v∈ins x (sortN xs)↔_
    rw [mem_ins,ih]
    simp
inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev L {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev N {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def getL4 {α : Type} (d : α) : List α → Nat → α
  | a :: b :: c :: e :: _,i=>bif Nat.beq i 0 then a else bif Nat.beq i 1 then b else bif Nat.beq i 2 then c else e
  | [a,b,c],i=>bif Nat.beq i 0 then a else bif Nat.beq i 1 then b else bif Nat.beq i 2 then c else d
  | [a,b],i=>bif Nat.beq i 0 then a else bif Nat.beq i 1 then b else d
  | [a],i=>bif Nat.beq i 0 then a else d
  | _,_=>d
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs,_=>vs
  | .n a b,k=>bif Nat.beq (Nat.land k 1) 0 then a.go (Nat.shiftRight k 1) else b.go (Nat.shiftRight k 1)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  getL4 d (t.go (Nat.shiftRight i 2)) (Nat.land i 3)
def mem1R (z : Nat) (l : List Nat) : Bool := anyR (fun x=>Nat.beq x z) l
lemma mem1R_eq (z : Nat) (l : List Nat) : mem1R z l=mem1 z l := anyR_eq _ l
def avR (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0||Nat.beq m d ||
    bif u then let dm := Nat.xor d m;anyR (fun x=>Nat.beq x m||Nat.beq x dm) P
    else anyR (Nat.beq m) P
lemma avR_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avR u d P v=av u d P v := by
  unfold avR av;cases u <;> simp only [bCF,bCT,anyR_eq]
def sumcR (d : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun v _ ih=>Nat.add (cn d v) ih) l
lemma sumcR_eq (d : Nat) (l : List Nat) : sumcR d l=sumc d l := by
  induction l with | nil=>rfl | cons v vs ih=>simp only [sumcR,sumc,←ih]
def cutEvalR (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  allR (avR u c.1 c.2.2.2) rest&&(bif ka then avR u c.1 c.2.2.2 a else true)&&(bif kb then avR u c.1 c.2.2.2 b else true) &&
  (bif avR u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumcR c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else avR u c.1 c.2.2.2 a&&avR u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumcR c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
lemma cutEvalR_eq (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) :
    cutEvalR u k rest a b z ka kb c=cutEval u k rest a b z ka kb c := by
  unfold cutEvalR cutEval keepB;rw [allR_eq,sumcR_eq,show avR u c.1 c.2.2.2=av u c.1 c.2.2.2 from funext (avR_eq u c.1 c.2.2.2)]
def sepFoldR (u : Bool) (pm : Nat) (l : List Nat) : Nat → Nat :=
  List.rec (fun acc=>acc) (fun w _ ih acc=>bif Nat.beq acc 0 then 0 else ih (sepStep u pm acc w)) l
lemma sepFoldR_eq (u : Bool) (pm : Nat) (l : List Nat) (acc : Nat) : sepFoldR u pm l acc=sepFold u pm acc l := by
  induction l generalizing acc with
  | nil=>rfl
  | cons w ws ih=>change (bif Nat.beq acc 0 then 0 else sepFoldR u pm ws (sepStep u pm acc w))=(bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws);rw [ih]
def sepPairR (u : Bool) (T : Nat) (posRows : List (Nat×Nat)) (rest : List Nat) : List (Nat×Nat×Nat) :=
  filterMapR (fun pm=>let m := sepFoldR u pm.2 rest (Nat.xor full T);bif Nat.beq m 0 then none else some (pm.1,pm.2,m)) posRows
lemma sepPairR_eq (u : Bool) (T : Nat) (posRows : List (Nat×Nat)) (rest : List Nat) :
    sepPairR u T posRows rest=sepPair u T posRows rest := by
  unfold sepPairR sepPair;rw [filterMapR_eq];congr 1;funext pm;rw [sepFoldR_eq]
def splitIdxR (idx : Nat) (xs : List (Nat×Nat×Nat)) : List (Nat×Nat)×List (Nat×Nat×Nat) :=
  List.rec ([],[]) (fun x rest ih=>bif Nat.beq x.1 idx then ((x.2.1,x.2.2) :: ih.1,ih.2) else ([],x :: rest)) xs
def allPairsIdxR (f : Nat×Nat×List Nat → List (Nat×Nat) → Bool)
    (ps : List (Nat×Nat×List Nat)) : Nat → List (Nat×Nat×Nat) → Bool :=
  List.rec (fun _ _=>true) (fun p _ ih idx sp=>let r := splitIdxR idx sp;f p r.1&&ih (Nat.add idx 1) r.2) ps
lemma allPairsIdxR_ok {f idx ps sp} (h : allPairsIdxR f ps idx sp=true) : ∀ p∈ps,∃ hs,f p hs=true := by
  induction ps generalizing idx sp with
  | nil=>intro p hp;cases hp
  | cons q ps ih=>simp only [allPairsIdxR,bAT] at h;intro p hp;rcases lMC.mp hp with rfl | hp;exact ⟨_,h.1⟩;exact ih h.2 p hp
def insR (z : Nat) (l : List Nat) : List Nat :=
  List.rec [z] (fun x xs ih=>bif Nat.ble z x then z :: x :: xs else x :: ih) l
lemma insR_eq (z : Nat) (l : List Nat) : insR z l=ins z l := by
  induction l with | nil=>rfl | cons x xs ih=>change (bif Nat.ble z x then z :: x :: xs else x :: insR z xs)=(bif Nat.ble z x then z :: x :: xs else x :: ins z xs);rw [ih]
def kidNR (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  insR z (bif ka then insR a (bif kb then insR b rest else rest) else bif kb then insR b rest else rest)
lemma kidNR_eq (rest : List Nat) (a b z : Nat) (ka kb : Bool) : kidNR rest a b z ka kb=kidN rest a b z ka kb := by
  unfold kidNR kidN;simp only [insR_eq]
def sortNR (l : List Nat) : List Nat := List.rec [] (fun x _ ih=>insR x ih) l
lemma sortNR_eq (l : List Nat) : sortNR l=sortN l := by
  induction l with | nil=>rfl | cons x xs ih=>change insR x (sortNR xs)=ins x (sortN xs);rw [insR_eq,ih]
def permNR (l : List Nat) (v : Nat) : Nat := List.rec (fun x=>x) (fun i _ ih x=>ih (swapN i x)) l v
lemma permNR_eq (l : List Nat) (v : Nat) : permNR l v=permN l v := by
  induction l generalizing v with | nil=>rfl | cons i ls ih=>exact ih (swapN i v)
def beqLR (a : List Nat) : List Nat → Bool :=
  List.rec (fun b=>match b with | []=>true | _=>false)
    (fun x _ ih b=>match b with | []=>false | y :: ys=>Nat.beq x y&&ih ys) a
lemma beqLR_eq (a b : List Nat) : beqLR a b=beqL a b := by
  induction a generalizing b with | nil=>cases b <;> rfl | cons x xs ih=>cases b with | nil=>rfl | cons y ys=>change (Nat.beq x y&&beqLR xs ys)=(Nat.beq x y&&beqL xs ys);rw [ih]
def kcCheck (u : Bool) (k : Nat) (kwAt : Nat → KwD) (kd : List Nat) : List Nat → Bool
  | [e0,e1,e2]=>Nat.beq (lenR kd) k&&(bif u then kwU1 kwAt kd e0 e1 e2 else kwK3 kwAt kd e0 e1 e2)
  | [e0,e1,e2,e3,e4,e5]=>!u&&Nat.beq (Nat.add (lenR kd) 1) k&&kwK4 kwAt kd e0 e1 e2 e3 e4 e5
  | _=>false
def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then Nat.blt i t.nCuts&&cutEvalR u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := Nat.sub i 2000;let kd := kidNR rest a b z ka kb
    Nat.blt j t.nKws&&Nat.beq (lenR kd) (Nat.add k 1)&&(bif u then kwListU kd (t.kwAt j) else kwList kd (t.kwAt j))
  else bif Nat.blt i 30000 then
    let j := Nat.sub i 10000;let kd := kidNR rest a b z ka kb
    Nat.blt j t.nKcs&&kcCheck u k t.kwAt kd (t.kcAt j)
  else
    let code := Nat.sub i 30000;let pi := Nat.mod code t.nPerms;let nj := Nat.div code t.nPerms
    Nat.blt pi t.nPerms&&Nat.blt nj nextN &&
      let pl := t.permAt pi;let kd := kidNR rest a b z ka kb
      beqLR (bif pl.isEmpty then kd else sortNR (mapR (permNR pl) kd)) (nextAt nj)
def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0,_,acc=>acc
  | n+1,x,acc=>let v := Nat.land x 4095;bif Nat.beq v 0 then acc else swAt (Nat.sub v 1) :: unpackW swAt n (Nat.shiftRight x 12) acc
def getW (swAt : Nat → Nat) (p : Nat×Nat) : List Nat := unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0,_=>[]
  | n+1,x=>let v := Nat.land x 4095;bif Nat.beq v 0 then [] else Nat.sub v 1 :: unpackSh1 n (Nat.shiftRight x 12)
def takeSh : List Nat → List Nat×List Nat
  | []=>([],[])
  | w :: ws=>let h := unpackSh1 5 w;bif Nat.beq (Nat.land w 0x1000000000000000) 0 then (h,ws) else let r := takeSh ws;(h ++ r.1,r.2)
def unpackSp : List Nat → List (Nat×Nat×Nat)
  | []=>[]
  | w :: ws =>
    let v0 := Nat.land w 1073741823;let v1 := Nat.land (Nat.shiftRight w 30) 1073741823
    let h0 := Nat.shiftRight v0 11;let h1 := Nat.shiftRight v1 11
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (Nat.land v1 63,Nat.land (Nat.shiftRight v1 6) 31,Nat.sub h1 1) :: rest
    bif Nat.beq h0 0 then r1 else (Nat.land v0 63,Nat.land (Nat.shiftRight v0 6) 31,Nat.sub h0 1) :: r1
structure SCut where
  d : Nat
  L : Nat
  kp : Nat
  P : List Nat
  totC : Nat
  bad : List Nat
structure FPCutB where
  d : Nat
  P : List Nat
  cTT : Bool
  cTF : Bool
  cFT : Bool
  cFF : Bool
  pTT : Bool
  pTF : Bool
  pFT : Bool
  pFF : Bool
  xTT : Bool
  xTF : Bool
  xFT : Bool
  xFF : Bool
  hasX : Bool
def scanWiresR (u : Bool) (d : Nat) (P : List Nat) (s : List Nat) : Nat → List Nat → Option (Nat×List Nat) :=
  List.rec (fun sc bad=>some (sc,bad)) (fun w _ ih sc bad =>
    let m := Nat.land w d;let isC := Nat.beq m 0||Nat.beq m d
    let sc' := bif isC then Nat.add sc 1 else sc
    let ok := isC||(bif u then let dm := Nat.xor d m;anyR (fun x=>Nat.beq x m||Nat.beq x dm) P else anyR (Nat.beq m) P)
    bif ok then ih sc' bad else match bad with | []=>ih sc' [w] | [b0]=>ih sc' [b0,w] | _=>none) s
def prepStateCutsR (u : Bool) (k : Nat) (shCuts : List CutV) (s : List Nat) : List SCut :=
  filterMapR (fun c=>match scanWiresR u c.1 c.2.2.2 s 0 [] with
    | some (totC,bad)=>let kp := Nat.add k c.2.2.1;bif Nat.blt (Nat.add c.2.1 totC) kp then none else some ⟨c.1,c.2.1,kp,c.2.2.2,totC,bad⟩
    | none=>none) shCuts
def mkFPCutB (canTT : Bool) (d : Nat) (P : List Nat) (kp base0 : Nat) (ava avb : Bool) (ca cb : Nat) : Option FPCutB :=
  let bA := Nat.add base0 ca;let bB := Nat.add base0 cb;let bAB := bif canTT then Nat.add bA cb else 0
  let cTT := canTT&&ava&&avb&&Nat.ble kp bAB;let cTF := ava&&Nat.ble kp bA;let cFT := avb&&Nat.ble kp bB;let cFF := Nat.ble kp base0
  bif !(cTT||cTF||cFT||cFF) then none else
    let pTT := cTT&&Nat.blt kp bAB;let pTF := cTF&&Nat.blt kp bA;let pFT := cFT&&Nat.blt kp bB;let pFF := cFF&&Nat.blt kp base0
    let ab := ava&&avb;let kp1 := Nat.add kp 1
    let xTT := ab&&pTT&&Nat.blt kp1 bAB;let xTF := ab&&pTF&&Nat.blt kp1 bA;let xFT := ab&&pFT&&Nat.blt kp1 bB;let xFF := ab&&pFF&&Nat.blt kp1 base0
    some ⟨d,P,cTT,cTF,cFT,cFF,pTT,pTF,pFT,pFF,xTT,xTF,xFT,xFF,xTT||xTF||xFT||xFF⟩
def prepPairCutsR (canTT : Bool) (sCuts : List SCut) (a b : Nat) : List FPCutB :=
  filterMapR (fun sc=>match sc.bad with
    | []=>let ca := cn sc.d a;let cb := cn sc.d b;mkFPCutB canTT sc.d sc.P sc.kp (Nat.add sc.L (Nat.sub (Nat.sub sc.totC ca) cb)) true true ca cb
    | [x]=>bif Nat.beq a x then let cb := cn sc.d b;mkFPCutB canTT sc.d sc.P sc.kp (Nat.add sc.L (Nat.sub sc.totC cb)) false true 0 cb
      else bif Nat.beq b x then let ca := cn sc.d a;mkFPCutB canTT sc.d sc.P sc.kp (Nat.add sc.L (Nat.sub sc.totC ca)) true false ca 0 else none
    | [x,y]=>bif (Nat.beq a x&&Nat.beq b y)||(Nat.beq a y&&Nat.beq b x) then mkFPCutB canTT sc.d sc.P sc.kp (Nat.add sc.L sc.totC) false false 0 0 else none
    | _=>none) sCuts
def sepLoopR (u : Bool) (a b z : Nat) (rs : List (Nat×Nat×Nat)) : Bool → Bool → Bool → Bool → Bool :=
  List.rec (fun _ _ _ _=>false) (fun r _ ih nTT nTF nFT nFF =>
    let pm := r.2.1;let m0 := sepStep u pm r.2.2 z
    bif Nat.beq m0 0 then ih nTT nTF nFT nFF
    else bif !(nTT||nTF||nFT) then true
    else let nFT' := bif nFT then Nat.beq (sepStep u pm m0 b) 0 else false
      bif !(nTT||nTF) then (bif nFT' then ih false false true false else true)
      else let mA := sepStep u pm m0 a
        bif Nat.beq mA 0 then ih nTT nTF nFT' false
        else let nTT' := bif nTT then Nat.beq (sepStep u pm mA b) 0 else false
          (!nTT'&&!nFT')||ih nTT' false nFT' false) rs
def cutThenSepR (u : Bool) (a b z : Nat) (pRest : List (Nat×Nat×Nat))
    (pcs : List FPCutB) : Bool → Bool → Bool → Bool → Bool :=
  List.rec (fun nTT nTF nFT nFF=>sepLoopR u a b z pRest nTT nTF nFT nFF) (fun pc _ ih nTT nTF nFT nFF =>
    bif !((nTT&&pc.cTT)||(nTF&&pc.cTF)||(nFT&&pc.cFT)||(nFF&&pc.cFF)) then ih nTT nTF nFT nFF
    else let m := Nat.land z pc.d
      bif Nat.beq m 0||Nat.beq m pc.d then
        let nTT' := nTT&&!pc.cTT;let nTF' := nTF&&!pc.cTF;let nFT' := nFT&&!pc.cFT;let nFF' := nFF&&!pc.cFF
        (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
      else bif !((nTT&&pc.pTT)||(nTF&&pc.pTF)||(nFT&&pc.pFT)||(nFF&&pc.pFF)) then ih nTT nTF nFT nFF
      else let inP := bif u then let dm := Nat.xor pc.d m;anyR (fun x=>Nat.beq x m||Nat.beq x dm) pc.P else anyR (Nat.beq m) pc.P
        bif inP then
          let nTT' := nTT&&!pc.pTT;let nTF' := nTF&&!pc.pTF;let nFT' := nFT&&!pc.pFT;let nFF' := nFF&&!pc.pFF
          (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
        else bif pc.hasX then
          let nTT' := nTT&&!pc.xTT;let nTF' := nTF&&!pc.xTF;let nFT' := nFT&&!pc.xFT;let nFF' := nFF&&!pc.xFF
          (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
        else ih nTT nTF nFT nFF) pcs
def checkHintR (u : Bool) (k nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (hints : List (Nat×Nat)) (a b z oBase ki : Nat) (ka kb : Bool) : Bool :=
  let target := Nat.add oBase ki
  anyR (fun ch=>(Nat.beq ch.1 0||Nat.beq ch.1 target)&&hintOK u k nextN nextAt t rest a b z ka kb ch.2) hints
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def killTTOnlyU (z : Nat) (ttCuts : List (Nat×List Nat×Bool)) : Bool :=
  anyR (fun c=>let m := Nat.land z c.1;Nat.beq m 0||Nat.beq m c.1||(c.2.2&&let dm := Nat.xor c.1 m;anyR (fun x=>Nat.beq x m||Nat.beq x dm) c.2.1)) ttCuts
def pairOK (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (sCuts : List SCut) (ttInfo : Bool×List (Nat×List Nat×Bool)) (canTT can1 can0 : Bool)
    (s : List Nat) (p : Nat×Nat×List Nat) (hints : List (Nat×Nat)) : Bool :=
  let a := p.1;let b := p.2.1;let rest := p.2.2
  let pRest := sepPairR true T t.posRows rest;let pCuts := prepPairCutsR (canTT&&!ttInfo.1) sCuts a b;let noH := hints.isEmpty
  allR (fun o =>
    let z := nb o a b
    mem1R z s||Nat.beq z 0||Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      let nTT := canTT&&(noH||!(checkHintR true k nextN nextAt t rest hints a b z oBase 0 true true))
      let nTF := can1&&(noH||!(checkHintR true k nextN nextAt t rest hints a b z oBase 1 true false))
      let nFT := can1&&(noH||!(checkHintR true k nextN nextAt t rest hints a b z oBase 2 false true))
      let nFF := can0&&(noH||!(checkHintR true k nextN nextAt t rest hints a b z oBase 3 false false))
      (!nTT&&!nTF&&!nFT&&!nFF)||
        (bif !nTF&&!nFT&&!nFF then (ttInfo.1||killTTOnlyU z ttInfo.2)
         else cutThenSepR true a b z pRest pCuts (nTT&&!ttInfo.1) nTF nFT nFF)) [0,1,2,3]
def asc : List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2^64)
  | x::y::l=>Nat.blt x y&&asc (y::l)
lemma asc_ok {l : List Nat} (h : asc l=true) : l.Pairwise (· < ·)∧∀ x∈l,x < 2^64 := by
  induction l with
  | nil=>simp
  | cons x l ih=>cases l with
    | nil=>simp only [asc,nLt] at h;simpa using h
    | cons y l =>
      simp only [asc,bAT,nLt] at h
      obtain ⟨i1,i2⟩ := ih h.2;have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv=>by rcases lMC.mp hv with rfl | hv;exact h.1;exact h.1.trans (hy.1 v hv),i1⟩,
        fun v hv=>by rcases lMC.mp hv with rfl | hv;exact h.1.trans (i2 y (by simp));exact i2 v hv⟩
lemma asc_nodup {l : List Nat} (h : asc l=true) : l.Nodup∧(l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h;have nd : l.Nodup := h1.imp (fun h=>Nat.ne_of_lt h)
  exact ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def unpackKw (x : Nat) : KwD :=
  (Nat.land x 63,Nat.land (Nat.shiftRight x 6) 63,Nat.land (Nat.shiftRight x 12) 63,Nat.land (Nat.shiftRight x 18) 63,Nat.land (Nat.shiftRight x 24) 63,Nat.land (Nat.shiftRight x 30) 63)
def unpackKc (x : Nat) : List Nat :=
  let e0 := Nat.land x 1023;let e1 := Nat.land (Nat.shiftRight x 10) 1023;let e2 := Nat.land (Nat.shiftRight x 20) 1023
  bif Nat.beq (Nat.land x 0x1000000000000000) 0 then [e0,e1,e2]
  else
    let y := Nat.shiftRight x 30
    [e0,e1,e2,Nat.land y 1023,Nat.land (Nat.shiftRight y 10) 1023,Nat.land (Nat.shiftRight y 20) 1023]
def prepStateCutsTT (sCuts : List SCut) : Bool×List (Nat×List Nat×Bool) :=
  List.rec (false,[]) (fun sc _ ih=>match sc.bad with
    | []=>let tot := Nat.add sc.L sc.totC
      bif Nat.blt (Nat.add sc.kp 1) tot then (true,[])
      else bif ih.1 then ih else (false,(sc.d,sc.P,Nat.blt sc.kp tot) :: ih.2)
    | _=>ih) sCuts
def killTTOnly (z : Nat) (ttCuts : List (Nat×List Nat×Bool)) : Bool :=
  anyR (fun c=>let m := Nat.land z c.1;Nat.beq m 0||Nat.beq m c.1||(c.2.2&&anyR (Nat.beq m) c.2.1)) ttCuts
def sepFoldB1 (pm negT : Nat) (s : List Nat) : Nat×Nat :=
  List.rec (negT,negT) (fun w _ ih=>bif Nat.beq (Nat.land w pm) 0 then ih else (Nat.land ih.1 w,Nat.lor (Nat.land ih.2 w) ih.1)) s
def sepStateB1 (negT : Nat) (s : List Nat) (posRows : List (Nat×Nat)) : List (Nat×Nat) :=
  filterMapR (fun pm=>let r := sepFoldB1 pm.2 negT s;bif Nat.beq r.2 0 then none else some (pm.2,r.2)) posRows
def cutLoopOnly (z : Nat) (pcs : List FPCutB) : Bool → Bool → Bool → Bool → Bool :=
  List.rec (fun _ _ _ _=>false) (fun pc _ ih nTT nTF nFT nFF =>
    bif !((nTT&&pc.cTT)||(nTF&&pc.cTF)||(nFT&&pc.cFT)||(nFF&&pc.cFF)) then ih nTT nTF nFT nFF
    else let m := Nat.land z pc.d
      bif Nat.beq m 0||Nat.beq m pc.d then
        let nTT' := nTT&&!pc.cTT;let nTF' := nTF&&!pc.cTF;let nFT' := nFT&&!pc.cFT;let nFF' := nFF&&!pc.cFF
        (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
      else bif !((nTT&&pc.pTT)||(nTF&&pc.pTF)||(nFT&&pc.pFT)||(nFF&&pc.pFF)) then ih nTT nTF nFT nFF
      else bif anyR (Nat.beq m) pc.P then
        let nTT' := nTT&&!pc.pTT;let nTF' := nTF&&!pc.pTF;let nFT' := nFT&&!pc.pFT;let nFF' := nFF&&!pc.pFF
        (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
      else bif pc.hasX then
        let nTT' := nTT&&!pc.xTT;let nTF' := nTF&&!pc.xTF;let nFT' := nFT&&!pc.xFT;let nFF' := nFF&&!pc.xFF
        (!nTT'&&!nTF'&&!nFT'&&!nFF')||ih nTT' nTF' nFT' nFF'
      else ih nTT nTF nFT nFF) pcs
def sepThenCutAnd (a b z : Nat) (sSep : List (Nat×Nat)) (allTT : Bool)
    (ttCuts : List (Nat×List Nat×Bool)) (pcs : List FPCutB) : Bool → Bool → Bool → Bool → Bool :=
  List.rec (fun nTT nTF nFT nFF=>bif !nTF&&!nFT&&!nFF then (!nTT||allTT||killTTOnly z ttCuts) else cutLoopOnly z pcs (nTT&&!allTT) nTF nFT nFF)
    (fun r _ ih nTT nTF nFT nFF =>
      let pm := r.1;let b1 := r.2
      bif Nat.beq (Nat.land a pm) 0 then
        bif Nat.beq (Nat.land b pm) 0 then ih nTT nTF nFT nFF
        else bif !(nTF||nFF)||Nat.beq (Nat.land b1 b) b1 then ih nTT nTF nFT nFF
          else bif !nFT then (!nTT||allTT||killTTOnly z ttCuts) else ih nTT false true false
      else
        bif !(Nat.beq (Nat.land b pm) 0) then ih nTT nTF nFT nFF
        else bif !(nFT||nFF)||Nat.beq (Nat.land b1 a) b1 then ih nTT nTF nFT nFF
          else bif !nTF then (!nTT||allTT||killTTOnly z ttCuts) else ih nTT true false false) sSep
def sepThenCutOr (a b z : Nat) (sSep : List (Nat×Nat)) (allTT : Bool)
    (ttCuts : List (Nat×List Nat×Bool)) (pcs : List FPCutB) : Bool → Bool → Bool → Bool → Bool :=
  List.rec (fun nTT nTF nFT nFF=>bif !nTF&&!nFT&&!nFF then (!nTT||allTT||killTTOnly z ttCuts) else cutLoopOnly z pcs (nTT&&!allTT) nTF nFT nFF)
    (fun r _ ih nTT nTF nFT nFF =>
      let pm := r.1;let b1 := r.2;let sa := !(Nat.beq (Nat.land a pm) 0);let sb := !(Nat.beq (Nat.land b pm) 0)
      bif !sa&&!sb then ih nTT nTF nFT nFF
      else let mz := Nat.land b1 z
        bif Nat.beq mz 0 then ih nTT nTF nFT nFF
        else let kB := sb&&(nTF||nFF)&&!(Nat.beq (Nat.land mz b) mz);let kA := sa&&(nFT||nFF)&&!(Nat.beq (Nat.land mz a) mz)
          bif !kA&&!kB then ih nTT nTF nFT nFF
          else let nTF' := nTF&&!kB;let nFT' := nFT&&!kA;let nFF' := nFF&&!(kA||kB)
            bif !nTF'&&!nFT'&&!nFF' then (!nTT||allTT||killTTOnly z ttCuts) else ih nTT nTF' nFT' nFF') sSep
def chkOpM (k nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs) (ttInfo : Bool×List (Nat×List Nat×Bool))
    (canTT can1 can0 noH : Bool) (s rest : List Nat) (hints : List (Nat×Nat)) (a b z oBase : Nat)
    (fin : Bool → Bool → Bool → Bool → Bool) : Bool :=
  mem1R z s||Nat.beq z 0||Nat.beq z full ||
    let nTT := canTT&&(noH||!(checkHintR false k nextN nextAt t rest hints a b z oBase 0 true true))
    let nTF := can1&&(noH||!(checkHintR false k nextN nextAt t rest hints a b z oBase 1 true false))
    let nFT := can1&&(noH||!(checkHintR false k nextN nextAt t rest hints a b z oBase 2 false true))
    let nFF := can0&&(noH||!(checkHintR false k nextN nextAt t rest hints a b z oBase 3 false false))
    (!nTT&&!nTF&&!nFT&&!nFF)||(bif !nTF&&!nFT&&!nFF then (ttInfo.1||killTTOnly z ttInfo.2) else fin nTT nTF nFT nFF)
def pairOKM (k nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (sCuts : List SCut) (ttInfo : Bool×List (Nat×List Nat×Bool)) (sSep : List (Nat×Nat))
    (canTT can1 can0 : Bool) (s : List Nat) (p : Nat×Nat×List Nat) (hints : List (Nat×Nat)) : Bool :=
  let a := p.1;let b := p.2.1;let rest := p.2.2;let pCuts := prepPairCutsR (canTT&&!ttInfo.1) sCuts a b;let noH := hints.isEmpty
  let z0 := Nat.land a b;let z1 := Nat.lor a b
  chkOpM k nextN nextAt t ttInfo canTT can1 can0 noH s rest hints a b z0 1 (sepThenCutAnd a b z0 sSep ttInfo.1 ttInfo.2 pCuts) &&
  chkOpM k nextN nextAt t ttInfo canTT can1 can0 noH s rest hints a b z1 5 (sepThenCutOr a b z1 sSep ttInfo.1 ttInfo.2 pCuts)
def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs;let shCuts := mapR t.cutAt (filterR (fun i=>Nat.blt i t.nCuts) sh.1)
  let sCuts := prepStateCutsR u k shCuts s;let ttInfo := prepStateCutsTT sCuts
  let rlen := Nat.sub (lenR s) 2
  let canTT := !(Nat.blt k (Nat.add rlen 2));let can1 := !(Nat.blt k (Nat.add rlen 1));let can0 := !(Nat.blt k rlen)
  asc s&&!(mem1R T s) &&
    bif u then allPairsIdxR (pairOK T k nextN nextAt t sCuts ttInfo canTT can1 can0 s) (pairs s) 0 (unpackSp sh.2)
    else
      let sSep := sepStateB1 (Nat.xor full T) s t.posRows
      allPairsIdxR (pairOKM k nextN nextAt t sCuts ttInfo sSep canTT can1 can0 s) (pairs s) 0 (unpackSp sh.2)
abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts,CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T)=true ∧
  (∀ i < t.nKws,kwOK T (t.kwAt i)=true) ∧
  (∀ i < t.nKcs,(t.kcAt i).all (fun e=>Nat.blt e t.nKws)=true) ∧
  (∀ i < t.nPerms,symOK T (t.permAt i)=true)
lemma FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts,CutP u R T (t.cutAt i) := h.1
lemma FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T)=true := h.2.1
lemma FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws,kwOK T (t.kwAt i)=true := h.2.2.1
lemma FTabsP.kc {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKcs,(t.kcAt i).all (fun e=>Nat.blt e t.nKws)=true := h.2.2.2.1
lemma FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms,symOK T (t.permAt i)=true := h.2.2.2.2
def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n,Impossible u (W T) k ((stAt j).map W).toFinset
lemma cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat×List (Nat×Nat×Nat)}
    (hZ : ∀ i < nZ,SliceN u R T (zAt i))
    (hC : span (fun i=>Nat.blt (cAt i).1 nZ) nC 0=true) :
    ∀ i < nC,CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [nLt] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := lMM.mp hv'
    rw [rf_land dom]
    exact base _ (lMMO (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1
lemma sumc_perm {d : Nat} {l1 l2 : List Nat} (h : l1.Perm l2) : sumc d l1=sumc d l2 := by
  induction h with
  | nil=>rfl
  | cons x _ ih=>simp only [sumc,ih]
  | swap x y l=>simp only [sumc,nAd];omega
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma scanWiresR_ok {u d P s sc bad totC bad'}
    (h : scanWiresR u d P s sc bad=some (totC,bad')) :
    totC=sc+sumc d s ∧
    (∀ w∈s,av u d P w=true∨w∈bad') ∧
    (∀ x∈bad,x∈bad') ∧
    (∀ x∈bad',x∈bad∨(x∈s∧av u d P x=false)) := by
  induction s generalizing sc bad with
  | nil =>
    simp only [scanWiresR,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨by simp [sumc],(fun _ hw=>by cases hw),(fun _ hx=>hx),(fun _ hx=>Or.inl hx)⟩
  | cons w ws ih =>
    simp only [scanWiresR] at h
    have hsc : (bif (Nat.beq (Nat.land w d) 0||Nat.beq (Nat.land w d) d) then Nat.add sc 1 else sc)=sc+cn d w := by
      unfold cn;dsimp only;cases (Nat.beq (Nat.land w d) 0||Nat.beq (Nat.land w d) d) <;> simp
    have hok : ((Nat.beq (Nat.land w d) 0||Nat.beq (Nat.land w d) d) ||
        (bif u then anyR (fun x=>Nat.beq x (Nat.land w d)||Nat.beq x (Nat.xor d (Nat.land w d))) P
         else anyR (Nat.beq (Nat.land w d)) P))=av u d P w := by
      rw [←avR_eq];rfl
    rw [hsc,hok] at h
    cases hav : av u d P w
    · rw [hav,bCF] at h
      cases bad with
      | nil =>
        obtain ⟨h1,h2,h3,h4⟩ := ih h
        refine ⟨by simp [sumc];omega,?_,(fun _ hx=>by cases hx),?_⟩
        · intro v hv;rcases lMC.mp hv with rfl | hv
          · exact Or.inr (h3 v (by simp))
          · exact h2 v hv
        · intro x hx;rcases h4 x hx with hx | ⟨hx,ha⟩
          · simp only [List.mem_singleton] at hx;subst hx;exact Or.inr ⟨by simp,hav⟩
          · exact Or.inr ⟨lMCO _ hx,ha⟩
      | cons b0 bs =>
        cases bs with
        | nil =>
          obtain ⟨h1,h2,h3,h4⟩ := ih h
          refine ⟨by simp [sumc];omega,?_,fun x hx=>h3 x (by simp at hx;simp [hx]),?_⟩
          · intro v hv;rcases lMC.mp hv with rfl | hv
            · exact Or.inr (h3 v (by simp))
            · exact h2 v hv
          · intro x hx;rcases h4 x hx with hx | ⟨hx,ha⟩
            · rcases lMC.mp hx with rfl | hx
              · exact Or.inl (by simp)
              · simp only [List.mem_singleton] at hx;subst hx;exact Or.inr ⟨by simp,hav⟩
            · exact Or.inr ⟨lMCO _ hx,ha⟩
        | cons _ _=>cases h
    · rw [hav,bCT] at h
      obtain ⟨h1,h2,h3,h4⟩ := ih h
      refine ⟨by simp [sumc];omega,?_,h3,?_⟩
      · intro v hv;rcases lMC.mp hv with rfl | hv
        · exact Or.inl hav
        · exact h2 v hv
      · intro x hx;rcases h4 x hx with hx | ⟨hx,ha⟩
        · exact Or.inl hx
        · exact Or.inr ⟨lMCO _ hx,ha⟩
def sel4 (bTT bTF bFT bFF ka kb : Bool) : Bool :=
  bif ka then (bif kb then bTT else bTF) else (bif kb then bFT else bFF)
def FPCutOK (u : Bool) (k : Nat) (rest : List Nat) (a b : Nat) (c : CutV) (pc : FPCutB) : Prop :=
  pc.d=c.1∧pc.P=c.2.2.2 ∧
  ∀ (z : Nat) (ka kb : Bool),
    ((sel4 pc.cTT pc.cTF pc.cFT pc.cFF ka kb=true∧(Nat.beq (Nat.land z pc.d) 0||Nat.beq (Nat.land z pc.d) pc.d)=true) ∨
     (sel4 pc.pTT pc.pTF pc.pFT pc.pFF ka kb=true∧av u pc.d pc.P z=true) ∨
     sel4 pc.xTT pc.xTF pc.xFT pc.xFF ka kb=true) →
    cutEval u k rest a b z ka kb c=true
lemma cn_eq_zero_of_av_false {u d P v} (h : av u d P v=false) : cn d v=0 := by
  unfold av at h;unfold cn;dsimp only at h ⊢
  cases hc : (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d)
  · rfl
  · rw [hc,Bool.true_or] at h;cases h
lemma mkFPCutB_ok {u k rest a b c canTT ava avb ca cb pc}
    (hrest : rest.all (av u c.1 c.2.2.2)=true)
    (ha : ava=true → av u c.1 c.2.2.2 a=true∧ca=cn c.1 a)
    (hb : avb=true → av u c.1 c.2.2.2 b=true∧cb=cn c.1 b)
    (hm : mkFPCutB canTT c.1 c.2.2.2 (Nat.add k c.2.2.1) (Nat.add c.2.1 (sumc c.1 rest)) ava avb ca cb=some pc) :
    FPCutOK u k rest a b c pc := by
  unfold mkFPCutB at hm;dsimp only at hm
  cases hnone : (!(canTT&&ava&&avb&&Nat.ble (Nat.add k c.2.2.1) (bif canTT then Nat.add (Nat.add (Nat.add c.2.1 (sumc c.1 rest)) ca) cb else 0) ||
      ava&&Nat.ble (Nat.add k c.2.2.1) (Nat.add (Nat.add c.2.1 (sumc c.1 rest)) ca) ||
      avb&&Nat.ble (Nat.add k c.2.2.1) (Nat.add (Nat.add c.2.1 (sumc c.1 rest)) cb) ||
      Nat.ble (Nat.add k c.2.2.1) (Nat.add c.2.1 (sumc c.1 rest))))
  · rw [hnone,bCF] at hm
    have hpc := Option.some.inj hm
    subst hpc
    refine ⟨rfl,rfl,fun z ka kb h=>?_⟩
    unfold sel4 at h;dsimp only at h
    unfold cutEval keepB keepC
    rw [hrest,bTA]
    have hcn_const : (Nat.beq (Nat.land z c.1) 0||Nat.beq (Nat.land z c.1) c.1)=true →
        av u c.1 c.2.2.2 z=true∧cn c.1 z=1 := by
      intro hcz
      refine ⟨by unfold av;dsimp only;rw [hcz,Bool.true_or],by unfold cn;dsimp only;rw [hcz];rfl⟩
    cases ka <;> cases kb
    · simp only [bCF,bAu,bTA] at h ⊢
      rcases h with ⟨hc,hcz⟩ | ⟨hp,havz⟩ | hx
      · obtain ⟨havz,hcnz⟩ := hcn_const hcz
        simp only [havz,bCT,hcnz,nLt,nAd]
        simp only [Nat.ble_eq,nAd] at hc;omega
      · simp only [havz,bCT,nLt,nAd]
        simp only [bAT,nLt,nAd] at hp;omega
      · simp only [bAT,nLt,nAd] at hx
        obtain ⟨⟨⟨hva,hvb⟩,_⟩,hlt⟩ := hx
        cases havz : av u c.1 c.2.2.2 z
        · simp only [bCF,(ha hva).1,(hb hvb).1,bAu,bTA,nLt,nAd];omega
        · simp only [bCT,nLt,nAd];omega
    · simp only [bCF,bCT,bAu,bTA] at h ⊢
      rcases h with ⟨hc,hcz⟩ | ⟨hp,havz⟩ | hx
      · simp only [bAT,Nat.ble_eq,nAd] at hc
        obtain ⟨havz,hcnz⟩ := hcn_const hcz
        have hcb := (hb hc.1).2
        simp only [(hb hc.1).1,bAu,bTA,havz,bCT,hcnz,nLt,nAd];omega
      · simp only [bAT,nLt,nAd] at hp
        have hcb := (hb hp.1.1).2
        simp only [(hb hp.1.1).1,bAu,bTA,havz,bCT,nLt,nAd];omega
      · simp only [bAT,nLt,nAd] at hx
        obtain ⟨⟨⟨hva,hvb⟩,_⟩,hlt⟩ := hx
        have hcb := (hb hvb).2
        simp only [(hb hvb).1,bAu,bTA]
        cases havz : av u c.1 c.2.2.2 z
        · simp only [bCF,(ha hva).1,(hb hvb).1,bAu,bTA,nLt,nAd];omega
        · simp only [bCT,nLt,nAd];omega
    · simp only [bCF,bCT,bAu,bTA] at h ⊢
      rcases h with ⟨hc,hcz⟩ | ⟨hp,havz⟩ | hx
      · simp only [bAT,Nat.ble_eq,nAd] at hc
        obtain ⟨havz,hcnz⟩ := hcn_const hcz
        have hca := (ha hc.1).2
        simp only [(ha hc.1).1,bAu,bTA,havz,bCT,hcnz,nLt,nAd];omega
      · simp only [bAT,nLt,nAd] at hp
        have hca := (ha hp.1.1).2
        simp only [(ha hp.1.1).1,bAu,bTA,havz,bCT,nLt,nAd];omega
      · simp only [bAT,nLt,nAd] at hx
        obtain ⟨⟨⟨hva,hvb⟩,_⟩,hlt⟩ := hx
        have hca := (ha hva).2
        simp only [(ha hva).1,bAu,bTA]
        cases havz : av u c.1 c.2.2.2 z
        · simp only [bCF,(ha hva).1,(hb hvb).1,bAu,bTA,nLt,nAd];omega
        · simp only [bCT,nLt,nAd];omega
    · simp only [bCT,bAu,bTA] at h ⊢
      rcases h with ⟨hc,hcz⟩ | ⟨hp,havz⟩ | hx
      · simp only [bAT,Nat.ble_eq,nAd] at hc
        obtain ⟨⟨⟨hct,hva⟩,hvb⟩,hle⟩ := hc
        simp only [hct,bCT,nAd] at hle
        obtain ⟨havz,hcnz⟩ := hcn_const hcz
        have hca := (ha hva).2;have hcb := (hb hvb).2
        simp only [(ha hva).1,(hb hvb).1,bAu,bTA,havz,bCT,hcnz,nLt,nAd];omega
      · simp only [bAT,nLt,nAd] at hp
        obtain ⟨⟨⟨⟨hct,hva⟩,hvb⟩,_⟩,hlt⟩ := hp
        simp only [hct,bCT,nAd] at hlt
        have hca := (ha hva).2;have hcb := (hb hvb).2
        simp only [(ha hva).1,(hb hvb).1,bAu,bTA,havz,bCT,nLt,nAd];omega
      · simp only [bAT,nLt,nAd] at hx
        obtain ⟨⟨⟨hva,hvb⟩,⟨⟨⟨⟨hct,_⟩,_⟩,_⟩,_⟩⟩,hlt⟩ := hx
        simp only [hct,bCT,nAd] at hlt
        have hca := (ha hva).2;have hcb := (hb hvb).2
        simp only [(ha hva).1,(hb hvb).1,bAu,bTA]
        cases havz : av u c.1 c.2.2.2 z
        · simp only [bCF,(ha hva).1,(hb hvb).1,bAu,bTA,nLt,nAd];omega
        · simp only [bCT,nLt,nAd];omega
  · rw [hnone,bCT] at hm;cases hm
lemma prepPairCutsR_ok {u k shCuts s canTT a b rest} (hnd : s.Nodup) (hperm : (a :: b :: rest).Perm s) :
    ∀ pc∈prepPairCutsR canTT (prepStateCutsR u k shCuts s) a b,
      ∃ c∈shCuts,FPCutOK u k rest a b c pc := by
  intro pc hpc
  rw [prepPairCutsR,filterMapR_eq,List.mem_filterMap] at hpc
  obtain ⟨sc,hsc,hmk⟩ := hpc
  rw [prepStateCutsR,filterMapR_eq,List.mem_filterMap] at hsc
  obtain ⟨c,hc,hscan⟩ := hsc
  cases hsw : scanWiresR u c.1 c.2.2.2 s 0 [] with
  | none=>rw [hsw] at hscan;cases hscan
  | some p0 =>
    rw [hsw] at hscan;dsimp only at hscan
    cases hblt : Nat.blt (Nat.add c.2.1 p0.1) (Nat.add k c.2.2.1)
    · rw [hblt,bCF] at hscan
      have hsc_eq := Option.some.inj hscan
      subst hsc_eq
      obtain ⟨htot,hall,_,hbad⟩ := scanWiresR_ok hsw
      have hndp : (a :: b :: rest).Nodup := hperm.nodup_iff.mpr hnd
      simp only [lNC,lMC,not_or] at hndp
      have hsum : p0.1=cn c.1 a+cn c.1 b+sumc c.1 rest := by
        rw [htot,Nat.zero_add,←sumc_perm hperm];simp [sumc];omega
      refine ⟨c,hc,?_⟩
      dsimp only at hmk
      cases hb_eq : p0.2 with
      | nil =>
        rw [hb_eq] at hmk hall;dsimp only at hmk
        have hrest : rest.all (av u c.1 c.2.2.2)=true := lAT.mpr fun w hw =>
          (hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (by simp)
        have hva : av u c.1 c.2.2.2 a=true := (hall a (hperm.mem_iff.mp (by simp))).resolve_right (by simp)
        have hvb : av u c.1 c.2.2.2 b=true := (hall b (hperm.mem_iff.mp (by simp))).resolve_right (by simp)
        have heq : Nat.sub (Nat.sub p0.1 (cn c.1 a)) (cn c.1 b)=sumc c.1 rest := by change p0.1 - cn c.1 a - cn c.1 b=sumc c.1 rest;omega
        rw [heq] at hmk
        exact mkFPCutB_ok hrest (fun _=>⟨hva,rfl⟩) (fun _=>⟨hvb,rfl⟩) hmk
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hb_eq] at hmk hall hbad;dsimp only at hmk
          have hfx : av u c.1 c.2.2.2 x=false := ((hbad x (by simp)).resolve_left (by simp)).2
          cases hax : Nat.beq a x
          · rw [hax,bCF] at hmk
            cases hbx : Nat.beq b x
            · rw [hbx,bCF] at hmk;cases hmk
            · rw [hbx,bCT] at hmk
              have hbe : b=x := bEq hbx
              subst hbe
              have hcnb : cn c.1 b=0 := cn_eq_zero_of_av_false hfx
              have hrest : rest.all (av u c.1 c.2.2.2)=true := lAT.mpr fun w hw =>
                (hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (fun hm=>by
                  simp only [List.mem_singleton] at hm;subst hm;exact hndp.2.1 hw)
              have hva : av u c.1 c.2.2.2 a=true :=
                (hall a (hperm.mem_iff.mp (by simp))).resolve_right (fun hm=>by
                  simp only [List.mem_singleton] at hm;exact hndp.1.1 hm)
              have heq : Nat.sub p0.1 (cn c.1 a)=sumc c.1 rest := by change p0.1 - cn c.1 a=sumc c.1 rest;omega
              rw [heq] at hmk
              exact mkFPCutB_ok hrest (fun _=>⟨hva,rfl⟩) (fun h=>by cases h) hmk
          · rw [hax,bCT] at hmk
            have hae : a=x := bEq hax
            subst hae
            have hcna : cn c.1 a=0 := cn_eq_zero_of_av_false hfx
            have hrest : rest.all (av u c.1 c.2.2.2)=true := lAT.mpr fun w hw =>
              (hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (fun hm=>by
                simp only [List.mem_singleton] at hm;subst hm;exact hndp.1.2 hw)
            have hvb : av u c.1 c.2.2.2 b=true :=
              (hall b (hperm.mem_iff.mp (by simp))).resolve_right (fun hm=>by
                simp only [List.mem_singleton] at hm;exact hndp.1.1 hm.symm)
            have heq : Nat.sub p0.1 (cn c.1 b)=sumc c.1 rest := by change p0.1 - cn c.1 b=sumc c.1 rest;omega
            rw [heq] at hmk
            exact mkFPCutB_ok hrest (fun h=>by cases h) (fun _=>⟨hvb,rfl⟩) hmk
        | cons y ys =>
          cases ys with
          | nil =>
            rw [hb_eq] at hmk hall hbad;dsimp only at hmk
            cases hxy : ((Nat.beq a x&&Nat.beq b y)||(Nat.beq a y&&Nat.beq b x))
            · rw [hxy,bCF] at hmk;cases hmk
            · rw [hxy,bCT] at hmk
              have hfx : av u c.1 c.2.2.2 x=false := ((hbad x (by simp)).resolve_left (by simp)).2
              have hfy : av u c.1 c.2.2.2 y=false := ((hbad y (by simp)).resolve_left (by simp)).2
              simp only [bOT,bAT] at hxy
              have hpair : (a=x∧b=y)∨(a=y∧b=x) := by
                rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
                · exact Or.inl ⟨bEq h1,bEq h2⟩
                · exact Or.inr ⟨bEq h1,bEq h2⟩
              have hcna : cn c.1 a=0 := by rcases hpair with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact cn_eq_zero_of_av_false ‹_›
              have hcnb : cn c.1 b=0 := by rcases hpair with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact cn_eq_zero_of_av_false ‹_›
              have hrest : rest.all (av u c.1 c.2.2.2)=true := lAT.mpr fun w hw =>
                (hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (fun hm=>by
                  rcases lMC.mp hm with rfl | hm
                  · rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                    · exact hndp.1.2 hw
                    · exact hndp.2.1 hw
                  · simp only [List.mem_singleton] at hm;subst hm
                    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                    · exact hndp.2.1 hw
                    · exact hndp.1.2 hw)
              have heq : p0.1=sumc c.1 rest := by omega
              rw [heq] at hmk
              exact mkFPCutB_ok hrest (fun h=>by cases h) (fun h=>by cases h) hmk
          | cons _ _=>rw [hb_eq] at hmk;cases hmk
    · rw [hblt,bCT] at hscan;cases hscan
lemma sepLoopR_sound {u a b z rs nTT nTF nFT nFF}
    (h : sepLoopR u a b z rs nTT nTF nFT nFF=true) :
    ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
      rs.any (fun r=>sepFast u r.2.1 r.2.2 a b z ka kb)=true := by
  induction rs generalizing nTT nTF nFT nFF with
  | nil=>simp [sepLoopR] at h
  | cons r rs ih =>
    simp only [sepLoopR] at h
    cases hm0 : Nat.beq (sepStep u r.2.1 r.2.2 z) 0
    · rw [hm0,bCF] at h
      have hFF : sepFast u r.2.1 r.2.2 a b z false false=true := by simp [sepFast,hm0]
      cases hrem : (nTT||nTF||nFT)
      · intro ka kb hsel
        cases ka <;> cases kb
        · simp [hFF]
        · simp only [sel4,bCF,bCT] at hsel;simp [hsel] at hrem
        · simp only [sel4,bCT,bCF] at hsel;simp [hsel] at hrem
        · simp only [sel4,bCT] at hsel;simp [hsel] at hrem
      · rw [hrem,bNTr,bCF] at h
        cases hmB : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) b) 0
        · have hFT : sepFast u r.2.1 r.2.2 a b z false true=true := by simp [sepFast,hm0,hmB]
          have hft0 : (bif nFT then Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) b) 0 else false)=false := by
            rw [hmB];cases nFT <;> rfl
          rw [hft0] at h
          cases h12 : (nTT||nTF)
          · intro ka kb hsel
            cases ka <;> cases kb
            · simp [hFF]
            · simp [hFT]
            · simp only [sel4,bCT,bCF] at hsel;simp [hsel] at h12
            · simp only [sel4,bCT] at hsel;simp [hsel] at h12
          · rw [h12,bNTr,bCF] at h
            cases hmA : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) a) 0
            · rw [hmA,bCF] at h
              have hTF : sepFast u r.2.1 r.2.2 a b z true false=true := by simp [sepFast,hm0,hmA]
              cases hmAB : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) a) b) 0
              · have hTT : sepFast u r.2.1 r.2.2 a b z true true=true := by simp [sepFast,hm0,hmA,hmAB]
                intro ka kb _
                cases ka <;> cases kb <;> simp [hFF,hFT,hTF,hTT]
              · rw [hmAB] at h
                intro ka kb hsel
                cases ka <;> cases kb
                · simp [hFF]
                · simp [hFT]
                · simp [hTF]
                · simp only [sel4,bCT] at hsel
                  rw [hsel,bCT] at h
                  simp only [bNTr,Bool.false_and,bFO] at h
                  simp [ih h true true rfl]
            · rw [hmA,bCT] at h
              intro ka kb hsel
              cases ka <;> cases kb
              · simp [hFF]
              · simp [hFT]
              · simp [ih h true false hsel]
              · simp [ih h true true hsel]
        · rw [hmB] at h
          have hft1 : (bif nFT then true else false)=nFT := by cases nFT <;> rfl
          rw [hft1] at h
          cases h12 : (nTT||nTF)
          · rw [h12,bNF,bCT] at h
            intro ka kb hsel
            cases ka <;> cases kb
            · simp [hFF]
            · simp only [sel4,bCF,bCT] at hsel
              rw [hsel,bCT] at h
              simp [ih h false true rfl]
            · simp only [sel4,bCT,bCF] at hsel;simp [hsel] at h12
            · simp only [sel4,bCT] at hsel;simp [hsel] at h12
          · rw [h12,bNTr,bCF] at h
            cases hmA : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) a) 0
            · rw [hmA,bCF] at h
              have hTF : sepFast u r.2.1 r.2.2 a b z true false=true := by simp [sepFast,hm0,hmA]
              cases hmAB : Nat.beq (sepStep u r.2.1 (sepStep u r.2.1 (sepStep u r.2.1 r.2.2 z) a) b) 0
              · rw [hmAB] at h
                have hTT : sepFast u r.2.1 r.2.2 a b z true true=true := by simp [sepFast,hm0,hmA,hmAB]
                have htt0 : (bif nTT then false else false)=false := by cases nTT <;> rfl
                rw [htt0] at h
                intro ka kb hsel
                cases ka <;> cases kb
                · simp [hFF]
                · simp only [sel4,bCF,bCT] at hsel
                  rw [hsel] at h
                  simp only [bNF,bNTr,Bool.and_false,bFO] at h
                  simp [ih h false true rfl]
                · simp [hTF]
                · simp [hTT]
              · rw [hmAB] at h
                have htt1 : (bif nTT then true else false)=nTT := by cases nTT <;> rfl
                rw [htt1] at h
                intro ka kb hsel
                cases ka <;> cases kb
                · simp [hFF]
                · simp only [sel4,bCF,bCT] at hsel
                  rw [hsel] at h
                  simp only [bNTr,Bool.and_false,bFO] at h
                  simp [ih h false true rfl]
                · simp [hTF]
                · simp only [sel4,bCT] at hsel
                  rw [hsel] at h
                  simp only [bNTr,Bool.false_and,bFO] at h
                  simp [ih h true true rfl]
            · rw [hmA,bCT] at h
              intro ka kb hsel
              cases ka <;> cases kb
              · simp [hFF]
              · simp [ih h false true hsel]
              · simp [ih h true false hsel]
              · simp [ih h true true hsel]
    · rw [hm0,bCT] at h
      intro ka kb hsel
      simp [ih h ka kb hsel]
lemma cutThenSepR_sound {u k rest a b z pRest pcs nTT nTF nFT nFF} {shCuts : List CutV}
    (hpcs : ∀ pc∈pcs,∃ c∈shCuts,FPCutOK u k rest a b c pc)
    (h : cutThenSepR u a b z pRest pcs nTT nTF nFT nFF=true) :
    ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
      (∃ c∈shCuts,cutEval u k rest a b z ka kb c=true) ∨
      pRest.any (fun r=>sepFast u r.2.1 r.2.2 a b z ka kb)=true := by
  induction pcs generalizing nTT nTF nFT nFF with
  | nil =>
    intro ka kb hsel
    exact Or.inr (sepLoopR_sound h ka kb hsel)
  | cons pc pcs ih =>
    have hpc := hpcs pc (by simp)
    have htail : ∀ q∈pcs,∃ c∈shCuts,FPCutOK u k rest a b c q := fun q hq=>hpcs q (by simp [hq])
    obtain ⟨c,hc,hok⟩ := hpc
    have hstep : ∀ (fTT fTF fFT fFF : Bool),
        (∀ ka kb,sel4 fTT fTF fFT fFF ka kb=true → cutEval u k rest a b z ka kb c=true) →
        ((!(nTT&&!fTT)&&!(nTF&&!fTF)&&!(nFT&&!fFT)&&!(nFF&&!fFF)) ||
          cutThenSepR u a b z pRest pcs (nTT&&!fTT) (nTF&&!fTF) (nFT&&!fFT) (nFF&&!fFF))=true →
        ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
          (∃ c∈shCuts,cutEval u k rest a b z ka kb c=true) ∨
          pRest.any (fun r=>sepFast u r.2.1 r.2.2 a b z ka kb)=true := by
      intro fTT fTF fFT fFF hkill hor ka kb hsel
      cases hf : sel4 fTT fTF fFT fFF ka kb
      · have hsel' : sel4 (nTT&&!fTT) (nTF&&!fTF) (nFT&&!fFT) (nFF&&!fFF) ka kb=true := by
          cases ka <;> cases kb <;> simp only [sel4,bCT,bCF] at hsel hf ⊢ <;> simp [hsel,hf]
        have hfalse : (!(nTT&&!fTT)&&!(nTF&&!fTF)&&!(nFT&&!fFT)&&!(nFF&&!fFF))=false := by
          cases ka <;> cases kb <;> simp only [sel4,bCT,bCF] at hsel' <;> simp [hsel']
        rw [hfalse,bFO] at hor
        exact ih htail hor ka kb hsel'
      · exact Or.inl ⟨c,hc,hkill ka kb hf⟩
    simp only [cutThenSepR] at h
    cases hskip1 : ((nTT&&pc.cTT)||(nTF&&pc.cTF)||(nFT&&pc.cFT)||(nFF&&pc.cFF))
    · rw [hskip1,bNF,bCT] at h
      exact ih htail h
    · rw [hskip1,bNTr,bCF] at h
      cases hcz : (Nat.beq (Nat.land z pc.d) 0||Nat.beq (Nat.land z pc.d) pc.d)
      · rw [hcz,bCF] at h
        cases hskip2 : ((nTT&&pc.pTT)||(nTF&&pc.pTF)||(nFT&&pc.pFT)||(nFF&&pc.pFF))
        · rw [hskip2,bNF,bCT] at h
          exact ih htail h
        · rw [hskip2,bNTr,bCF] at h
          cases hinP : (bif u then anyR (fun x=>Nat.beq x (Nat.land z pc.d)||Nat.beq x (Nat.xor pc.d (Nat.land z pc.d))) pc.P
              else anyR (Nat.beq (Nat.land z pc.d)) pc.P)
          · rw [hinP,bCF] at h
            cases hhx : pc.hasX
            · rw [hhx,bCF] at h
              exact ih htail h
            · rw [hhx,bCT] at h
              exact hstep pc.xTT pc.xTF pc.xFT pc.xFF (fun ka kb hx=>hok.2.2 z ka kb (Or.inr (Or.inr hx))) h
          · rw [hinP,bCT] at h
            have havz : av u pc.d pc.P z=true := by
              rw [←avR_eq];unfold avR;dsimp only;rw [hinP,bOrT]
            exact hstep pc.pTT pc.pTF pc.pFT pc.pFF (fun ka kb hp=>hok.2.2 z ka kb (Or.inr (Or.inl ⟨hp,havz⟩))) h
      · rw [hcz,bCT] at h
        exact hstep pc.cTT pc.cTF pc.cFT pc.cFF (fun ka kb hc'=>hok.2.2 z ka kb (Or.inl ⟨hc',hcz⟩)) h
lemma prepStateCutsTT_gen {u : Bool} {k a b : Nat} {s rest : List Nat} {shCuts : List CutV}
    (hperm : (a :: b :: rest).Perm s) (kf : Nat → List (Nat×List Nat×Bool) → Bool)
    (hkf_nil : ∀ z,kf z []=false)
    (hkf_cons : ∀ z e es,kf z (e :: es)=true → ((Nat.beq (Nat.land z e.1) 0||Nat.beq (Nat.land z e.1) e.1)=true∨(e.2.2=true∧av u e.1 e.2.1 z=true))∨kf z es=true) :
    ((prepStateCutsTT (prepStateCutsR u k shCuts s)).1=true → ∀ z,∃ c∈shCuts,cutEval u k rest a b z true true c=true) ∧
    (∀ z,kf z (prepStateCutsTT (prepStateCutsR u k shCuts s)).2=true → ∃ c∈shCuts,cutEval u k rest a b z true true c=true) := by
  have hsc_all : ∀ sc∈prepStateCutsR u k shCuts s,sc.bad=[] →
      ∃ c∈shCuts,c.1=sc.d∧c.2.2.2=sc.P∧Nat.add k c.2.2.1=sc.kp ∧
        rest.all (av u c.1 c.2.2.2)=true∧av u c.1 c.2.2.2 a=true∧av u c.1 c.2.2.2 b=true ∧
        sc.L=c.2.1∧sc.totC=cn c.1 a+cn c.1 b+sumc c.1 rest∧sc.kp ≤ Nat.add sc.L sc.totC := by
    intro sc hsc hbad
    rw [prepStateCutsR,filterMapR_eq,List.mem_filterMap] at hsc
    obtain ⟨c,hc,hscan⟩ := hsc
    cases hsw : scanWiresR u c.1 c.2.2.2 s 0 [] with
    | none=>rw [hsw] at hscan;cases hscan
    | some p0 =>
      rw [hsw] at hscan;dsimp only at hscan
      cases hblt : Nat.blt (Nat.add c.2.1 p0.1) (Nat.add k c.2.2.1)
      · rw [hblt,bCF] at hscan
        have hsc_eq := Option.some.inj hscan;subst hsc_eq;dsimp only at hbad
        obtain ⟨htot,hall,_,_⟩ := scanWiresR_ok hsw
        rw [hbad] at hall
        have hsum : p0.1=cn c.1 a+cn c.1 b+sumc c.1 rest := by
          rw [htot,Nat.zero_add,←sumc_perm hperm];simp [sumc];omega
        have hle : Nat.add k c.2.2.1 ≤ Nat.add c.2.1 p0.1 := by
          by_contra hlt;have : Nat.blt (Nat.add c.2.1 p0.1) (Nat.add k c.2.2.1)=true := nLt.mpr (by omega)
          rw [this] at hblt;cases hblt
        exact ⟨c,hc,rfl,rfl,rfl,
          lAT.mpr fun w hw=>(hall w (hperm.mem_iff.mp (by simp [hw]))).resolve_right (by simp),
          (hall a (hperm.mem_iff.mp (by simp))).resolve_right (by simp),
          (hall b (hperm.mem_iff.mp (by simp))).resolve_right (by simp),rfl,hsum,hle⟩
      · rw [hblt,bCT] at hscan;cases hscan
  suffices hgen : ∀ (scs : List SCut),
      (∀ sc∈scs,sc.bad=[] → ∃ c∈shCuts,c.1=sc.d∧c.2.2.2=sc.P∧Nat.add k c.2.2.1=sc.kp ∧
        rest.all (av u c.1 c.2.2.2)=true∧av u c.1 c.2.2.2 a=true∧av u c.1 c.2.2.2 b=true ∧
        sc.L=c.2.1∧sc.totC=cn c.1 a+cn c.1 b+sumc c.1 rest∧sc.kp ≤ Nat.add sc.L sc.totC) →
      ((prepStateCutsTT scs).1=true → ∀ z,∃ c∈shCuts,cutEval u k rest a b z true true c=true) ∧
      (∀ z,kf z (prepStateCutsTT scs).2=true → ∃ c∈shCuts,cutEval u k rest a b z true true c=true) from
    hgen _ hsc_all
  intro scs hscs
  induction scs with
  | nil=>exact ⟨(fun h=>by cases h),(fun z h=>by rw [prepStateCutsTT,hkf_nil] at h;cases h)⟩
  | cons sc scs ih =>
    obtain ⟨ih1,ih2⟩ := ih (fun x hx=>hscs x (by simp [hx]))
    have hstep : prepStateCutsTT (sc :: scs) = (match sc.bad with | [] => bif Nat.blt (Nat.add sc.kp 1) (Nat.add sc.L sc.totC) then (true,[]) else bif (prepStateCutsTT scs).1 then prepStateCutsTT scs else (false,(sc.d,sc.P,Nat.blt sc.kp (Nat.add sc.L sc.totC)) :: (prepStateCutsTT scs).2) | _ => prepStateCutsTT scs) := rfl
    rw [hstep]
    cases hb : sc.bad with
    | cons _ _=>exact ⟨ih1,ih2⟩
    | nil =>
      obtain ⟨c,hc,hd,hP,hkp,hrest,hva,hvb,hL,hsum,hle⟩ := hscs sc (by simp) hb
      cases hx : Nat.blt (Nat.add sc.kp 1) (Nat.add sc.L sc.totC)
      · simp only [bCF]
        cases hi : (prepStateCutsTT scs).1
        · simp only [bCF]
          refine ⟨(fun h=>by cases h),(fun z hz=>?_)⟩
          rcases hkf_cons z _ _ hz with h1 | h2
          · refine ⟨c,hc,?_⟩
            simp only [cutEval,keepB,keepC,hrest,hva,hvb,bCT,bTA,bAu]
            rw [←hd,←hP] at h1
            rcases h1 with hcz | ⟨hp,havz⟩
            · have havz : av u c.1 c.2.2.2 z=true := by unfold av;dsimp only;rw [hcz,Bool.true_or]
              have hcnz : cn c.1 z=1 := by unfold cn;dsimp only;rw [hcz];rfl
              rw [havz,bCT,hcnz,nLt];simp only [nAd] at hle hkp ⊢;omega
            · rw [nLt] at hp;rw [havz,bCT,nLt];simp only [nAd] at hp hkp ⊢;omega
          · exact ih2 z h2
        · simp only [bCT];exact ⟨ih1,ih2⟩
      · simp only [bCT];rw [nLt] at hx
        refine ⟨(fun _ z=>⟨c,hc,?_⟩),(fun z h=>by rw [hkf_nil] at h;cases h)⟩
        simp only [cutEval,keepB,keepC,hrest,hva,hvb,bCT,bTA,bAu]
        cases havz : av u c.1 c.2.2.2 z
        · rw [bCF,nLt];simp only [nAd] at hx hkp ⊢;omega
        · rw [bCT,nLt];simp only [nAd] at hx hkp ⊢;omega
lemma prepStateCutsTT_ok {k a b : Nat} {s rest : List Nat} {shCuts : List CutV} (hperm : (a :: b :: rest).Perm s) :
    ((prepStateCutsTT (prepStateCutsR false k shCuts s)).1=true → ∀ z,∃ c∈shCuts,cutEval false k rest a b z true true c=true) ∧
    (∀ z,killTTOnly z (prepStateCutsTT (prepStateCutsR false k shCuts s)).2=true → ∃ c∈shCuts,cutEval false k rest a b z true true c=true) :=
  prepStateCutsTT_gen hperm killTTOnly (fun _=>rfl) fun z e es h=>by
    unfold killTTOnly at h;rw [anyR_eq,List.any_cons,bOT] at h
    rcases h with h1 | h2
    · left;simp only [bOT,bAT,anyR_eq] at h1
      rcases h1 with (hcz | hcz) | ⟨hp,hin⟩
      · exact Or.inl (by rw [hcz];rfl)
      · exact Or.inl (by rw [hcz,bOrT])
      · exact Or.inr ⟨hp,by unfold av;dsimp only;rw [bCF,hin,bOrT]⟩
    · exact Or.inr (by unfold killTTOnly;rw [anyR_eq];exact h2)
lemma prepStateCutsTTU_ok {k a b : Nat} {s rest : List Nat} {shCuts : List CutV} (hperm : (a :: b :: rest).Perm s) :
    ((prepStateCutsTT (prepStateCutsR true k shCuts s)).1=true → ∀ z,∃ c∈shCuts,cutEval true k rest a b z true true c=true) ∧
    (∀ z,killTTOnlyU z (prepStateCutsTT (prepStateCutsR true k shCuts s)).2=true → ∃ c∈shCuts,cutEval true k rest a b z true true c=true) :=
  prepStateCutsTT_gen hperm killTTOnlyU (fun _=>rfl) fun z e es h=>by
    unfold killTTOnlyU at h;rw [anyR_eq,List.any_cons,bOT] at h
    rcases h with h1 | h2
    · left;simp only [bOT,bAT,anyR_eq] at h1
      rcases h1 with (hcz | hcz) | ⟨hp,hin⟩
      · exact Or.inl (by rw [hcz];rfl)
      · exact Or.inl (by rw [hcz,bOrT])
      · exact Or.inr ⟨hp,by unfold av;dsimp only;rw [bCT,hin,bOrT]⟩
    · exact Or.inr (by unfold killTTOnlyU;rw [anyR_eq];exact h2)
lemma cutLoopOnly_sound {k rest a b z pcs nTT nTF nFT nFF} {shCuts : List CutV}
    (hpcs : ∀ pc∈pcs,∃ c∈shCuts,FPCutOK false k rest a b c pc)
    (h : cutLoopOnly z pcs nTT nTF nFT nFF=true) :
    ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true → ∃ c∈shCuts,cutEval false k rest a b z ka kb c=true := by
  have heq : cutLoopOnly z pcs=cutThenSepR false a b z [] pcs := by
    clear hpcs h
    induction pcs with
    | nil=>rfl
    | cons pc pcs ih =>
      funext nTT nTF nFT nFF
      show (bif !((nTT&&pc.cTT)||(nTF&&pc.cTF)||(nFT&&pc.cFT)||(nFF&&pc.cFF)) then cutLoopOnly z pcs nTT nTF nFT nFF
        else let m := Nat.land z pc.d
          bif Nat.beq m 0||Nat.beq m pc.d then
            let nTT' := nTT&&!pc.cTT;let nTF' := nTF&&!pc.cTF;let nFT' := nFT&&!pc.cFT;let nFF' := nFF&&!pc.cFF
            (!nTT'&&!nTF'&&!nFT'&&!nFF')||cutLoopOnly z pcs nTT' nTF' nFT' nFF'
          else bif !((nTT&&pc.pTT)||(nTF&&pc.pTF)||(nFT&&pc.pFT)||(nFF&&pc.pFF)) then cutLoopOnly z pcs nTT nTF nFT nFF
          else bif anyR (Nat.beq m) pc.P then
            let nTT' := nTT&&!pc.pTT;let nTF' := nTF&&!pc.pTF;let nFT' := nFT&&!pc.pFT;let nFF' := nFF&&!pc.pFF
            (!nTT'&&!nTF'&&!nFT'&&!nFF')||cutLoopOnly z pcs nTT' nTF' nFT' nFF'
          else bif pc.hasX then
            let nTT' := nTT&&!pc.xTT;let nTF' := nTF&&!pc.xTF;let nFT' := nFT&&!pc.xFT;let nFF' := nFF&&!pc.xFF
            (!nTT'&&!nTF'&&!nFT'&&!nFF')||cutLoopOnly z pcs nTT' nTF' nFT' nFF'
          else cutLoopOnly z pcs nTT nTF nFT nFF) = _
      rw [ih];rfl
  rw [congrFun (congrFun (congrFun (congrFun heq nTT) nTF) nFT) nFF] at h
  intro ka kb hsel
  rcases cutThenSepR_sound hpcs h ka kb hsel with h1 | h2
  · exact h1
  · simp at h2
lemma sepFoldB1_lt {pm negT : Nat} (hn : negT < 2^64) (s : List Nat) :
    (sepFoldB1 pm negT s).1 < 2^64∧(sepFoldB1 pm negT s).2 < 2^64 := by
  induction s with
  | nil=>exact ⟨hn,hn⟩
  | cons w ws ih =>
    simp only [sepFoldB1]
    cases Nat.beq (Nat.land w pm) 0
    · exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left ih.1,Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left ih.2) ih.1⟩
    · exact ih
lemma sepFoldB1_bit {p T n : Nat} (hn : n < 64) (s : List Nat) :
    ((sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) s).1.testBit n=true → T.testBit n=false∧∀ w∈s,same false (p,n) w=true) ∧
    ((sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) s).2.testBit n=true → T.testBit n=false∧∀ a∈s,same false (p,n) a=false → ∀ w∈s,w≠a → same false (p,n) w=true) := by
  induction s with
  | nil =>
    simp only [sepFoldB1]
    have hx : (Nat.xor full T).testBit n=!(T.testBit n) := by rw [tb_xor,full_testBit,decide_eq_true hn,Bool.true_xor]
    exact ⟨(fun h=>⟨by rw [hx,bNT] at h;exact h,fun _ hw=>by cases hw⟩),
           (fun h=>⟨by rw [hx,bNT] at h;exact h,fun _ ha=>by cases ha⟩)⟩
  | cons w ws ih =>
    obtain ⟨ih1,ih2⟩ := ih
    have hstep : sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) (w :: ws) =
        (bif !(w.testBit p) then sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) ws
         else (Nat.land (sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) ws).1 w,
               Nat.lor (Nat.land (sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) ws).2 w) (sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) ws).1)) := by
      unfold sepFoldB1;dsimp only;rw [testBit_land_shl1]
    rw [hstep]
    cases hwp : w.testBit p
    · rw [bNF,bCT]
      have hws : same false (p,n) w=true := by simp [same,hwp]
      refine ⟨fun h=>⟨(ih1 h).1,fun x hx=>by rcases lMC.mp hx with rfl | hx;exact hws;exact (ih1 h).2 x hx⟩,
              fun h=>⟨(ih2 h).1,fun a ha haf x hx hne=>?_⟩⟩
      rcases lMC.mp ha with rfl | ha
      · rw [hws] at haf;cases haf
      · rcases lMC.mp hx with rfl | hx
        · exact hws
        · exact (ih2 h).2 a ha haf x hx hne
    · rw [bNTr,bCF]
      refine ⟨fun h=>?_,fun h=>?_⟩
      · rw [tb_land,bAT] at h
        have hws : same false (p,n) w=true := by simp [same,h.2]
        exact ⟨(ih1 h.1).1,fun x hx=>by rcases lMC.mp hx with rfl | hx;exact hws;exact (ih1 h.1).2 x hx⟩
      · rw [tb_lor,tb_land,bOT,bAT] at h
        rcases h with ⟨h2,hwn⟩ | h1
        · have hws : same false (p,n) w=true := by simp [same,hwn]
          refine ⟨(ih2 h2).1,fun a ha haf x hx hne=>?_⟩
          rcases lMC.mp ha with rfl | ha
          · rw [hws] at haf;cases haf
          · rcases lMC.mp hx with rfl | hx
            · exact hws
            · exact (ih2 h2).2 a ha haf x hx hne
        · refine ⟨(ih1 h1).1,fun a ha haf x hx hne=>?_⟩
          rcases lMC.mp ha with rfl | ha
          · rcases lMC.mp hx with rfl | hx
            · exact absurd rfl hne
            · exact (ih1 h1).2 x hx
          · rw [(ih1 h1).2 a ha] at haf;cases haf
lemma exists_bit_diff {m x : Nat} (hlt : m < 2^64) (hne : !(Nat.beq (Nat.land m x) m)=true) :
    ∃ n < 64,m.testBit n=true∧x.testBit n=false := by
  have hne' : Nat.land m x≠m := by intro e;rw [e,Nat.beq_refl] at hne;exact bNC hne
  have hex : ∃ n,(Nat.land m x).testBit n≠m.testBit n := by
    by_contra hall;apply hne';apply Nat.eq_of_testBit_eq;intro n;by_contra hd;exact hall ⟨n,hd⟩
  obtain ⟨n,hn⟩ := hex;rw [tb_land] at hn
  cases hm : m.testBit n
  · rw [hm,Bool.false_and] at hn;exact absurd rfl hn
  · cases hx : x.testBit n
    · have hn64 : n < 64 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
        rw [this] at hm;exact bNC hm
      exact ⟨n,hn64,hm,hx⟩
    · rw [hm,hx,bAu] at hn;exact absurd rfl hn
lemma sepStateB1_mem {T : Nat} {s : List Nat} {posRows : List (Nat×Nat)} {r : Nat×Nat}
    (hTlt : T < 2^64) (hpos : posRows.all (posOK T)=true)
    (hr : r∈sepStateB1 (Nat.xor full T) s posRows) :
    ∃ p,p < 64∧T.testBit p=true∧r.1=Nat.shiftLeft 1 p∧r.2=(sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) s).2∧r.2 < 2^64 := by
  rw [sepStateB1,filterMapR_eq,List.mem_filterMap] at hr;obtain ⟨⟨p,pm⟩,hp,heq⟩ := hr
  dsimp only at heq
  cases h0 : Nat.beq (sepFoldB1 pm (Nat.xor full T) s).2 0
  · rw [h0,bCF] at heq;have hpe := Option.some.inj heq;subst hpe
    have hok := lAT.mp hpos (p,pm) hp;simp only [posOK,bAT,nLt] at hok
    have hpm := bEq hok.2;subst hpm
    have hflt : full < 2^64 := by unfold full;decide +kernel
    exact ⟨p,hok.1.1,hok.1.2,rfl,rfl,(sepFoldB1_lt (Nat.xor_lt_two_pow hflt hTlt) s).2⟩
  · rw [h0,bCT] at heq;cases heq
lemma sepKillB1 {T k a b o p b1 : Nat} {s rest : List Nat} {ka kb : Bool}
    (hnd : s.Nodup) (hperm : (a :: b :: rest).Perm s)
    (hp64 : p < 64) (hTp : T.testBit p=true)
    (hb1 : b1=(sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) s).2)
    (hfail_n : ∃ n < 64,b1.testBit n=true∧same false (p,n) (nb o a b)=true ∧
      ((ka=false∧a.testBit p=true∧a.testBit n=false)∨(kb=false∧b.testBit p=true∧b.testBit n=false))) :
    Impossible false (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨n,hn64,hbn,hzs,hdrop⟩ := hfail_n;rw [hb1] at hbn
  obtain ⟨hTn,hall⟩ := (sepFoldB1_bit hn64 s).2 hbn
  have hndp : (a :: b :: rest).Nodup := hperm.nodup_iff.mpr hnd
  simp only [lNC,lMC,not_or] at hndp
  have hsepOK : sepOK T (p,n)=true := by simp [sepOK,nLt,hp64,hn64,hTp,hTn]
  have hsepEv : sepEval false rest a b (nb o a b) ka kb (p,n)=true := by
    rcases hdrop with ⟨rfl,hap,han⟩ | ⟨rfl,hbp,hbn'⟩
    · have haf : same false (p,n) a=false := by simp [same,hap,han]
      have haS : a∈s := hperm.mem_iff.mp (by simp)
      have hbS : same false (p,n) b=true := hall a haS haf b (hperm.mem_iff.mp (by simp)) (Ne.symm hndp.1.1)
      have hrS : rest.all (same false (p,n))=true := lAT.mpr fun w hw=>
        hall a haS haf w (hperm.mem_iff.mp (by simp [hw])) (fun e=>hndp.1.2 (e ▸ hw))
      simp [sepEval,hzs,hbS,hrS]
    · have hbf : same false (p,n) b=false := by simp [same,hbp,hbn']
      have hbS : b∈s := hperm.mem_iff.mp (by simp)
      have haS : same false (p,n) a=true := hall b hbS hbf a (hperm.mem_iff.mp (by simp)) hndp.1.1
      have hrS : rest.all (same false (p,n))=true := lAT.mpr fun w hw=>
        hall b hbS hbf w (hperm.mem_iff.mp (by simp [hw])) (fun e=>hndp.2.1 (e ▸ hw))
      simp [sepEval,hzs,haS,hrS]
  exact sep_sound hsepOK hsepEv
lemma sepThenCut_nil {T k a b z : Nat} {rest : List Nat} {shCuts : List CutV} {allTT nTT nTF nFT nFF : Bool} {ttCuts : List (Nat×List Nat×Bool)} {pcs : List FPCutB}
    (htt1 : allTT=true → ∀ w,∃ c∈shCuts,cutEval false k rest a b w true true c=true)
    (htt2 : ∀ w,killTTOnly w ttCuts=true → ∃ c∈shCuts,cutEval false k rest a b w true true c=true)
    (hpcs : ∀ pc∈pcs,∃ c∈shCuts,FPCutOK false k rest a b c pc)
    (h : (bif !nTF&&!nFT&&!nFF then (!nTT||allTT||killTTOnly z ttCuts) else cutLoopOnly z pcs (nTT&&!allTT) nTF nFT nFF)=true) :
    ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
      (∃ c∈shCuts,cutEval false k rest a b z ka kb c=true)∨Impossible false (W T) k (kidW rest a b z ka kb).toFinset := by
  cases hf : (!nTF&&!nFT&&!nFF)
  · rw [hf,bCF] at h
    intro ka kb hsel;cases ka <;> cases kb
    · exact Or.inl (cutLoopOnly_sound hpcs h false false hsel)
    · exact Or.inl (cutLoopOnly_sound hpcs h false true hsel)
    · exact Or.inl (cutLoopOnly_sound hpcs h true false hsel)
    · cases ha : allTT
      · exact Or.inl (cutLoopOnly_sound hpcs h true true (by simp only [sel4,bCT] at hsel ⊢;simp [hsel,ha]))
      · exact Or.inl (htt1 ha z)
  · rw [hf,bCT] at h
    simp only [bAT,bNT] at hf
    intro ka kb hsel;cases ka <;> cases kb <;> simp only [sel4,bCT,bCF] at hsel
    · rw [hf.2] at hsel;cases hsel
    · rw [hf.1.2] at hsel;cases hsel
    · rw [hf.1.1] at hsel;cases hsel
    · rw [hsel,bNTr,bFO,bOT] at h
      rcases h with h1 | h2
      · exact Or.inl (htt1 h1 z)
      · exact Or.inl (htt2 z h2)
lemma sepThenCutAnd_sound {T k a b : Nat} {s rest : List Nat} {shCuts : List CutV} {sSep : List (Nat×Nat)} {allTT nTT nTF nFT nFF : Bool} {ttCuts : List (Nat×List Nat×Bool)} {pcs : List FPCutB}
    (hnd : s.Nodup) (hperm : (a :: b :: rest).Perm s)
    (hsep : ∀ r∈sSep,∃ p,p < 64∧T.testBit p=true∧r.1=Nat.shiftLeft 1 p∧r.2=(sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) s).2∧r.2 < 2^64)
    (htt1 : allTT=true → ∀ w,∃ c∈shCuts,cutEval false k rest a b w true true c=true)
    (htt2 : ∀ w,killTTOnly w ttCuts=true → ∃ c∈shCuts,cutEval false k rest a b w true true c=true)
    (hpcs : ∀ pc∈pcs,∃ c∈shCuts,FPCutOK false k rest a b c pc)
    (h : sepThenCutAnd a b (Nat.land a b) sSep allTT ttCuts pcs nTT nTF nFT nFF=true) :
    ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
      (∃ c∈shCuts,cutEval false k rest a b (Nat.land a b) ka kb c=true) ∨
      Impossible false (W T) k (kidW rest a b (Nat.land a b) ka kb).toFinset := by
  induction sSep generalizing nTT nTF nFT nFF with
  | nil=>exact sepThenCut_nil htt1 htt2 hpcs h
  | cons r rs ih =>
    obtain ⟨p,hp64,hTp,hpm,hb1,hb1lt⟩ := hsep r (by simp)
    have iht : ∀ {n1 n2 n3 n4},sepThenCutAnd a b (Nat.land a b) rs allTT ttCuts pcs n1 n2 n3 n4=true → ∀ ka kb,sel4 n1 n2 n3 n4 ka kb=true → (∃ c∈shCuts,cutEval false k rest a b (Nat.land a b) ka kb c=true)∨Impossible false (W T) k (kidW rest a b (Nat.land a b) ka kb).toFinset := fun h'=>ih (fun q hq=>hsep q (by simp [hq])) h'
    have hstep : sepThenCutAnd a b (Nat.land a b) (r :: rs) allTT ttCuts pcs nTT nTF nFT nFF =
        (let pm := r.1;let b1 := r.2
         bif Nat.beq (Nat.land a pm) 0 then
           bif Nat.beq (Nat.land b pm) 0 then sepThenCutAnd a b (Nat.land a b) rs allTT ttCuts pcs nTT nTF nFT nFF
           else bif !(nTF||nFF)||Nat.beq (Nat.land b1 b) b1 then sepThenCutAnd a b (Nat.land a b) rs allTT ttCuts pcs nTT nTF nFT nFF
             else bif !nFT then (!nTT||allTT||killTTOnly (Nat.land a b) ttCuts) else sepThenCutAnd a b (Nat.land a b) rs allTT ttCuts pcs nTT false true false
         else
           bif !(Nat.beq (Nat.land b pm) 0) then sepThenCutAnd a b (Nat.land a b) rs allTT ttCuts pcs nTT nTF nFT nFF
           else bif !(nFT||nFF)||Nat.beq (Nat.land b1 a) b1 then sepThenCutAnd a b (Nat.land a b) rs allTT ttCuts pcs nTT nTF nFT nFF
             else bif !nTF then (!nTT||allTT||killTTOnly (Nat.land a b) ttCuts) else sepThenCutAnd a b (Nat.land a b) rs allTT ttCuts pcs nTT true false false) := rfl
    rw [hstep] at h;dsimp only at h
    rw [hpm,testBit_land_shl1,testBit_land_shl1] at h
    cases hsa : a.testBit p <;> cases hsb : b.testBit p <;> simp only [hsa,hsb,bNF,bNTr,bCT,bCF] at h
    · exact iht h
    · cases hskip : (!(nTF||nFF)||Nat.beq (Nat.land r.2 b) r.2)
      · rw [hskip,bCF] at h
        simp only [bOEF,bNTf] at hskip
        obtain ⟨n,hn64,hbn,hbnf⟩ := exists_bit_diff hb1lt (by rw [hskip.2];rfl)
        have hkB : ∀ ka,Impossible false (W T) k (kidW rest a b (Nat.land a b) ka false).toFinset := fun ka=>
          sepKillB1 (o:=0) hnd hperm hp64 hTp hb1 ⟨n,hn64,hbn,by change same false (p,n) (Nat.land a b)=true;simp [same,tb_land,hsa],Or.inr ⟨rfl,hsb,hbnf⟩⟩
        cases hft : nFT
        · rw [hft,bNF,bCT] at h
          intro ka kb hsel;cases ka <;> cases kb
          · exact Or.inr (hkB false)
          · simp only [sel4,bCF,bCT] at hsel;cases hsel
          · exact Or.inr (hkB true)
          · exact sepThenCut_nil htt1 htt2 hpcs (nTF:=false) (nFT:=false) (nFF:=false) (by simpa using h) true true hsel
        · rw [hft,bNTr,bCF] at h
          intro ka kb hsel;cases ka <;> cases kb
          · exact Or.inr (hkB false)
          · exact iht h false true rfl
          · exact Or.inr (hkB true)
          · exact iht h true true hsel
      · rw [hskip,bCT] at h;exact iht h
    · cases hskip : (!(nFT||nFF)||Nat.beq (Nat.land r.2 a) r.2)
      · rw [hskip,bCF] at h
        simp only [bOEF,bNTf] at hskip
        obtain ⟨n,hn64,hbn,hanf⟩ := exists_bit_diff hb1lt (by rw [hskip.2];rfl)
        have hkA : ∀ kb,Impossible false (W T) k (kidW rest a b (Nat.land a b) false kb).toFinset := fun kb=>
          sepKillB1 (o:=0) hnd hperm hp64 hTp hb1 ⟨n,hn64,hbn,by change same false (p,n) (Nat.land a b)=true;simp [same,tb_land,hsb],Or.inl ⟨rfl,hsa,hanf⟩⟩
        cases htf : nTF
        · rw [htf,bNF,bCT] at h
          intro ka kb hsel;cases ka <;> cases kb
          · exact Or.inr (hkA false)
          · exact Or.inr (hkA true)
          · simp only [sel4,bCT,bCF] at hsel;cases hsel
          · exact sepThenCut_nil htt1 htt2 hpcs (nTF:=false) (nFT:=false) (nFF:=false) (by simpa using h) true true hsel
        · rw [htf,bNTr,bCF] at h
          intro ka kb hsel;cases ka <;> cases kb
          · exact Or.inr (hkA false)
          · exact Or.inr (hkA true)
          · exact iht h true false rfl
          · exact iht h true true hsel
      · rw [hskip,bCT] at h;exact iht h
    · exact iht h
lemma sepThenCutOr_sound {T k a b : Nat} {s rest : List Nat} {shCuts : List CutV} {sSep : List (Nat×Nat)} {allTT nTT nTF nFT nFF : Bool} {ttCuts : List (Nat×List Nat×Bool)} {pcs : List FPCutB}
    (hnd : s.Nodup) (hperm : (a :: b :: rest).Perm s)
    (hsep : ∀ r∈sSep,∃ p,p < 64∧T.testBit p=true∧r.1=Nat.shiftLeft 1 p∧r.2=(sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) s).2∧r.2 < 2^64)
    (htt1 : allTT=true → ∀ w,∃ c∈shCuts,cutEval false k rest a b w true true c=true)
    (htt2 : ∀ w,killTTOnly w ttCuts=true → ∃ c∈shCuts,cutEval false k rest a b w true true c=true)
    (hpcs : ∀ pc∈pcs,∃ c∈shCuts,FPCutOK false k rest a b c pc)
    (h : sepThenCutOr a b (Nat.lor a b) sSep allTT ttCuts pcs nTT nTF nFT nFF=true) :
    ∀ ka kb,sel4 nTT nTF nFT nFF ka kb=true →
      (∃ c∈shCuts,cutEval false k rest a b (Nat.lor a b) ka kb c=true) ∨
      Impossible false (W T) k (kidW rest a b (Nat.lor a b) ka kb).toFinset := by
  induction sSep generalizing nTT nTF nFT nFF with
  | nil=>exact sepThenCut_nil htt1 htt2 hpcs h
  | cons r rs ih =>
    obtain ⟨p,hp64,hTp,hpm,hb1,hb1lt⟩ := hsep r (by simp)
    have iht : ∀ {n1 n2 n3 n4},sepThenCutOr a b (Nat.lor a b) rs allTT ttCuts pcs n1 n2 n3 n4=true → ∀ ka kb,sel4 n1 n2 n3 n4 ka kb=true → (∃ c∈shCuts,cutEval false k rest a b (Nat.lor a b) ka kb c=true)∨Impossible false (W T) k (kidW rest a b (Nat.lor a b) ka kb).toFinset := fun h'=>ih (fun q hq=>hsep q (by simp [hq])) h'
    have hstep : sepThenCutOr a b (Nat.lor a b) (r :: rs) allTT ttCuts pcs nTT nTF nFT nFF =
        (let pm := r.1;let b1 := r.2;let sa := !(Nat.beq (Nat.land a pm) 0);let sb := !(Nat.beq (Nat.land b pm) 0)
         bif !sa&&!sb then sepThenCutOr a b (Nat.lor a b) rs allTT ttCuts pcs nTT nTF nFT nFF
         else let mz := Nat.land b1 (Nat.lor a b)
           bif Nat.beq mz 0 then sepThenCutOr a b (Nat.lor a b) rs allTT ttCuts pcs nTT nTF nFT nFF
           else let kB := sb&&(nTF||nFF)&&!(Nat.beq (Nat.land mz b) mz);let kA := sa&&(nFT||nFF)&&!(Nat.beq (Nat.land mz a) mz)
             bif !kA&&!kB then sepThenCutOr a b (Nat.lor a b) rs allTT ttCuts pcs nTT nTF nFT nFF
             else let nTF' := nTF&&!kB;let nFT' := nFT&&!kA;let nFF' := nFF&&!(kA||kB)
               bif !nTF'&&!nFT'&&!nFF' then (!nTT||allTT||killTTOnly (Nat.lor a b) ttCuts) else sepThenCutOr a b (Nat.lor a b) rs allTT ttCuts pcs nTT nTF' nFT' nFF') := rfl
    rw [hstep] at h;dsimp only at h
    rw [hpm,testBit_land_shl1,testBit_land_shl1] at h;simp only [Bool.not_not] at h
    cases hno : (!a.testBit p&&!b.testBit p)
    · rw [hno,bCF] at h
      cases hmz0 : Nat.beq (Nat.land r.2 (Nat.lor a b)) 0
      · rw [hmz0,bCF] at h
        let mz := Nat.land r.2 (Nat.lor a b)
        have hmzlt : mz < 2^64 := Nat.lt_of_le_of_lt Nat.and_le_left hb1lt
        let kB := b.testBit p&&(nTF||nFF)&&!(Nat.beq (Nat.land mz b) mz)
        let kA := a.testBit p&&(nFT||nFF)&&!(Nat.beq (Nat.land mz a) mz)
        have hkillB : kB=true → ∀ ka,Impossible false (W T) k (kidW rest a b (Nat.lor a b) ka false).toFinset := by
          intro hk ka;simp only [kB,bAT] at hk
          obtain ⟨n,hn64,hmzn,hbnf⟩ := exists_bit_diff hmzlt hk.2
          have hmzb := tb_land r.2 (Nat.lor a b) n;rw [hmzb] at hmzn;rw [bAT] at hmzn
          exact sepKillB1 (o:=1) hnd hperm hp64 hTp hb1 ⟨n,hn64,hmzn.1,by change (!((Nat.lor a b).testBit p)||(Nat.lor a b).testBit n)=true;rw [hmzn.2,bOrT],Or.inr ⟨rfl,hk.1.1,hbnf⟩⟩
        have hkillA : kA=true → ∀ kb,Impossible false (W T) k (kidW rest a b (Nat.lor a b) false kb).toFinset := by
          intro hk kb;simp only [kA,bAT] at hk
          obtain ⟨n,hn64,hmzn,hanf⟩ := exists_bit_diff hmzlt hk.2
          have hmzb := tb_land r.2 (Nat.lor a b) n;rw [hmzb] at hmzn;rw [bAT] at hmzn
          exact sepKillB1 (o:=1) hnd hperm hp64 hTp hb1 ⟨n,hn64,hmzn.1,by change (!((Nat.lor a b).testBit p)||(Nat.lor a b).testBit n)=true;rw [hmzn.2,bOrT],Or.inl ⟨rfl,hk.1.1,hanf⟩⟩
        change (bif !kA&&!kB then sepThenCutOr a b (Nat.lor a b) rs allTT ttCuts pcs nTT nTF nFT nFF
          else let nTF' := nTF&&!kB;let nFT' := nFT&&!kA;let nFF' := nFF&&!(kA||kB)
            bif !nTF'&&!nFT'&&!nFF' then (!nTT||allTT||killTTOnly (Nat.lor a b) ttCuts) else sepThenCutOr a b (Nat.lor a b) rs allTT ttCuts pcs nTT nTF' nFT' nFF')=true at h
        cases hnk : (!kA&&!kB)
        · rw [hnk,bCF] at h;dsimp only at h
          cases hfin : (!(nTF&&!kB)&&!(nFT&&!kA)&&!(nFF&&!(kA||kB)))
          · rw [hfin,bCF] at h
            intro ka kb hsel;cases ka <;> cases kb
            · cases hk : (kA||kB)
              · exact iht h false false (by simp only [sel4,bCF] at hsel ⊢;simp [hsel,hk])
              · rcases bOT _ _ |>.mp hk with h1 | h2
                · exact Or.inr (hkillA h1 false)
                · exact Or.inr (hkillB h2 false)
            · cases hk : kA
              · exact iht h false true (by simp only [sel4,bCF,bCT] at hsel ⊢;simp [hsel,hk])
              · exact Or.inr (hkillA hk true)
            · cases hk : kB
              · exact iht h true false (by simp only [sel4,bCT,bCF] at hsel ⊢;simp [hsel,hk])
              · exact Or.inr (hkillB hk true)
            · exact iht h true true hsel
          · rw [hfin,bCT] at h
            simp only [bAT,bNT,bAEF,bNTf,bOT] at hfin
            intro ka kb hsel;cases ka <;> cases kb
            · simp only [sel4,bCF] at hsel
              rcases hfin.2 with h1 | h2
              · rw [hsel] at h1;cases h1
              · rcases h2 with h2 | h2
                · exact Or.inr (hkillA h2 false)
                · exact Or.inr (hkillB h2 false)
            · simp only [sel4,bCF,bCT] at hsel
              rcases hfin.1.2 with h1 | h2
              · rw [hsel] at h1;cases h1
              · exact Or.inr (hkillA h2 true)
            · simp only [sel4,bCT,bCF] at hsel
              rcases hfin.1.1 with h1 | h2
              · rw [hsel] at h1;cases h1
              · exact Or.inr (hkillB h2 true)
            · exact sepThenCut_nil htt1 htt2 hpcs (nTF:=false) (nFT:=false) (nFF:=false) (by simpa using h) true true hsel
        · rw [hnk,bCT] at h;exact iht h
      · rw [hmz0,bCT] at h;exact iht h
    · rw [hno,bCT] at h;exact iht h
set_option maxHeartbeats 0 in
lemma stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E=true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs=true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,bAT,bNT,mem1R_eq] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T∉s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := lMM.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s=true := lAn.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact bNC this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := lMM.mp ha'
  obtain ⟨c,hcm,rfl⟩ := lMM.mp hb'
  have hac : a≠c := fun h=>hab (by rw [h])
  have inOps : ∀ {o : Nat},allowed u o → o∈opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o=0∨o=1 := by omega
        simpa [opsOf] using this
      · exact bNC h
    · have : o=0∨o=1∨o=2∨o=3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat},allowed u o → opOK u o=true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,bFO,nLt] using h
      · exact bNC h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have pm (v : Nat) : v∈s↔v=p.1∨v=p.2.1∨v∈p.2.2 := by rw [←perm.mem_iff];simp
  let shCuts := mapR t.cutAt (filterR (fun i=>Nat.blt i t.nCuts) (takeSh hs).1)
  have hint_ok : ∀ (o : Nat) (ja jb : Bool),allowed u o → W (nb o p.1 p.2.1)=bin d (W a) (W c) →
      (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup →
      (∃ i,hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i=true) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW nk ⟨i,hi⟩
    unfold hintOK at hi
    have sub : ∀ y∈kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb,y < 2^64 := by
      intro y hy
      have hy' : y=nb o p.1 p.2.1∨y∈s := by
        unfold kidN at hy;rw [mem_ins] at hy
        rcases hy with hy | hy
        · exact Or.inl hy
        · right;rw [pm];cases ja <;> cases jb <;> simp only [bCT,bCF,mem_ins] at hy <;> tauto
      rcases hy' with rfl | hy'
      · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
        have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
        have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
        unfold nb
        cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
          first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
      · exact lt y hy'
    have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
      apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
      have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card=(kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
        rw [kid_fin,lTC nk]
      rw [List.card_toFinset] at c1;rw [c1,lLM]
      have il : ∀ (z : Nat) (l : List Nat),(ins z l).length=l.length+1 := by
        intro z l;induction l with
        | nil=>rfl
        | cons y ys ih=>
          unfold ins;cases Nat.ble z y
          · rw [bCF,lLC,ih,lLC]
          · rfl
      unfold kidN kidW;cases ja <;> cases jb <;> simp [kept,il]
    cases h1 : Nat.blt i 2000
    · rw [h1,bCF] at hi
      cases h2 : Nat.blt i 10000
      · rw [h2,bCF] at hi
        cases h3 : Nat.blt i 30000
        · rw [h3,bCF] at hi
          simp only [bAT,nLt,kidNR_eq,beqLR_eq,sortNR_eq,mapR_eq] at hi
          obtain ⟨⟨hpi,hnj⟩,he⟩ := hi
          have hp_eq : permNR (t.permAt (Nat.mod (Nat.sub i 30000) t.nPerms))=permN (t.permAt (Nat.mod (Nat.sub i 30000) t.nPerms)) := funext (permNR_eq _)
          rw [hp_eq] at he;rw [←kid_fin]
          cases hpl : (t.permAt (Nat.mod (Nat.sub i 30000) t.nPerms)).isEmpty
          · rw [hpl,bCF] at he
            apply perm_sound (t.permAt (Nat.mod (Nat.sub i 30000) t.nPerms)) (ht.p _ hpi)
            have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt (Nat.mod (Nat.sub i 30000) t.nPerms)))).map W).toFinset=((nextAt (Nat.div (Nat.sub i 30000) t.nPerms)).map W).toFinset := by
              rw [←beqL_ok he];ext v;simp only [lMF,lMM,mem_sortN]
            rw [this];exact hn _ hnj
          · rw [hpl,bCT] at he;rw [beqL_ok he];exact hn _ hnj
        · rw [h3,bCT] at hi
          simp only [bAT,nLt,kidNR_eq] at hi
          obtain ⟨hlt_kc,hkc⟩ := hi;have hall := lAT.mp (ht.kc _ hlt_kc);rw [←kid_fin]
          cases hkl : t.kcAt (Nat.sub i 10000) with
          | nil=>rw [hkl] at hkc;cases hkc
          | cons e0 l1 => cases l1 with
            | nil=>rw [hkl] at hkc;cases hkc
            | cons e1 l2 => cases l2 with
              | nil=>rw [hkl] at hkc;cases hkc
              | cons e2 l3 => cases l3 with
                | nil =>
                  rw [hkl] at hkc hall;simp only [kcCheck,bAT,lenR_eq] at hkc
                  have sz := bEq hkc.1
                  have he0 := ht.k e0 (nLt.mp (hall e0 (by simp)))
                  have he1 := ht.k e1 (nLt.mp (hall e1 (by simp)))
                  have he2 := ht.k e2 (nLt.mp (hall e2 (by simp)))
                  cases u
                  · exact kwK3_sound b.lt nd' sz sub he0 he1 he2 hkc.2
                  · exact kwU1_sound nd' sz sub he0 he1 he2 hkc.2
                | cons e3 l4 => cases l4 with
                  | nil=>rw [hkl] at hkc;cases hkc
                  | cons e4 l5 => cases l5 with
                    | nil=>rw [hkl] at hkc;cases hkc
                    | cons e5 l6 => cases l6 with
                      | nil =>
                        rw [hkl] at hkc hall;simp only [kcCheck,bAT,bNT,lenR_eq] at hkc
                        obtain ⟨⟨hu,hlen⟩,hk4⟩ := hkc;have sz := bEq hlen
                        have he0 := ht.k e0 (nLt.mp (hall e0 (by simp)))
                        have he1 := ht.k e1 (nLt.mp (hall e1 (by simp)))
                        have he2 := ht.k e2 (nLt.mp (hall e2 (by simp)))
                        have he3 := ht.k e3 (nLt.mp (hall e3 (by simp)))
                        have he4 := ht.k e4 (nLt.mp (hall e4 (by simp)))
                        have he5 := ht.k e5 (nLt.mp (hall e5 (by simp)))
                        subst hu;exact kwK4_sound b.lt nd' sz sub he0 he1 he2 he3 he4 he5 hk4
                      | cons _ _=>rw [hkl] at hkc;cases hkc
      · rw [h2,bCT] at hi
        simp only [bAT,nLt,kidNR_eq,lenR_eq] at hi
        obtain ⟨⟨hlt_kw,hlen⟩,hkw⟩ := hi;rw [←kid_fin];have sz := bEq hlen
        cases u
        · exact kw_sound b.lt nd' sz sub (t.kwAt (Nat.sub i 2000)) (ht.k _ hlt_kw) hkw
        · exact kwU0_sound nd' sz sub (t.kwAt (Nat.sub i 2000)) (ht.k _ hlt_kw) hkw
    · rw [h1,bCT] at hi;simp only [bAT,nLt,cutEvalR_eq] at hi
      exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
  have mk_nk : ∀ (o : Nat) (ja jb : Bool),W (nb o p.1 p.2.1)=bin d (W a) (W c) →
      (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
    intro o ja jb hW
    have ndp : ((p.1 :: p.2.1 :: p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,lNC,lMC,not_or] at ndp
    have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
    have n2 : W p.1∉kept jb (W p.2.1) (p.2.2.map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,lMC,not_or];exact ndp.1
    refine lNC.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm;apply fresh;rw [←hW]
    have sub : W (nb o p.1 p.2.1)∈(p.1 :: p.2.1 :: p.2.2).map W := by
      rcases mem_kept hm with h | h
      · rw [h];simp
      · rcases mem_kept h with h | h
        · rw [h];simp
        · simp [h]
    exact (perm.map W).mem_iff.mp sub
  have core : ∀ (o : Nat) (ja jb : Bool),allowed u o → W (nb o p.1 p.2.1)=bin d (W a) (W c) →
      (p.2.2.length+(bl ja+bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have nk := mk_nk o ja jb hW
    have hnb : ∀ m,m ≤ k → !(Nat.blt k m)=true := fun m hm=>by
      cases hlt : Nat.blt k m
      · rfl
      · rw [nLt] at hlt;omega
    cases u
    · rw [bCF] at hz;obtain ⟨x,hx⟩ := allPairsIdxR_ok hz p hp
      have ho01 : o=0∨o=1 := by
        rcases ho4 with h | ⟨h,_⟩
        · omega
        · cases h
      have hrlen : Nat.sub (lenR s) 2=p.2.2.length := by change (lenR s) - 2=p.2.2.length;rw [lenR_eq,←perm.length_eq];simp
      let canTT := !(Nat.blt k (Nat.add (Nat.sub (lenR s) 2) 2))
      let can1 := !(Nat.blt k (Nat.add (Nat.sub (lenR s) 2) 1))
      let can0 := !(Nat.blt k (Nat.sub (lenR s) 2))
      have hcan : sel4 canTT can1 can1 can0 ja jb=true := by
        simp only [canTT,can1,can0,hrlen];cases ja <;> cases jb <;> simp only [sel4,bCT,bCF] <;>
          simp only [bl,bCT,bCF] at hl <;> exact hnb _ (by omega)
      dsimp only [pairOKM] at hx;rw [bAT] at hx
      obtain ⟨htt1,htt2⟩ := prepStateCutsTT_ok perm (k:=k) (shCuts:=shCuts)
      have hsepM : ∀ r∈sepStateB1 (Nat.xor full T) s t.posRows,
          ∃ p,p < 64∧T.testBit p=true∧r.1=Nat.shiftLeft 1 p∧r.2=(sepFoldB1 (Nat.shiftLeft 1 p) (Nat.xor full T) s).2∧r.2 < 2^64 :=
        fun r hr=>sepStateB1_mem b.lt ht.s hr
      have hcut_im : ∀ {z},(∃ cut∈shCuts,cutEval false k p.2.2 p.1 p.2.1 z ja jb cut=true) →
          z=nb o p.1 p.2.1 → Impossible false (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
        intro z ⟨cut,hcut,hce⟩ hze;subst hze
        simp only [shCuts,mapR_eq,filterR_eq,lMM,List.mem_filter] at hcut
        obtain ⟨i,⟨_,hlt⟩,rfl⟩ := hcut;exact cut_sound (ht.c i (nLt.mp hlt)) (opk ho4) nk hce
      have run_op : ∀ (z oBase : Nat) (fin : Bool → Bool → Bool → Bool → Bool),
          z=nb o p.1 p.2.1 →
          chkOpM k nextN nextAt t (prepStateCutsTT (prepStateCutsR false k shCuts s)) canTT can1 can0 x.isEmpty s p.2.2 x p.1 p.2.1 z oBase fin=true →
          (∀ nTT nTF nFT nFF,fin nTT nTF nFT nFF=true → sel4 nTT nTF nFT nFF ja jb=true →
            (∃ cut∈shCuts,cutEval false k p.2.2 p.1 p.2.1 z ja jb cut=true)∨Impossible false (W T) k (kidW p.2.2 p.1 p.2.1 z ja jb).toFinset) →
          Impossible false (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
        intro z oBase fin hze hchk hfin
        unfold chkOpM at hchk;simp only [bOT,mem1R_eq] at hchk
        rcases hchk with ((hf | hf) | hf) | hf
        · exfalso;obtain ⟨y,hy,e⟩ := lAn.mp hf;apply fresh;rw [←hW,←hze,←bEq e];exact lMMO hy
        · exfalso;apply hprop.1;rw [←hW,←hze,bEq hf];rfl
        · exfalso;apply hprop.2;rw [←hW,←hze,bEq hf];exact W_full
        · let nTT := canTT&&(x.isEmpty||!(checkHintR false k nextN nextAt t p.2.2 x p.1 p.2.1 z oBase 0 true true))
          let nTF := can1&&(x.isEmpty||!(checkHintR false k nextN nextAt t p.2.2 x p.1 p.2.1 z oBase 1 true false))
          let nFT := can1&&(x.isEmpty||!(checkHintR false k nextN nextAt t p.2.2 x p.1 p.2.1 z oBase 2 false true))
          let nFF := can0&&(x.isEmpty||!(checkHintR false k nextN nextAt t p.2.2 x p.1 p.2.1 z oBase 3 false false))
          cases hsel : sel4 nTT nTF nFT nFF ja jb
          · apply hint_ok o ja jb ho4 hW nk
            have hch : checkHintR false k nextN nextAt t p.2.2 x p.1 p.2.1 z oBase
                (bif ja then (bif jb then 0 else 1) else (bif jb then 2 else 3)) ja jb=true := by
              cases ja <;> cases jb <;>
                simp only [sel4,nTT,nTF,nFT,nFF,bCT,bCF] at hsel hcan ⊢ <;>
                rw [hcan,bTA] at hsel <;>
                cases hch' : checkHintR false k nextN nextAt t p.2.2 x p.1 p.2.1 z oBase _ _ _
              all_goals first | rfl | (rw [hch'] at hsel;simp only [bNF,bOrT] at hsel;exact bNC hsel)
            unfold checkHintR at hch;rw [anyR_eq] at hch
            obtain ⟨ch,_,hch⟩ := lAn.mp hch
            exact ⟨ch.2,hze ▸ (bAT _ _ |>.mp hch).2⟩
          · have hnone : (!nTT&&!nTF&&!nFT&&!nFF)=false := by
              cases ja <;> cases jb <;> simp only [sel4,bCT,bCF] at hsel <;> simp [hsel]
            rcases hf with hf | hf
            · rw [hnone] at hf;cases hf
            · cases htf0 : (!nTF&&!nFT&&!nFF)
              · rw [htf0,bCF] at hf
                rcases hfin nTT nTF nFT nFF hf hsel with hc | hi
                · exact hcut_im hc hze
                · exact hze ▸ hi
              · rw [htf0,bCT,bOT] at hf
                simp only [bAT,bNT] at htf0
                have hjj : ja=true∧jb=true := by
                  cases ja <;> cases jb <;> simp only [sel4,bCT,bCF] at hsel
                  · rw [htf0.2] at hsel;exact bNC hsel
                  · rw [htf0.1.2] at hsel;exact bNC hsel
                  · rw [htf0.1.1] at hsel;exact bNC hsel
                  · exact ⟨rfl,rfl⟩
                obtain ⟨rfl,rfl⟩ := hjj
                rcases hf with h1 | h2
                · exact hcut_im (htt1 h1 z) hze
                · exact hcut_im (htt2 z h2) hze
      rcases ho01 with rfl | rfl
      · exact run_op (Nat.land p.1 p.2.1) 1 _ rfl hx.1 (fun _ _ _ _ hf hsel=>sepThenCutAnd_sound nd perm hsepM htt1 htt2 (prepPairCutsR_ok nd perm) hf ja jb hsel)
      · exact run_op (Nat.lor p.1 p.2.1) 5 _ rfl hx.2 (fun _ _ _ _ hf hsel=>sepThenCutOr_sound nd perm hsepM htt1 htt2 (prepPairCutsR_ok nd perm) hf ja jb hsel)
    · rw [bCT] at hz;obtain ⟨x,hx⟩ := allPairsIdxR_ok hz p hp
      have hrlen : Nat.sub (lenR s) 2=p.2.2.length := by change (lenR s) - 2=p.2.2.length;rw [lenR_eq,←perm.length_eq];simp
      let canTT := !(Nat.blt k (Nat.add (Nat.sub (lenR s) 2) 2))
      let can1 := !(Nat.blt k (Nat.add (Nat.sub (lenR s) 2) 1))
      let can0 := !(Nat.blt k (Nat.sub (lenR s) 2))
      have hcan : sel4 canTT can1 can1 can0 ja jb=true := by
        simp only [canTT,can1,can0,hrlen];cases ja <;> cases jb <;> simp only [sel4,bCT,bCF] <;>
          simp only [bl,bCT,bCF] at hl <;> exact hnb _ (by omega)
      dsimp only [pairOK] at hx;rw [allR_eq] at hx
      have hf := lAT.mp hx o (inOps ho4);simp only [bOT,mem1R_eq] at hf
      rcases hf with ((hf | hf) | hf) | hf
      · exfalso;obtain ⟨y,hy,e⟩ := lAn.mp hf;apply fresh;rw [←hW,←bEq e];exact lMMO hy
      · exfalso;apply hprop.1;rw [←hW,bEq hf];rfl
      · exfalso;apply hprop.2;rw [←hW,bEq hf];exact W_full
      · let oBase := Nat.add (Nat.mul o 4) 1
        let nTT := canTT&&(x.isEmpty||!(checkHintR true k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase 0 true true))
        let nTF := can1&&(x.isEmpty||!(checkHintR true k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase 1 true false))
        let nFT := can1&&(x.isEmpty||!(checkHintR true k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase 2 false true))
        let nFF := can0&&(x.isEmpty||!(checkHintR true k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase 3 false false))
        cases hsel : sel4 nTT nTF nFT nFF ja jb
        · apply hint_ok o ja jb ho4 hW nk
          have hch : checkHintR true k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase
              (bif ja then (bif jb then 0 else 1) else (bif jb then 2 else 3)) ja jb=true := by
            cases ja <;> cases jb <;>
              simp only [sel4,nTT,nTF,nFT,nFF,bCT,bCF] at hsel hcan ⊢ <;>
              rw [hcan,bTA] at hsel <;>
              cases hch' : checkHintR true k nextN nextAt t p.2.2 x p.1 p.2.1 (nb o p.1 p.2.1) oBase _ _ _
            all_goals first | rfl | (rw [hch'] at hsel;simp only [bNF,bOrT] at hsel;exact bNC hsel)
          unfold checkHintR at hch;rw [anyR_eq] at hch
          obtain ⟨ch,_,hch⟩ := lAn.mp hch
          exact ⟨ch.2,(bAT _ _ |>.mp hch).2⟩
        · have hnone : (!nTT&&!nTF&&!nFT&&!nFF)=false := by
            cases ja <;> cases jb <;> simp only [sel4,bCT,bCF] at hsel <;> simp [hsel]
          obtain ⟨htt1,htt2⟩ := prepStateCutsTTU_ok perm (k:=k) (shCuts:=shCuts)
          have hcut_im : (∃ cut∈shCuts,cutEval true k p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb cut=true) →
              Impossible true (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
            intro ⟨cut,hcut,hce⟩
            simp only [shCuts,mapR_eq,filterR_eq,lMM,List.mem_filter] at hcut
            obtain ⟨i,⟨_,hlt⟩,rfl⟩ := hcut;exact cut_sound (ht.c i (nLt.mp hlt)) (opk ho4) nk hce
          rcases hf with hf | hf
          · rw [hnone] at hf;cases hf
          · cases htf0 : (!nTF&&!nFT&&!nFF)
            · rw [htf0,bCF] at hf
              cases ha1 : (prepStateCutsTT (prepStateCutsR true k shCuts s)).1
              · have hsel' : sel4 (nTT&&!(prepStateCutsTT (prepStateCutsR true k shCuts s)).1) nTF nFT nFF ja jb=true := by
                  cases ja <;> cases jb <;> simp only [sel4,bCT,bCF,ha1,bNF,Bool.and_true] at hsel ⊢ <;> exact hsel
                rcases cutThenSepR_sound (prepPairCutsR_ok nd perm) hf ja jb hsel' with hcut | hsep
                · exact hcut_im hcut
                · rw [sepPairR_eq] at hsep;exact sepFast_sound b.lt ht.s hsep
              · cases ja <;> cases jb
                · rcases cutThenSepR_sound (prepPairCutsR_ok nd perm) hf false false (by simpa only [sel4,bCF] using hsel) with hcut | hsep
                  · exact hcut_im hcut
                  · rw [sepPairR_eq] at hsep;exact sepFast_sound b.lt ht.s hsep
                · rcases cutThenSepR_sound (prepPairCutsR_ok nd perm) hf false true (by simpa only [sel4,bCF,bCT] using hsel) with hcut | hsep
                  · exact hcut_im hcut
                  · rw [sepPairR_eq] at hsep;exact sepFast_sound b.lt ht.s hsep
                · rcases cutThenSepR_sound (prepPairCutsR_ok nd perm) hf true false (by simpa only [sel4,bCT,bCF] using hsel) with hcut | hsep
                  · exact hcut_im hcut
                  · rw [sepPairR_eq] at hsep;exact sepFast_sound b.lt ht.s hsep
                · exact hcut_im (htt1 ha1 (nb o p.1 p.2.1))
            · rw [htf0,bCT,bOT] at hf
              simp only [bAT,bNT] at htf0
              have hjj : ja=true∧jb=true := by
                cases ja <;> cases jb <;> simp only [sel4,bCT,bCF] at hsel
                · rw [htf0.2] at hsel;exact bNC hsel
                · rw [htf0.1.2] at hsel;exact bNC hsel
                · rw [htf0.1.1] at hsel;exact bNC hsel
                · exact ⟨rfl,rfl⟩
              obtain ⟨rfl,rfl⟩ := hjj
              rcases hf with h1 | h2
              · exact hcut_im (htt1 h1 (nb o p.1 p.2.1))
              · exact hcut_im (htt2 (nb o p.1 p.2.1) h2)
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
  have lenr : (((s.map W).erase (W a)).erase (W c)).length=p.2.2.length := by
    rw [rp.length_eq,lLM]
  have fits : p.2.2.length+(bl ka+bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset=(kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb];exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset=(kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
lemma levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
    (hB : baseOK T R E=true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j,0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j)=true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj=>stStepF hB ht hI (h j (Nat.zero_le j) hj)
lemma lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E=true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN)=true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h

def swT : BTree Nat := N (N (N (N (N (N (N (
L [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]) (
L [0xffffccc0ffffccc0,0xeeeceeeceeeceeec,0xffffaaa0ffffaaa0,0xffa0aaa0ffa0aaa0])) (N (
L [0x3030fcfc3030fcfc,0xf3f3c0c0f3f3c0c0,0xeac0eac0eac0eac0,0xba30ba30ba30ba30]) (
L [0xfefeaaaafefeaaaa,0xfafac8c8aaaa8888,0xfca8cc88fca8cc88,0xfff0ccc0fff0ccc0]))) (N (N (
L [0xf0f0ffff00000000,0xf2f2f2f222222222,0xfafafafaaaaaaaaa,0x22222222f2f2f2f2]) (
L [0xececececec00ec00,0xecececececec0000,0xfafaf0f0fafaf0f0,0xf0f0f0f0a0a00000])) (N (
L [0xbabababababababa,0x88888888cccccccc,0xaa0aaa0aaa0aaa0a,0xaaaaffffaaaaaaaa]) (
L [0xeaeaaaaaeaeaaaaa,0xeecceecccccccccc,0xffffffffc0c00000,0xa8a8a0a0a8a8a0a0])))) (N (N (N (
L [0x88888888ff88ff88,0xffffffff0f0f0000,0xf0f0f0f000f000f0,0xf8f8f8f888888888]) (
L [0xff88ff88ff88ff88,0xf8f8a8a8f8f8a8a8,0xf8f8f8f8a8a8a8a8,0xf8f8f8f8c8c8c8c8])) (N (
L [4042322160,0xe0e0e0e0e0e0e0e0,4008636142,0xf2f2f2f2f2f2f2f2]) (
L [0xfefefefefefefefe,0xfefeeeeefefeeeee,0xfefefefeeeeeeeee,0xeaaaeaaaeaaaeaaa]))) (N (N (
L [0xfafafafafafafafa,0x3232fafa3232fafa,0xaa00aa00aa00aa00,0xfafac8c8fafac8c8]) (
L [0xfaaafaaafaaafaaa,0xf0f0f0f0f0f00000,0xfff0fff0fcf0fcf0,0xfff0fff0ccc0ccc0])) (N (
L [0xaa88aa88aa88aa00,0xeeeeeeeeeeeeaaaa,0xeeeaeeeaeeeaccc0,0xfefeaaaaeeeeaaaa]) (
L [0xfcfcfcfcf0f0f0f0,0xfffafffafffafffa,0xfffffafafffffafa,0xffffffaaffffffaa]))))) (N (N (N (N (
L [0x3300330033003300,0xf0f0f0f000000000,0x6666666666666666,0xffffffff00000000]) (
L [0xfca8a8a8fca8a8a8,0xeaeaeac0eaeaeac0,0xfc00fc00cc00cc00,0xffaaaaaa00000000])) (N (
L [0xcfcccfcccfcccfcc,0x7530753075307530,0xf3f3f0f033330000,0x3030ff303030ff30]) (
L [0xffffffffff000000,0xfafafaf0aaaaaa00,0xf8f0f8f0f8f0f8f0,0xf8f8f0f0f8f8f0f0]))) (N (N (
L [0xb3a0b3a0b3a0b3a0,0xeaeac0c0eaeac0c0,0x33223322ffaaffaa,0xa0a0ececa0a0ecec]) (
L [0xfcf0eca0fcf0eca0,0xfcf0fcf0cc00cc00,0xecececececa0eca0,0xffffc0c0ffffc0c0])) (N (
L [0xaaaaffaaaaaaffaa,0xa0a0a0a0aaaaaaaa,0xffc8c8c8ffc8c8c8,0xeaeaeaeaeaea0000]) (
L [0xfcfcfcfcfcfccccc,0xfff0fff0fff0f0f0,0xaaaaaaa0aaaaaaa0,0xaaaaaaaaaaa0aaa0])))) (N (N (N (
L [0xe0e0eeeee0e0eeee,0xaaaaaa00aaaaaa,0xeeeeee00eeeeee,0xe0e0e0e0eeeeeeee]) (
L [0xfefe0000fefe0000,0xee00ee00ee00ee00,0xeeee0000eeee0000,0xfef0fef0ee00ee00])) (N (
L [0xaa88aa88aa88aa88,0xffffffffcccccccc,0xaaaaaaaaeeeeeeee,0xaa22aa22aa22aa22]) (
L [0xcccccc00cccccc00,0xcccccccccc00cc00,0xfafafafaf8f8f8f8,0xffccffcc00000000]))) (N (N (
L [0x3030baba3030baba,0xf5f5f5f5f5f50000,0xccffff00cc00cc,0x7350735073507350]) (
L [0xffaaaaaaff000000,0xffffeac0ffffeac0,0xfcfcf0f0ececa0a0,0xfcfcfcfc00000000])) (
L [0xf0f0e0e0f0f0e0e0,0xf0f0f0f0e0e0e0e0,0xffccffcccccccccc,0xffccffccaa880000]))))) (N (N (N (N (N (
L [0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffaaffaaffaaffaa]) (
L [0xfafafafaeaeaeaea,0xaaa0aaa0aa80aa80,0xffc0ccc0ffc0ccc0,0xffeaaaaaffeaaaaa])) (N (
L [0xf3f3f3f3a2a2a2a2,0xfcfcfcfcfcfc0000,0xaaaaaaaaffffaaaa,0xf0fff0ffa0aaa0aa]) (
L [0xff00ff00ff000000,0xf0c0c0c0f0c0c0c0,0xfff0f0f0fff0f0f0,0xaaa0aaa0aa00aa00]))) (N (N (
L [0xffff00ffffff0000,0x22222222aaaaaaaa,0xff000000ff000000,0x33333333cccccccc]) (
L [0xfcf0fcf0a8a0a8a0,0xfcfcf0f0fcfcf0f0,0xfcf0ccc0fcf0ccc0,0xfafaf0f0aaaaa0a0])) (N (
L [0x3333333333003300,0xaaaaaaaaaa00aa00,0xaaaaaaaaffaaffaa,0xaa00aa00aaaaaaaa]) (
L [0xaaaaa8a8aaaaa8a8,0xfffffcfcffff0000,0xfcfcfcfcecececec,0xa888a888a888a888])))) (N (N (N (
L [0xffffffffcccc0000,0x3333ffff00000000,0xe2e2e2e2e2e2e2e2,0xeee0eee0eee0eee0]) (
L [0xf0808080f0808080,0xfff8fff8ff88ff88,0xece0ece0ece0ece0,0xeeeeeeeeeeee0000])) (N (
L [0x5500550055005500,0xff00ff0000000000,0xffffffffff00ff00,0xecececececececec]) (
L [0xeaeaeaeaaaaaaaaa,0xececececcccccccc,0xffffffffaa000000,0xffffffffcc000000]))) (N (N (
L [0xfafafafafafa0000,0xf0fff0ffc0ccc0cc,0xccaaee00ccaaee,0xaa00aa00eecceecc]) (
L [0xf0c0f0c0f0c00000,0xeaeaeaeaea00ea00,0xf0f0f0f0a000a000,0xfaf0faf0aaa0aaa0])) (N (
L [0xffffffffaaaa0000,0xffffffffcc00cc00,0xff888888ff888888,0xf8f8f8f8c8c88888]) (
L [0xfff0ff00fff0ff00,0xf0f0f0f0f000f000,0xf0f0f000f0f0f000]))))) (N (N (N (N (
L [0x7474747474747474,0xb8b8b8b8b8b8b8b8,0x7770777077707770,0x3330333033303330]) (
L [0xf0f0f0f080800000,0xff88ff88ff00ff00,0xffffffff88888888,0xf0f0f0f080008000])) (N (
L [0xf8f8f8f8f8f8f8f8,0x7070707070707070,0xf000f000f000f000,4294901760]) (
L [0xf0000000f0000000,0x8880888088808880,0xfffffff0fffffff0,0x8888808088888080]))) (N (N (
L [0xa0a0ffa0a0a0ffa0,3435973836,0xffcc0000ffcc0000,0x3232323232323232]) (
L [0xffeeaaaaffeeaaaa,0xeeeeeeeecccccccc,0xfaf8aa88faf8aa88,0xfaf0faf0c8c0c8c0])) (N (
L [0xeeeaeeeaeeeaeeea,0xfcf0fcf0ccc0ccc0,0xfac8c8c8fac8c8c8,0xfcfcf0f0cccc0000]) (
L [0xeeeeeeeeeecceecc,0xaaa0a0a0aaa0a0a0,0xff00f000ff000000,0xaaaaaa00aaaaaa00])))) (N (N (N (
L [0xffffffffffff0000,0x22222222ffff2222,0x2222ffff22222222,0xf2f22222f2f22222]) (
L [0xfefefefefefe0000,0xffff000000000000,0xfff00000fff00000,0xe0e0e0e0e0e00000])) (N (
L [0x88888888aaaaaaaa,0xaaaaaaaa00000000,0x5555000055550000,0xeaeaeaeaeaeaeaea]) (
L [0xfffffffffafa0000,0xfcfcececfcfcecec,0xaaaaaaaaaa88aa88,0xf0f0f0f0f0c0f0c0]))) (N (N (
L [0xffffffffaaaaaaaa,0x33003300bbaabbaa,0x7373505073735050,0x3333333300000000]) (
L [0xfffffffff0f0f0f0,0xf0a0a0a0f0a0a0a0,0xfafaf8f8aaaa8888,0xfcf8cc88fcf8cc88])) (
L [0xc8c8c8c8c8c8c8c8,0xffaaffaaffaa0000,0xfaf8faf8aa88aa88,0xaa80aa80aa80aa80])))))) (N (N (N (N (N (N (
L [0xffff0000ffff0000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0]) (
L [0xfaaafaaac888c888,0xfff0aaa0fff0aaa0,0xfff0faf0fff0faf0,0xfcfca8a8cccc8888])) (N (
L [0xfaf0faf0aa00aa00,0xaa00aa00faf0faf0,0x3322332233223322,0xfcfcfcfca8a8a8a8]) (
L [0xfaaafaaafaaa0000,0xfafafafafafaf0f0,0xfcfcfcfcfcfcf0f0,0xfffaaaaafffaaaaa]))) (N (N (
L [0x2222ff222222ff22,0xf4f44444f4f44444,0xbbbbb0b0bbbbb0b0,0x22222222ff22ff22]) (
L [0xf0f0f0f0c000c000,0xfcf0fcf0fcf0fcf0,0xfafac8c8fafa0000,0xffffccccffff0000])) (N (
L [0xa0aaa0aaa0aaa0aa,0xfcfcccccfcfccccc,0xaa00aaaaaaaaaa,0xaaaaa0a0aaaaa0a0]) (
L [0xffaaffaaff00ff00,0xffaaffaa00000000,0xfffffffffcfc0000,0xfafaeaeafafaeaea])))) (N (N (N (
L [0x88888888f8f8f8f8,0x22222222eeeeeeee,0xe4e4e4e4e4e4e4e4,0x2222eeee2222eeee]) (
L [0xf8f8f8f8f8f80000,0xf0f0f0f0c0c00000,0xf8888888f8888888,0xfff0fff0ff00ff00])) (N (
L [0xd0d0d0d0d0d0d0d0,0xff22ff22ff22ff22,0xdd00dd00dd00dd00,0x4444444444444444]) (
L [0xffa00000ffa00000,0xa8a0a8a0a8a0a8a0,0xececccccececcccc,0xff00a000ff00a000]))) (N (N (
L [0xf3f3a2a2f3f3a2a2,0xaa88aa88ffccffcc,0xfafafafac8c8c8c8,0xf5f5f5f5c4c4c4c4]) (
L [0xfffffafaffff0000,0xffffffffffcc0000,0xfac8fac8aa88aa88,0xfac8aa88fac8aa88])) (N (
L [0xfca8a8a8cc888888,0xffffffff88880000,0xffffffff88008800,0xffff8800ffff8800]) (
L [0xaa00aa0000000000,0xf0a0f0a0f0a0f0a0,0xfffffcfcfffffcfc,0xfffff000fffff000]))))) (N (N (N (N (
L [0x7272727272727272,0xf0f0f0f0c0c0c0c0,4210752250,0xbb88bb88bb88bb88]) (
L [0xfa00fa00aa00aa00,0xffffffffccc0ccc0,0xfcfc0000cccc0000,0xfac8c8c8aa888888])) (N (
L [0xaaa0aaa0aaa0aaa0,0xfcfcfcfccccccccc,0xfff0fff0fff00000,0xfff0f0f0ff000000]) (
L [0xffffffff80808080,0xf0f08080f0f08080,0xf0f0f0f080808080,0xf0c0f0c0f0c0f0c0]))) (N (N (
L [0xcc00cc00cc00cc00,0xb3b3a0a0b3b3a0a0,0xfafaf0f0aaaa0000,0xcccc00cccccc00cc]) (
L [0xffc0ffc0ffc0ffc0,0xfcfca8a8fcfca8a8,0xf0f0a0a0f0f0a0a0,0xffaa0000ffaa0000])) (N (
L [0xffaaaaaacc888888,0xffaaaaaaffaaaaaa,0xeeecaaa0eeecaaa0,0xeecceecceeccaa00]) (
L [0xaa88aa8888888888,0xa8a88888a8a88888,0xeeeeececeeeeecec,0xeeeeeaeaeeeeeaea])))) (N (N (N (
L [0x2222222222222222,0xfafafafa00000000,0xbbb0bbb0bbb0bbb0,0xccc0ccc0ccc0ccc0]) (
L [0xf0e0f0e0f0e0f0e0,0xfff0ffe0fff0ffe0,0xfff0fff0ffe0ffe0,0xffffeeeeffffeeee])) (N (
L [0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc,0xf000f000f000f00,0xbbaabbaabbaabbaa]) (
L [0xaaaaaaaa88888888,0xaaa8aaa8aaa8aaa8,0xf0f0f0f0f0f0a0a0,0xf0f0f0f0f0f0c0c0]))) (N (N (
L [0x5050505050505050,0xbb33bb33aa00aa00,0xffffaaaaffff0000,0xa8a8fcfca8a8fcfc]) (
L [0xeaeaeaeaeac0eac0,0xfffff0f0ffff0000,0xfffffaf0ffffaa00,0xccccccccc0c0c0c0])) (
L [0xffa0a0a0ffa0a0a0,0xfafafafaaaaa0000,0xfefefefecccccccc,0xececececececa0a0]))))) (N (N (N (N (N (
L [0xeeeeeeeeeeeeeeee,0xfafafafac8c80000,0xfefefafacccc0000,2863311530]) (
L [0xffaaaaaaffaa0000,0xff00aa00ff000000,0xffc0c0c0ffc0c0c0,0xfefcfefcaa00aa00])) (N (
L [0xaaccee00aaccee,0xc0c0c0c0c0c0c0c,0xf3f3f3f3f3f30000,0xaaffff00aa00aa]) (
L [0xffccffccffcccccc,0xfafaaaaafa00aa00,0xfafaaaaafaf0aa00,0xfaeaeaeafaeaeaea]))) (N (N (
L [0x33003300ffccffcc,0xff00aa00ff00aa00,0xf5f5a0a0f5f5a0a0,0xeca0eca0eca0eca0]) (
L [0xaa88aa88aa00aa00,0xfafa0000fafa0000,0xffcceeccffcceecc,0xfcf0fcf0eca0eca0])) (N (
L [0xaaaafafaaaaafafa,0xa0a0aaaaa0a0aaaa,0xaaaaaaaafafafafa,0xaa00aaaaaa00aaaa]) (
L [0xfaaaaaaafaaaaaaa,0xfaaafaaaaaaaaaaa,0xfff0fff000000000,0xfafafafafafaaaaa])))) (N (N (N (
L [0xe0eee0eee0eee0ee,0xcc00cccccccccc,0xee00eeeeeeeeee,0xeeeee0e0eeeee0e0]) (
L [0xfff0fff0ffc0ffc0,0xeae0eae0eae0eae0,0xecece0e0ecece0e0,0xfe00fe00fe00fe00])) (N (
L [0xffffaaaaffffaaaa,0xcccccccc00000000,0xffffccccffffcccc,0xaaaa0000aaaa0000]) (
L [0xffffffffaa00aa00,0xcc88cc88cc88cc88,0xff00ff00aa00aa00,0xff00ff00cc00cc00]))) (N (N (
L [0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xf5f5c4c4f5f5c4c4,0xaa00aacceeccee]) (
L [0xffc00000ffc00000,0xfafafafaeaeaaaaa,0xfcfcf0f0a8a8a0a0,0xfcfc0000fcfc0000])) (
L [0xeee0eae0eee0eae0,0xf0f0c0c0f0f0c0c0,0xf0f0f0f0a0a0a0a0,0xffff0000eeee0000])))) (N (N (N (N (
L [0x88888888ffff8888,0xf8f88888f8f88888,0x7777707077777070,0x3333303033333030]) (
L [0xff88ff00ff88ff00,0xffff8888ffff8888,0xf8f0f8f088008800,0x8080808080808080])) (N (
L [0xf0f00000f0f00000,0xfffff0f0fffff0f0,4278255360,0xffffff00ffffff00]) (
L [0xfafafafaf0f0f0f0,0xeeeeeeee00000000,0xfef0fef0fef0fef0,0xfefef0f0fefef0f0]))) (N (N (
L [0x3030303030303030,0xcccc8888cccc8888,0xcccc0000cccc0000,0x2222aaaa2222aaaa]) (
L [0xffaaffaacc88cc88,0xfaf0faf0eac0eac0,0xf0c0a080f0c0a080,0xffffffffaaa0aaa0])) (N (
L [0xffccccccffcccccc,0xa8a8a8a888888888,0xfcfcfcfccccc0000,0xeaeaeaeaeaeac0c0]) (
L [0xeeeeeeaaeeeeeeaa,0xa000a000a000a000,0xa0a00000a0a00000,0xa0a0a0a000000000])))) (N (N (N (
L [0xfafaaaaafafaaaaa,0xbbbbbbbbbb00bb00,0xccccc0c0ccccc0c0,0x2222f2f22222f2f2]) (
L [0xffffeee0ffffeee0,0xeeeeeee0eeeeeee0,0xffa0ffa0ffa0ffa0,0xffffa0a0ffffa0a0])) (N (
L [0xa8a8a8a8a8a8a8a8,0xaaaaeeeeaaaaeeee,0xa2a2a2a2a2a2a2a2,0x5555555500000000]) (
L [0xaaaaaa88aaaaaa88,0xe0c0e0c0e0c0e0c0,0xc8c0c8c0c8c0c8c0,0xfaf0faf000000000]))) (N (N (
L [0xf3f0f3f033003300,0x33003300f3f0f3f0,0xaaaaaaaa0a0a0a0a,0x3333cccc3333cccc]) (
L [0xffaacc88ffaacc88,0xfff0fff0faf0faf0,0xff00cc00ff00cc00,0xfff0fcf0fff0fcf0])) (
L [0xffc0eac0ffc0eac0,0xcccccccccccc0000,0xffccaa88ffccaa88,0xffccffccffcc0000]))))))
def swAt (i : Nat) : Nat := swT.get 0 i

def s10_T : Nat := 0xe8e8e8e8e8e8e8e8
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
lemma s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_zAt : Nat → SliceD
 | _=>(0,0,[])
lemma s10_Y : ∀ i < 0, SliceN true s10_R s10_T (s10_zAt i) := by omega
def s10_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s10_kcAt (_ : Nat) : List Nat := []
def s10_permAt (_ : Nat) : List Nat := []
def s10_t : FTabs := ⟨0, s10_cutAt, [(3,8),(5,32),(6,64)], 0, s10_kwAt, 0, s10_kcAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s10_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st2 (_ : Nat) : List Nat := []
lemma s10_I2 : LevelNF true s10_T 2 0 s10_st2 := by intro j hj; omega
def s10_stT3 : BTree (Nat × Nat) := 
L [(50339841,0)]
def s10_st3 (i : Nat) : List Nat := getW swAt (s10_stT3.get (0,0) i)
def s10_hT3 : BTree (List Nat) := 
L [[]]
def s10_h3 (i : Nat) : List Nat := s10_hT3.get [] i
def s10_k3 (j : Nat) : Bool := stOKF true s10_T s10_t 2 0 s10_st2 (s10_st3 j) (s10_h3 j)
set_option maxHeartbeats 0 in
lemma s10_C3 : sp s10_k3 1 0 := D (by decide +kernel)
lemma s10_I3 : LevelNF true s10_T 3 1 s10_st3 := levelStepF s10_B s10_W s10_I2 s10_C3
lemma s10_L : LowN true s10_R s10_T 4 := lowSearchF s10_B s10_I3 (by omega) (by decide +kernel)

def s9_T : Nat := 0xe8a8e8a8e8a8e8a8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
lemma s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_zAt : Nat → SliceD
 | 0=>(0xff00ff00ff00ff00,4,[0,1,2])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s9_Y : ∀ i < 1, SliceN true s9_R s9_T (s9_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=8) s9_B s10_B s10_L (by decide +kernel)
def s9_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s9_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s9_cT.get (0,[]) i
def s9_cutAt (i : Nat) : CutV := mkCutF true s9_zAt (s9_cAt i)
def s9_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s9_kcAt (_ : Nat) : List Nat := []
def s9_permAt (_ : Nat) : List Nat := []
def s9_t : FTabs := ⟨1, s9_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s9_kwAt, 0, s9_kcAt, 0, s9_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s9_W : FTabsP true s9_R s9_T s9_t :=
  ⟨cutsGoodF s9_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s9_T (s9_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s9_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s9_T (s9_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s9_st3 (_ : Nat) : List Nat := []
lemma s9_I3 : LevelNF true s9_T 3 0 s9_st3 := by intro j hj; omega
def s9_stT4 : BTree (Nat × Nat) := 
L [(274928246785,0)]
def s9_st4 (i : Nat) : List Nat := getW swAt (s9_stT4.get (0,0) i)
def s9_hT4 : BTree (List Nat) := 
L [[1]]
def s9_h4 (i : Nat) : List Nat := s9_hT4.get [] i
def s9_k4 (j : Nat) : Bool := stOKF true s9_T s9_t 3 0 s9_st3 (s9_st4 j) (s9_h4 j)
set_option maxHeartbeats 0 in
lemma s9_C4 : sp s9_k4 1 0 := D (by decide +kernel)
lemma s9_I4 : LevelNF true s9_T 4 1 s9_st4 := levelStepF s9_B s9_W s9_I3 s9_C4
lemma s9_L : LowN true s9_R s9_T 5 := lowSearchF s9_B s9_I4 (by omega) (by decide +kernel)

def s12_T : Nat := 0xe888e888e888e888
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
lemma s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_zAt : Nat → SliceD
 | 0=>(0xf0f0f0f0f0f0f0f0,4,[0,1,3])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s12_Y : ∀ i < 1, SliceN true s12_R s12_T (s12_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=4) s12_B s10_B s10_L (by decide +kernel)
def s12_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s12_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s12_cT.get (0,[]) i
def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s12_kcAt (_ : Nat) : List Nat := []
def s12_permAt (_ : Nat) : List Nat := []
def s12_t : FTabs := ⟨1, s12_cutAt, [(3,8),(13,8192),(14,16384),(7,128),(11,2048)], 0, s12_kwAt, 0, s12_kcAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s12_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st3 (_ : Nat) : List Nat := []
lemma s12_I3 : LevelNF true s12_T 3 0 s12_st3 := by intro j hj; omega
def s12_stT4 : BTree (Nat × Nat) := 
L [(274928246785,0)]
def s12_st4 (i : Nat) : List Nat := getW swAt (s12_stT4.get (0,0) i)
def s12_hT4 : BTree (List Nat) := 
L [[0,2053]]
def s12_h4 (i : Nat) : List Nat := s12_hT4.get [] i
def s12_k4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxHeartbeats 0 in
lemma s12_C4 : sp s12_k4 1 0 := D (by decide +kernel)
lemma s12_I4 : LevelNF true s12_T 4 1 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
lemma s12_L : LowN true s12_R s12_T 5 := lowSearchF s12_B s12_I4 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe888a080e888a080
def s1_R : List Nat := [0,1,2,3,4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
lemma s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_zAt : Nat → SliceD
 | 0=>(0xcccccccccccccccc,5,[0,2,4,3])
 | 1=>(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
 | 2=>(0xff00ff00ff00ff00,5,[0,2,1,4])
 | 3=>(0xffff0000ffff0000,5,[0,1,2,3])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s1_Y : ∀ i < 4, SliceN true s1_R s1_T (s1_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=2) s1_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=4) s1_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=8) s1_B s12_B s12_L (by decide +kernel)
 · exact ms (w:=16) s1_B s12_B s12_L (by decide +kernel)
def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[])]
def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_kcAt (_ : Nat) : List Nat := []
def s1_permAt (_ : Nat) : List Nat := []
def s1_t : FTabs := ⟨4, s1_cutAt, [(7,128),(13,8192),(19,524288),(30,1073741824),(27,134217728),(29,536870912)], 0, s1_kwAt, 0, s1_kcAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s1_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st5 (_ : Nat) : List Nat := []
lemma s1_I5 : LevelNF true s1_T 5 0 s1_st5 := by intro j hj; omega
def s1_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stT6.get (0,0) i)
def s1_hT6 : BTree (List Nat) := 
L [[50339841,8195]]
def s1_h6 (i : Nat) : List Nat := s1_hT6.get [] i
def s1_k6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 0 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxHeartbeats 0 in
lemma s1_C6 : sp s1_k6 1 0 := D (by decide +kernel)
lemma s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
lemma s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

def s21_T : Nat := 0xe880e880e880e880
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
lemma s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_zAt : Nat → SliceD
 | 0=>(0xcccccccccccccccc,4,[0,2,3])
 | 1=>(0xaaaaaaaaaaaaaaaa,4,[1,2,3])
 | 2=>(0xf0f0f0f0f0f0f0f0,4,[0,1,3])
 | 3=>(0xff00ff00ff00ff00,4,[0,1,2])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s21_Y : ∀ i < 4, SliceN true s21_R s21_T (s21_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=2) s21_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=1) s21_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=4) s21_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=8) s21_B s10_B s10_L (by decide +kernel)
def s21_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[])]
def s21_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s21_cT.get (0,[]) i
def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
def s21_kwT : BTree Nat := 
L [15186830091,15119704839]
def s21_kwAt (i : Nat) : KwD := unpackKw (s21_kwT.get 0 i)
def s21_kcAt (_ : Nat) : List Nat := []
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
def s21_t : FTabs := ⟨4, s21_cutAt, [(7,128),(11,2048),(13,8192),(14,16384)], 2, s21_kwAt, 0, s21_kcAt, 9, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s21_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 9 0 = true) i (Nat.zero_le i) hi⟩
def s21_st2 (_ : Nat) : List Nat := []
lemma s21_I2 : LevelNF true s21_T 2 0 s21_st2 := by intro j hj; omega
def s21_stT3 : BTree (Nat × Nat) := 
L [(275012153350,0)]
def s21_st3 (i : Nat) : List Nat := getW swAt (s21_stT3.get (0,0) i)
def s21_hT3 : BTree (List Nat) := 
L [[0,4948876069376,2563]]
def s21_h3 (i : Nat) : List Nat := s21_hT3.get [] i
def s21_k3 (j : Nat) : Bool := stOKF true s21_T s21_t 2 0 s21_st2 (s21_st3 j) (s21_h3 j)
set_option maxHeartbeats 0 in
lemma s21_C3 : sp s21_k3 1 0 := D (by decide +kernel)
lemma s21_I3 : LevelNF true s21_T 3 1 s21_st3 := levelStepF s21_B s21_W s21_I2 s21_C3
def s21_stT4 : BTree (Nat × Nat) := 
L [(0x4003002007006,0)]
def s21_st4 (i : Nat) : List Nat := getW swAt (s21_stT4.get (0,0) i)
def s21_hT4 : BTree (List Nat) := 
L [[0,7148973066752,0xea6241c0000a04]]
def s21_h4 (i : Nat) : List Nat := s21_hT4.get [] i
def s21_k4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 1 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxHeartbeats 0 in
lemma s21_C4 : sp s21_k4 1 0 := D (by decide +kernel)
lemma s21_I4 : LevelNF true s21_T 4 1 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
def s21_stT5 : BTree (Nat × Nat) := 
L [(0x4003002001006,0)]
def s21_st5 (i : Nat) : List Nat := getW swAt (s21_stT5.get (0,0) i)
def s21_hT5 : BTree (List Nat) := 
L [[1,0xfa20080001381,0xfa400c0001802,5364414160899,5434268813509,5435342557382,0xea6c3203a9a8c7]]
def s21_h5 (i : Nat) : List Nat := s21_hT5.get [] i
def s21_k5 (j : Nat) : Bool := stOKF true s21_T s21_t 4 1 s21_st4 (s21_st5 j) (s21_h5 j)
set_option maxHeartbeats 0 in
lemma s21_C5 : sp s21_k5 1 0 := D (by decide +kernel)
lemma s21_I5 : LevelNF true s21_T 5 1 s21_st5 := levelStepF s21_B s21_W s21_I4 s21_C5
def s21_stT6 : BTree (Nat × Nat) := 
L [(274928246785,0)]
def s21_st6 (i : Nat) : List Nat := getW swAt (s21_stT6.get (0,0) i)
def s21_hT6 : BTree (List Nat) := 
L [[1,5291461150784,4399181699137,0xea681080001a41,9416715800578,7218827737155,9418924736580,6602499934277,8773]]
def s21_h6 (i : Nat) : List Nat := s21_hT6.get [] i
def s21_k6 (j : Nat) : Bool := stOKF true s21_T s21_t 5 1 s21_st5 (s21_st6 j) (s21_h6 j)
set_option maxHeartbeats 0 in
lemma s21_C6 : sp s21_k6 1 0 := D (by decide +kernel)
lemma s21_I6 : LevelNF true s21_T 6 1 s21_st6 := levelStepF s21_B s21_W s21_I5 s21_C6
lemma s21_L : LowN true s21_R s21_T 7 := lowSearchF s21_B s21_I6 (by omega) (by decide +kernel)

def s19_T : Nat := 0xe8a8e880e8a8e880
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
lemma s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_zAt : Nat → SliceD
 | 0=>(0xffff0000ffff,7,[0,1,2,3])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s19_Y : ∀ i < 1, SliceN true s19_R s19_T (s19_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=0) s19_B s21_B s21_L (by decide +kernel)
def s19_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s19_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s19_cT.get (0,[]) i
def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_kcAt (_ : Nat) : List Nat := []
def s19_permAt (_ : Nat) : List Nat := []
def s19_t : FTabs := ⟨1, s19_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(14,16384),(21,2097152),(30,1073741824)], 0, s19_kwAt, 0, s19_kcAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s19_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st6 (_ : Nat) : List Nat := []
lemma s19_I6 : LevelNF true s19_T 6 0 s19_st6 := by intro j hj; omega
def s19_stT7 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s19_st7 (i : Nat) : List Nat := getW swAt (s19_stT7.get (0,0) i)
def s19_hT7 : BTree (List Nat) := 
L [[1]]
def s19_h7 (i : Nat) : List Nat := s19_hT7.get [] i
def s19_k7 (j : Nat) : Bool := stOKF true s19_T s19_t 6 0 s19_st6 (s19_st7 j) (s19_h7 j)
set_option maxHeartbeats 0 in
lemma s19_C7 : sp s19_k7 1 0 := D (by decide +kernel)
lemma s19_I7 : LevelNF true s19_T 7 1 s19_st7 := levelStepF s19_B s19_W s19_I6 s19_C7
lemma s19_L : LowN true s19_R s19_T 8 := lowSearchF s19_B s19_I7 (by omega) (by decide +kernel)

def s16_T : Nat := 0xeae8eae8eae8eae8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
lemma s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_zAt : Nat → SliceD
 | 0=>(0xff00ff00ff00ff,4,[0,1,2])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s16_Y : ∀ i < 1, SliceN true s16_R s16_T (s16_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=0) s16_B s10_B s10_L (by decide +kernel)
def s16_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s16_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s16_cT.get (0,[]) i
def s16_cutAt (i : Nat) : CutV := mkCutF true s16_zAt (s16_cAt i)
def s16_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s16_kcAt (_ : Nat) : List Nat := []
def s16_permAt (_ : Nat) : List Nat := []
def s16_t : FTabs := ⟨1, s16_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s16_kwAt, 0, s16_kcAt, 0, s16_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s16_W : FTabsP true s16_R s16_T s16_t :=
  ⟨cutsGoodF s16_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s16_T (s16_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s16_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s16_T (s16_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s16_st3 (_ : Nat) : List Nat := []
lemma s16_I3 : LevelNF true s16_T 3 0 s16_st3 := by intro j hj; omega
def s16_stT4 : BTree (Nat × Nat) := 
L [(274928246785,0)]
def s16_st4 (i : Nat) : List Nat := getW swAt (s16_stT4.get (0,0) i)
def s16_hT4 : BTree (List Nat) := 
L [[1]]
def s16_h4 (i : Nat) : List Nat := s16_hT4.get [] i
def s16_k4 (j : Nat) : Bool := stOKF true s16_T s16_t 3 0 s16_st3 (s16_st4 j) (s16_h4 j)
set_option maxHeartbeats 0 in
lemma s16_C4 : sp s16_k4 1 0 := D (by decide +kernel)
lemma s16_I4 : LevelNF true s16_T 4 1 s16_st4 := levelStepF s16_B s16_W s16_I3 s16_C4
lemma s16_L : LowN true s16_R s16_T 5 := lowSearchF s16_B s16_I4 (by omega) (by decide +kernel)

def s17_T : Nat := 0xeee8eee8eee8eee8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
lemma s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_zAt : Nat → SliceD
 | 0=>(0xf0f0f0f0f0f0f0f,4,[0,1,3])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s17_Y : ∀ i < 1, SliceN true s17_R s17_T (s17_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=0) s17_B s10_B s10_L (by decide +kernel)
def s17_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s17_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s17_cT.get (0,[]) i
def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s17_kcAt (_ : Nat) : List Nat := []
def s17_permAt (_ : Nat) : List Nat := []
def s17_t : FTabs := ⟨1, s17_cutAt, [(3,8),(5,32),(9,512),(6,64),(10,1024)], 0, s17_kwAt, 0, s17_kcAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s17_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st3 (_ : Nat) : List Nat := []
lemma s17_I3 : LevelNF true s17_T 3 0 s17_st3 := by intro j hj; omega
def s17_stT4 : BTree (Nat × Nat) := 
L [(274928246785,0)]
def s17_st4 (i : Nat) : List Nat := getW swAt (s17_stT4.get (0,0) i)
def s17_hT4 : BTree (List Nat) := 
L [[0,2053]]
def s17_h4 (i : Nat) : List Nat := s17_hT4.get [] i
def s17_k4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 0 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxHeartbeats 0 in
lemma s17_C4 : sp s17_k4 1 0 := D (by decide +kernel)
lemma s17_I4 : LevelNF true s17_T 4 1 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
lemma s17_L : LowN true s17_R s17_T 5 := lowSearchF s17_B s17_I4 (by omega) (by decide +kernel)

def s13_T : Nat := 0xfeeefae8feeefae8
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
lemma s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_zAt : Nat → SliceD
 | 0=>(0x3333333333333333,5,[0,2,3,4])
 | 1=>(0xf0f0f0f0f0f0f0f,5,[0,1,4,3])
 | 2=>(0xff00ff00ff00ff,5,[0,1,2,4])
 | 3=>(0xffff0000ffff,5,[0,2,1,3])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s13_Y : ∀ i < 4, SliceN true s13_R s13_T (s13_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=0) s13_B s16_B s16_L (by decide +kernel)
 · exact ms (w:=0) s13_B s16_B s16_L (by decide +kernel)
 · exact ms (w:=0) s13_B s17_B s17_L (by decide +kernel)
 · exact ms (w:=0) s13_B s17_B s17_L (by decide +kernel)
def s13_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[])]
def s13_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s13_cT.get (0,[]) i
def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_kcAt (_ : Nat) : List Nat := []
def s13_permAt (_ : Nat) : List Nat := []
def s13_t : FTabs := ⟨4, s13_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(12,4096),(18,262144),(26,67108864),(28,268435456)], 0, s13_kwAt, 0, s13_kcAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s13_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st5 (_ : Nat) : List Nat := []
lemma s13_I5 : LevelNF true s13_T 5 0 s13_st5 := by intro j hj; omega
def s13_stT6 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s13_st6 (i : Nat) : List Nat := getW swAt (s13_stT6.get (0,0) i)
def s13_hT6 : BTree (List Nat) := 
L [[50339841,8195]]
def s13_h6 (i : Nat) : List Nat := s13_hT6.get [] i
def s13_k6 (j : Nat) : Bool := stOKF true s13_T s13_t 5 0 s13_st5 (s13_st6 j) (s13_h6 j)
set_option maxHeartbeats 0 in
lemma s13_C6 : sp s13_k6 1 0 := D (by decide +kernel)
lemma s13_I6 : LevelNF true s13_T 6 1 s13_st6 := levelStepF s13_B s13_W s13_I5 s13_C6
lemma s13_L : LowN true s13_R s13_T 7 := lowSearchF s13_B s13_I6 (by omega) (by decide +kernel)

def s24_T : Nat := 0xfee8fee8fee8fee8
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
lemma s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_zAt : Nat → SliceD
 | 0=>(0x5555555555555555,4,[1,2,3])
 | 1=>(0x3333333333333333,4,[0,2,3])
 | 2=>(0xf0f0f0f0f0f0f0f,4,[0,1,3])
 | 3=>(0xff00ff00ff00ff,4,[0,1,2])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s24_Y : ∀ i < 4, SliceN true s24_R s24_T (s24_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=0) s24_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=0) s24_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=0) s24_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=0) s24_B s10_B s10_L (by decide +kernel)
def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[]),(1,[]),(2,[]),(3,[])]
def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
def s24_kwT : BTree Nat := 
L [6460547331,10756563459]
def s24_kwAt (i : Nat) : KwD := unpackKw (s24_kwT.get 0 i)
def s24_kcAt (_ : Nat) : List Nat := []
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
def s24_t : FTabs := ⟨4, s24_cutAt, [(3,8),(5,32),(9,512),(6,64),(12,4096),(10,1024),(7,128)], 2, s24_kwAt, 0, s24_kcAt, 11, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s24_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s24_st2 (_ : Nat) : List Nat := []
lemma s24_I2 : LevelNF true s24_T 2 0 s24_st2 := by intro j hj; omega
def s24_stT3 : BTree (Nat × Nat) := 
L [(756082053121,0)]
def s24_st3 (i : Nat) : List Nat := getW swAt (s24_stT3.get (0,0) i)
def s24_hT3 : BTree (List Nat) := 
L [[0,4677219391747,4357]]
def s24_h3 (i : Nat) : List Nat := s24_hT3.get [] i
def s24_k3 (j : Nat) : Bool := stOKF true s24_T s24_t 2 0 s24_st2 (s24_st3 j) (s24_h3 j)
set_option maxHeartbeats 0 in
lemma s24_C3 : sp s24_k3 1 0 := D (by decide +kernel)
lemma s24_I3 : LevelNF true s24_T 3 1 s24_st3 := levelStepF s24_B s24_W s24_I2 s24_C3
def s24_stT4 : BTree (Nat × Nat) := 
L [(0xa00c003002001,0)]
def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stT4.get (0,0) i)
def s24_hT4 : BTree (List Nat) := 
L [[0,2477183840768,2483564843269]]
def s24_h4 (i : Nat) : List Nat := s24_hT4.get [] i
def s24_k4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 1 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxHeartbeats 0 in
lemma s24_C4 : sp s24_k4 1 0 := D (by decide +kernel)
lemma s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
def s24_stT5 : BTree (Nat × Nat) := 
L [(0x400300d002001,0)]
def s24_st5 (i : Nat) : List Nat := getW swAt (s24_stT5.get (0,0) i)
def s24_hT5 : BTree (List Nat) := 
L [[1,5429912409024,0xea7670c3a9d1c2,5159390912965,5160464656838,6604590057479,8804687056904]]
def s24_h5 (i : Nat) : List Nat := s24_hT5.get [] i
def s24_k5 (j : Nat) : Bool := stOKF true s24_T s24_t 4 1 s24_st4 (s24_st5 j) (s24_h5 j)
set_option maxHeartbeats 0 in
lemma s24_C5 : sp s24_k5 1 0 := D (by decide +kernel)
lemma s24_I5 : LevelNF true s24_T 5 1 s24_st5 := levelStepF s24_B s24_W s24_I4 s24_C5
def s24_stT6 : BTree (Nat × Nat) := 
L [(274928246785,0)]
def s24_st6 (i : Nat) : List Nat := getW swAt (s24_stT6.get (0,0) i)
def s24_hT6 : BTree (List Nat) := 
L [[1,5291461151040,7491558150465,9691655149890,4401329191235,0xea705100001b43,9693741191172,6602499934533,9029]]
def s24_h6 (i : Nat) : List Nat := s24_hT6.get [] i
def s24_k6 (j : Nat) : Bool := stOKF true s24_T s24_t 5 1 s24_st5 (s24_st6 j) (s24_h6 j)
set_option maxHeartbeats 0 in
lemma s24_C6 : sp s24_k6 1 0 := D (by decide +kernel)
lemma s24_I6 : LevelNF true s24_T 6 1 s24_st6 := levelStepF s24_B s24_W s24_I5 s24_C6
lemma s24_L : LowN true s24_R s24_T 7 := lowSearchF s24_B s24_I6 (by omega) (by decide +kernel)

def s22_T : Nat := 0xfee8eae8fee8eae8
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
lemma s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_zAt : Nat → SliceD
 | 0=>(0xffff0000ffff0000,7,[0,1,2,3])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s22_Y : ∀ i < 1, SliceN true s22_R s22_T (s22_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=16) s22_B s24_B s24_L (by decide +kernel)
def s22_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s22_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s22_cT.get (0,[]) i
def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
def s22_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s22_kcAt (_ : Nat) : List Nat := []
def s22_permAt (_ : Nat) : List Nat := []
def s22_t : FTabs := ⟨1, s22_cutAt, [(3,8),(5,32),(9,512),(26,67108864),(6,64),(19,524288),(28,268435456),(14,16384),(21,2097152),(25,33554432)], 0, s22_kwAt, 0, s22_kcAt, 0, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s22_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s22_st6 (_ : Nat) : List Nat := []
lemma s22_I6 : LevelNF true s22_T 6 0 s22_st6 := by intro j hj; omega
def s22_stT7 : BTree (Nat × Nat) := 
L [(0x5004003002001,0)]
def s22_st7 (i : Nat) : List Nat := getW swAt (s22_stT7.get (0,0) i)
def s22_hT7 : BTree (List Nat) := 
L [[1]]
def s22_h7 (i : Nat) : List Nat := s22_hT7.get [] i
def s22_k7 (j : Nat) : Bool := stOKF true s22_T s22_t 6 0 s22_st6 (s22_st7 j) (s22_h7 j)
set_option maxHeartbeats 0 in
lemma s22_C7 : sp s22_k7 1 0 := D (by decide +kernel)
lemma s22_I7 : LevelNF true s22_T 7 1 s22_st7 := levelStepF s22_B s22_W s22_I6 s22_C7
lemma s22_L : LowN true s22_R s22_T 8 := lowSearchF s22_B s22_I7 (by omega) (by decide +kernel)

def s23_T : Nat := 0xfeeafeeafeeafeea
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
lemma s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_zAt : Nat → SliceD
 | 0=>(0x5555555555555555,4,[1,2,3])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s23_Y : ∀ i < 1, SliceN true s23_R s23_T (s23_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=0) s23_B s10_B s10_L (by decide +kernel)
def s23_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
L [(0,[])]
def s23_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s23_cT.get (0,[]) i
def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s23_kcAt (_ : Nat) : List Nat := []
def s23_permAt (_ : Nat) : List Nat := []
def s23_t : FTabs := ⟨1, s23_cutAt, [(6,64),(1,2),(10,1024),(12,4096),(3,8),(5,32),(9,512)], 0, s23_kwAt, 0, s23_kcAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s23_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st3 (_ : Nat) : List Nat := []
lemma s23_I3 : LevelNF true s23_T 3 0 s23_st3 := by intro j hj; omega
def s23_stT4 : BTree (Nat × Nat) := 
L [(274928246785,0)]
def s23_st4 (i : Nat) : List Nat := getW swAt (s23_stT4.get (0,0) i)
def s23_hT4 : BTree (List Nat) := 
L [[1]]
def s23_h4 (i : Nat) : List Nat := s23_hT4.get [] i
def s23_k4 (j : Nat) : Bool := stOKF true s23_T s23_t 3 0 s23_st3 (s23_st4 j) (s23_h4 j)
set_option maxHeartbeats 0 in
lemma s23_C4 : sp s23_k4 1 0 := D (by decide +kernel)
lemma s23_I4 : LevelNF true s23_T 4 1 s23_st4 := levelStepF s23_B s23_W s23_I3 s23_C4
lemma s23_L : LowN true s23_R s23_T 5 := lowSearchF s23_B s23_I4 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfee8eae8eec88880
def s0_R : List Nat := [0,1,2,3,4,5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
lemma s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_zAt : Nat → SliceD
 | 0=>(0x5555555555555555,7,[1,2,4,3,5])
 | 1=>(0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5])
 | 2=>(0x3333333333333333,7,[0,3,5,2,4])
 | 3=>(0xc0c0c0c0c0c0c0c,5,[0,3,4,5])
 | 4=>(0x5050505050505050,5,[1,4,5,3])
 | 5=>(0xcc00cc00cc00cc,5,[0,2,4,5])
 | 6=>(0x5500550055005500,5,[1,4,2,5])
 | 7=>(0xcccc0000cccc,5,[0,2,5,3])
 | 8=>(0x5555000055550000,5,[1,2,3,5])
 | 9=>(0xaaaaaaaaaaaaaaaa,7,[1,3,5,2,4])
 | 10=>(0xf0f0f0f0f0f0f0f0,8,[1,0,5,4,3])
 | 11=>(0xff00ff00ff00ff00,8,[0,1,4,5,2])
 | 12=>(0xff00ff00ff00ff,8,[1,0,2,5,4])
 | 13=>(0xffff0000ffff0000,8,[1,0,3,2,5])
 | 14=>(0xffff0000ffff,8,[0,1,5,2,3])
 | 15=>(0xffffffff00000000,8,[0,1,2,3,4])
 | 16=>(4294967295,8,[1,0,4,3,2])
 | 17=>(0xf000f000f000f000,7,[0,1,4,5])
 | 18=>(0xf000f000f000f0,5,[1,0,5,4])
 | 19=>(0xf0f00000f0f00000,5,[1,0,3,5])
 | 20=>(0x3030000030300000,4,[0,3,5])
 | 21=>(4042322160,5,[1,0,4,3])
 | 22=>(0x5555555500000000,5,[1,2,3,4])
 | 23=>(0x5000500050005000,4,[1,4,5])
 | 24=>(0xf0f0f0f00000000,5,[0,1,3,4])
 | 25=>(252645135,7,[0,1,3,4])
 | 26=>(2863311530,5,[1,3,4,2])
 | 27=>(0xcccccccccccccccc,7,[0,2,4,3,5])
 | 28=>(0xa0a0a0a0a0a0a0a,5,[1,3,4,5])
 | 29=>(0xaa00aa00aa00aa,5,[1,2,5,4])
 | 30=>(0xaaaa0000aaaa,5,[1,5,2,3])
 | 31=>(0xf000f000f000f00,5,[0,1,4,5])
 | 32=>(0xffff000000000000,7,[0,1,2,3])
 | 33=>(0x3300330033003300,5,[0,4,5,2])
 | 34=>(0xff000000ff0000,5,[1,0,2,5])
 | 35=>(0xff00000000,4,[0,1,2])
 | 36=>(3435973836,5,[0,4,2,3])
 | 37=>(0xa0a00000a0a,4,[1,3,5])
 | 38=>(0xff00ff0000000000,5,[0,1,2,4])
 | 39=>(0x5500550000000000,4,[1,2,4])
 | 40=>(0xf0000000f0,4,[0,1,5])
 | 41=>(730144440490,4,[1,2,5])
 | 42=>(251662080,4,[0,1,4])
 | 43=>(0x3333333300000000,5,[0,2,3,4])
 | 44=>(0x5555000000000000,4,[1,2,3])
 | 45=>(13369548,4,[0,2,4])
 | 46=>(0xff000000ff,7,[0,1,2,5])
 | 47=>(168430090,4,[1,3,4])
 | 48=>(202116108,4,[0,3,4])
 | 49=>(252641280,4,[0,1,3])
 | 50=>(876173328588,4,[0,2,5])
 | 51=>(0xff000000000000,4,[0,1,2])
 | 52=>(0x3333000000000000,4,[0,2,3])
 | 53=>(4026593280,4,[0,1,4])
 | 54=>(0xf0000000f000,4,[0,1,5])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s0_Y : ∀ i < 55, SliceN true s0_R s0_T (s0_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=0) s0_B s1_B s1_L (by decide +kernel)
 · exact ms (w:=0) s0_B s19_B s19_L (by decide +kernel)
 · exact ms (w:=0) s0_B s1_B s1_L (by decide +kernel)
 · exact ms (w:=2) s0_B s16_B s16_L (by decide +kernel)
 · exact ms (w:=4) s0_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=2) s0_B s17_B s17_L (by decide +kernel)
 · exact ms (w:=8) s0_B s12_B s12_L (by decide +kernel)
 · exact ms (w:=2) s0_B s16_B s16_L (by decide +kernel)
 · exact ms (w:=16) s0_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=1) s0_B s13_B s13_L (by decide +kernel)
 · exact ms (w:=4) s0_B s22_B s22_L (by decide +kernel)
 · exact ms (w:=8) s0_B s22_B s22_L (by decide +kernel)
 · exact ms (w:=0) s0_B s19_B s19_L (by decide +kernel)
 · exact ms (w:=16) s0_B s22_B s22_L (by decide +kernel)
 · exact ms (w:=0) s0_B s19_B s19_L (by decide +kernel)
 · exact ms (w:=32) s0_B s22_B s22_L (by decide +kernel)
 · exact ms (w:=0) s0_B s19_B s19_L (by decide +kernel)
 · exact ms (w:=12) s0_B s24_B s24_L (by decide +kernel)
 · exact ms (w:=4) s0_B s16_B s16_L (by decide +kernel)
 · exact ms (w:=20) s0_B s23_B s23_L (by decide +kernel)
 · exact ms (w:=20) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=4) s0_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=32) s0_B s12_B s12_L (by decide +kernel)
 · exact ms (w:=12) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=32) s0_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=0) s0_B s21_B s21_L (by decide +kernel)
 · exact ms (w:=1) s0_B s16_B s16_L (by decide +kernel)
 · exact ms (w:=2) s0_B s13_B s13_L (by decide +kernel)
 · exact ms (w:=1) s0_B s17_B s17_L (by decide +kernel)
 · exact ms (w:=1) s0_B s16_B s16_L (by decide +kernel)
 · exact ms (w:=1) s0_B s17_B s17_L (by decide +kernel)
 · exact ms (w:=8) s0_B s16_B s16_L (by decide +kernel)
 · exact ms (w:=48) s0_B s24_B s24_L (by decide +kernel)
 · exact ms (w:=8) s0_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=16) s0_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=32) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=2) s0_B s17_B s17_L (by decide +kernel)
 · exact ms (w:=1) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=40) s0_B s23_B s23_L (by decide +kernel)
 · exact ms (w:=40) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=4) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=1) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=8) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=32) s0_B s9_B s9_L (by decide +kernel)
 · exact ms (w:=48) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=2) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=0) s0_B s21_B s21_L (by decide +kernel)
 · exact ms (w:=1) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=2) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=16) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=2) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=48) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=48) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=12) s0_B s10_B s10_L (by decide +kernel)
 · exact ms (w:=12) s0_B s10_B s10_L (by decide +kernel)
def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (N (N (N (
L [(0,[]),(1,[]),(2,[]),(3,[])]) (
L [(12,[(0,0,2)]),(1,[(0,1,2)]),(17,[(1,0,1)]),(11,[(1,0,2)])])) (
L [(15,[(1,0,1)]),(1,[(0,0,1)]),(12,[(0,0,1)]),(14,[(0,0,1)])])) (N (N (
L [(16,[]),(17,[]),(18,[]),(19,[])]) (
L [(14,[(0,0,2)]),(10,[(1,1,2)]),(51,[]),(46,[(0,2,3)])])) (
L [(38,[]),(39,[]),(40,[]),(41,[])]))) (N (N (N (
L [(8,[]),(9,[]),(10,[]),(11,[])]) (
L [(25,[(0,1,2)]),(46,[(0,0,1)]),(10,[(1,0,2)]),(17,[(1,1,2)])])) (
L [(31,[]),(32,[]),(33,[]),(34,[])])) (N (N (
L [(16,[(0,0,1)]),(24,[]),(25,[]),(26,[])]) (
L [(32,[(1,1,2)]),(32,[(1,2,3)]),(53,[]),(54,[])])) (
L [(46,[]),(12,[(0,1,2)]),(1,[(0,0,2)]),(47,[])])))) (N (N (N (N (
L [(4,[]),(5,[]),(6,[]),(7,[])]) (
L [(25,[(0,0,3)]),(16,[(0,0,2)]),(46,[(0,0,2)]),(11,[(1,1,2)])])) (
L [(28,[]),(29,[]),(30,[]),(15,[(1,0,2)])])) (N (N (
L [(20,[]),(21,[]),(22,[]),(23,[])]) (
L [(46,[(0,1,2)]),(25,[(0,0,2)]),(25,[(0,0,1)]),(52,[])])) (
L [(42,[]),(43,[]),(44,[]),(45,[])]))) (N (N (N (
L [(12,[]),(13,[]),(14,[]),(15,[])]) (
L [(13,[(1,0,2)]),(17,[(1,1,3)]),(32,[(1,0,2)]),(17,[(1,2,3)])])) (
L [(35,[]),(36,[]),(15,[(1,1,2)]),(37,[])])) (N (N (
L [(27,[]),(10,[(1,0,1)]),(11,[(1,0,1)]),(13,[(1,0,1)])]) (
L [(17,[(1,0,3)])])) (
L [(48,[]),(49,[]),(50,[]),(13,[(1,1,2)])]))))
def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
def s0_kwT : BTree Nat := N (N (N (N (
L [64723717401,20555043033,48736803609,23674560915]) (
L [63027514044,7823962515,62389824150,41277899196])) (
L [64790842653,8130154917,44499911292,31706092905])) (N (N (
L [8095817958,20571824346,7823188182,62300497443]) (
L [44082960459,57385895292,8129896806])) (
L [32831989542,64740756762,49693080339,8079036645]))) (N (N (N (
L [38055887100,8096592291,12685639932,37734977769]) (
L [26896831059,8079552867,65144540718,12220408410])) (
L [40308197478,50347551546,64490069511,37683601638])) (N (
L [27159135322,55178763417,20503666902,12374020329]) (
L [58008611091,39792236615,21010977957,41365162149])))
def s0_kwAt (i : Nat) : KwD := unpackKw (s0_kwT.get 0 i)
def s0_kcT : BTree Nat := N (N (N (
L [2098176,5246979,8395782,10494982]) (
L [28347426,38801444,40908838,44082216])) (
L [19941377,22034452,25189398,27272217])) (N (
L [13643787,8392718,15732737,17832976]) (
L [28318726,31487004,28315662,34635807]))
def s0_kcAt (i : Nat) : List Nat := unpackKc (s0_kcT.get 0 i)
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | 2 => [0,2,4]
  | 3 => [0,2,3,4,2,3,2]
  | _ => []
def s0_t : FTabs := ⟨93, s0_cutAt, [(7,128),(11,2048),(19,524288),(22,4194304),(35,34359738368),(25,33554432),(37,137438953472),(26,67108864),(38,274877906944),(41,2199023255552),(29,536870912),(60,0x1000000000000000),(58,0x400000000000000),(46,70368744177664),(53,9007199254740992),(15,32768),(51,0x8000000000000),(45,35184372088832),(57,0x200000000000000),(43,8796093022208),(23,8388608),(30,1073741824),(54,0x40000000000000)], 43, s0_kwAt, 20, s0_kcAt, 4, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 43 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 43)) 20 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s0_st6 (_ : Nat) : List Nat := []
lemma s0_I6 : LevelNF true s0_T 6 0 s0_st6 := by intro j hj; omega
def s0_stT7 : BTree (Nat × Nat) := 
L [(0x400e003002001,5),(0x400f003002001,5),(5066687036592144,20491)]
def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stT7.get (0,0) i)
def s0_hT7 : BTree (List Nat) := 
L [[86068],[86067,79874],[24,46665893528003,98966784011145,99937446637712]]
def s0_h7 (i : Nat) : List Nat := s0_hT7.get [] i
def s0_k7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 0 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxHeartbeats 0 in
lemma s0_C7 : sp s0_k7 3 0 := D (by decide +kernel)
lemma s0_I7 : LevelNF true s0_T 7 3 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
def s0_stT8 : BTree (Nat × Nat) := N (N (N (N (N (N (
L [(0x4003002001013,81925),(0x5004003001013,20),(0x4003002001015,81925),(0x4016002001006,81925)]) (
L [(0x4003002001086,81925),(844562386415632,335564804),(0x4003002001087,956383237),(0x4088003002001,81925)])) (
L [(0x400300200104d,81925),(0x4e003002001007,81925),(0x404f003002001,81925),(0x4003050002001,81925)])) (N (
L [(0x402300d002001,81925),(0x400300d002032,81925),(0x4003002001033,81925),(0x4003034002001,81925)]) (
L [(0x400300200106b,81925),(0x400300200106c,81925),(0x400306d00105a,81925),(0x406e00200105a,81925)]))) (N (N (N (
L [(0x4023002001006,81925),(0x4024003002001,81925),(0x4003002001025,81925),(0x4003002001026,81925)]) (
L [(0x4003002001094,81925),(0x4b003002001095,81925),(0x4096003002001,233477),(0xb004012002001,233477)])) (
L [(0x400305e00105d,81925),(0x400305f00105c,81925),(0x4061003002060,81925),(0x4061003002001,167941)])) (N (
L [(0x400303f001035,81925),(0x4003002001040,81925),(0x4003002001035,139269),(0x41003002001035,20484)]) (
L [(844562385932304,335564811),(5066687036592144,83902467),(0x400300200107b,81925),(844562386370656,335564804)])))) (N (N (N (N (
L [(0x400300200101b,81925),(0x400300100601c,81925),(0x400300200101d,81925),(0x401e003002001,81925)]) (
L [(0x400300200108d,81925),(5066687037104144,20484),(0x408f003002001,81925),(0x4012002001010,20491)])) (
L [(0x4003002001054,81925),(5066688445812752,83902467),(0x4003002056001,81925),(0x4057003002001,81925)])) (N (
L [(0x4003002037001,81925),(0x4003038001035,81925),(845661914271797,956321796),(0x400300200103a,81925)]) (
L [(0x4003002001073,81925),(0x4003002001074,81925),(0xb002001075011,81925),(0x4003002076001,81925)]))) (N (N (
L [(0x400302b002001,81925),(0x400302c002001,81925),(0x400302d002001,81925),(0x400300d00102e,81925)]) (
L [(0x4065003002001,81925),(0x4003002001010,82011),(0x4003002001066,81925),(0x4e00300200105d,81925)])) (N (
L [(0x4046003002001,81925),(0x4003002047001,81925),(0x4003002001048,81925),(0x4003002001035,81993)]) (
L [(0x4009003002001,167941),(0x400300200105d,167941),(0x4003002001080,20),(0x4003002001081,81925)]))))) (N (N (N (N (N (
L [(844562385887255,20484),(0x4003002018001,81925),(0x4003002001019,81925),(0x400300201a001,81925)]) (
L [(0x4089003002001,81925),(0x408a003002001,81925),(0x900300208b001,335564804),(0x408c003002001,81925)])) (
L [(0x4003002051001,81925),(0x4003052002001,81925),(0x4003002001007,167941),(0x4003002001053,81925)])) (N (
L [(0x36003002001035,20484),(844562386079767,20484),(0x4003002001035,167941),(844562386034741,20484)]) (
L [(0x406f003002001,81925),(0x4003002001070,81925),(0x4003002001071,81925),(0x4072003002001,81925)]))) (N (N (N (
L [(0x4003027002001,81925),(0x4003002001028,81925),(0x400300d002001,167941),(845318316888106,20484)]) (
L [(0x4b003012002001,233476),(0x97004003002001,81925),(0x98004003002001,81925)])) (
L [(0x4003002001062,81925),(0x4016002001063,81925),(0x4064003002001,81925),(0xc004016002001,81925)])) (N (
L [(0x4042003002001,81925),(0x4043003002035,81925),(0x4003002001044,81925),(0x4003002001045,81925)]) (
L [(0xb012002001011,81925),(0x407d003002001,81925),(0x400300200107e,81925),(844562386382865,335564804)])))) (N (N (N (N (
L [(0x400300200101f,81925),(0x4003001006020,81925),(0x4003002001021,81925),(0x4003002001006,139269)]) (
L [(0x4003002001090,81925),(854389287817232,335564804),(0x4003002001092,81925),(0x4093003002001,81925)])) (
L [(844563845484551,335564804),(0x4003002001059,81925),(0x400300200105a,82011),(844562386239504,335564804)])) (N (
L [(0x400300200103b,81925),(0x403c003002001,81925),(0x403d003002035,81925),(0x400300203e001,81925)]) (
L [(0x4003002001011,82039),(0x4003002001078,81925),(0xb003002001011,2030125061),(0x400300200107a,81925)]))) (N (N (
L [(0x400300200102f,81925),(0x4003030002001,81925),(0x4003031002001,81925),(0x400300d002001,139269)]) (
L [(0x4067003002001,81925),(0x4068003002001,81925),(0x4069003002001,81925),(0x406a003002001,81925)])) (N (
L [(0x4023002001035,81925),(844562385932362,335564804),(0x4b00300200104a,335564804),(0x400300200104c,5)]) (
L [(0x4082003002001,81925),(0x4003083002001,81925),(0x4003002084001,81925),(0x4085003002001,81925)])))))
def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
def s0_hT8 : BTree (List Nat) := N (N (N (N (N (N (
L [[0x32030038015001,22479858836423,22482006328265,83575768623115,61587683559437],[922943512,61576946200578,57421],[249880],[838877239,75249974569921]]) (
L [[372791,2562],[114712,85773718145035],[249906,17872432676868,94851131595782],[1560645719,0xa9000012800]])) (
L [[184381],[77879,47211354272193,0x7470c00053c2,0x74030000a80b],[86071,75791],[1225027651,47072841578496]])) (N (
L [[229424,59663538225934],[229428],[229424],[229436,53261]]) (
L [[204821],[225336],[249901],[204821]]))) (N (N (N (
L [[360498,69634],[6756843489787991,0x64730001b286],[372791],[225336]]) (
L [[229397],[225328,40139690633730],[258069,35471061211398],[204821,60350733015948]])) (
L [[245781],[196671],[86040],[352485427,58138824849537,61442321]])) (N (
L [[196632],[225331],[32792,47109],[32792,94211]]) (
L [[249880,98961415246339,0xea724600016bcb],[98365,58284853733830,0xea72864001680c],[213013],[221247,46182709600259,43022]])))) (N (N (N (N (
L [[204821],[86040],[254007,102412],[1459920917]]) (
L [[176180,112657],[360472,59863254227395],[249877,163843],[1510060056,0x6c2343a9cb8c]])) (
L [[225343],[229400,46666967212545,98974300165135],[196629,124947],[344112,9215926082183,0xaf44002280a]])) (N (
L [[204821,84527103878016,37600291199176],[360472,7572027349441,102609],[196629,102404],[254002]]) (
L [[86072],[249880],[249908,40621800723395],[352344,12291]]))) (N (N (
L [[274493,18636936937476,18893],[0x38030032015043,9766755709826],[217151],[213042]]) (
L [[81981,49155],[184344,95589865890241],[249906],[86072]])) (N (
L [[213013],[360496],[258098,108546],[188440,18436]]) (
L [[788541491,86726127171714],[106559,43008],[229397,95179717013504,8802535559748,92367566755847,9428526965324],[254015]]))))) (N (N (N (N (N (
L [[204821],[1023713323,0x64014000a802,35951023762119],[245781],[356373,0xc320000c003,15048]]) (
L [[360509,49155],[327701,22954452715650,18366353995781],[258110,50862076536835],[217140]])) (
L [[290877,83977348057728],[1157886000,0xe7300001a86],[196658,18074296130497],[721535029,20551418527940]])) (N (
L [[20536,86798067868101],[225304,23032835887559],[32818,58207544322498],[196664,46663745936321,16837]]) (
L [[245781],[249906],[213013,126981],[204821]]))) (N (N (N (
L [[1006907440],[225343],[553660468,98315],[229424]]) (
L [[229424,93410170065870],[204821],[229424]])) (
L [[654397491,37388764086277],[100905005,0xea70808000bbc0,47496],[1275293717,37607807390594],[200752,0x6c2200002388]])) (N (
L [[196664,0xaa140000a82,20289425508747],[196664,0xaa4400053c2],[16434,45060],[376887]]) (
L [[1409359928,0xea72a280013187],[344120,94560147480577,4747],[16429,45056],[28733,98961415285248,92171]])))) (N (N (N (N (
L [[98325,98309],[98325],[360498,108546],[204821,92913027546116]]) (
L [[36909,108555],[188440,98961415252994,92180],[204821],[229397]])) (
L [[225372,46181635863041],[376887],[184381],[114712,85773718145035,79892]])) (N (
L [[36920,92162],[249877,49155],[249877],[360504,49154]]) (
L [[180285,62053687495616],[208951],[204861,95663954160580,98983963825173],[245805]]))) (N (N (
L [[249906],[274480,35680440936458,35790],[258096,126990],[258096,67598]]) (
L [[1325719639,47072841572352],[204848,4363],[204821,62539018802050,22008486179023,163986],[217151,4363]])) (N (
L [[16434,112644],[176189,18628346918917,43461],[98360,20620138045955,62132070664197],[229397,8866980472832,8802535489604,17600776067079,18500571636300]]) (
L [[196669,40975],[1443188803,82257213663232],[229397,2567],[196664,0xaa140000a82,20289425508363,172436]])))))
def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
def s0_k8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 3 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxHeartbeats 0 in
lemma s0_c8_0 : sp s0_k8 32 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c8_1 : sp s0_k8 32 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c8_2 : sp s0_k8 32 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c8_3 : sp s0_k8 32 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c8_4 : sp s0_k8 23 128 := D (by decide +kernel)
lemma s0_C8 : sp s0_k8 151 0 := (rs s0_c8_0 (rs s0_c8_1 (rs s0_c8_2 (rs s0_c8_3 s0_c8_4))))
lemma s0_I8 : LevelNF true s0_T 8 151 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
def s0_stT9 : BTree (Nat × Nat) := N (N (N (N (N (N (
L [(0x4003002006035,81925),(0x4003002001035,81925),(0x99003002001006,335564804),(844562385887386,335564804)]) (
L [(0x4003002001087,81925),(0x4009003002001,2030125061),(0x9003002001010,335564804),(0x4003002001010,335564812)])) (
L [(844562386079903,335564804),(0x40030ac002001,81925),(0x400300200104a,81925),(0x4061002001007,81925)])) (N (N (
L [(845662098825217,335564804),(0x400300d002001,336199685),(845318316888225,335564804),(0x4003002001006,81925)]) (
L [(0x40030020010c9,81925),(0x40030020010ca,81925),(0x4003002001020,81925),(0x40030020cb001,81925)])) (
L [(844562386268250,335564804),(0x400300200105a,335564812),(844562386608144,335564804),(844562386554970,335564804)]))) (N (N (N (
L [(845661914271750,335564804),(0x4003002001006,336199685),(844562385887393,335564804),(0x400300d001035,81925)]) (
L [(844562386554973,335564804),(0x4b00300200105d,335564804),(844562386555041,335564804),(0x4003002001095,81925)])) (
L [(0x61003002001010,335564804),(0x40030020010b1,81925),(0x400300200105c,81925),(0x4003002001063,2986426373)])) (N (
L [(844562386550800,335564804),(844563795152949,335564804),(844562386079834,335564804),(855076482584629,335564804)]) (
L [(844562503307281,335564804),(0xb003002001011,81925),(845661914271761,335564804),(844562385932449,335564804)])))) (N (N (N (N (
L [(0x9003002001006,335564804),(844562385887325,335564804),(855076482584582,335564804),(0x4003002001006,335564811)]) (
L [(844562386554896,335564804),(844562386649104,20484),(844562386444304,335564804),(0x4003002001010,335564811)])) (
L [(844562385891345,335564804),(844563962925063,335564804),(0x4003002001007,336261125),(844563795152912,335564804)])) (N (N (
L [(855901116305461,335564804),(844562386550837,335564804),(0x40030010a8035,81925),(0x61003002001035,335564804)]) (
L [(0x5004023002001,20),(0x4043003002001,81925),(0x4003002001032,81925),(0x4b003012002001,335564804)])) (
L [(844562386612314,335564804),(0x40030020b8001,81925),(0x40030020010b9,81925),(844562386341905,335564804)]))) (N (N (N (
L [(845321001246721,335564804),(845318316888227,335564804),(855076667138049,335564804),(0x400300d002001,335564811)]) (
L [(0x40030020010c3,81925),(0x40030020c4001,81925),(0x40030020010c5,81925),(0x403d003002001,81925)])) (
L [(0x6100300200105a,335564804),(0x5004016002001,20),(0x4003002001017,5),(0x4061003002001,956383237)])) (N (
L [(0x4003002001035,336191493),(844562386550943,335564804),(845661914271797,335564804),(0x4003002001035,336199685)]) (
L [(0xc003002001063,81925),(0x4003002001063,2030125061),(844563962925149,335564804),(844562503307363,335564804)]))))) (N (N (N (N (N (
L [(845318316888070,335564804),(0x400300d001006,81925),(0x61003002001006,335564804),(844562385887249,335564804)]) (
L [(0x4009003002001,956383237),(0x900300200109c,335564804),(0x40030020be001,81925),(0x40030020010bf,81925)])) (
L [(844563795152989,335564804),(0x4003002001007,336252933),(844565288325137,335564804),(844563795152903,335564804)])) (N (N (
L [(0x400300d002001,81925),(0xa4003002001035,335564804),(855763677351989,335564804),(0x4003002001035,335564966)]) (
L [(0x40030020010cc,81925),(0x40030020cd001,81925),(0x40030020010ce,81925),(0x5004003002001,34)])) (
L [(0x900300200105a,335564804),(844562385932378,335564804),(844562386370650,20484),(0x400300200105a,335564811)]))) (N (N (N (
L [(845318316888071,335564804),(845318316888154,335564804),(845318316888163,335564804),(845318316888080,335564804)]) (
L [(0x400300200101c,81925),(0x4003012002001,233477),(0xb004003002001,956383237),(0x400300208b001,81925)])) (
L [(0x4061003002001,336261125),(0x4003002001010,335564810),(0x400300200105d,336252933),(0x4061003002001,2986426373)])) (N (
L [(0x4003002001035,335564811),(844562386079900,335564804),(844562386550940,335564804),(855213921538101,335564804)]) (
L [(0x40030bc002001,81925),(0x4003002001060,81925),(0x5004003002001,41),(0x400300200102a,5)])))) (N (N (N (N (
L [(844562385887388,335564804),(855213921538054,335564804),(0x4003002001006,336191493),(844562385887391,335564804)]) (
L [(844562386612240,335564804),(845661914271760,20484),(0x40030020c1001,81925),(0x40030020010c2,81925)])) (
L [(844562386583645,335564804),(0x4b003002001007,335564804),(844563795153057,335564804),(0x400300200105a,335564810)])) (N (N (
L [(844562386341941,335564804),(0x4003002001035,335564812),(844562386554933,335564804),(844562503307317,335564804)]) (
L [(0x40030020cf001,81925),(0x40030020010d0,81925),(0x40030020d1001,81925),(0x40030020010d2,81925)])) (
L [(844562386624529,335564804),(0x4003002001011,2030125061),(844562385932304,335564804),(844562386628701,335564804)]))) (N (N (N (
L [(845318316888220,335564804),(855214106091521,335564804),(0x400300d002001,336191493),(845318316888223,335564804)]) (
L [(0x400300200102e,81925),(0x40c6003002001,81925),(0x40030020010c7,81925),(0x40030020010c8,81925)])) (
L [(0x6100300200109c,335564804),(0x40030020b3001,81925),(0x40030020010b4,81925),(844562386604122,335564804)])) (N (
L [(844562386079905,335564804),(844562386550945,335564804),(0xaa003002001035,335564804),(0x4003002001035,2868985861)]) (
L [(844562386268253,335564804),(845661914271843,335564804),(844562386268321,335564804),(0x40030020010bd,81925)])))))
def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
def s0_hT9 : BTree (List Nat) := N (N (N (N (N (N (
L [[486744085,4947802327488,8880918629254,0xc1480002051,16468],[402882561,5430986166721,26872536652226,31271656909763,35670777166788,7634304404421,6611028416587,9432821932048,47124],[98325,5500779366402,49415766706630,51359218973397,51416],[1459716117,3033320675840]]) (
L [[167890962,31271656885184,35670777166788,0x4e429240008bc5,0xee6a9280004049,0xee72550001704a,0x5cd500004014],[381017,81363860465664,22954452715650,49347026757765,58145267308679,9771050604684,62515477],[364568,9278203108289,24742295380995,58151709759629,35096],[114712,0xee6ae3c3b92404,19808389279887,20573967169552,92377]])) (
L [[258098,2199085173248,0xec3c80c0006b00,9830168333315,40073118624195,54217],[1057083419,2337535953024,0x8600c0001b81,2821813999940,28806345679564,33205465936589],[50335771,26872536650177,31271656909763,0xec4ad300007bc4,0x4e28d34000394c,0xec52148000494d,20429011957778],[17002514,85775927575554,55310]])) (N (N (
L [[229424,22542197568258,64330081876744,4412066878221,4687956824589,36027259443982,35089],[1057239092,93133144705040,108753],[249904,4400255730690,0xcf100005202,40358734002628,36031554480339,35093],[5086080225281,5430986152897,26872536652226,35670777164228,7084548590533,55062554483534]]) (
L [[486711314,22471268895680],[16949266,64253784497089,61840326],[486711314,22471268895680,61548678],[218144810,64534031112390,24952686252231,0xb602c001280b]])) (
L [[386105389,2199085492736,0xed728200001b00,0xed7a8240001c08,46670188435465],[176178,82396800127426,6601427002372,86798067847684,47161962267077,98977521389715,46962246268948,36036923189465,35098],[360472,2199085527552,7168],[939728941,6597132048896,21504]]))) (N (N (N (
L [[3299474493527,0xeaea8081388982,39586713570050,92364345491780,22411139353224,0xaa300002a4a,0x6ca38000e98d,78017007204819,0x6475800123d4],[204821,29690035200515,34089155457540,26943403591685,117765],[839000119,3298596473344,82403242651650,9291088026121],[922787864,3162169674624,8881992373249,0xc1480002051,12371]]) (
L [[229424,4398109116928,21504],[229424,4401330352643,26942329875459,31341450128388,5242007616517,23058],[204848,4398109137408,0x4e40f080005400,35747012817346,35852],[922750994,64253784497089,34020435980740,38419556237765,0x8e0343aebbc6,0xeeea348002b00e]])) (
L [[323608,60476360810497,0xecdae3800051c7,37684043165838],[922750994,29069412408257,34020435980740,38419556237765,0xece8f28000e9c6,0x4e28138002500d,60238],[167890962,31271656885184,35670777166788,17670569233349,0xecda928000aa49,0xecea334001704a,46200963219476],[385900589,64322566087681,59375837512194,35739496765890,0xed090180008c05,35740570355718,2486848177164,39605029316885,27513560619157,26904]])) (N (
L [[360508,0xe7283ac3a00,93130],[402911288,0xeb068040001bc0,0x84f0c00091c3,7567732396423,6822555558862],[249906,0x6e02c3abea00],[229400,5499705624578,0x7e0140009202]]) (
L [[348221,40133248243712,83982779150983,26954141014152],[1023643666,0xedb2e1c000a806,0xede29283b7494a,0xee02344000188c],[302334008,62053707998144,5499768023554,0x4e2ca200001403,0xedeaa300013188,62392854],[249901,4398108920320,0xee1af040006c00,26942329926081,51615843249156,76231]])))) (N (N (N (N (
L [[98325,49415807716355,51359219022278,51416],[356373,9834462865920,40074192368586,52792664320397,60371],[939827224,39584566160321,53702],[204821,24741159113730,29690035200515,2203379731460,0xeaaf0280005a04,0xeaab03c000090a,6415]]) (
L [[184344,61574861093376],[704647195,0xe0403b8da00,77840],[360472,2199085814272,5500779371520,35747012827651,0xeeaa4600008c0c],[368664,47211374744001,24741159113730,24743369171972,0x4e28e3c3b78b8e,0xeeba454001b08f,35098]])) (
L [[290877,3298596882944,22472342637505,26948772336583,37262],[1023701040,3024792728065,18075369872322,0x8cf1800151c6,0xec928440004bcd,60491393186257],[16439,0x9070c00033c3,34089155457540,2204453995525,4694399283717,0xee5c0005c14,118935],[402874413,0xeca6804001c3c0,7697655138305,0x84f0c00091c3,84537841308039,0xecaa260000d3ce]])) (N (N (
L [[229400,2203318247938,129029],[0x1032030015003001,10,84598032271872,62609885845956,9836548960710,0xcf2800029c9,20284056814539,0xa74800173cc,20293720533971,58325],[922787864,2611401566720,81449759804289,83650930597969,57427],[86040,0xea8f00c00051c1,49415746304965,22484153876934,9773198088334,17823040544785,0xeb824600004ad7,51359280671512,85790898090200]]) (
L [[233499,0xeb625003ab8840,0xec00d003b10a40],[872456219,6742086789824,0xba020000eb87,0xeef87300027809,28809566905039,33208687162064],[4153,64253784497089,24672439636930,38419556237765,0xa02c3ada9c6,0x4e28038001800b,0xa044000b80e,98321],[229424,4413141568014,26954141035534,31353261288463,5242007616528,0xef0484c0005a12,38508676809240,62655003]])) (
L [[229397,6597132063232,26942329871360,0x4e3471c0006c04,48071],[1006673977,2411624196801,4611721159366,35951023774407,64127082989770,64130304268875,88654],[1476399131,35666482174913,29621315723715,34020435980740,63784559372742,0xed48138d852],[249908,4398108813824,5500779391744,26948772321795,0xedb28580006c0a]]))) (N (N (N (
L [[249904,0xcf3c0005c0d,22009559972303,90936289300691,13270],[245816,72573136178178,99183679853268,18308371861525],[229424,39596377247757,25028921921806,28878286381839],[1443948068931,2340757255042,6745246147465,9702331130762,0xeb2a43c138908f,0x66040000540f,0x70144000b011,71151502082261,73351599022298]]) (
L [[452988946,64253784497089,34020435980740,0x60034000480d],[453025834,64534031112390,28802050712264,83575789131788],[956305426,64253784497089,38419556237765,0x6a038000b80e],[168005659,6742086732480,60295]])) (
L [[110613,22471268895680,6600353203203,40067749925379,0x640280009bc4,99185827338966,33560],[8234,0xeb88d003a9e840,0xed0a108000e800,0xed2c9083b46942,0xec6e1183b4fb42,63778178945606],[172050,0xeb8a9143aa0845,20485],[1342287893,2342904718212,36030480667526,31633570089237]])) (N (
L [[225304,0xebdf014000f1c1,24744380336133,0xebe2440000abc7,6751688648720],[221236,6597131614720,0xebf880c0006b00,46663807796227,40073118690243,54217],[196664,0xec02808000cbc0,5499705624578,5500779386883,0xec0a82000151c5,22411139352584,9846212536972,20293720490964,0xebb266c0002198],[258072,26943403591685,0x64018001cc05]]) (
L [[168017977,0xa02c3b8e403,47118],[4141,0x6cf04138a1c1,59375837815298,0xee4101800291c2,81377819109389,0xce44138f891,0x762540002b95],[258096,46185993277953,59391943944721,53713],[302342229,7630071867905,2893734224322,0xa0200005187,75784]]))))) (N (N (N (N (N (
L [[0x103203001501d001,10,66455016672258,68655052239812,62609885823429,7368016464326,7370163886287,74992276478161,79392470538451,51413],[922787864,0xea6b0040000b80,81449759804289,83650930597969,57427],[86040,49415807683587,0xea8046000141c6,51359280401176,51416],[1023713323,40073180097024,64197950007756,0x64044000a80e,60370]]) (
L [[1342541845,19930858249090,0x4e2ee183b76384,33280627845254,0xee8a4540008914],[134582323,0xaf003ba49c0,24742295405571,86733643364489,30999],[1057005610,2961379956929,4611721140422,27152783268551,6608880953544,81998462390607],[922750994,22472342639553,34020435980740,38419556237765,6679747894214,0x7a038000234d]])) (
L [[229397,0x4e2ca1c0009201,40152575584647],[151607,47211374746049,0x8870c00133c3,0xe0383b1a405,0x4e2e240001300e,0xec6a45c0002390,0x7425c0009017],[176189,0xec4aa1c3b1e201,17603997282695,18640158107659,90576],[299079,0xec7a80400093c0,0xc7080001bc2,22410065611399,46188078309384,0xef340009189,8595]])) (N (N (
L [[4605010477066,3167538387136,4616016108105,31556198492364,35955318749389,70733816432846],[249880,5500779366402,0x66f14000a1c5],[249880,2202244504066,0x7c71400183c5],[229400,29691108919299,129029]]) (
L [[285216786,64253784497089,34020435980740,98970005161997],[234922011,64534031112390,28802050712264,0xb8030001300c],[251662354,64253784497089,38419556237765,0x7c038000b80e],[172050,0xeb5a5003ab6840,0xec3ed003afca40]])) (
L [[229397,0x4e32e24000dc03,6885906364553],[184381,94565578148352],[50442282,0xc0343b16a00,88077],[204821,24741159113730,29690035200515,6601427026948,36036923120132,35098]]))) (N (N (N (
L [[249904,0xcf103ac0402,0xeb4c000f9c4,118995],[50581560,0x6e02c3ac2402,99183679810260],[229428,0xeb1880c3ac4402,9830168036355,0xab48000f1c3,121042],[16990268,0xe03c3aca402,0xeb4c0004810,20568598472915,92372]]) (
L [[118802,22471268895680,34020435980740,38419556237765,17601911236742,0x4e28028000a809,17613660975114,43028],[172059,46179550153280,0x6000c0018140,0xa810c0028243,0xeeec2143b82384,0xeec0a1c3bbc986,0xa0520000a808,0xeefa73c002a348,62654610],[204821,4691240675600,0xeefc44c0005c11,28884728833045,33283849089814,37682969346839,24215088277784,29464],[956342314,64534031112390,24952686252231,0xeed092c3ba494b,75787]])) (
L [[1325711381,9760313198721,22957673941125,0xed204543b44914],[360472,9278203108289,2203380392964,18628346929668,0x6271800269c5,99934225396684,93210516171033,37411312724185,33562],[86076,4403477406725,0xece24400005205,0xed3a45c000ec10,0xc25c0009017],[453308494,46179488374784,22958747682950,9766755637384,62195989]])) (N (
L [[86066,4400194056641,0xeba70100005a02,24743306594308,9773198187461,63787842316559,8952859334799,0xebb435c0002b93,20573967106265],[32818,2199085050368,9830106430208,58215060482499,31347892656585,31755],[221236,6597131573760,0x6000c0007b00,98313],[258109,0xebca808000abc0,5499705624578,0xebd28200012b87,22411139352584]]) (
L [[872456219,0xed76b1000018c0,6740951174022,0x4e3a5240021808,27157078219337,31556198492364,30925],[50335801,5430986166721,35670777158082,0xecf271c0008bc5,0x60d2c000294b,50936227031886,0x600440002811],[65593,0xeb929003ac4940,0xec921040001800,0xed809043b3e941,0xee225143b71b41,6602500909893],[233499,0xeb9a9143ac6945,6149]])))) (N (N (N (N (
L [[360498,2199084780032,0xa70c0007b00,58215060542403,31347892656585,31755],[1006936085,0xeaba80800023c0,57662083435266],[98325,24741159113730,34089155457540,2204453506053,0x6e0180005a05,6889189092368,112667],[360498,2199084812800,0xeae080c0006b00,0xa70c3ab8c03,40073118684099,26948772352969,27658]]) (
L [[184344,2199085847040,0xc7080005c00,0xeeca720000abc2,35747012916168,35852],[402825243,22410065666054,0xecaa1343baaa8c,0xeeba7483b7ab4d],[352362523,2411624196801,27152783268550,31551903525064,63784559343817,79890],[838873115,22471268895680,29621315723715,34020435980740,21999896252806,114706]])) (
L [[1157886000,3298596934144,23049],[290864,0xc7043b163c1,3026940260867,31341450125828,0x70f1800151c6,9223462763150,0x640443b2ba90,51084341127185,0x6476c000dbd8],[906268717,84043982117824,7697717213697,81783693556359,33297],[249906,0xecd24643b1e404,99189048561689]])) (N (N (
L [[249880,86798129285632,127429],[1057169432,0xea9f01000051c1,0x807140013bc5,22483080074183,20573967095951],[229400,0x7e0143aa5a00],[196669,0xeb228040001bc0,0x82f1000091c4,2893734259141,0xa0280005187,0xeb9d03c3ae520f,0xe73c00033cf,20289425523664,46206331918547]]) (
L [[704684059,64534031112390,28802050712264,0x64030001300c],[301994041,64253784497089,38419556237765,0xee1cd383b3204e,47118],[704684089,64534031112390,24952686252231,0xb802c001280b],[301994011,64253784497089,34020435980740,19805188464653]])) (
L [[213053,2199085576704,3230889175808,0x70f1000051c1,0xa2f1400049c5,26399016577991,0xedc282c0006c0a,0x7302c00161cb,15059],[1023565869,58207544379841,0xedd101800291c2,28868622700550,6752762442382,40567102196114],[1023508525,2199085607424,7630009428992,22478785122755,84470195606473,0x6ca4c0013391,0xedea2603b78996],[258108,4398108889600,21504]]))) (N (N (N (
L [[134352948,22542197515266,0x600480018003,35093],[249904,22542197521154,4412066831117,4687956824589,0x6803c0005b0e,33277406638864,106515],[1476669488,0xeb4a4400002b87,48602923684880],[229428,21992441734146,0xeb6080c0006902,9830168103939,40357660258755,36031554441426,35093]]) (
L [[50565147,22471268895680,61663622],[486772763,22954452715650],[17010715,64253784497089],[16949266,64253784497089]])) (
L [[110644,47211374756289,0xed6100c0005a02,33263447986179,0x6c238000438e,33560],[939565098,2961379956929,4611721140422,27152783268551,6608880953544,102415],[922750994,22472342641601,34020435980740,38419556237765,0x7e0340001bc6,114702],[204821,2199085486592,6912]])) (N (
L [[16439,2199085140480,0x640100001300,102410],[221232,4398108408320,84597970836480,40074192443844,35747012897738,35852],[249906,2202306386435,0x7e0140006c03],[229400,0xec2f018001b804,26944477333510]]) (
L [[352319,3298597358080,22472342637505,24748675339207,37263],[1409359928,5499768105474,2894807962627,0xaa300005188],[73783,2199085746688,0x4e40f080001300,29691108929986,0x6cf2000021c8,5129],[922750994,7628935664065,34020435980740,38419556237765,0x4e26134000e9c6,0xae038000eb4d]])))))
def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
def s0_k9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 151 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxHeartbeats 0 in
lemma s0_c9_0 : sp s0_k9 32 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c9_1 : sp s0_k9 32 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c9_2 : sp s0_k9 32 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c9_3 : sp s0_k9 32 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c9_4 : sp s0_k9 32 128 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c9_5 : sp s0_k9 16 160 := D (by decide +kernel)
lemma s0_C9 : sp s0_k9 176 0 := (rs s0_c9_0 (rs s0_c9_1 (rs s0_c9_2 (rs s0_c9_3 (rs s0_c9_4 s0_c9_5)))))
lemma s0_I9 : LevelNF true s0_T 9 176 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
def s0_stT10 : BTree (Nat × Nat) := N (N (N (
L [(0x4003002001006,81925),(0x400300d002001,81925),(0x4003002001035,81925),(0x4003002001007,81925)]) (
L [(0x400300200109f,81925),(0x4003012002001,81925),(0x5004003002001,82080),(0x40030020010a1,81925)])) (
L [(0x4009003002001,81925),(0x4003002001010,81925),(0x400300200105d,81925),(0x400309b002001,81925)])) (N (
L [(0x4061003002001,81925),(0x400300200105a,81925),(0x4003002001011,81925),(0x4003002001063,81925)]) (
L [(0xb004003002001,81925),(0x400300200109c,81925),(0x400309d002001,81925),(0x5004003002001,82078)]))
def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
def s0_hT10 : BTree (List Nat) := N (N (N (
L [[12289,0xea6af003a98b80,0xea6ef043a99b81,0xea7ad083a9c942,24191403298818,0xea7ed0c3a9d943,28590523572227,0xea7cd103a9d144,32989643829252,0xea80d143a9e145,37388764086277,0xea8a6183aa0946,0xea62b183aa39c6,0xea9251c3a99b86,0xeaa65203aa7b47,0xea945243aabb48,0xeaa85283aa8349,0xeaa252c3aac34a,0xea965303aaab4b,0xeaa45343aa6b4c,0xea985383aab34d,0xeab213c3aa734e,0xeac493c3aae94f,0xeaca1403ab234f,0xeade9403ab4950,0xeae21443ab8350,0xeaf29443abb151,0xeae41483abe351,0xeaf69483aba952,0xeace14c3abd352,0xeada94c3ab5953,0xeab41503ab7353,0xeac29503aaf154,61545300],[118794,0xea8a2003aa0840,0xeafaa003aa38c0,0xea6ee043abfbc0,0xeb021083abfbc1,0xeb1210c3ac4242,0xeb041103ac7243,0xeb141143ac3a44,0xea6ae183ac6a45,0xeb1611c3abebc6,0xeb061203ac8247,0xeb181243ac3248,0xeb081283ac7a49,0xeb2212c3ac2a4a,4409919324747,0xeb26130000580b,26401225617996,0xeb24134000680c,30800345872973,0xeb28138000780d,35199466121806,0xeb3213c000880e,0xeb4493c3ace94f,0xeb4a1403ad234f,0xeb5e9403ad4950,0xeb621443ad8350,0xeb729443adb151,0xeb641483ade351,0xeb769483ada952,0xeb4e14c3add352,0xeb5a94c3ad5953,0xeb341503ad7353,0xeb429503acf154,61676372],[118785,0xeb7af003a98b80,0xeb827043abe981,0xeb92d083ae2942,24191403298818,0xeba2d0c3ae6943,28590523572227,0xeb94d103ae3144,32989643829252,0xeba4d143ae7145,37388764086277,0xeafa6183a988c6,0xebb2e183aeab46,0xebba51c3aedbc6,0xebca5203af0b47,0xebbc5243af4b48,0xebcc5283af1349,0xebda12c3af534a,0xebea1303afa24b,0xebdc1343afd24c,0xebec1383af9a4d,0xebfa13c3afca4e,0xec0c93c3b0094f,0xec1a1403b0634f,0xec2e9403b08950,0xec321443b0c350,0xec429443b0f151,0xec341483b14351,0xec4e9483b0e952,0xec5214c3b11352,0xec6294c3b16953,0xebfc1503b19353,0xec0a9503b01154,61889364],[73755,0xec78f043b1a9c1,31271656909763,0xeb025180007bc4,2205527554886,0xec86d203b1e987,0xec8a5240000848,2208748954441,0xeca2d303b2684c,0xecb25343b2a84d,0xecc4d343b2fa4d,0xecd69483b32852]]) (
L [[53290,0xef84f003bde9c0,0xef98f043be39c1,0xefa30083be8202,24672439636930,0xeb5a5183ab6846,0xec2ad183b18a46,59381144129543,59385439096843],[704716827,0xeb625003ab8840,0xec38d003b0ca40,0xefb4a043bea981,0xeeeed0c3b92843,0xedf8d103b33044,0xefb06183bb2a85,0xeed0a1c3beda86,0xedf2d203b33848,0xeeecd243b94049,34030099655628,0xefba1483bc41cf,62663060],[172050,0xeb6a5003aba840,0xec40d003b0ea40,0x72024001c804],[110634,0xefccf003bf09c0,0xefe0f043bf59c1,29621315723715,0xeb725183abc846,0xec4ad183b10a46,0xeef2d203b94848,0xecd21300009008,39595365886796]])) (
L [[110610,0xebced003aa8840,0xee5a208000e800,0xecb41103b99b82,0xed6e9103b41144,0xee6a5143b74344,0xee262183b9ca45,0xee7e9243b8c049,0xed82928000e809,31559419750730,35958539974864,0xee8a9503ba0954],[110634,0xeea0f043ba59c1,26872536652226,0xeb1a5180006bc3,2205527542598,2825076836679,0xeea2d203b9e948,0xeeaae280000808,0xeeb292c3b9c94b,0xed0a5303b2e84c,0xedd2d303b5ca4c,0xeec2d3c3bae94f,62597265],[73755,0xeee0f003bb49c0,31271656909763,0xeaaa1180007bc4,63778178685766,0xeee2d203b90848,0xed125243b30849,0xeddad243b5fa49,0xec821303bac28b,0xee32134000eb4c,63785695615565,0xeef69483bba852],[956411922,0xeb325003aac840,0xebfed003afea40]])) (N (
L [[110610,0xebba9003aa4840,0xec7a2040005000,0xecde9103b23044,0xece29140005004,0xecee21c0005145,0xed001243b3cb87,0xed0e9243b40949,0xed1a5283b45349,31559481854538,0xed3044400078d0,35958602124049,0xed429503b4e954],[110634,0xed54f003b529c0,26872536652226,0xeb0a5180006bc3,6603574069830,0xed5a91c3b48947,0xed6a5203b58848,0xed7ad203b5d248,7227418478923,0xed8ad303b3694c,0xed92e38000180c,0xeda2d3c3b6694f],[73785,0xedb4f003b6a9c0,35670777140162,0xea9a1180008bc5,63778178669382,0xedbad1c3b28847,0xedca5283b7084a,0xede0d283b74a4a,64676901128267,0xec921383b6528c,63786769066574,0xedf21443b7a98f,62384721],[73785,0xee10f043b819c1,0xee210083b86202,35670777140162,0xeb125180008bc5,2205527538502,2275321289543,0xee2a5283b88988,2209823122250,0xee42d2c3b8e84b,0xecfa5383b2c04e,0xedc4d383b58a4e,0xee529443b92851]]) (
L [[956411922,0xeb3a5003aae840,0xec06d003b00a40,0xeefa20c3b7bb81,0xed3c5103bc1b83,0xee885143b67a44,0xedeae1c3baea45,0xef02e203bbf888,0xeebe9243ba1149,0xed9a9283b5014a,0xef0c3403bc40ce,35960687456978,62671188],[172089,0xef24f003bc69c0,0xef38f043bcb9c1,24672439636930,0xeb425183ab0846,0xec12d183b02a46,0xeda891c3b50947,0xee8a52c000d807,59385501655627],[233499,0xeb4a5003ab2840,0xec56d003b06a40,0xef46a043bce981,0xef56a183bd2986],[172050,0xeb525003ab4840,0xec5ed003b08a40,0xef66e103bd6884,0xef72e243bdb889]]))
def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
def s0_k10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 176 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxHeartbeats 0 in
lemma s0_c10_0 : sp s0_k10 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c10_1 : sp s0_k10 8 8 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s0_c10_2 : sp s0_k10 4 16 := D (by decide +kernel)
lemma s0_C10 : sp s0_k10 20 0 := (rs s0_c10_0 (rs s0_c10_1 s0_c10_2))
lemma s0_I10 : LevelNF true s0_T 10 20 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
def s0_stT11 : BTree (Nat × Nat) := 
L [(0x5004003002001,20)]
def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stT11.get (0,0) i)
def s0_hT11 : BTree (List Nat) := 
L [[0,0xea6a5003a98840,0xea76d003a9ca40,0xea825043a9e841,0xea96d043aa4241,0xeaa65083aa6842,0xeab6d083aab242,0xea8450c3a9f043,0xea98d0c3aa3a43,0xeaa85103aa7044,0xeab8d103aaaa44,0xeaa25143aa7845,0xeab2d143aac245,0xea865183a9f846,0xea92d183aa3246,0xeaa451c3aa8047,0xeab4d1c3aaba47,0xea885203aa0048,0xea94d203aa2a48,0xeac25243aae849,0xead0d243ab3249,0xeada5283ab484a,0xeae8d283ab9a4a,0xeaf452c3aba84b,0xeb00d2c3abea4b,0xeaf25303abb04c,0xeafcd303abfa4c,0xeade5343ab584d,0xeae4d343ab8a4d,0xeac45383aaf04e,0xeaced383ab2a4e]]
def s0_h11 (i : Nat) : List Nat := s0_hT11.get [] i
def s0_k11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 20 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxHeartbeats 0 in
lemma s0_C11 : sp s0_k11 1 0 := D (by decide +kernel)
lemma s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
lemma s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def s26_T : Nat := 0xe888a080e888a080
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
lemma s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
lemma s26_L : LowN false s26_R s26_T 7 := lower_down s1_L

def s47_T : Nat := 0xfee8eae8fee8eae8
def s47_R : List Nat := [0,1,2,3,4]
def s47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
lemma s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
lemma s47_L : LowN false s47_R s47_T 8 := lower_down s22_L

def s49_T : Nat := 0xfee8fee8fee8fee8
def s49_R : List Nat := [0,1,2,3]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
lemma s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
lemma s49_L : LowN false s49_R s49_T 7 := lower_down s24_L

def s48_T : Nat := 0xfeeafeeafeeafeea
def s48_R : List Nat := [0,1,2,3]
def s48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
lemma s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
lemma s48_L : LowN false s48_R s48_T 5 := lower_down s23_L

def s34_T : Nat := 0xe8a8e8a8e8a8e8a8
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
lemma s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
lemma s34_L : LowN false s34_R s34_T 5 := lower_down s9_L

def s35_T : Nat := 0xe8e8e8e8e8e8e8e8
def s35_R : List Nat := [0,1,2]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
lemma s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
lemma s35_L : LowN false s35_R s35_T 4 := lower_down s10_L

def s44_T : Nat := 0xe8a8e880e8a8e880
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
lemma s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
lemma s44_L : LowN false s44_R s44_T 8 := lower_down s19_L

def s46_T : Nat := 0xe880e880e880e880
def s46_R : List Nat := [0,1,2,3]
def s46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
lemma s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
lemma s46_L : LowN false s46_R s46_T 7 := lower_down s21_L

def s41_T : Nat := 0xeae8eae8eae8eae8
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
lemma s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
lemma s41_L : LowN false s41_R s41_T 5 := lower_down s16_L

def s38_T : Nat := 0xfeeefae8feeefae8
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
lemma s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
lemma s38_L : LowN false s38_R s38_T 7 := lower_down s13_L

def s5_T : Nat := 0xeac8eac8eac8eac8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
lemma s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_zAt : Nat → SliceD
 | _=>(0,0,[])
lemma s5_Y : ∀ i < 0, SliceN true s5_R s5_T (s5_zAt i) := by omega
def s5_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
def s5_cutAt (i : Nat) : CutV := mkCutF true s5_zAt (s5_cAt i)
def s5_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s5_kcAt (_ : Nat) : List Nat := []
def s5_permAt (_ : Nat) : List Nat := []
def s5_t : FTabs := ⟨0, s5_cutAt, [(3,8),(6,64),(9,512)], 0, s5_kwAt, 0, s5_kcAt, 0, s5_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s5_W : FTabsP true s5_R s5_T s5_t :=
  ⟨cutsGoodF s5_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s5_T (s5_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s5_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s5_T (s5_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s5_st2 (_ : Nat) : List Nat := []
lemma s5_I2 : LevelNF true s5_T 2 0 s5_st2 := by intro j hj; omega
def s5_stT3 : BTree (Nat × Nat) := 
L [(274928246785,0)]
def s5_st3 (i : Nat) : List Nat := getW swAt (s5_stT3.get (0,0) i)
def s5_hT3 : BTree (List Nat) := 
L [[]]
def s5_h3 (i : Nat) : List Nat := s5_hT3.get [] i
def s5_k3 (j : Nat) : Bool := stOKF true s5_T s5_t 2 0 s5_st2 (s5_st3 j) (s5_h3 j)
set_option maxHeartbeats 0 in
lemma s5_C3 : sp s5_k3 1 0 := D (by decide +kernel)
lemma s5_I3 : LevelNF true s5_T 3 1 s5_st3 := levelStepF s5_B s5_W s5_I2 s5_C3
lemma s5_L : LowN true s5_R s5_T 4 := lowSearchF s5_B s5_I3 (by omega) (by decide +kernel)

def s30_T : Nat := 0xeac8eac8eac8eac8
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
lemma s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
lemma s30_L : LowN false s30_R s30_T 4 := lower_down s5_L

def s25_T : Nat := 0xfee8eae8eec88880
def s25_R : List Nat := [0,1,2,3,4,5]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
lemma s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_zAt : Nat → SliceD
 | 0=>(0x5555555555555555,7,[1,2,4,3,5])
 | 1=>(0xf0f0f0f0f0f0f0f0,8,[1,0,5,4,3])
 | 2=>(0xf000f000f000f000,7,[0,1,4,5])
 | 3=>(0xf0f00000f0f00000,5,[1,0,3,5])
 | 4=>(0x3333333333333333,7,[0,3,5,2,4])
 | 5=>(0x5050505050505050,5,[1,4,5,3])
 | 6=>(0x5000500050005000,4,[1,4,5])
 | 7=>(0x3030000030300000,4,[0,3,5])
 | 8=>(0xa0a00000a0a,4,[1,3,5])
 | 9=>(0xffff000000000000,7,[0,1,2,3])
 | 10=>(4294967295,8,[1,0,4,3,2])
 | 11=>(0xffff0000ffff,8,[0,1,5,2,3])
 | 12=>(0x5500550000000000,4,[1,2,4])
 | 13=>(13369548,4,[0,2,4])
 | 14=>(252645135,7,[0,1,3,4])
 | 15=>(0x5555000000000000,4,[1,2,3])
 | 16=>(0xff00ff00ff00ff,8,[1,0,2,5,4])
 | 17=>(0xff000000ff,7,[0,1,2,5])
 | 18=>(0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5])
 | 19=>(0xc0c0c0c0c0c0c0c,5,[0,3,4,5])
 | 20=>(4294901760,5,[1,0,3,2])
 | 21=>(0xf000f000f000f0,5,[1,0,5,4])
 | 22=>(0xffffffff00000000,8,[0,1,2,3,4])
 | 23=>(0xff00000000,4,[0,1,2])
 | 24=>(0xf000f000f000f00,5,[0,1,4,5])
 | 25=>(0xf0000000f0,4,[0,1,5])
 | 26=>(0xaaaaaaaaaaaaaaaa,7,[1,3,5,2,4])
 | 27=>(0xcccccccccccccccc,7,[0,2,4,3,5])
 | 28=>(0x3333333300000000,5,[0,2,3,4])
 | 29=>(0x3000300030003000,4,[0,4,5])
 | 30=>(168430090,4,[1,3,4])
 | 31=>(252641280,4,[0,1,3])
 | 32=>(730144440490,4,[1,2,5])
 | 33=>(0xffff0000ffff0000,8,[1,0,3,2,5])
 | 34=>(0x3333000000000000,4,[0,2,3])
 | 35=>(0xf0f0f0f00000000,5,[0,1,3,4])
 | 36=>(0xff000000ff00,5,[0,1,5,2])
 | 37=>(4042322160,5,[1,0,4,3])
 | 38=>(0xcccc0000cccc,5,[0,2,5,3])
 | 39=>(0xff000000ff0000,5,[1,0,2,5])
 | 40=>(202116108,4,[0,3,4])
 | 41=>(876173328588,4,[0,2,5])
 | 42=>(0xff00ff00ff00ff00,8,[0,1,4,5,2])
 | 43=>(4026593280,4,[0,1,4])
 | 44=>(0xf0f000000000000,4,[0,1,3])
 | 45=>(0xf0000000f000,4,[0,1,5])
 | 46=>(0x2222222222222222,4,[3,5,2,4])
 | 47=>(0x4444444444444444,4,[2,4,3,5])
 | _=>(0,0,[])
set_option maxHeartbeats 0 in
lemma s25_Y : ∀ i < 48, SliceN false s25_R s25_T (s25_zAt i) := by
 intro i hi;interval_cases i
 · exact ms (w:=0) s25_B s26_B s26_L (by decide +kernel)
 · exact ms (w:=4) s25_B s47_B s47_L (by decide +kernel)
 · exact ms (w:=12) s25_B s49_B s49_L (by decide +kernel)
 · exact ms (w:=20) s25_B s48_B s48_L (by decide +kernel)
 · exact ms (w:=0) s25_B s26_B s26_L (by decide +kernel)
 · exact ms (w:=4) s25_B s34_B s34_L (by decide +kernel)
 · exact ms (w:=12) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=20) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=1) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=48) s25_B s49_B s49_L (by decide +kernel)
 · exact ms (w:=0) s25_B s44_B s44_L (by decide +kernel)
 · exact ms (w:=0) s25_B s44_B s44_L (by decide +kernel)
 · exact ms (w:=40) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=2) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=0) s25_B s46_B s46_L (by decide +kernel)
 · exact ms (w:=48) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=0) s25_B s44_B s44_L (by decide +kernel)
 · exact ms (w:=0) s25_B s46_B s46_L (by decide +kernel)
 · exact ms (w:=0) s25_B s44_B s44_L (by decide +kernel)
 · exact ms (w:=2) s25_B s41_B s41_L (by decide +kernel)
 · exact ms (w:=16) s25_B s41_B s41_L (by decide +kernel)
 · exact ms (w:=4) s25_B s41_B s41_L (by decide +kernel)
 · exact ms (w:=32) s25_B s47_B s47_L (by decide +kernel)
 · exact ms (w:=32) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=8) s25_B s41_B s41_L (by decide +kernel)
 · exact ms (w:=4) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=1) s25_B s38_B s38_L (by decide +kernel)
 · exact ms (w:=2) s25_B s38_B s38_L (by decide +kernel)
 · exact ms (w:=32) s25_B s34_B s34_L (by decide +kernel)
 · exact ms (w:=12) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=1) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=16) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=1) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=16) s25_B s47_B s47_L (by decide +kernel)
 · exact ms (w:=48) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=32) s25_B s34_B s34_L (by decide +kernel)
 · exact ms (w:=8) s25_B s34_B s34_L (by decide +kernel)
 · exact ms (w:=4) s25_B s34_B s34_L (by decide +kernel)
 · exact ms (w:=2) s25_B s41_B s41_L (by decide +kernel)
 · exact ms (w:=16) s25_B s34_B s34_L (by decide +kernel)
 · exact ms (w:=2) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=2) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=8) s25_B s47_B s47_L (by decide +kernel)
 · exact ms (w:=12) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=48) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=12) s25_B s35_B s35_L (by decide +kernel)
 · exact ms (w:=1) s25_B s30_B s30_L (by decide +kernel)
 · exact ms (w:=2) s25_B s30_B s30_L (by decide +kernel)
def s25_cT : BTree (Nat × List (Nat × Nat × Nat)) := N (N (N (N (N (
L [(0,[]),(1,[]),(2,[]),(3,[])]) (
L [(17,[(0,0,2)]),(14,[(0,0,3)]),(14,[(0,0,2)]),(17,[(0,1,2)])])) (
L [(27,[]),(28,[]),(29,[]),(1,[(1,0,1)])])) (N (N (
L [(16,[(0,0,1)]),(17,[(0,0,1)]),(18,[]),(17,[])]) (
L [(2,[(1,2,3),(1,1,3)]),(44,[]),(9,[(1,2,3)]),(14,[(0,0,2),(0,2,3)])])) (
L [(2,[(1,0,3)]),(18,[(0,0,2),(0,0,1)]),(16,[(0,1,2),(0,0,1)]),(2,[(1,1,2)])]))) (N (N (N (
L [(8,[]),(9,[]),(10,[(0,0,1)]),(11,[(0,0,1)])]) (
L [(1,[(1,0,2),(1,0,1)]),(2,[(1,1,3),(1,0,1)]),(17,[(0,0,3)]),(17,[(0,1,3)])])) (
L [(2,[(1,2,3)]),(31,[]),(32,[]),(33,[(1,0,1)])])) (N (N (
L [(22,[(1,0,2)]),(1,[(1,1,2)]),(22,[(1,1,2)]),(1,[(1,0,2)])]) (
L [(47,[])])) (
L [(17,[(0,2,3)]),(37,[]),(38,[]),(16,[(0,1,2)])])))) (N (N (N (N (
L [(4,[]),(5,[]),(6,[]),(7,[])]) (
L [(14,[(0,1,3)]),(18,[(0,1,2)]),(14,[(0,2,3)]),(22,[(1,1,2),(1,0,1)])])) (
L [(2,[(1,0,1)]),(30,[]),(18,[(0,0,2)]),(2,[(1,1,3)])])) (N (N (
L [(14,[]),(19,[]),(20,[]),(21,[])]) (
L [(18,[(0,1,2),(0,0,1)]),(45,[]),(9,[(1,1,3),(1,2,3)]),(46,[])])) (
L [(34,[]),(17,[(0,0,3),(0,0,1)]),(35,[]),(36,[])]))) (N (N (N (
L [(12,[]),(13,[]),(14,[(0,0,1)]),(15,[])]) (
L [(14,[(0,1,2)]),(9,[(1,0,3)]),(42,[(1,0,1),(1,1,2)]),(43,[])])) (
L [(9,[(1,0,2)]),(2,[(1,0,2)]),(9,[(1,1,3)]),(9,[(1,1,2)])])) (N (
L [(23,[]),(24,[]),(25,[]),(26,[])]) (
L [(39,[]),(40,[]),(9,[(1,0,1)]),(41,[])]))))
def s25_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s25_cT.get (0,[]) i
def s25_cutAt (i : Nat) : CutV := mkCutF false s25_zAt (s25_cAt i)
def s25_kwT : BTree Nat := N (N (N (N (N (N (N (N (
L [28746130963,27151402330,20810636441,28007753223]) (
L [28023948476,23917308179,44076700243,12101386457])) (
L [40895802119,27725776252,23715933447,28744582297])) (N (N (
L [23674560915,7823188182,39780753827,64984927781]) (
L [40576567382,28795702460,44078767179,64530963719])) (
L [27080344406,12220682905,64484842763,40039729238]))) (N (N (N (
L [27970577043,40855544739,38055887100,41358903973]) (
L [40442447974,21232891235,27976821899,8230810531])) (
L [12655803027,21347507353,37936382204,20575698059])) (N (N (
L [64481535779,64484875027,39783896419,21010977957]) (
L [64649316133,64669567766,24242054950,64476746579])) (
L [12425912934,40046181139,21142388988,23917309203])))) (N (N (N (N (
L [28079131289,28795700412,20555043033,28142003723]) (
L [64988040483,20759983879,40857527431,40035566694])) (
L [21112755369,8096592803,23712818951,23776314265])) (N (N (
L [26947306070,44082960459,64716754454,64715590938]) (
L [8230810019,37683634406,7673755403,20810376538])) (
L [28151135751,64485617159,23984368903,41640016659]))) (N (N (N (
L [41153489686,64732499226,41690360598,7875081043]) (
L [40035441750,37674563655,27147601242,20494694471])) (
L [23675610003,23775265177,64481746439,40955191721])) (N (
L [40962926859,37938446588,40895834887,40854496163]) (
L [27150748762,27550253658,40204943996,23715932423]))))) (N (N (N (N (N (
L [27976895641,64481601315,26895811930,39780816227]) (
L [39780750691,64514975525,44499788412,28074895115])) (
L [40035507286,8230835113,28007785991,40854528931])) (N (N (
L [41366801061,28079262361,41647893142,39886198121]) (
L [41103145747,64481568547,44268272263,40863328903])) (
L [37742721099,44261327462,28007802387,39886009705]))) (N (N (N (
L [27970710163,64485006099,12374020329,64585321241]) (
L [40962910983,24370711228,23712785927,27725759868])) (
L [23712786187,23677658251,28006270105,44082944075])) (N (
L [64665306918,64783533861,20622168281,40146885401]) (
L [40963058443,39788010567,44076831331,40963057931])))) (N (N (N (N (
L [41365162149,27972775051,40039696470,40861722759]) (
L [27970577299,28276237843,28274689177,26896847443])) (
L [27972773003,28142120459,21112568971,28142118411])) (N (N (
L [37935194326,24186866341,28661484220,23981270803]) (
L [40435074406,8129897830,27969530515,27731711781])) (
L [28204450201,64719538457,41030019847,12690154070]))) (N (N (N (
L [8079036645,39783849031,64732368154,23914161939]) (
L [12170048339,41164270343,41164269831,28275578009])) (
L [64733519382,28745368764,27977656982,27597510441])) (N (
L [8264389033,20810376282,27014300250,27972625547]) (
L [26903614825,41365711651,26904699482,39787993159])))))) (N (N (N (N (N (N (
L [37734977769,28142003719,40855464583,28071264921]) (
L [23712785931,26946142550,12118155478,40854528419])) (
L [12102939219,28276238099,27698149155,41164238087])) (N (N (
L [64531121958,39787976775,64733531670,64535350038]) (
L [23981401875,39787977799,40888123813,23914161683])) (
L [28213276167,44871551066,38259006633,40855479203]))) (N (N (N (
L [26898895947,28071265177,39788043335,23775248793]) (
L [39781798499,7740863819,27725892732,37994440794])) (
L [44075717475,64484584715,27970579091,44127142502])) (N (
L [23847036427,12219634585,7924626329,37817852134]) (
L [12685525244,26947207510,39787976779,41097308435])))) (N (N (N (N (
L [28074878475,41358871205,64733400598,44637493925]) (
L [20503666906,26946142554,44082944071,7823188186])) (
L [23847020299,28141987339,26898912331,40955183529])) (N (N (
L [20571824346,20555047130,12692865276,24040779034]) (
L [65139329814,28274705596,7934649690,7828157347])) (
L [64527156070,39953319292,65136151718,28665653948]))) (N (N (N (
L [39979072779,41635236517,41031101195,39780761958]) (
L [23779894791,64531121702,26946142806,24370577852])) (
L [64989113893,44872206460,38527442089,40963992331])) (N (
L [64480648459,20575696011,8347989347,39787980871]) (
L [28070216345,27013251674,27591541372,23708189093]))))) (N (N (N (N (N (
L [27147470170,39886132585,23775249305,26946126678]) (
L [27089289852,41360968869,64484616979,20491548423])) (
L [40855431815,12119980691,26895782483,8080601699])) (N (N (
L [28211793049,26898957402,37734912233,7928844713]) (
L [37888735891,20491548167,7923863769,64480053027])) (
L [44905761916,41164237063,37687409799,27080348502]))) (N (N (N (
L [20555059417,38053822716,65253297701,64652413721]) (
L [38195042981,41365678883,23681903251,40962959635])) (
L [28074878731,26951046663,23681854599,12287500886])) (N (
L [12391560099,38055878908,8096592291,28007753479]) (
L [39835092326,26951079431,26895752459,26896974419])))) (N (N (N (N (
L [23712786183,26895750475,39780749667,23677658247]) (
L [26898896203,65139215130,8264438693,12170048083])) (
L [7827570902,12122554586,37755567243,37691603079])) (N (N (
L [40204977532,39831094630,41635170981,28146240153]) (
L [20555205273,41022341541,40962927371,41633630373])) (
L [64733464102,64733496870,28486678307,39788042311]))) (N (N (N (
L [65256525081,23850183943,37825821319,23789059339]) (
L [27081409114,41022276005,28079074827,40576698454])) (
L [28075009547,41098357523,41031084811,37889784467])) (N (
L [12685508860,37683536102,12101390553,40308197478]) (
L [40035566678,40036276499,24185743635,40035567702]))))))) (N (N (N (N (N (N (N (
L [64484601099,40888058277,26895766859,39831093606]) (
L [23675609491,65135103142,20504715478,24370686652])) (
L [44334680154,26946130774,41277899196,40576571478])) (N (N (
L [64515163941,26898900107,44076765795,64535251734]) (
L [23847151371,7879275363,26951112199,26895784723])) (
L [64989056549,40415403305,28280385031,28481826339]))) (N (N (N (
L [26896831059,64733433366,26947207766,24181163173]) (
L [41030052615,38426655379,28141971207,27150615898])) (
L [28074880523,44076700259,65139198742,27969528467])) (N (N (
L [27597494053,24453729445,40039697494,26899682635]) (
L [64484715787,64484748051,64479845447,38326181033])) (
L [21279413413,20877759641,28141987595,40035632470])))) (N (N (N (N (
L [23776297881,26898912587,26896847699,37990448281]) (
L [44078765131,27972625543,41357822629,27969528211])) (
L [12559356841,28142003979,12286727065,12525777827])) (N (N (
L [20503662806,24236025190,41634179347,27977001619]) (
L [8398333286,28476146857,64515180329,27969528723])) (
L [40962910471,39780749923,8130171301,64783598437]))) (N (N (N (
L [64481422855,64481680903,21141356796,40895801607]) (
L [64518211673,20486951141,27147600218,40204898684])) (
L [40889172901,23847036679,26946159446,39831126886])) (N (
L [40963975947,28744524969,12525802409,28141970951]) (
L [12220668569,40956248745,40032473430,27592589948]))))) (N (N (N (N (N (
L [28477629987,38292438155,40146902297,64719523097]) (
L [40955134377,12105584873,41365711139,40146869017])) (
L [26895750219,7690794123,40438287462,12693740197])) (N (N (
L [37683601638,24451163923,12656851603,24451163939]) (
L [40888058789,24031602010,27551187546,11921799815])) (
L [27027085097,27027085067,41633663141,40304004198]))) (N (N (N (
L [64515098405,64719654169,44969794201,64786631961]) (
L [28011947527,26903090251,44075717219,41097177875])) (
L [27147469146,8130154917,39839095047,23981221639])) (N (
L [65269239066,21108826330,20637884630,39783783495]) (
L [39788009543,44127109734,41634048275,64480745251])))) (N (N (N (N (
L [27972643979,40854495651,12685639932,37666820325]) (
L [8129896806,28276221447,41361034405,39831159142])) (
L [41635097363,44334811226,64787680537,41626182035])) (N (N (
L [27972699289,23674556819,8079552931,39835026790]) (
L [44201188107,65256410393,7677061899,8072907429])) (
L [7828156835,40962943755,28074862091,26947191386]))) (N (N (N (
L [28274705561,39783961955,40861756039,41030052103]) (
L [64530962183,28207713433,41164417299,23917440275])) (
L [41097177363,12220666521,28746098211,27429713699])) (N (
L [20504715482,37667868905,38055854332,40854430115]) (
L [40962943243,39780816211,40035632214,40040470803])))))) (N (N (N (N (N (N (
L [64481713671,26947174998,28027988630,28746130979]) (
L [40442415206,12056017543,64481453575,41156493733])) (
L [12119978643,20507538567,40895802631,24449598629])) (N (N (
L [8096330147,28079147673,41366768293,64515131173]) (
L [12118930067,23779911179,39780750179,64481455623])) (
L [12123124643,40854430627,23784106763,39780749651]))) (N (N (N (
L [26895799123,44432923289,44905760892,28028119702]) (
L [8075034853,27976836235,28795671740,23923338522])) (
L [12635308284,24182728483,23779927819,41365678371])) (N (
L [24242087718,64988024105,37935321317,27463341861]) (
L [26896831315,23847003911,12153283158,12560130662])))) (N (N (N (N (
L [28209128979,24181097637,28207580313,27150615642]) (
L [40955199913,40955117977,40039826518,26896831075])) (
L [38052790524,44341148435,64485665555,41165335315])) (N (N (
L [20877761689,28071266969,27551302234,28665678524]) (
L [20555043049,27970577955,7827472598,64783533605])) (
L [28007753227,26947191130,12118155482,7991759257]))) (N (N (N (
L [12492247977,64586353433,44499911292,27530401577]) (
L [39953241449,12685611260,27969496203,23775380377])) (
L [64586369817,40956249001,37943000135,20763130951])) (N (
L [20503793878,8344056211,8460878076,28276188935]) (
L [27592606332,41030019335,26896962131,44382347900]))))) (N (N (N (N (N (
L [20503666902,40035503190,12425116325,41366735525]) (
L [64786648153,40204965244,64733388310,7925474650])) (
L [39783782471,26947179094,28162206358,12170093142])) (N (N (
L [64984862245,64585304857,21148582140,40039827542]) (
L [20964455779,64535079702,64988040489,64515151657])) (
L [40896883463,12220408410,12170060374,27555044875]))) (N (N (N (
L [20622151897,20810634393,40213977881,20503797974]) (
L [44082960455,40438253670,24370594236,23712835347])) (
L [40896850695,64480664843,64484891411,23779911435])) (N (
L [26895782739,7823962515,28011949575,40039700566]) (
L [20555186393,28071398041,21112566923,21108695258])))) (N (N (N (N (
L [28476089513,64719539481,27147486554,27972641931]) (
L [24577649946,39911963915,27152422419,41365162661])) (
L [39834901767,40895949063,8360835731,41030166795])) (N (N (
L [27151418714,27463276325,64535218966,27976870547]) (
L [28138504857,28744453273,27687488602,7807972179])) (
L [41156559269,8398655909,12375568995,38195042469]))) (N (N (N (
L [28276188679,39831160166,7924650393,27976838283]) (
L [27148518746,39781798243,21011043493,39834900743])) (
L [23775265689,40955200425,41031215883,23981254407])) (N (
L [20558656587,8079552867,7673754955,28007755271]) (
L [64732498202,28527264956,64510345625,64732496282])))))))
def s25_kwAt (i : Nat) : KwD := unpackKw (s25_kwT.get 0 i)
def s25_kcT : BTree Nat := N (N (N (N (N (N (N (N (
L [2098176,0x1020070180501003,0x10380d0300b02809,0x102013048110400f]) (
L [467732548,468970868,469853570,470915117])) (N (
L [0x1070dc224800ec38,0x1070dc224800ec67,0x107044224800ec03,0x1020370d8350fc3b]) (
L [507689063,0x12bcae194ad0ec67,0x194e242e5496f252,0x1404482e64d6f254]))) (N (N (
L [0x10dc131c4110b42c,80769055,0x1070510c8500c000,0x110808088b72f801]) (
L [0x1089725c45141170,0x108a187c04b01211,278989338,0x18743a060378721b])) (N (
L [389134700,0x1038440c8bf0b574,0x1108592a0411003f,0x12e094084351d03b]) (
L [0x10884c0194a4c284,0x1108082a0b95783e,0x10881c0d82601962,391196898])))) (N (N (N (
L [129030156,0x10207d060050107c,132155396,0x1088260944b01023]) (
L [0x11b98f2b9eb14de3,0x10d93527c3f0edd6,0x1085e027c2e0edd6,0x1071ee750800eded])) (N (
L [0x1385422a0e31003f,338745395,338748456,330441831]) (
L [607277174,0x19cc18224740ec38,0x12001c434449d089,0x10842f226750c1cb]))) (N (N (
L [0x1020370d8f70fc3b,0x110837070352003b,0x13e8481103f100e4,231805152]) (
L [0x1070c1224800ec03,0x1070c1224800ec38,244483075,157534672])) (N (
L [0x10e808640413903f,113657060,281243945,226551852]) (
L [601071619,101284025,282770093,0x194c39ac149abe52]))))) (N (N (N (N (
L [0x10884c0184b01003,80775191,0x10884f1382005c1f,0x108851004500c400]) (
L [282170371,282079463,0x107046750500c1d3,0x10700d030500c1d0])) (N (
L [0x1170dc4a8400fd29,104024070,226642990,132225124]) (
L [0x11b94b2b8f72b5b2,0x19ae6a9a4806f268,0x10d8391954946067,0x12bcae194ad46067]))) (N (N (
L [0x13643a37035200db,228657280,231960679,0x10203a120351fcdb]) (
L [0x1070c16ec800ed57,0x10d8482254946003,0x1138483ec2e8d82c,0x102237018110b8b3])) (N (
L [303058303,281101620,404095266,281243938]) (
L [0x10dc131c694a4d7f,0x1108370701330471,0x1070c16ec800ec7c,157376561])))) (N (N (N (
L [0x10889e148530f454,0x10842f27c2e0ec2c,0x1070a02280b02828,0x10d8a127c7f0cc28]) (
L [0x16a5a8019a73e863,0x16a5a8019a780c63,0x181e06816040a551,0x1829538255181208])) (N (
L [363884556,0x1070441940b02912,0x102086120110b82c,0x1109483703520038]) (
L [0x17f4188a8740ec38,0x12001c434449fcd7,0x11382fa002e0c003,0x12a04fa04800fc30]))) (N (N (
L [281088224,0x110808088352003f,0x13643a11035200db,0x1088660d8400fc33]) (
L [109169058,613472357,0x1088660d84c01865,0x1108371983a37089])) (N (
L [442930596,439526514,0x12781c0dc800143b,0x10dc3a224050ec67]) (
L [0x11080808ac008017,0x110808088e32003f,0x102086120e31fc67,0x1020860e4e30fc67])))))) (N (N (N (N (N (
L [0x10842f0742e0b42c,0x1084010c8310c000,0x1020370d8350d033,0x10203a0e40501038]) (
L [0x102007018f70fc67,0x1088660d8240109c,0x107044224a70c1cb,391196962])) (N (
L [0x1020ce0d886120d7,0x1418370383a47489,301234313,302023739]) (
L [0x19451a9025a8fe57,468971099,0x12e0b9061bc1d038,0x113a5c9022589a50]))) (N (N (
L [100835442,211840009,214117418,116400333]) (
L [0x102086120351fdb2,0x102086284350fdb2,0x1020750bc350fc2c,0x10d8482254946067])) (N (
L [0x1084480c82e0b42c,393224238,0x10d8481942e0ec03,0x1088441214a4c178]) (
L [157512139,683897483,0x10d839225490c28d,0x1070c1194800ec03])))) (N (N (N (
L [116459552,97565699,146868352,0x110837070542341f]) (
L [0x11c0890e83b3dc67,0x10718f470800ede3,0x10d8a127c3f0ece0,0x12508627c350ed74])) (N (
L [244352271,0x1084180747443d4e,204729679,0x10855454d5254550]) (
L [0x102086284350fe7a,0x124c860bc350b82c,0x113c449ec800c174,0x12e27d9f0351d150]))) (N (N (
L [0x12a01c0d8800fc3b,0x10203a0e4350fcdb,0x107044224800ed02,0x108418224740ec38]) (
L [0x12bc44900808fdb2,231805159,0x1020110b8861223e,0x11080808835200f3])) (N (
L [0x11b83a66ce302d9c,228925788,0x10203a284410d028,0x11083a3044158028]) (
L [724574269,0x1020411fc3a122b4,0x10207d0f8110b8b3,0x10207d0f8350fd57]))))) (N (N (N (N (
L [103843846,0x11984c1944b19003,109058151,0x1084060a8041a423]) (
L [295140656,0x10853527c2e0edd6,0x10705127c800edd6,0x10d86127c3f0edd6])) (N (
L [0x10d9352283f0ed34,228778294,0x124c94084350b83b,0x10d9394e03f0ed37]) (
L [0x1070dc35c800ed02,329311272,0x10203a0e4110b8b3,244352045]))) (N (N (
L [0x1108592a0822003f,0x10d8e80303f0ece7,244373563,245423217]) (
L [228727008,228726824,0x10da383ed490cc28,0x107044194800ec03])) (N (
L [329333124,228597887,329301382,329569671]) (
L [705332504,393275794,707822634,709025854])))) (N (N (N (
L [0x1020b00d83a0e489,0x11b81c2c854080b1,0x124c370845405c9c,0x1020130f8112d0b3]) (
L [0x12a046284400fc28,0x1166100be0f01157,439388469,0x110859089d714401])) (N (
L [0x1418190885408017,0x141819089632003f,0x106407120051fc67,0x106407120840b82c]) (
L [676489222,103837797,591548517,0x12001c43687a1871]))) (N (N (
L [0x10203a120110b82c,0x1020130bc350fc7c,0x124c3a0bc350b803,0x10dc3a224350ec67]) (
L [0x10711a224a70c1cb,0x10711a35c800ed02,466806018,0x108418470740ec38])) (N (
L [0x12a01c0d8a03a08a,0x16b8a16dcf3201b6,0x1250863ec350ec28,0x13e4866e0f70ec28]) (
L [244377210,0x10203a0e41115c2c,0x1348dc0e6c5b11d3,228741179]))))))) (N (N (N (N (N (N (
L [31486976,0x10880e0842005c1f,0x1088260942401023,40912911]) (
L [0x12e03a060c01d073,0x12e03a060411d14e,475029619,0x1084184707411c73])) (N (
L [266393884,0x10dc3a224350cc38,0x1108371983510033,264275216]) (
L [0x12a0c10e4400fc38,0x1070dc470800ec38,0x12e0b90e5bc0fc38,397590079]))) (N (N (
L [0x1020370d85415c1f,0x10881c0d8be0042a,205577358,0x110837198540801f]) (
L [0x18ae2a8a62589c03,0x1269451222c011f4,0x13e62f8ba2d0ece0,0x108844120800b82c])) (N (
L [391196968,391147530,0x1108071311302d22,309349750]) (
L [0x10203a120e31fce2,0x10203a0e4e30fce2,0x1020130bce30fe35,0x1020130be8a01157])))) (N (N (N (
L [135301174,0x110837070822003b,0x1020370d88405c83,0x10881c0d8802143b]) (
L [232024484,457512429,231805300,457512308])) (N (
L [0x110948370c051c38,0x1088441214a52438,226551923,226831400]) (
L [591405062,0x1108080880713006,397480308,467895364]))) (N (N (
L [0x12e03a060351d0db,231805031,266393737,0x10203a0e4f70fcff]) (
L [0x110808088118682e,0x10dc3a224c00b578,598827065,599819402])) (N (
L [0x10203a0e44152428,0x16603965d4965828,430032281,430136423]) (
L [0x110808088d108017,0x10d848470fa93108,0x1108861129102d12,391477631]))))) (N (N (N (N (
L [0x110837070540801f,0x1108591605408057,0x11701c0d85b05c5a,97565740]) (
L [0x1164370d9d81c82a,0x12a01c0d88b1848a,433234152,0x1770800fddb769d9])) (N (
L [315656238,0x110808088114b82e,0x10884c0192e0b92f,0x10881c0d8800b83b]) (
L [0x1404392e43f6f10e,0x141a6c0885427417,0x19b0071200552467,0x19b007120840b82c]))) (N (N (
L [0x13843a110e3100e2,0x10203a120410fce4,0x108844120400fc28,0x108844120400fce4]) (
L [0x10203a120411fce4,439388161,391202289,0x10705127c0b029f1])) (N (
L [0x10643a0bc410b82c,226511987,244713700,226831588]) (
L [695346232,696862271,696543604,266601657])))) (N (N (N (
L [0x1070510c8a70c0a6,0x1108592a03707036,0x10d8720c8310c0a6,178325673]) (
L [357584215,0x11482f04c0401557,391153993,0x10d8488314946028])) (N (
L [0x102086284350fd44,0x12a15e574800fc67,0x10881c0d8800d03b,0x108844121600d15f]) (
L [0x12e086060c01d038,103903238,0x102007018110b8b3,0x10884c018500c684]))) (N (N (
L [228820096,0x13843a1103520100,0x108844120800fc03,0x1084484403f43d0e]) (
L [0x124c379283a0bc89,615594121,0x10d82e20c484723e,0x10d8fa9304847044])) (N (
L [0x13e848111b058438,0x108844121616c438,0x1020370d96401083,357903794]) (
L [0x12001c436c39d089,0x102086284350d028,0x14b086194c00ec03,0x1708c12848052652])))))) (N (N (N (N (N (
L [0x110808088411003f,0x1038440c80b10c28,0x103846114400b428,0x1084480c82e11c2c]) (
L [484614376,0x12a046284800fc7c,0x107046030800edb2,0x10704435c800ed00])) (N (
L [0x11083a370e310122,281243922,226500671,0x10203a0e4410fce4]) (
L [0x1020f90d80701865,0x10d8391943f0ec67,0x1084180747443c73,0x10391a0c8bf0b574]))) (N (N (
L [221464663,100881620,0x124c370845405c1f,0x1088d60d82005c1f]) (
L [266393701,0x1164070e4350fc67,0x10d8391943f0ec03,0x10d84835d4946003])) (N (
L [244324730,0x10203a0e4410fd5f,281243763,397635699]) (
L [245423178,0x10dc131c4050ec7c,0x13388635e91a3d12,607380490])))) (N (N (N (
L [117591073,0x1020130bc110b82c,0x1108080889407036,157369493]) (
L [0x17f5fc7ec740edfa,0x1801ff205fe0ec80,0x1072027e0800ee01,0x1084614e0740ed37])) (N (
L [0x102086120351fd58,0x102086284351fc28,0x12001c434dc56489,0x10dc3a224050ec03]) (
L [0x12e086060351d1cd,0x12e248060351d157,231914537,0x107044194800ec67]))) (N (N (
L [157321265,97523977,0x1070dc224800ecdb,0x10dc3a224350ecdb]) (
L [607181942,607606340,609251376,0x12e24891c351d246])) (N (
L [436367775,0x1108371983a3c889,0x124c3a0bc050f438,357655556]) (
L [0x1065d5062b91d038,0x10381b076bcaeeba,226500735,0x102086120411fe7a]))))) (N (N (N (N (
L [0x10884c0184b05c03,117531702,0x1164370d8131c871,0x1084181c4740b473]) (
L [0x10d8392254946067,109110375,0x1148390e804014db,391366659])) (N (
L [226552036,226511916,0x10841835c740ec38,0x12001c434444f0d7]) (
L [0x1020860e4c00fc38,0x1070442266f028e2,276852951,0x13848611008088fc]))) (N (N (
L [0x107044224800ecdb,0x10dc3a224350ccdb,252762225,178325672]) (
L [0x1250863ec350cce0,0x10881c0d88b1c88a,0x1070c127c800ed74,0x12508627c350ece0])) (N (
L [244376804,0x10203a0e58b0fce4,0x10d8391943f0ed5c,415244351]) (
L [0x1348dc0e6a752403,0x10d8391954919003,0x10d8e8195490ec03,715826804])))) (N (N (N (
L [0x1020370d85405c9c,0x102007018351fc38,0x1020b90f8110b8b3,0x1088260184b0107c]) (
L [0x1854485154985158,0x10203a0e40501067,439388420,0x10704427c800ee13])) (N (
L [0x10203a120411fd5f,281385317,0x110967598e310165,379954536]) (
L [0x10884c018500c53f,0x108826094500c533,157364872,2122035]))) (N (N (
L [231805186,0x13e8481103f2010e,231805198,0x10d8482243f0ed0e]) (
L [0x1138a1900f30a5b2,0x19282f9002e8fce7,0x113904901030a5b2,0x19451a9008089a50])) (N (
L [252762555,0x12e03a060111d073,0x1088660d84b01064,0x107044470800ec38]) (
L [0x1708c12848052403,745585767,430056706])))))))) (N (N (N (N (N (N (N (
L [22021140,23069705,0x1064070600505c03,0x10701b0301a02809]) (
L [0x1108597083719836,0x12e037084111d02d,204692931,474176963])) (N (
L [290738395,292837646,294754584,296814874]) (
L [466755815,0x1406552e43f6f10e,475029560,0x12e256060c01d038]))) (N (N (
L [90206239,0x1020370d85405c1f,0x1108c2304c02fc2c,204523564]) (
L [569755166,0x1874130603787221,0x13e22488d4988828,0x16ae286aa2789a25])) (N (
L [0x1084180c8740b54e,0x10841854c7454550,0x124c3a0bcc00b82c,0x10203a120c00b82c]) (
L [0x133886a24c00ec38,0x1020860e4355247c,0x1349cc0e4805247c,0x110808088e31003f])))) (N (N (N (
L [117508124,0x1020370d8351fc33,117448758,0x10881c0d8800fc3b]) (
L [520600610,0x12508627d131d9f1,262654355,231805421])) (N (
L [109125735,0x126945120350d144,338696295,0x132d45194e346067]) (
L [0x12a01c0d8500c430,0x10d8a1224310c1d3,609301110,468934263]))) (N (N (
L [0x10704427c800ece0,0x10d8483ec3f0ece0,264296585,265357380]) (
L [0x1198f2030400cce7,439382175,598229375,278977607])) (N (
L [226552210,0x12a0c10bc400fc2c,424037439,424933439]) (
L [722657342,0x10d8391954946003,0x110a10304c0ac803,0x110a10304c052803]))))) (N (N (N (N (
L [86050850,0x1108080885414c3d,90212437,0x1108080885408017]) (
L [0x10700d030800ece7,0x1164370d9d53a00c,0x12a01c0d80d3a00c,0x1251d70c8350edd6])) (N (
L [0x11092c1992b12c64,0x110894070352003b,0x1108940711302c0a,0x1020940d8351fc33]) (
L [0x194c392e5496f252,0x108a5e404be004b7,0x1978dc2e4806f038,0x197846220806f0e7]))) (N (N (
L [0x10203a120351fcde,0x10880e08444120df,204523744,226722880]) (
L [468970540,393353260,0x1138483ec2e0c02c,0x102086120c00b82c])) (N (
L [231804984,0x1038dc0c8400b473,0x1108080883a11048,0x11083a110415815f]) (
L [693142570,508188728,329311335,0x1108075783520038])))) (N (N (N (
L [0x1088a40d88b28ca2,102795378,0x10885f0d88d0f41f,173023233]) (
L [0x10884c018800b838,109100375,0x10dc131c60b4607c,0x1020130bc0501157])) (N (
L [0x1020860e4350fd5c,0x125086194350ec03,0x10842f1942e0ec03,0x10203a2840501067]) (
L [0x1138a1a003f0c067,244976250,0x12001c43444a0c89,282287362]))) (N (N (
L [0x10203a120350fcdb,0x10884f1384412107,0x108844120800fcdb,282207451]) (
L [0x1020370d8130bc71,198237340,407951748,419485833])) (N (
L [0x16a5a8121a73e908,0x16acf46a8800a4f3,0x16b9536b4f3201ac,452005944]) (
L [737177737,296958167,740446250,0x12a046284800fc28])))))) (N (N (N (N (N (
L [0x102007018350d038,0x106437084350f03b,0x10643a0bc050f438,0x1064070f8350b838]) (
L [0x10881c0d8260948a,0x1071cc27c800edc6,0x12508627c350ed58,452008397])) (N (
L [0x124c37084353943b,0x10842f2242e0ec03,0x110808088351003f,303106112]) (
L [0x12bcae974ad0a5b2,466806030,0x1978442e4806f102,116504608]))) (N (N (
L [217266266,0x10889e1489d05c54,0x1108cb070d02f82a,0x1020ce0d8d105c5a]) (
L [0x1198442244b46003,0x1164070e4118ca31,0x1162330e4500c5d3,591488057])) (N (
L [157512057,0x110808088c014031,0x10203a120410d0e4,0x102007018410fd28]) (
L [0x132e8e194e30ec03,0x1070442240ba3d12,687894641,57787626])))) (N (N (N (
L [0x1108370708f0808e,0x10881c0d82005c90,0x10881c0d8911541f,153126990]) (
L [0x13e5457d8f70ed74,0x10846127c740edd6,0x12001c434447dc9f,0x12001c434447e5f8])) (N (
L [357571687,0x10d84835c2e0ec03,0x12001c43444558d7,0x1020130bc351fd57]) (
L [0x124c070f8350b838,0x125007194350ec67,262222409,228609442]))) (N (N (
L [0x108504225030ecff,0x107044224800ec67,265558277,276905223]) (
L [605036591,0x113848902420a5b2,0x108844120803cce7,0x102086120351fd86])) (N (
L [433166348,434214924,0x1108592a03719836,278977667]) (
L [0x1070dc35c800ec38,0x119844224500c1d3,0x1198513ec400cdd6,0x107044226b8adeb6]))))) (N (N (N (N (
L [113355882,116504685,0x1020070180501067,0x10884c0184901023]) (
L [231818710,475104726,98009558,0x17883a7840514c67])) (N (
L [329259111,330521703,278980652,0x1108c23044110073]) (
L [0x1084180c8740b557,0x12a01c9b4800fc3b,0x1020130f8350fd57,0x1020860e4c09b838]))) (N (N (
L [248754411,178325538,249595958,251677935]) (
L [231804931,251666436,251795956,0x10704427c800edf4])) (N (
L [228727174,329326982,0x102086450351fd88,413541766]) (
L [601380396,601116775,393467557,0x108418224740b473])))) (N (N (N (
L [190908597,117508198,179340330,0x12e037084b70042a]) (
L [451971076,0x18499308a1158404,0x1269451221401213,0x1148390e94901403])) (N (
L [0x1064070e4050fc67,0x10647d0bc050fc7c,0x10203a121640114e,245375023]) (
L [22026559,157364854,320870719,0x1070dc224500c13f]))) (N (N (
L [0x107044224800ec38,0x107044224800ed00,0x10dc3a224350ed00,244392192]) (
L [0x12001c434444f11c,609511883,231915071,0x1108593d035200f3])) (N (
L [0x13e54b6e4f70ec28,463561729,0x1108590892c19836,463561988]) (
L [0x12001c43444a0ec6,0x1348dc0e48052403,0x10dc3a224c00ec03,0x1088441208052438]))))))) (N (N (N (N (N (N (
L [0x10380d0a80b0a428,0x1084060a80407c23,0x1084250a80407c23,45131811]) (
L [0x119844224bf0b574,0x1088660d8911549c,0x17202571c3f0edc6,0x16b9ca724f32007c])) (N (
L [228597823,0x108844120800fc67,282207335,0x1108cb070e32003b]) (
L [629736023,0x19282f9002e8fc2c,0x113904901030a5d0,629736025]))) (N (N (
L [0x1084c73187f31428,0x1108370705416c1f,0x10881c0d82005c5a,210802888]) (
L [0x10207d0f80501157,439382066,0x102086120d101038,0x1348dc0e63052428])) (N (
L [0x1108082a0411003f,97523891,278980723,393275436]) (
L [607145525,227033132,0x102086120351fda2,0x1020860e4350fd0b])))) (N (N (N (
L [0x1108080888611048,0x1108370708821c45,0x1020370d83a0e489,0x10881c0d88b1848a]) (
L [0x10711a7cc800eda4,457512436,282230230,0x1071f51c4800eda2])) (N (
L [0x1020130bc410fc2c,0x102086284410fce4,0x102094530351fc33,0x10203a120112614d]) (
L [0x1384080888611048,0x136494070352003b,281190463,0x1108592a0352003f]))) (N (N (
L [0x10dc3a224f70ec67,0x12bcae224ad0ed00,265478168,264504505]) (
L [600907879,198248531,0x12a0f2284400fc03,467682878])) (N (
L [116459629,0x1354c1285600d028,116504749,391540090]) (
L [0x110948370c010038,0x1020860e4c00fc67,0x11083a110c052978,0x110a10304352007c]))))) (N (N (N (N (
L [98601021,0x10885f0d82005c1f,100698113,102795361]) (
L [0x12a00d3a0800fce7,484470796,0x10700d031dd0a5d3,501274669])) (N (
L [294684976,320870705,0x10884c018500c533,0x1020940d8350fc3b]) (
L [0x19b0070e4050fc67,0x19b07d0bc050fc7c,0x10704427c800ed74,0x10704427c0b02828]))) (N (N (
L [226643173,241285184,0x1108080883719836,157458481]) (
L [0x102086120351fce0,0x102086284350fce0,0x10711a224800ec67,231933300])) (N (
L [0x10203a284410fc28,0x10384660c400b428,0x107046194800ec03,407976324]) (
L [244376679,698641049,700637767,704699672])))) (N (N (N (
L [179361834,100836466,180356245,0x12bcae030ad02877]) (
L [550665713,0x10881c0d80b5240a,0x12508627c350cc28,0x13e5457d91383828])) (N (
L [0x1088441216101038,0x10884c018800d038,0x107046030800ece7,0x10d82f5883f0ec7c]) (
L [329311235,0x1020940d80701865,0x10881c0d84c01865,0x1020940d87d06162]))) (N (N (
L [0x108844120800fcff,228740325,286374016,0x11083a1111302d12]) (
L [232241645,609292747,0x10203a0e58b934e4,620312791])) (N (
L [456302824,0x12a0f2284800fc28,457518120,251997621]) (
L [0x10d8a1195490ec03,0x1070c18a8800ee52,0x1108083485416c57,0x1108083483a37039])))))) (N (N (N (N (N (
L [0x10842f0743f0b42c,0x10842f0c82e0b428,0x1088260184901023,0x10dc131281107c0f]) (
L [485547020,0x107046030500c1d0,469818380,0x10ddd2744110b40f])) (N (
L [306252067,308359461,309397515,0x11083a3704110128]) (
L [569410602,0x1085549815243e5f,0x18743a9883787261,0x199d8f99a6599263]))) (N (N (
L [0x10842f35c2e0ec03,0x1088d60d82005c8e,226560064,228811904]) (
L [0x1198dc224400b473,0x1198f2030400b428,0x1070446ec800ed99,0x1070446ec0b02a35])) (N (
L [265357532,0x11083a3717d5f122,157512062,281216115]) (
L [607253887,550759921,0x1198442240b02912,690079103])))) (N (N (N (
L [0x1020132641126097,162686980,0x1088660d82005c1f,0x10881c0d89d05c9c]) (
L [0x1070c16ec800ed99,109100450,0x1108082a0133042f,0x1020370d80501064])) (N (
L [0x102086450c01fc38,0x102086120c01fc38,0x1070800ec442253c,0x10d87f568482253c]) (
L [669021442,0x10704435c800ec67,0x12a0c1284800fc67,265346185]))) (N (N (
L [278929454,0x1108071303520067,0x102007018350fc67,0x13e8481103f2010b]) (
L [0x10704435c800ed02,231816240,0x1108371983a11089,0x1020370d83a12089])) (N (
L [0x1108592a43719836,109107617,357584290,439525473]) (
L [0x10203a0e4411fce4,0x113abe35ebd0ec03,276852873,737177815]))))) (N (N (N (N (
L [0x10884c0182401023,0x108401030171d809,0x1084720307802877,127938681]) (
L [507689443,0x179cf27980b79428,0x17a9e90e9e801403,0x17b0f263c0b7ac03])) (N (
L [333672765,335769919,336641343,157511999]) (
L [132159781,654346277,128042609,0x10dc131c5131da72]))) (N (N (
L [0x12a0f2284800fc03,0x10203a1200501067,0x13d8f53d035200f3,0x1268f93e0f70fc3b]) (
L [0x10d8a13ed490cc28,0x108844120800b803,0x10d8482242e0ec03,157358544])) (N (
L [0x1020f90d8f70fc3b,0x11b83a2b98d2b4e2,116417599,0x11b98f2b9602b58e]) (
L [716385339,228788268,0x16b9ca724f3201ac,0x1ab2028908052403])))) (N (N (N (
L [0x11701c0d8bb05cba,0x10881c0d82005c1f,100698300,198237215]) (
L [0x1250863ec350cd58,0x1198518304b46216,0x12a0f2284400fc28,561022999])) (N (
L [0x11b83a2b96d5b16b,117460334,117460335,0x1089725c4514d570]) (
L [320870707,550618677,157364543,0x102007018350d067]))) (N (N (
L [0x10d8482243f0ec67,0x10dc3a224350cc67,0x10704435c800ec38,0x10dc3a224350cd00]) (
L [0x12e013060351d157,0x102086284f70fd44,244324455,507689394])) (
L [0x1418b9469bc58438,0x10d8484714946003,0x12e0b9121bc52438,466805816])))))))
def s25_kcAt (i : Nat) : List Nat := unpackKc (s25_kcT.get 0 i)
def s25_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | 2 => [0,2,4]
  | 3 => [0,2,3,4,2,3,2]
  | _ => []
def s25_t : FTabs := ⟨89, s25_cutAt, [(7,128),(22,4194304),(19,524288),(25,33554432),(11,2048),(37,137438953472),(26,67108864),(35,34359738368),(60,0x1000000000000000),(38,274877906944),(41,2199023255552)], 712, s25_kwAt, 1019, s25_kcAt, 4, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma s25_W : FTabsP false s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 712 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s25_kcAt j).all (fun e => Nat.blt e 712)) 1019 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s25_st5 (_ : Nat) : List Nat := []
lemma s25_I5 : LevelNF false s25_T 5 0 s25_st5 := by intro j hj; omega
def s25_stT6 : BTree (Nat × Nat) := N (N (
L [(0xd3003002001063,233492),(0x4b0030d4002001,729092),(0xd60d5003002063,57),(0x390d5003002063,0)]) (
L [(5634655256584341,0),(5630259157123073,0),(0x40df0080010de,233477),(0x50040960e0001,57)])) (N (
L [(0x4b0610d7002095,20),(0xb204b0030d8001,0),(0xa0da0120d9001,81925),(0x504b0db002095,20)]) (
L [(0x4b0030e20020e1,20),(0x40120e3002001,5),(0x40e40030020de,57),(0x40e5003002001,57)]))
def s25_st6 (i : Nat) : List Nat := getW swAt (s25_stT6.get (0,0) i)
def s25_hT6 : BTree (List Nat) := N (N (
L [[32803],[36902],[235036685],[637591565,4168007]]) (
L [[53256],[57353],[241672,4118794],[32777,0xfb631403e90c1,4110475]])) (N (
L [[134283273],[53262,4323332],[139278,5212673],[36872,0xfa4604040b180,4239746]]) (
L [[134271011,0xfba728040b1c7],[32775,4616237297660354,4161993],[234917952,0xfae32003eb8c4],[57353,0xfae32003ed8c4,4110541]]))
def s25_h6 (i : Nat) : List Nat := s25_hT6.get [] i
def s25_k6 (j : Nat) : Bool := stOKF false s25_T s25_t 5 0 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxHeartbeats 0 in
lemma s25_c6_0 : sp s25_k6 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c6_1 : sp s25_k6 8 8 := D (by decide +kernel)
lemma s25_C6 : sp s25_k6 16 0 := (rs s25_c6_0 s25_c6_1)
lemma s25_I6 : LevelNF false s25_T 6 16 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
def s25_stT7 : BTree (Nat × Nat) := N (N (N (N (N (
L [(0x4024003002001,942085),(0x4024003002001,946181),(0x4024003002001,82152),(0x4024003002001,954373)]) (
L [(0xd6004016002001,57),(74309600312041473,233476),(0x96108003002001,233476),(0x4108003002001,57)])) (N (
L [(0x40da016002001,233477),(0x50040030f8001,178),(0xd3003002001063,81925),(844566546616419,956383307)]) (
L [(0xdd003038001095,81925),(0x4003012002001,233741),(0x960030fe0010de,956321796),(0xb043115002095,81925)]))) (N (N (
L [(0x400302c002001,167941),(0x40ee02c002001,81925),(0x40ef02c002001,81925),(0x400302c002001,82160)]) (
L [(0x4012083002001,233477),(76279924880576611,233492),(0x4110003002001,233477),(0x5111003002063,20)])) (N (
L [(0x40610d7002095,81925),(0x50040030d8001,178),(0x5004067002095,20),(0x6700e003002001,20484)]) (
L [(0x40030e3002001,81925),(78531724694261982,956383236),(78531724694261982,233476),(0xdf0030020010de,956321796)])))) (N (N (N (
L [(0x4024003002095,81925),(0xeb004003002095,81925),(0xeb04b003002095,81925),(0x50eb003002095,20)]) (
L [(75154024973734140,81925),(0x510c0030020fc,20),(0x4003012002001,487693),(0x4b003002001095,41)])) (N (
L [(0x4085003002001,233645),(0x40fb003002001,233477),(0xf700e003002001,20484),(0xfd0030020010fc,81925)]) (
L [(0xda0120d9002001,335564804),(0x4b003102002095,335565014),(844566630502625,81995),(0xd604b003002095,82179)]))) (N (N (
L [(0x409600302c001,81925),(0x50dd00302c001,20),(0x401202c002001,233477),(0xf3004003030001,81925)]) (
L [(0x41130080010de,81925),(0x40960080010de,233477),(0xd6114003002063,57),(0xd60030020fe063,233492)])) (
L [(72907174556213397,20),(73188649532924053,81925),(0xdd04b061002095,81925),(5634655122366613,57)])))) (N (N (N (N (
L [(0x4024003002001,958469),(0xeb004016002001,81925),(0x4024003002001,167941),(0x40ec003002001,167941)]) (
L [(0x5004109002095,20),(0x500410900210a,20),(0x4b0030d4002001,81924),(0x50d60030020fc,20)])) (N (
L [(0x69003002001063,81995),(0x4b0030bc002001,957030404),(0x40030d4002001,729093),(0xad0fa003002063,20)]) (
L [(0xb04b043002095,81925),(0x40030e20020e1,81925),(845665521377281,4664086532),(0x40120d9002001,1138693)]))) (N (N (
L [(0x40f102c002001,81925),(0x40f202c002001,81925),(0xb0dd00302c001,81925),(0xdd00400302c001,81925)]) (
L [(0xdd0040dc003001,20),(76279993868492801,57),(0xd6003012002063,57),(0x4012112002001,81925)])) (N (
L [(0x4003012002001,233727),(0x4003012002001,708864),(0x500a0030d9001,82177),(0x4b061102002095,81925)]) (
L [(0xe4096003002001,233476),(0x4096003002001,233686),(0x40e40030020de,81925),(0x4118003002001,81925)])))) (N (N (N (
L [(0x4003012002001,233707),(0x401e0030020ca,81925),(0x401602c002001,81925),(0x4e0030ed002001,81925)]) (
L [(0xb10e012002001,119),(0x40090e0002001,81925),(0x5004096083001,20),(0xfd003083002001,81925)])) (N (
L [(0xd60d5003002063,81925),(0x50d5003002063,20),(0xb20d6003002063,57),(0x4b0030fe001063,178)]) (
L [(0x40f6012002001,20491),(0xdd0d6003002095,81925),(0xd604b003002095,233492),(844566630502549,81995)]))) (N (N (
L [(0x4003012002001,20724),(0x50f5061002063,20),(0x40db002001007,81925),(0xf70f6003002001,20484)]) (
L [(0xd610d003002063,233492),(0x40120e0002001,233477),(859199651188885,81995),(0x40120e0002001,5)])) (
L [(0x5004069002095,20),(0x4105003002001,233477),(73746719078096897,57),(74033279296086017,57)]))))
def s25_st7 (i : Nat) : List Nat := getW swAt (s25_stT7.get (0,0) i)
def s25_hT7 : BTree (List Nat) := N (N (N (N (N (
L [[28680],[28680],[28680],[36871]]) (
L [[1308659725,21709058],[234913801,4847142311719173],[805568520,0xea7641803ec803],[151257096,0xea7e41403ec802,4401484]])) (N (
L [[893504311304,4589953],[282637],[872452127,61442516],[2611558363140,61442575]]) (
L [[3573647708168,4657753524256968,4440273],[327689,0xfae22803ed986],[53271,0xfae45c03ed90c],[57387,4767627377623430,4337800]]))) (N (N (
L [[53257],[32782],[721473545],[53257]]) (
L [[235143177,4372877],[134254606],[100818958],[126990]])) (N (
L [[520159240,61475090],[65549,0xea8a430041f805],[134381584],[893940502536]]) (
L [[217095,61548817],[0x59026008009017],[134479881,0xfae31403ec803,0xfb63283ab4a08,4110542],[241687,0xeab243403ed90c]])))) (N (N (N (
L [[24584],[53256],[65544],[65544]]) (
L [[0xe034023009044,4657947871424897,4440273],[3161213407270,4196672],[962206928903,4110474],[1090572297,22118918]])) (N (
L [[0x3b006009039010],[234905613,61446278],[893504335880,0xfaa33003ee081],[962207047689,0xfee62c03fb982]]) (
L [[139322,0xea928280537a02],[57375,4552537563955717],[962207035405,5882877970156038,4552476359322061],[32784,4552397977518528,5472393]]))) (N (N (
L [[57353],[253961],[36878],[155670]]) (
L [[2061735645248,4126723],[134479881,0xfb631403ec984,0xeab234403ed8ca],[155662],[2130454831117,0xeabe80003eb9c0,0xfae33003eb808,4110483]])) (
L [[65544],[134254608,4552398033541568,4100488],[5497776275465,4552392607576448,0xfac33003e9183,61499660],[53256,61507851]])))) (N (N (N (N (
L [[53256],[36877],[32781],[32781]]) (
L [[53291],[1124126736,4589573],[134373385,61450634],[36880]])) (N (
L [[2405248847903],[2405416722441,61450513],[270389,61450386],[218259472]]) (
L [[234934281,4657677288587655],[65571,61540626],[0x5800e00600d03a],[235098125,0xeac441405371c2,0xfe072c04199c7,4257806]]))) (N (N (
L [[57352],[53257],[253961],[57353]]) (
L [[57353,61516294],[57353,61518341],[36878,61522433],[1073958921]])) (N (
L [[218132488,4522192],[234934280],[3848408461365,4136968],[151060488,4552467826760131,0xfe403403e91cc]]) (
L [[962207154185,0xfb63143ab4902,0xfae34403eb8ca],[57353,0xfae32803ed8c5,0xfae3443ab6910,4118740],[155712,61557268],[57353,61567500]])))) (N (N (N (
L [[32781],[143366],[53257],[32782]]) (
L [[57352],[270344],[151269440],[962710487049]])) (N (
L [[637599758,61458964],[637599758,0xea7a83803f9949],[235036685,0xea7223014b410a,61466892],[218247182,0xea8a8043aa21c1,21713410]]) (
L [[126983,5873738222508422],[4123386740745,4552394755060096,4239828],[134254605,5875938319446407],[53256,5891668694479361,4552473139446217,4239824]]))) (N (N (
L [[989995021],[151060511],[213001],[0x7042026008019,4616244812490947,4106387]]) (
L [[234934310,0xeab622003eb887,4110474],[218140680,4976547528894983],[1090555920,0xea8282003f91c1],[117473289,4572118375873028,4634634]])) (
L [[53256,61507852],[587464717],[53256,61509892],[57352]]))))
def s25_h7 (i : Nat) : List Nat := s25_hT7.get [] i
def s25_k7 (j : Nat) : Bool := stOKF false s25_T s25_t 6 16 s25_st6 (s25_st7 j) (s25_h7 j)
set_option maxHeartbeats 0 in
lemma s25_c7_0 : sp s25_k7 16 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c7_1 : sp s25_k7 16 16 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c7_2 : sp s25_k7 16 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c7_3 : sp s25_k7 16 48 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c7_4 : sp s25_k7 16 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c7_5 : sp s25_k7 16 80 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c7_6 : sp s25_k7 16 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c7_7 : sp s25_k7 8 112 := D (by decide +kernel)
lemma s25_C7 : sp s25_k7 120 0 := (rs s25_c7_0 (rs s25_c7_1 (rs s25_c7_2 (rs s25_c7_3 (rs s25_c7_4 (rs s25_c7_5 (rs s25_c7_6 s25_c7_7)))))))
lemma s25_I7 : LevelNF false s25_T 7 120 s25_st7 := levelStepF s25_B s25_W s25_I6 s25_C7
def s25_stT8 : BTree (Nat × Nat) := N (N (N (N (N (N (N (
L [(845661914271750,3858780164),(863735136653318,3858780164),(845661914271750,3875557380),(0x511a003002001,283)]) (
L [(74028199507402753,81925),(0x4e003157002001,335565135),(0x164004016002001,81925),(74033284748681217,81925)])) (N (
L [(0x40f6003002001,81925),(0x96003012002001,3909111812),(0x4096003002001,954373),(0x4003012002001,3909112104)]) (
L [(0x17f003002001095,335564811),(0x17f003002001095,81925),(0x17f003012002001,335564811),(0x4003012002001,233816)]))) (N (N (
L [(0x400302c002001,336252933),(0x6900300d002001,335564804),(0x400312e002001,81925),(0x406e12e002001,81925)]) (
L [(0xb004126002001,167941),(0xb004012002001,119),(0x416e003002001,167941),(0x96003126002001,687886340)])) (N (
L [(96546056027770979,1374473437187),(0x4085003002001,336252933),(845661914271843,957009924),(0x5004061002095,495636)]) (
L [(0x4043003002001,956322088),(0x4043012002001,956321803),(845661914271966,956321796),(0xdd04b18a002001,335564811)])))) (N (N (N (
L [(845661914271750,687886340),(864628489850886,687886340),(853427215142918,335564804),(0x24003002001063,335564804)]) (
L [(0x40030bc002095,81925),(0x40030bc002001,335565021),(0x4b0030bc002001,956383236),(0x400316a002001,81925)])) (N (
L [(0x4003052002001,335564810),(0x4012052002001,81925),(0x4126002001007,167941),(0x4150003002001,81925)]) (
L [(0x40030d9002001,336596997),(862154588688533,1374473437259),(862154588688533,335564875),(844566630502625,335564804)]))) (N (N (
L [(0x400302c002001,336842757),(855214626185217,335564804),(845662618918913,335564804),(0x401202c002001,81925)]) (
L [(0x4085003002001,956383237),(0x4085003002001,233477),(0x4b003002001063,82294),(0xd6003012002063,81925)])) (N (
L [(0xb00a0ef002001,81925),(84724792992735233,81925),(0x5004061002095,729108),(0x4067003002001,233477)]) (
L [(0x4096003002001,1642501),(0x4b00300200118c,81925),(0x4192003002001,81925)]))))) (N (N (N (N (
L [(0x4122003002001,81925),(0x4123003002001,81925),(0x4124003002001,81925),(0x4125003002001,81925)]) (
L [(0x40db003002001,81925),(0x4003012002001,335565056),(0x4003012002001,956322048),(0x4003012002001,20736)])) (N (
L [(0x4003052002001,82093),(0x4064002001007,81925),(0x3614e002001007,20484),(0x4057003002001,82093)]) (
L [(0x4003002001095,336605499),(0x4186012002001,233477),(0x4186162002001,81925),(0x4187162002001,81925)]))) (N (N (
L [(865455807930369,3917345738756),(0x9d1330a2002001,81924),(865043491069953,335564804),(0x4134003002001,81925)]) (
L [(0x4003083002001,956383237),(76279924880576611,81925),(0x4096008001063,81925),(5066687153967203,956321796)])) (N (
L [(0xd60040030020b1,81925),(844566630502577,335564804),(0x406e016002001,81925),(0x415c003002001,81925)]) (
L [(0x188004003002001,233492),(0x3d0030020010ca,335564804),(0x403d0030020ca,81925),(0x3d18e003002001,335564804)])))) (N (N (N (
L [(845661914271750,956317771),(0x401e003002001,2868985861),(855213922361350,335564804),(0x4024003002001,336191493)]) (
L [(0x416c003002001,81925),(0x4b0030020010fc,81925),(0x4043003002001,167941),(0x96003012002001,687886340)])) (N (
L [(844566546616419,335564875),(844566546616419,3917345738756),(0x61016002001063,335564804),(0x67003002001063,335564804)]) (
L [(0x4b003002001095,335565060),(0xf6003012002001,20484),(0xd604b003002095,81925),(0x4b003002001095,335565021)]))) (N (N (
L [(0x4003141002001,81925),(0x4003142002001,81925),(0x4143012002001,954373),(0x4143144002001,81925)]) (
L [(0x40030e0002001,956383237),(859199651188885,335564804),(0x40030e0002001,81925),(0x1700030020010bd,956383236)])) (
L [(0x5004061002095,233492),(0x4161003002001,957030405),(0xb004016002001,233477),(0xb004012002001,233645)]))))) (N (N (N (N (N (
L [(0x4003002001120,335565035),(0x411f003002001,81925),(0x5121003002001,700699),(0x401e003002001,81925)]) (
L [(0x4003012002001,233563),(0x40f7003002001,1462277),(0x401600200110a,81925),(0x4e003002001095,335565063)])) (N (
L [(0x414c003002001,81925),(0x4b00300200114d,81925),(0x43003012002001,3925889028),(0x4043003002001,958469)]) (
L [(0x4003012002001,956322042),(0x4003012002001,20730),(0x4183003002001,81925),(0x4003002001095,335565188)]))) (N (N (
L [(0x40ee00d002001,335564811),(0x40ef00d002001,335564811),(0x400302c002001,336261125),(0x8a00300d002001,335564804)]) (
L [(0x85003002001063,335564812),(0xc085003002001,81925),(844566630502499,335564812),(0xfa003002001063,81925)])) (N (
L [(0x4067003002001,81925),(97109141893423281,81925),(0x4067016002001,81925),(0x5b0040030020b1,82265)]) (
L [(0x4003012002001,233686),(845661914272140,956321796),(0xb004012002001,233477),(0x4b003012002001,233768)])))) (N (N (N (
L [(0x4127003002001,81925),(0x4003038095006,81925),(845661914877958,335564804),(0x4b003002095006,335564804)]) (
L [(0x4085003002001,81925),(0x40dc003002001,167941),(95983173250322684,336936965),(0x414a003002001,168111)])) (N (
L [(0x4057003002001,335565096),(95138748588630017,956321796),(0x4057003002001,335564811),(0x4152003002001,233477)]) (
L [(0x43003002001095,335564804),(0x4043003002095,81925),(0x96003002001095,335564804),(845661914271893,956321796)]))) (N (N (
L [(0x401200d002001,956321803),(0x400313e002001,81925),(0xf300400300d001,336191493),(0xaa003030002001,335564804)]) (
L [(0xd6003002001063,233492),(0x40960080010de,81925),(0xd600317a002063,81925),(0xd6114003002063,81925)])) (
L [(0x400315f002001,335565055),(0x4003012002001,335565055),(0x4b061002001095,81925),(0x4061102002095,81925)])))) (N (N (N (N (
L [(845661914271750,3909111812),(845661914271750,3925889028),(0x4003002001007,335565035),(0x57003002001006,335564804)]) (
L [(0x4003162002001,335565056),(0x4003169002001,335565056),(0x40030bc0020fc,81925),(0x4003083002001,81925)])) (N (
L [(0xd6003002063007,81925),(0x4e003002001007,335564810),(0x4003002001007,335565055),(0x40da016002001,81925)]) (
L [(0x4b012002001095,335564811),(0x4012002001095,335565115),(0xd604b003002095,335564811),(0x4b003002001095,1374473466077)]))) (N (N (
L [(0x40f200d002001,335565111),(0x400302c002001,336822277),(88101874086977537,335564804),(0x4139003002001,81925)]) (
L [(0x40dc003002001,233477),(870057328513226,335564804),(0x4003175002001,81925),(0x43085003002001,335564804)])) (N (
L [(0x415e003002001,81925),(0x415e016002001,81925),(0x400f003002001,5),(74592380690370659,335564804)]) (
L [(0xdd00418a002001,335565195),(0x18b00418a002001,81925),(0x18b00417a002001,81925),(77405824787419358,335564804)])))) (N (N (N (
L [(0x4024003002001,336199685),(0x400312b002001,81925),(865040806711303,335564804),(0x6700300d002001,335564804)]) (
L [(95983173250322684,336261125),(0x16d0030020010fc,81925),(0x5155003002001,41),(75998449903865955,82039)])) (N (
L [(84724655553781761,81925),(0x5b004016002001,20),(0x4b0030bc002001,0xb2014005004),(0x40030bc002001,957030405)]) (
L [(0x960030020010de,3917345738756),(0xdd00418a002001,335564811),(0x4316c003002001,335564804),(0x430f6003002001,335564804)]))) (N (N (
L [(0x4b003002001063,82248),(0x41460ef002001,81925),(0x4149003002001,81925),(0x414a003002001,82248)]) (
L [(0xb04b0ee002001,81925),(0x17e0040ef002001,81925),(0x408a003002001,81925),(0xb17f0ee002001,81925)])) (
L [(84724243236921345,233477),(0x4e003012002001,57),(0x96003012002001,957009924),(0x4096003002001,233645)])))))) (N (N (N (N (N (N (
L [(863941295083526,3875557380),(80521428440457217,20),(845661914271750,336494596),(80783524507947014,335564804)]) (
L [(0x40f7003002001,233477),(0x4016002001095,81925),(0x4e003002001095,335564811),(0x4e003002001095,81925)])) (N (
L [(0x4003012002001,3909111819),(0x4146012002001,233477),(0x4b003002001063,82240),(0x41430ef002001,81925)]) (
L [(88664896551526401,335564811),(0x182003012002001,335564804),(0x4182003002001,81925),(0x4003012002001,335565050)]))) (N (N (
L [(0x400300d002001,687886347),(845662098825217,487428),(0x400312f002001,81925),(865040806711395,335564804)]) (
L [(75998450172305409,487428),(0x4003083002001,336936965),(0x416f003002001,81925),(0x1700020080010bd,335564804)])) (N (
L [(0xb00a0ee002001,81925),(0x4096003002001,233477),(0x408a003002001,729093),(0x4003157002001,82264)]) (
L [(0xb04b18a002001,81925),(0x960030020010de,956321796),(0xb0dd18a002001,81925),(0x960df003002001,956321796)])))) (N (N (N (
L [(0x85003002001006,335564804),(0xeb003002001063,81925),(0xd6003002063006,81925),(0x4024003002001,335564812)]) (
L [(0x40030d4002001,81925),(95983173250322531,336936965),(0x406e16b002001,81925),(0x414a126002001,81925)])) (N (
L [(0x4057003002001,335564810),(0x4151003002001,81925),(0x40030fe001007,729093),(0x96057003002001,335564804)]) (
L [(0x4b003002001095,336605188),(0x4b003002001095,82179),(0x403d003002095,81925),(0x16c003002001095,335564804)]))) (N (N (
L [(0x400302c002001,956383237),(0x409600300d001,956383237),(0x409600300d001,335564811),(0x409600300d001,233477)]) (
L [(845661914271843,233547),(0x4003112002001,81925),(844568677322851,335564875),(0x50d6003002063,1544212)])) (
L [(0x4069003002001,729093),(0x4003012002001,957009930),(0x4e003157002001,335564810),(0x4003157002001,335565055)])))) (N (N (N (N (
L [(847448620666886,335564804),(8444455677861889,335564804),(847723498573830,335564804),(0x2400300d002001,335564804)]) (
L [(0x3d168003002001,335564804),(0x4168003002001,81925),(0x4105003002001,81925),(0x4003002001095,335565062)])) (N (
L [(0x4061002001007,335565021),(0x61069002001007,335564804),(0x4069002001007,81925),(0xf5003002001063,81925)]) (
L [(5066687959273621,335564804),(0x40df003002001,233477),(0x4043012002095,335564811),(0xb004043002095,81925)]))) (N (N (
L [(0x413500d002001,956383237),(0x40f100d002001,335564811),(0x40f100d002001,335565110),(0x40f200d002001,335564811)]) (
L [(0x4173003002001,81925),(0x174003002001063,956321796),(0xd6009003002063,81925),(0x8a003002001063,335564804)])) (N (
L [(95983173250322684,336252933),(0x400e003002001,167941),(0x400e003002001,5),(98234973064007779,81925)]) (
L [(0x18f0030020010ca,335564804),(0x40430030020ca,81925),(0x4300300200118c,335564804),(0x404300300218c,81925)])))) (N (N (N (
L [(0x4024003002001,335565096),(0x4003129002001,335565035),(0x4024003002001,335565098),(0x4003012002001,335565035)]) (
L [(0x4096003002001,167941),(0x406e012002001,233477),(0x4b003012002001,487428),(95983242238238721,233477)])) (N (
L [(0x61003002001063,956383307),(0x69003002001063,335564804),(0xb00a016002001,81925),(0x4069003002001,82093)]) (
L [(0x4b003002001095,233492),(844566630502549,335564804),(0x4162002001095,81925),(0x189003002001095,81925)]))) (N (N (
L [(0x4146145002001,81925),(0x4057003002001,81925),(0x4147003002001,81925),(0x4003012002001,3909111818)]) (
L [(0x1740030020010bd,956321796),(0x417b003002001,81925),(0x417c003002001,81925),(0x4003012002001,335565181)])) (
L [(0xb00a162002001,81925),(73746718826438657,233492),(0x4e003012002001,233476),(0x4096016002001,233477)]))))) (N (N (N (N (N (
L [(0x4024003002001,81925),(0x4003012002001,1379187839265),(0x4024003002001,335565089),(0x40990a2002001,81925)]) (
L [(0x4003012002001,1466459),(0xd6004016002001,81925),(0x167003012002001,335564804),(0x40db003002001,335565021)])) (N (
L [(0x4143012002001,233477),(0x4b061002063007,81925),(94012783837843463,335564804),(0x360020f9001007,20484)]) (
L [(0x4003162002001,335565050),(0x4185003002001,81925),(0x40120d9002001,335564811),(0x4b003002001095,336605195)]))) (N (N (
L [(0x400302c002001,81925),(0x4003030002001,81925),(0x51300a2002001,20),(0x41310a2002001,20)]) (
L [(0x171003002001063,81925),(0x4003083002001,336261125),(0x4003083002001,337059845),(0x4012083002001,81925)])) (N (
L [(0x500400315a0b1,20),(0x415b003002001,81925),(0x40fb003002001,81925),(845661914271921,956321796)]) (
L [(0x189003012002001,956322088),(0xb189012002001,233477),(0x4003012002001,956322189),(0x4b003012002001,233476)])))) (N (N (N (
L [(0x4b003002095006,81925),(0x4024003002001,335564811),(0x24003012002001,956321796),(0x4024003002001,233477)]) (
L [(0x414a126002001,167941),(0x4b003002001063,82039),(95983173250322531,336261125),(0x406e0ef002001,81925)])) (N (
L [(0x4003153002001,81925),(0x40030f8002001,956383237),(0x40030f8002001,81925),(0x40030bc002001,1380093808650)]) (
L [(0x4003002001095,335565060),(0x4003002001095,335565014),(0xd6004003002095,81925),(0x4003002001095,335565021)]))) (N (N (
L [(0x409604300300d,81925),(0x4b0030ac002001,335565119),(0x40610ac002001,336855045),(0x4b0030ac002001,336855044)]) (
L [(5644205552574563,57),(844566630502499,956383307),(844566630502499,81995),(868751658455139,956383307)])) (
L [(0x5004061002095,82179),(0x5004061002095,1441812),(0x504b061002095,20),(88383419192451221,81925)])))) (N (N (N (N (
L [(0x4016002001006,233477),(0x4124016002001,81925),(845661914271750,335564878),(0x4024003002001,335564810)]) (
L [(95983176370888956,81925),(95983588687749121,81925),(95983175414587393,81925),(0x40090bc002001,336936965)])) (N (
L [(0x4e003002001007,335565135),(0x4e003002001007,233492),(0x4003050002001,956383237),(0x4009052002001,81925)]) (
L [(0xdd003002001095,335564811),(0x4003002001095,335565192),(0x188004003002095,81925),(0x40030d9002001,4664147973)]))) (N (N (
L [(0x400302c002001,335565114),(0x401202c002001,335564811),(0x400302c002001,335565115),(865046074761217,335564804)]) (
L [(0x4085003002001,337076229),(0x85003012002001,956321796),(0x4085003002001,337080325),(0x4003012002001,20849)])) (N (
L [(0x50d6003002063,729108),(0x4b003002001063,233650),(0x40030fe001063,729093),(0x4156003002001,233492)]) (
L [(78531724694261982,335564804),(0x4190003002001,335565021),(0x4043003002001,335565021),(0x4043003002001,1642501)])))) (N (N (N (
L [(0x406100d002095,81925),(0xa00302c002001,81925),(0x401600d002001,335564811),(0x401600d002001,335565101)]) (
L [(0x40df003002001,167941),(0x4003012002001,487436),(0x4b06e002001095,81925),(0x4003002001095,167941)])) (N (
L [(0xad00c003002063,233492),(0x4003083002001,336252933),(95983173250322531,336252933),(96264648227033187,335564804)]) (
L [(0x4003012002001,956322013),(0x18b004012002001,233477),(0x4003012002001,233787),(0x96043003002001,956321796)]))) (N (N (
L [(0x4b003002001095,81925),(0x41460ee002001,81925),(0x414b003002001,81925),(0x4146016002001,81925)]) (
L [(0x1800040ee002001,81925),(0x4181003002001,233492),(0x40ee002001095,335564811),(0x40ee002001095,81925)])) (
L [(0x4003012002001,957010216),(0x69003012002001,20484),(99923891979296769,81925),(0x4069003002001,81925)]))))))
def s25_st8 (i : Nat) : List Nat := getW swAt (s25_stT8.get (0,0) i)
def s25_hT8 : BTree (List Nat) := N (N (N (N (N (N (N (
L [[687345815560,61442562],[687345815560,61442562],[234934280,0x4e2c8103a9aa02],[0xd00100f035007,20498508]]) (
L [[721760264],[4504218891456520,0xfc434c03f10cf],[1392824333],[1392775176]])) (N (
L [[0x100d02d00702b042,57349,0xfaa51c03e9047],[1992982376457,4616251254954447],[68870668352,21147910],[570478601,4118919]]) (
L [[1993099804680,0xfa4368043c0d5],[962207158288,21799431],[0x2b01001600400e],[4054935719945,4110410]]))) (N (N (
L [[4467487563784,0xfc804013ec10b,61561111],[2956044828681],[618609782821],[0xd02b00e008025,0x4fbe34803e914e]]) (
L [[2336596463629,0xecc644003f8946],[1443226509320,0xecbe21c1519186,62064845],[343748481067,0x53104443b2b105],[1993452138505,4164051]])) (N (
L [[100696073,4596510511682049],[0x100800d043039009,59,0xeba2868047f08b],[0x1004006039009010,64,0xeba28083ae39c1],[134271019]]) (
L [[3917127667721,22438148],[3917144428557,5896001243533574,0xedc2454053788a],[0x3b00600800900d],[1140908041]])))) (N (N (N (
L [[687345795085,61491714],[687345795085,61499906],[0x100e009025023007,16,4767969901162949,20720135],[3367355088910,0xea9880813bf201,4155843]]) (
L [[618609782821],[721674249,0x51dc43c14fb904],[9854235659264009,0xfba3443ae298b,62015761],[3642853838862]])) (N (
L [[0x2600e035044007,4141269],[0x3b003026035009,0xfcc5201463a07],[167825417],[282987694567501,4126722]]) (
L [[0x100604f044008035,43,0xfc803c3b04a09,4136976],[1101004836901,0xed9681803fba04,4176395],[962223702032,0xed9e8143b699c4,0xedaa7283b06a09,0xfe4240040b1cf,0xfe405003e91d3],[5222948810765,0xedb24643b62a07]]))) (N (N (
L [[0x100a00602a02b008,14,0x502c43c03f200f,4695143419218196,61618455],[637566985],[36878,0xeb228203ac7a02,0x4fb483403f218d],[2955155640334,4695272268282370,61655444]]) (
L [[956366862],[0x100600e00d009039,59,0xecee2183ae8984,0xed0e448040600a],[167809038,0x54e48201538a02],[36878,0x54e48343b42201,62147092]])) (N (
L [[0xf00901600d,0x52e844014b9908],[251711497],[134381584,61851918],[419483656,5455861584486666,0x53104443afe891,61872274]]) (
L [[824784826432,22532358],[50368526,0x560a8201451a03],[0x100500900602d031,14,0xfc851c03e9047]]))))) (N (N (N (N (
L [[771813384],[1099662823439],[549906972687],[687919112]]) (
L [[0x100d00803e009034,35,0xfb20083ad4881,0xec7c8303af4109,4442449],[688119821],[687919112],[0x100600e00d008029,59,0xec0a6140505141,0xec5883c3ae1887]])) (N (
L [[549873291302,21258631],[2955809947664,21262477],[270379],[3917228314662,61681925]]) (
L [[268488712],[412468023304],[687919112],[893806350344]]))) (N (N (
L [[0x103700d00e008009,61],[537124873],[0x100e02c02503e009,13,4110738],[956338190]]) (
L [[0x104002600a044043,143366,5792656757246351,0xfaa3440409891,4642568685156625,0xece64583b38914],[1140908041,0x53ce80c1532202,62106068],[151269440,62081537],[0x4000d00800e009,0xecee80c3b38a01]])) (N (
L [[893588267026],[268578829,0x528281c14a0201],[0x1008043009010028,176162],[0x100f008040010028,14,0x4e782180400142,0x4e78348139e0cb]]) (
L [[335597576,0x521c44c156d105],[9571661305241607],[9571661137502253,5924176171700544],[1511962882093,5517321]])))) (N (N (N (
L [[218140680,0xeac28103ab1a02],[235098119,0xfa42543ab2906],[207064616967,61549058],[117477384]]) (
L [[0x1005043009010031,14,0xfee51c03e9047],[50397193,0xec9a8201450a03],[343748481067,0x53104443b27105],[453042185]])) (N (
L [[0x100e00d00800901f,32,0xeb7283c03eb18f,61729243],[0x101002301f00d008,34,0xfaa80803eaa01,61729054],[1512952725520,4624698399230466],[6194855088914448,21467649]]) (
L [[550762483728,0x55848143b699c1,4552405550148104,4100495],[520122377,0xfa41201562986,0x558c73c03ea948,62327248],[550762512393,0xedba6103b6a940,0xff61283b72987,62343636],[0x5400803c010009,4551981364457857,0xfa46101563a03,0xec32820040b185,0xfb20283b72a09,4239835]]))) (N (N (
L [[268587022],[0x100e00800d040045,5,0x508882803eb941],[0x3b02d01d00d009],[0x3b02601d00d009]]) (
L [[962291048456,4754449401981204,4634776],[134483984,0xebe282403f91c1,62212377],[0x100e009007008042,38,4572119449975300,4976402574289287,62220561],[8165591923875848]])) (
L [[53256,0xec3a43c3b1090e,21799185],[9857190613745677,61942036],[53256,21805330],[352374792,0xec524483b0f105]]))))) (N (N (N (N (N (
L [[32781,0xea6e8143a99203,61463046],[618576187406],[16920589],[302051336]]) (
L [[4054583398409],[5566629994504,0xec904280438002,0x52be24414af890,20900113],[962290937872,0xec8a81c14aea02],[1993502457864,4124885]])) (N (
L [[0xe01d01700d009],[50397198,0x50ce8201433203],[184334],[0x503700e01902b,0x50d84441435905]]) (
L [[134254605,0xfae23003ed987],[687919113,4110409],[0xa00e023026012,4118865],[0x102600e034010008,82,4440277]]))) (N (N (
L [[4673075445774,61581583],[0xf02b01600d009,61589775],[0x4400601600800e,0xeaea45003f2010,61593879],[69877137472]]) (
L [[822140944],[822140937],[587513869,62077441],[2817649594384,61762057]])) (N (
L [[1512583626767],[0xe03b00d02e012,0xfba04c03ee84a],[0xe01600d02d00f,0xfd603c03f3848],[0xe03b00d02e012,0xfba05003ee84a]]) (
L [[687412928521,0xed843143b44903,0xfae1283b82986,62236884],[3917077319694,22438408],[53256],[57353]])))) (N (N (N (
L [[151068687],[53256],[3436007419912,61508098],[0x3300300d008007,61516291]]) (
L [[956338190],[956497929],[6193000367734793,4554594852155780],[196643]])) (N (
L [[962223697977,4137098],[151027726,4611495653067137],[962173390857,4149386],[956358664,4118850]]) (
L [[0xe00802600602b],[0x1008043009010031,14,0xfa411c03fb940],[0x1009008043028059,57345],[100700168]]))) (N (N (
L [[218136585,0xeb384443acc90f],[100921381],[413558550590,61663499],[218365990,0xfae0383acea09]]) (
L [[155661],[0x2a01e00904000f,0xfb251003ef943,0xed2a6503b488cf],[962609811494,62167176],[1258446862,0xed328501502a10]])) (
L [[0x100d00702600802e,922837010,5581349733789905,4855953379758102],[0x103500700f02f02e,241707,4583192891748559,0x532683c03ee9cf,5581347643990546,0xec0286c049c09a],[65545],[0x3a01f008010025,0xfe40343b059c5,0xec1a34803ef80e]])))) (N (N (N (N (
L [[687345979399,61467138],[2749014003720,61475330],[0x2e00e01000900d,0xfb27103a9f203,61479429],[962827685895]]) (
L [[687919112],[134471693],[0x8023009043025,4657884520657220],[413457985573]])) (N (
L [[234917904],[0x100e00800902e00d,16],[0x3b03c00802e00d,4133078],[0x101e01603504004d,53257,0xfe21083ad8181,0xeb626500411142]]) (
L [[5703951503369,0xed828203b5b202,5724211083723150],[5704438042633,22409738],[0x100802e00d00901f,14,4657679437095304,4184282],[0x900800e00701f,5867554543178243,4657838349758738]]))) (N (N (
L [[0xf00e00d009,61614351],[32782,0xeb0e45c3ac0914,61602075],[3023791251465,20955405],[69357178888]]) (
L [[36872],[1993754042382],[0x900600e035025,4257805],[822120462]])) (N (
L [[0x1002009010040043,13,4516801304562049,0x52b465014ac9cb],[0x100d009010040043,34,4516801304562049,21688724],[2405701816328,0x52be5183aef042,0x52c272814b0188,21696654],[6197053910716432,4624698399230466]]) (
L [[369156105],[1191239689],[962844717065],[0x100605502800e040,9,0xfbe61003ec983,62163213]])))) (N (N (N (
L [[302043144,4100116],[2955072032805],[4261345792013],[0x100d00800f016026,43,4578382545037568,4106256]]) (
L [[0x103e00903500d034,155683,4657535554564481,0xfee61403f8005,4657762114191573,62032151],[5772486430729,0x522460c0400941,0x544461014dba03,62040584],[151048200,0x544a23015120cb],[275045744654,0x540a8201502202]])) (N (
L [[618727038989,0x5204440147b108],[234934281,0x52086381481189],[0x101d02603500e009,43,4620169339463943,61745697],[0xe00d005015035,0xeb924440403811,61745302]]) (
L [[4055942332431,0xedea46c03f8914,4163869],[0x5902b04403400e,62369923],[6047549108267,4100233],[0x100e01904202b026,88,4100233]]))) (N (N (
L [[687261941774,0x50988201425a02],[5292121346097],[0xe00602b035031,4102471],[327688]]) (
L [[36872],[9575785329365005],[284292928299016],[4509235765370888]])) (
L [[550829592589,0x532e4483b17910],[687345819656,0x53382183b19985,61958604],[0x3900d00e008009,4847144459620614,0xec6a45c03e9817],[3298686140424,0xebd641803ec802,0xec7a4403b1c890,61970706]])))))) (N (N (N (N (N (N (
L [[234934280,0x4e2c8103a9aa02],[0x8001012035007,20504651],[234934280,0x4e2c8103a9ca02],[756149178376,20492804]]) (
L [[352583688,0x4fba4443b2210a],[962290937872,0xec8281c14dfa02],[402706440],[962207137808,21799431]])) (N (
L [[0x4002200600900d],[413004783624,4766017],[65545,21176834],[0x3b02601d00d009]]) (
L [[369135629,4149386],[184334],[4506004960108589,0xecfc4141554085,0x555222403e9047,0x4f8873003f214c,4137295],[550393384973,4118919]]))) (N (N (
L [[134270985,61573391],[251695118,20906190],[1157779465],[0x100300903f01000e,8,61579779]]) (
L [[618592747534,0xecc2840151aa0f],[4399170863113],[805507081],[235143176]])) (N (
L [[253960,21561616],[352583688],[453017664,61765894],[503472137]]) (
L [[1511962996745],[893487452224,0xfb631803ec805,0xfb633003ec98b,0xed723443b4a90d,0xedfa3603b7c917],[134254654,0xedf42083b81181,0xed7e320043c043,0x559c33c3b4e109,22444304],[618928308288,0xedfa20c03ed882,0xed4641c03ed886,22407447]])))) (N (N (N (
L [[3367522852871],[0x100e009007012010,8,20726274],[6756567789637648],[2405366288393]]) (
L [[0x100102602b008042,3,4519342852006404,0xeb9262803ee948,0xec9224803ee94c],[0x1034008043044009,22],[822317070],[570658825]])) (N (
L [[0xe00500903900d],[1090834440],[32781,0xeb6a804146c1c1],[0x101d00704203b009,30,4299215]]) (
L [[0x5902304102e00d,62282177],[151027728,0x545c8083b679c1,0xec2281c15611c3,4552334683597256,62316685],[772026376],[0x100802701a010007,89,4176321]]))) (N (N (
L [[53256,0x502e44403f2091,0x50304543acc914,0x4f644603acd916],[4948054020110,61632780],[5016773517321,61638922],[352583689,0xeb2c4283ac50ca]]) (
L [[167809038,0xed128243b43a02],[2886369234981,62154961],[0x2605400801000e,62159361],[155664]])) (
L [[419483656,0x531044414c490e,61880466],[0xe00900700d008,0xec0a4683b00919],[0x100700902f02e008,16],[481825054728]])))) (N (N (N (N (
L [[2542838775815],[0xf00c02b026],[3024261021731],[251715593]]) (
L [[1100551888904],[0xa02b00803e012,4442449],[5635215458319,61942164],[1090572296]])) (N (
L [[1040400393,61688083],[1107329067],[1107329037],[1006669840,61680135]]) (
L [[618609565709,0x557480c043c1c3,0xed66824043c1c9,4616250181358030,5331161],[1442967560,0x557821403eb802,0xed6e248155e890],[0x100802700d009050,14,4767630598707591,4137424],[962509058061,0xed662203b5e046,0xed7a22c03f2149,62261456]]))) (N (N (
L [[234934281,0xeafc444140410e],[134275081,0x50164403ac090f],[134275081,0x50164403ac090f],[0xf00e00d009,61614351]]) (
L [[846418164252681,62120396],[412954411022,62114307],[36878,0xecfa43c15338cf],[0x900100402900e]])) (N (
L [[9854785431826470,0x522445c04151c1],[0x100900d02b02302d,59,0xfaa51c14a6085,21653650],[2405701816328,0x529810814a7081,0x529e7283aec946,21659790],[2611575050256,21674126]]) (
L [[2336697274375,5050817],[1124257806],[822140937],[36878,22438292]])))) (N (N (N (
L [[1580699013134],[0x100d00c02a007009,55,0xea6e8403a9920e,0x4f4084c03ec9d3,4162011],[0x3800b00902300d,0xfa424813d0904,0xff675013d1112],[57353,0xfb273c13d1a0e,0x4f4a84013d220f,0xeac286c3ab2212]]) (
L [[893504303168,22049030],[412467912712],[57353,22059535],[962223702029]])) (N (
L [[0x102300e00400d01f,38,0xeb824603ade88e],[0x101900e00401f00d,35,0xeb8246403ea9c1],[0xf00901600d,0x51ee440147b108],[755027976,0x51f2448147c092]]) (
L [[1374540562445,0xec3a81c3b711c3,4552334683621832,62351502],[53256,0xedda4643b79201],[218263568,0x532881c1564202],[687329230864,21799431]]))) (N (N (
L [[0x2b02801d00800e],[0xe01d01700d009],[0xe023010042008,61675666],[4055019589645,61671706]]) (
L [[0x2900f00600e008],[0x100d00900e00702d,5,0xfa411c1542105],[637607944],[5360991657993,0x551c83c03ec9cf]])) (
L [[251691021,0x533244014cc108],[1392562184,0xec524343b11105],[687345778702],[893705715776,21813520]]))))) (N (N (N (N (N (
L [[0xe00900d00800f],[0x101700e007009008,30],[0x100801200b02300d,9,4100242],[618609659919]]) (
L [[990023689,0xec6083c03f300a],[2337770889225,0xec6285014b3902],[618542600206,0xec7084c044f9d0,5263771],[151207998,0xebc842c03ec804,61985294]])) (N (
L [[36872],[50397193,61680131],[1099561992201],[549806321679]]) (
L [[549973954601,4118919],[0x102600d009042029,234901546,0xfb651c03e9047],[0x2b02200e00d009],[771805192]]))) (N (N (
L [[0xd00e009008025],[889344009],[0x2602002500e009,20955470],[0x2602002500e009,20955469]]) (
L [[1258328078,0x54a4808150b9c2],[0x603400904400e,4108686],[0x104002a010009044,57350,4695143361720334,4642648125229530],[654348302,0xecde62c3b34a07,4695272228317707,62097812]])) (N (
L [[9290186328432647],[4260876066824],[0x100500601000e031,9,0xeb76218149e105,5249146898311175,0xebaa6500419010],[0x3b00600e00400d,0xebaa80804191c2,61733006]]) (
L [[385933325],[53256],[2817649573901,22452492],[57353]])))) (N (N (N (
L [[50397192,0xeaba80c3aac9c3],[32781,0xeaae4283aa8904,0x4e7844c03e9093],[962290810889,61526278],[412467908616,0xfa413c3aaf105,61544594]]) (
L [[956497929],[687261941774,0x540a8201502202],[0x100700900804400e,22],[0x100901000702b043,570482714]])) (N (
L [[0x900803e010025,4102157],[282637],[0x3e02b00800d045,0x512260803eb941,0xeb6a828146b98a,4644356447189068,21428370],[117477384,0xfaa4440415104]]) (
L [[6116167835664,4176321],[0xe00800702b010],[0x100802e00d026041,14,4699390010702144],[0x100e001041034059,274479]]))) (N (N (
L [[57353],[0x2a02501600d009],[117506057],[8728610865205257]]) (
L [[893688897550,0xebd261c3b4b846,0xed122283b4e848,0xed421343b4c88c],[8726342887596045,0xed4e80403ed9c1,4642301363415562],[5222898479118,0xed5e8043b561c1,0xfe45183b30203,61827601],[0x2600e00400d009,4323473]])) (
L [[771817480,0x53284403b0890f],[549772791824,61888960],[618525687816,0xec2a5083b06940,0xec325183b08983,0xec3a7383af8087],[65567]])))) (N (N (N (N (
L [[167804941,20672962],[0x102200d01000900f,14,0x4edc65003f580f],[151052296,61487618],[0x100900800f01600d,18,61485337]]) (
L [[0x8023009043025,4657884520657220],[618827829285],[0x8007009043025,0xfac53403eb149],[4054801485832]])) (N (
L [[0x100802600e010041,118827,0xeb5c80c03f1003,0xfc402803f1004,4552488170491923],[962207047693,4552334682986947],[5292490280968,0x516a44403ef891],[3643239600192,21258628]]) (
L [[0x5700903403e008,4532396313788801,0xed6243c043c0c9,4767707966013712,4767506044797141,22411542],[1090572296],[53256,22409422],[0x800904d03500d,4571786590433542,0xed92250040f811,62286100]]))) (N (N (
L [[167829513,4137359],[549906866189,61626882],[2886436163592],[0x2c01e00d03e009,0xfae04813eba01,0xfc834c140aa12]]) (
L [[956358665],[956358665],[151060494],[1191239689,0xed1083c3b41a01]])) (N (
L [[637591568,0xebc224414b390e,0xebd28483af2911],[0x100900800e00d01d,73738,0xebd282014b4a02,0x52d64403af690e],[218247184,0xebea8043afa1c1,0xebda44814b6202],[962173534216,0x52e441403fb803]]) (
L [[0xe00d030040009,0xfb261403ec983,0xedea76c3b84a09,62376475],[3574134464521,0xee048383b85104],[57353,0xee1a44c3b8320e],[151097387,0x51e8444157c905]])))) (N (N (N (
L [[0x3a00d00800102b],[0x104000800702503e,9,20871442],[0xf00e00d009,61557007],[0xf00e00d009,61569295]]) (
L [[0x1037022040023030,53257,0xeca421403eb802,62052498],[549990723593,0xecb235003eb84a],[962123272208,22114820],[4055539679245,0xecba4481517a07]])) (N (
L [[335699981,61761809],[9856022885974054,21530891],[2405953716262,0x522445c04151c1],[0x3000d02602e040,4176347]]) (
L [[989888521],[36872],[36872],[893588111369,0xedcc41805378c6,5896078494709964,0x558a45403ea8d5,4110552]]))) (N (N (
L [[50397193],[4507242263011336],[285117612351496],[0x100801d03e035028,721473606]]) (
L [[4509235211722760],[335699976,0x5218444147a905],[274440],[0xe01e008027010,0x532881c13f2202]])) (
L [[0x800700e00900d,4514183],[36872],[1292185613],[687919112]]))))))
def s25_h8 (i : Nat) : List Nat := s25_hT8.get [] i
def s25_k8 (j : Nat) : Bool := stOKF false s25_T s25_t 7 120 s25_st7 (s25_st8 j) (s25_h8 j)
set_option maxHeartbeats 0 in
lemma s25_c8_0 : sp s25_k8 32 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_1 : sp s25_k8 32 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_2 : sp s25_k8 32 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_3 : sp s25_k8 32 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_4 : sp s25_k8 32 128 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_5 : sp s25_k8 32 160 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_6 : sp s25_k8 32 192 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_7 : sp s25_k8 32 224 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_8 : sp s25_k8 32 256 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_9 : sp s25_k8 32 288 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_10 : sp s25_k8 32 320 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_11 : sp s25_k8 32 352 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_12 : sp s25_k8 32 384 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_13 : sp s25_k8 32 416 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_14 : sp s25_k8 32 448 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c8_15 : sp s25_k8 3 480 := D (by decide +kernel)
lemma s25_C8 : sp s25_k8 483 0 := (rs s25_c8_0 (rs s25_c8_1 (rs s25_c8_2 (rs s25_c8_3 (rs s25_c8_4 (rs s25_c8_5 (rs s25_c8_6 (rs s25_c8_7 (rs s25_c8_8 (rs s25_c8_9 (rs s25_c8_10 (rs s25_c8_11 (rs s25_c8_12 (rs s25_c8_13 (rs s25_c8_14 s25_c8_15)))))))))))))))
lemma s25_I8 : LevelNF false s25_T 8 483 s25_st8 := levelStepF s25_B s25_W s25_I7 s25_C8
def s25_stT9 : BTree (Nat × Nat) := N (N (N (N (N (N (N (N (
L [(0x193003002001006,335564804),(0x4003002001006,942085),(0x194003002001006,335564804),(0x4003002001006,946181)]) (
L [(0x4003002001095,336605189),(0x4003002001095,5905661957),(855213921538197,335564804),(845661914271893,335564804)])) (
L [(0x403d003002001,81925),(0x4003016002001,335564810),(0xa004016002001,81925),(0x40030bc002001,2986426373)])) (N (
L [(0x400302c002001,81925),(855214106091521,1374473465860),(845662098825217,1374473465860),(845662098825217,956321796)]) (
L [(0x4003012002001,167941),(0x4003012002001,487429),(0x406e003002001,956383237),(0x4009003002001,82039)]))) (N (N (N (
L [(0xc6003002001006,335564804),(855213921538054,0xab014005004),(0x400300200119c,81925),(0x40030020ca006,2868985861)]) (
L [(0x4b00318a002001,335564804),(0x4b00317a002001,335564804),(0x43003012002001,1377073909764),(0x960030020010de,335564804)])) (
L [(0x50040030021b6,20),(0x50041b7002001,20),(0x50041b8002001,20),(0x4061003002001,7398834181)])) (N (
L [(0x5004003002001,427),(0x5004003002001,428),(844566546616327,335564804),(0x4061002063007,81925)]) (
L [(844566630502499,335564804),(868751658455139,3917345738756),(868751658455139,335564804),(0x1700030020010bd,335564804)])))) (N (N (N (N (
L [(5067442967547910,1374473437187),(91761048599662598,335564804),(90916623669530630,335564804),(844562385891334,1374473437259)]) (
L [(0x40030020011d4,81925),(0x97004003002001,81925),(0xc603d003002001,335564804),(0xaa0030020011d5,335564804)])) (
L [(0x406e003002001,2986426373),(0x4061003002001,167941),(0xc003002001063,2986426373),(845936792178787,335564804)])) (N (
L [(0x40030ac002001,2868985861),(0x40030ac002001,956383237),(0x40031a4002001,81925),(0x4143003002001,3909173253)]) (
L [(844563962925245,335564804),(860848918630499,335564804),(0x4b003002001063,2030125061),(853427215143011,335564804)]))) (N (N (
L [(872874827059299,335564804),(845318316888163,335564875),(845318316888163,3917345738756),(0x40090a2002001,81925)]) (
L [(0x4003002001095,336252933),(0x4003002001095,2986426373),(0x61069003002001,335564804),(0x4069003002001,956383237)])) (N (
L [(0x17f003002001007,335564804),(0x4b003002001007,0xb2014005004),(0x1b0003002001007,335564804),(0x4003002001007,957030405)]) (
L [(0x17f003012002001,335564804),(0x43003012002001,1377325568004),(0x4043003002001,336261125),(0x4003012002001,3917345738764)]))))) (N (N (N (N (N (
L [(872393790722054,335564804),(845661914271750,1374474604548),(0x9900300d002001,335564804),(0x4099002001007,81925)]) (
L [(0x43003012002001,956321796),(0x96003012002001,956321796),(0x4096003002001,233477),(0x4003012002001,956322088)])) (
L [(0x4003157002001,335564812),(0x4009016002001,81925),(0x4043003002001,81925),(0x40030ee002001,335564810)])) (N (
L [(0x9600301200d001,335564804),(0x409600300d001,81925),(0x41a3003002001,81925),(845662098825217,1377073909764)]) (
L [(844562503307363,1380093808644),(869370133745763,335564804),(0x40030020011c4,81925),(0x4003002001063,336936965)]))) (N (N (N (
L [(845318316888071,3917345738756),(0x400300d0020b1,81925),(0x6100300d002001,0xb2014005004),(0x40610a2002001,81925)]) (
L [(0x98004003002001,81925),(845661914272220,335564804),(0x40031dd002001,81925)])) (
L [(0xb004016002001,81925),(0x4e003012002001,335564804),(0x4109016002001,81925),(0x4096016002001,81925)])) (N (
L [(0x4003002001007,335565144),(0x4003002001007,1377292013578),(0x4e003002001007,335564804),(0x4e003002001007,81925)]) (
L [(0x40030ef002001,335564812),(0x903d003002001,335564804),(0x9043003002001,335564804),(0x4009003002001,337076229)])))) (N (N (N (N (
L [(844562386268166,335564875),(860780199153670,335564804),(860848918630406,335564804),(845661914271750,1374473469956)]) (
L [(844563426054344,335564804),(876791837233352,335564804),(0x40031d7002001,81925),(845661914271944,335564804)])) (
L [(0x4003157002001,335564810),(0x61067003002001,335564804),(0x4067003002001,81925),(0x4003012002001,1377292013578)])) (N (
L [(0x4146003002001,956383237),(0x40031a7002001,81925),(0x4061002001007,336855045),(0x4b003002001007,336855044)]) (
L [(0x85003012002001,335564804),(0x4085003002001,81925),(845661914271843,1374473437251),(0x43003002001063,335564804)]))) (N (N (
L [(0x4b0030a2002001,335564804),(0x413500d002001,81925),(860986542137345,335564804),(0x40f100d002001,81925)]) (
L [(0x4b0030bc002001,335564804),(0x40030bc002001,2868985861),(0x40030bc002001,956383237),(0x406e003002001,7197507589)])) (N (
L [(0x4b003002001007,956383236),(844569633624071,335564804),(844569650401287,335564804),(844566630502407,3917345738756)]) (
L [(0x41cd003002001,81925),(0x41ce003002001,81925),(0x4003002001095,1374474706955),(0x4003002001095,335565114)])))))) (N (N (N (N (N (N (
L [(0x5004003002001,231),(0x5004003002001,405),(0x4b003002001120,335564804),(0x4099003002001,336715781)]) (
L [(0x403d003002001,335564811),(0x40c6003002001,335564811),(0x4043003002001,335564811),(0x4043003002001,956383237)])) (
L [(844563946147939,1377292013572),(844563946147939,335564804),(867995744211043,1377292013572),(867995744211043,335564804)])) (N (
L [(0xf300400300d001,81925),(0x41a2003002001,81925),(855214106091521,0xab014005004),(845318316888264,335564804)]) (
L [(0xb004003002001,167941),(0x4003126002001,167941),(0x4003012002001,119),(0x5004016002001,20)]))) (N (N (N (
L [(0x4024003002001,81925),(0x43003002001006,335564804),(845661914271750,1374474633220),(845661914271750,1374473437259)]) (
L [(0x4043003002001,336199685),(845661914272140,335564804),(0x4b0030020011da,335564804),(0x4b003012002001,6727684100)])) (
L [(0x50040030021bb,20),(0x50041bc002001,20),(0x4109003002001,2986426373),(0x4061003002001,337006597)])) (N (
L [(0x6114e002001007,335564804),(0x61036002001007,20484),(0x4b061002001007,335564804),(0x4061002001007,956383237)]) (
L [(0x4b0030020010bd,335564804),(0xaa0030020010bd,335564804),(0x40030020010bd,956383237),(0x40030ee002001,335564812)])))) (N (N (N (N (
L [(0x4016002001006,81925),(845661914271750,1374473461764),(0x400306d001006,81925),(0x6e003002001006,335564804)]) (
L [(855213921538518,335564804),(0xc60030020011d6,335564804),(0x40030020011d6,81925),(0x40c6003002001,2868985861)])) (
L [(0x4064003002001,81925),(0x4003016002001,335564812),(0xc004016002001,81925),(0x40030ef002001,335564810)])) (N (
L [(0x4003002001063,336887813),(0x4146003002001,2030125061),(89790723762688099,81925),(0x4003002001095,81925)]) (
L [(0x174003002001063,335564804),(0x9003002001063,335564875),(0x9003002001063,3917345738756),(860780199153763,335564804)]))) (N (N (
L [(0x19f00300d002001,335564804),(0x1a000300d002001,335564804),(0x41a10a2002001,81925),(865455807930369,335564804)]) (
L [(95983176370888705,81925),(0x40030bc002001,336936965),(851915386654819,335564812),(875073850314851,335564804)])) (N (
L [(0x4003002001007,335565045),(0x57003012002001,335564804),(0x4057003002001,81925),(0x4003002001007,335565014)]) (
L [(0x4003002001095,336261125),(0x4003002001095,2030125061),(0x908a003002001,335564804),(0x408a003002001,956383237)]))))) (N (N (N (N (N (
L [(81346474461368419,81925),(0x40030020010b1,81925),(0x4099003002001,2986426373),(0x4099003002001,956383237)]) (
L [(0x41d1003002001,956383237),(0x1d2004003002001,956383237),(0x4003012002001,233477),(0xb004162002001,956383237)])) (
L [(0x4003002001006,81925),(0x40030021b5063,81925),(855213921538225,335564804),(845661914271921,335564804)])) (N (
L [(0x400300d002001,81925),(0x610030ac002001,335564804),(0x40030ac002001,336252933),(0x40030ac002001,2030125061)]) (
L [(844562503307453,335564804),(0x90020080010bd,335564804),(0xc003002001063,336261125),(845661914271843,335564812)]))) (N (N (
L [(845936976732161,335564804),(0x401600d002001,81925),(0x6100300d002001,3917345738756),(0x6e00300d002001,335564804)]) (
L [(0x4043003002001,335564810),(0x4003012002001,1380664233994),(0x4061003002001,6727745541),(0x4003012002001,3917345738762)])) (N (
L [(0x40030020b1007,81925),(0x4003002001007,82011),(0x4003052002001,81925),(0x4003002001007,687947781)]) (
L [(0x17f0030ee002001,335564804),(0x41c8003002001,81925),(0xb0040ee002001,81925),(0x40030020011c9,81925)])))) (N (N (N (N (
L [(0x4003002095006,81925),(845661914271750,1374473465860),(845661914271750,956321796),(0x4003002001006,337227781)]) (
L [(0x4043003002001,336191493),(0x4043003002001,2868985861),(0x96043003002001,335564804),(845661914271966,1374473437334)])) (
L [(0x4003016002001,233477),(0x5004016002001,57),(0x4003012002001,233645),(0x5004003002001,41)])) (N (
L [(0x4143003002001,2030125061),(0x400300200114d,81925),(0x4003002001007,3925950469),(0x4143003002001,2986426373)]) (
L [(845661914271843,3917345738756),(845661914271843,956321796),(844568677322851,335564804),(0x4b003002001063,6325092357)]))) (N (N (
L [(0x50040f1002001,20),(0x50040f2002001,20),(0x41a1003002001,956383237),(872531414228993,335564804)]) (
L [(0x414a003002001,167941),(0xc06e002001063,81925),(0x6e0021bf001063,335564804),(0x6e1c0002001063,335564804)])) (N (
L [(0x4061003002001,7197507589),(844566546616419,335564804),(0x61003002001063,0xb2014005004),(0x36003002001063,20484)]) (
L [(0x4187003002001,956383237),(844563308613781,335564804),(0x4012002001095,335564811),(0x4b003002001095,335564811)]))))))) (N (N (N (N (N (N (N (
L [(0x4003002001006,1658885),(0x4099002001120,81925),(844562385887520,1374473437259),(0x5004003002001,230)]) (
L [(0x4b003002001095,335564804),(0x4b003002001095,81925),(0xaa003002001095,335564804),(0x4003002001095,956383237)])) (
L [(0x4061003002001,82039),(0x500c003002063,82093),(844562503307363,1377292013572),(0x9003002001063,1377292013572)])) (N (
L [(868751843008513,3917345738756),(0x400300d002001,337227781),(0x400300d002001,3917345738763),(0x40aa00300d001,335565043)]) (
L [(95983173250322684,81925),(0x4003002001063,82039),(0x4009003002001,167941),(0x406e002001095,81925)]))) (N (N (N (
L [(0x40030020ca006,81925),(845661914271750,1377040355332),(0x24003002001006,335564804),(0x24003012002001,335564804)]) (
L [(0x40030020010de,81925),(0x400318a002001,335565021),(0x400317a002001,335565014),(0x4003012002001,335565014)])) (
L [(0x4e003157002001,335564804),(0x4e003157002001,81925),(0x41ba003002001,81925),(0x40030020011bb,81925)])) (N (
L [(0x610020f9001007,335564804),(844563795152903,335564810),(0x6100205f001007,335564804),(0x4061002001007,336261125)]) (
L [(0x1740030020010bd,335564804),(0x90030020010bd,3917345738756),(855213921538237,335564804),(845661914271933,335564804)])))) (N (N (N (N (
L [(0x4003002001006,957030405),(872462510198790,335564804),(867995744210950,335564804),(845936792178694,335564804)]) (
L [(0x40030020011d5,335565043),(0x40030020011d5,81925),(0x403d003002001,336191493),(0x403d003002001,2868985861)])) (
L [(0x4016002001063,81925),(0x4b003002001063,2986426373),(0x4003002001063,957030405),(0x4009003002001,956383405)])) (N (
L [(0x4b003002001007,335565119),(0x4003002001007,335565221),(0x40030020011a6,81925),(0x4061003002001,336887813)]) (
L [(0x4003083002001,81925),(5066687153967203,335564804),(844562503307363,3917345738756),(0x40030020630bd,81925)]))) (N (N (
L [(0x40030ac002001,81925),(860780383707137,335564804),(860849103183873,335564804),(0x900300d002001,3917345738756)]) (
L [(0x4069003002001,81925),(0x4003162002001,3917345738762),(0x4003162002001,335564810),(0x40030bc002001,335565141)])) (N (
L [(844563308613639,335564804),(0x4b003002001007,335564811),(0x4003002001007,335565115),(844563426054151,335564804)]) (
L [(0x4003012002001,956321804),(0x40c6003002001,335564812),(0x4161003002001,336261125),(0x4003002001095,1377325568011)]))))) (N (N (N (N (N (
L [(0x40030020010bd,81925),(0x4099003002001,336252933),(0x4003002001063,336715781),(0x4099003002001,2030125061)]) (
L [(0xb004012002001,233477),(0x4b003012002001,233476),(0x189003012002001,956321796),(0x41d0003002001,956383237)])) (
L [(0x41b3003002001,2986426373),(0x40030020010b1,335564891),(0x40030020010b1,82011),(0x40030020010b1,335565236)])) (N (
L [(0x40030ac002001,335565119),(0x40030ac002001,336855045),(0x610ac002001007,335564804),(856244713689095,1374473437259)]) (
L [(0x414a003002001,2030125061),(0x1c5003002001063,81925),(0x40030020010ca,81925),(0x414a003002001,956383237)]))) (N (N (
L [(0x40030bc002001,81925),(0x40030a2002001,335564810),(0x400300d002001,957030405),(867995928764417,335564804)]) (
L [(84724243236921345,81925),(0x4e003012002001,81925),(0x40030020011bd,81925),(0x43003012002001,1374473461764)])) (N (
L [(0x4003002001007,956383405),(0x1af003002001007,335564804),(0x4003050002001,81925),(844563795152903,3917345738756)]) (
L [(0x4b0030ee002001,335564804),(0x9003012002001,956321796),(0x4009003002001,7633715205),(0xb0040ee002001,336261125)])))) (N (N (N (N (
L [(872531229675526,335564804),(855076482584582,3917345738756),(0x400300200119a,81925),(0x4003002095006,335564811)]) (
L [(0x40031d8002001,336191493),(876929276186826,335564804),(0x40031d8002001,81925),(845661914271946,335564804)])) (
L [(0x4061002001095,81925),(0x5004061002095,20),(0x400309b002001,957030405),(0xb004003002001,957030405)])) (N (
L [(0x1a8003002001007,335564804),(0x4143002001007,81925),(0x40030020010c8,81925),(0x4003002001063,336855045)]) (
L [(0x96003002001063,335564804),(845661914271843,1380664233988),(0x4003002001063,337076229),(845661914271843,335564875)]))) (N (N (
L [(861055261614081,335564804),(0x40f200d002001,81925),(0x1a100300d002001,3917345738756),(0x5004135002001,20)]) (
L [(844562503307363,335565141),(844569868505187,335564804),(0x6e012002001063,335564804),(0x1c0003002001063,335564804)])) (N (
L [(844566630502407,335564804),(851915386654819,1374473437281),(0x40030bc002001,335564810),(0x61003002001063,29480991084548)]) (
L [(862154588688533,1374473465860),(0x40030d9002001,335564811),(0x4003002001095,1378734854155),(0x4186003002001,956383237)])))))) (N (N (N (N (N (N (
L [(0x4099003002001,4748034053),(0x4003002001006,957460485),(0x4003002001006,2870063109),(872325071245318,335564804)]) (
L [(0x18b004003002001,956383237),(0x4b003012002001,956321796),(0x189003012002001,335564804),(0x4003012002001,956321803)])) (
L [(845661914271843,1377292013572),(0x4003002001063,956383405),(0x4009003002001,957030405),(0x40610ef002001,81925)])) (N (
L [(845318316888266,335564804),(845319088644097,335564804),(0x4003030002001,336191493),(0x4003030002001,81925)]) (
L [(0x40031c1002001,81925),(0x50040031c2001,20),(0x5004003002001,451),(0xc003002001063,7197507589)]))) (N (N (N (
L [(845661914271750,1377073909764),(91761048784216065,335564804),(90916623854084097,335564804),(865453123571719,335564804)]) (
L [(0x1db003012002001,335564804),(0x40030020011da,81925),(0x400300200118c,81925),(0x4003012002001,1642501)])) (
L [(0xb004016002001,2986426373),(0x4109016002001,2986426373),(84724243236921345,2986426373),(0x4109003002001,81925)])) (N (
L [(0x406e002001007,81925),(0x4003002001007,7197507589),(844562386268167,335564875),(844569583292423,335564804)]) (
L [(0x4088003002001,81925),(0x4003012002001,1377325568012),(0x40090ee002001,81925),(0x40c6003002001,81925)])))) (N (N (N (N (
L [(0x4003002001006,167941),(92886948506505222,335564804),(563499726417926,1374473437187),(5066687036928006,1374473437187)]) (
L [(0xaa0030020010ca,335564804),(855213921538250,335564804),(0xaa0030020010c8,335564804),(0x40031d7002001,336191493)])) (
L [(0x4061003002001,957030405),(0x4061016002001,2986426373),(0x4061016002001,81925),(0x4003157002001,1377292013578)])) (N (
L [(0x4146003002001,336261125),(0x4003002001007,3909173253),(0x4061003002001,3909173253),(0x4003012002001,954373)]) (
L [(844563308613731,335564804),(0x4012002001063,335564811),(844563426054243,335564804),(0x85003002001063,335564804)]))) (N (N (
L [(865524527407105,335564804),(0x9d00d0a2002001,335564804),(5067445651906561,335564804),(845321001246721,3917345738756)]) (
L [(0x500400306d001,82095),(0x90030bc002001,335564804),(0x40030bc002001,335564811),(0x40030bc002001,336191493)])) (N (
L [(0x4b003002001007,1374474326020),(0x4003002001007,335565021),(0x4b003002001007,27556845735940),(0x4b003002001007,3917345738756)]) (
L [(0x408a003002001,81925),(0x4003162002001,3917345738764),(0x40030020011cc,81925),(0x4161003002001,956383237)]))))) (N (N (N (N (N (
L [(855557518921734,335564804),(845318316888070,1374473465860),(0x9d00d002001006,1374473437187),(845318316888070,1377040355332)]) (
L [(0x41d0003002001,81925),(0x41d1003002001,81925),(0xb004162002001,81925),(0x40030020011d3,81925)])) (
L [(0x4b0030020010b1,335564804),(0xaa0030020010b1,335564804),(0x40030020010b1,956383237),(0x500400306d001,729108)])) (N (
L [(0x50040030ac001,729108),(0x40030ac002001,335564811),(0x40030ac002001,336191493),(0x4b0030ac002001,335564804)]) (
L [(0x1c6003002001063,335564812),(0xc003002001063,956383237),(5066687037284451,83902467),(844562503307363,1377325568004)]))) (N (N (
L [(0x400300d002001,167941),(0x19d00300d002001,335564804),(92886948691058689,335564804),(855557518921827,335564804)]) (
L [(0x4003012002001,956321802),(0x403d003002001,335564810),(0x4161003002001,2986426373),(0x4003002001095,1377292013579)])) (N (
L [(0x4003002001007,167941),(844563962925063,336261124),(844563962925063,0xb2014005004),(844563962925063,335560779)]) (
L [(0x4009003002001,337420293),(0xb0040ef002001,2030125061),(0x41cb003002001,81925),(0xb0040ef002001,81925)])))) (N (N (N (N (
L [(8444455493308422,335564804),(8444458093780993,335564804),(0x401e003002001,81925),(0x3d003002001006,335564804)]) (
L [(845661914271966,335564804),(0x4043003002001,335565096),(0x4043003002001,337076229),(0x4b00318a002001,1374474326020)])) (
L [(0x4043003002001,2986426373),(0x4b003157002001,335564804),(0x61003012002001,956321796),(0x40030020011b6,81925)])) (N (
L [(0x4003012002001,958469),(0x4143003002001,956383237),(0x40031a9002001,81925),(0x50040031aa001,20)]) (
L [(0xd6003002001063,81925),(0x50d6003002063,20),(0x4b003002001063,233492),(844566630502499,3917345738756)]))) (N (N (
L [(855076667138049,3917345738756),(845318316888213,335564804),(845319021535233,335564804),(0x400302c002001,335564811)]) (
L [(0x4003002001063,336031749),(0x406e003002001,2030125061),(95983173250322531,81925),(0x40030020010fc,81925)])) (N (
L [(0x61003002001063,335564875),(0x61003002001063,3917345738756),(0x4061003002001,956383405),(0x4061157002001,81925)]) (
L [(0x4003002001095,335565115),(0x4003002001095,335565263),(862154588688533,335564804),(0x40030d9002001,81925)])))))))
def s25_st9 (i : Nat) : List Nat := getW swAt (s25_stT9.get (0,0) i)
def s25_hT9 : BTree (List Nat) := N (N (N (N (N (N (N (N (
L [[0xb001003008007,0xea6835413889c6],[0xa01200d008001,0x4e2670c13891c2,61450321],[0xb002001008007,0x4e2a718138a205,61464789],[0xa01200d008001,0x4e3070c138b9c2,0xea821443a9f203]]) (
L [[0x104100100802e010,39,0x54568083dd79c1,0xf7802403c70a08,0xf78a4583de0896,63596823],[286079399956496,0x54588083dd99c1,0x55862443c72a08],[0x1009002008043041,22,0x4fbe60803fb941,0x4fbe620148ca02,0x55886343de4a08],[0x100a009010003043,14,0xfee504139e0c1,0xf3e28083de6982,0xf7a26203aec8c7,0xf7b26343deaa08,64940443]])) (
L [[344134340628],[0x100d02f00f02803e,36897,0x51fa210147e181,0x51fc4643c04a12,21494171],[0x102f01500e00d021,22,0x520220c1480141,0x52063483c0898b,0x520a6503c0a912],[0x101d02b016035015,620810250,4518997089433603,0x520c21803f9806,0x520e41813e38c6,4519008900593678,0x521024403f9811,0x520e444141a0d1,4624571739195478,0x52126683c0e999]])) (N (
L [[0x101200f00a002025,135200,0x4f645003ac0840,0x4f5e10813ec001,0x4f6410c3b13982,0xec625103b0d044,0xecb65143b27045,0x4f6411c13d9006,0xec4a62013d9048,0xecb25243b28049,0xec665283b0e04a,0x4f6413013d904b,0xed625343b5704d,0xed665383b5804e,0xed721443b5a850,0xed761483b5e8d1,0xed6e14c3b5f8d2,0xed825503b50854],[0x2601200f008009,62236946],[2474152878089,0xed928243b64202,0xed7244813ed20f],[0x103901500e008009,59,0xed503443b66a08,0xeda27583b60111]]) (
L [[344553721866,0x51962043ad8840,0xf3ec2143cfc981,0xf4026183cfe946,0x541e51c3cf3887,0x54225301508148,0x542253c15091cc,0xf4162483d041cf],[618609594378,0x54282101501843,0x542a5203b91085,0xf42073c150b089,63981714],[0x101401500d029008,1,0xf40a440150b8d0,0x5432454150c111,63994134],[0x103000e008007015,1,0x543433c1486182,0x543634014d59cf]]))) (N (N (N (
L [[0x102301200f00e008,3574218100789],[0x100800300f035007,10,0xebf24383afaa02],[0x100300d009008001,10],[50388999]]) (
L [[0x100304404700e009,22,0xf92a8483ce9a0e,65145363],[0x100a00303c047009,90126,0xf9328483b8320e],[0x3900803100902a,5121676565320072],[0x103002804000f021,14,0xfbe51003ec942,0xfbe51803ec945,0xfb252803ec948,0xfb253003ec94b,0x53944483d6a90d,0xfb255003f8953,0xf94235c3e4e8d6,0xf88a66c3e0895b]])) (
L [[553652227,0x534e51014d3143,0x535612014d5047,21846030],[536948746,0x523a10813b7840,0x535c51814d6846],[553725962,0x535e10813c7040,0x536211814d8142],[283193181900808,0xf25a4543c96114]])) (N (
L [[16859146,0x50f050413f0940,0x50f4514143c845],[83968010,0x50f8104143d940,0x50fc514143e941],[4504149534191631,0x4e84804141a1c1,0x506a808141a1c2],[0x4301f001010003,62597330]]) (
L [[0x104000e02300d04c,2680596504579,0xf5f68043d7c1c1,0xf46080c13e19c2,0xf4b262803f9147,0xf5d24643c54a15],[0x100a04300403900d,253966,0xf5da478041f894],[0x100e00d009043039,131094,0x543080c153ca02],[0x102100603b008003,0x101d00f00d001009,69,0x54f680c13a0983,0x4e8262403eb946,0x4e8c2383d2688d,64481755]])))) (N (N (N (N (
L [[9290873506422793,0xeb1a80c03ec983],[0xb005003007008,0xeb2835413b61c6],[0x100b001002008007,45,0xeb3035413b6a05],[0x100e01000300900d,22,0xeb3c82c3acca04,0xeb2e8343ac920c]]) (
L [[2267759550467],[0x101401503900d008,9290873338597447,21018944],[2199375659016,0xeaba4481570883],[962374725645,61536771]])) (
L [[0x101d00e008010028,302010369,0xf05621c13ed186,0xf0f244414a30d1,0xf0fa45414a38d5,21639382],[0x101200902d02b008,20515,0xf1041141446881,0x529073013ee987,0x529414414a49cf,0xf10a34414a5891,0x52a22483c44911],[282437686972432,0x52ac45414aa890,63203608],[0x101000d009040043,536961034,0x52b0608139e0c1,0x52b660c3c48a02,0xeff26243c3ca03,21684635]])) (N (
L [[1237219168270,62359825],[0x101200800d040015,2542637473836,0x507a61813a0984,0x4f862301420a0b,0x4f8604403e9811,62368017],[344134340628],[0x100101400900702d,139272,0x508c6201422987,0xedfa4443b7c910,0xee0a4543b82114]]) (
L [[0x102100902301001f,0x4500100f00a003,0x51ba60403eb941,0x507680413f69c1,0x54b271c13a0987,0x51ba33c152d207,0x545284413a3191,20590745],[0x101000900d02b043,369156106,4767827109732545,0xf3e2808152d982,0xf3da80c152d983],[2199291727915,0x4f0e2443d13202],[0x100302500600e044,131085,0xf35680c13d91c1,0xfee5203d239c6,0xfee530152e18a,0xfee55413d9193]]))) (N (N (
L [[6475024513118222,0x4fc880c3b26202,20916742],[1237487489038,62009859],[0x100800903f01000e,67,0xec9a4643b22203],[2543174549525,0x4fd633c13f5144,20930768]]) (
L [[0x101404100802e010,39,0x532882014ed9c1,0xf29a45c3c3c090],[0x104300d021028010,40961,0xf17282014b3202,0xf28a45414ee090],[286011099877384,0xf2784603bc2881],[1237302956040,0xf2f62583cc7086,63740056]])) (N (
L [[0x100a02b01003e041,151207950,0x51a660c13cc0c1,0x51a86103bdfa03,0x51aa6143b8ba04,21406099],[0x100e04700a00900d,245782,0xef8480c04091c3,0xfe62403b87204,4231314],[962442039309,62798339],[0x3b01500a05200d,0x51ae2441420a01,0x519446c3be4911]]) (
L [[0x103901603400a00e,721457154,0x554a83c155220e,0xf68084c3d9c993],[755011598,64629020],[0x102b01000900e02d,212997,0x55502181553885,0xfa41203d45106,0xfc8538155488a,0x4f8825013e21ce,0x4f882543da4914,22368533],[0x100802600b00900d,35,0xf67847803ed988,64645408]]))))) (N (N (N (N (N (
L [[0x100100900d00800f,2268279726090,0xeac28081399182,0x4e3680c1399183,0x4e7a624139e0c4],[0x100900800b02300d,18,0xead280803f69c2,0xeaca718138b104],[0x100103e009008025,2199543410693,0x4e8223413a01cc,0x4e822383ab690d,0x4e8674413a110e],[0xf001010003,0x4e3c71413a21c4,20588621]]) (
L [[3917144485897,0xf7f44183dcd0c6,5121604684179847,0xfae130050514a,0xf86a74c3e189cf,0xf7ea46014ee8d8,5263386],[0x102900e009008015,57,0xfb200c3e16981,0xf2326143e1c883,0xf7fc2183dcf046,0x559a73c3dc60cc,0xf87c25c3e1c1d3,0xfa60603e21117,22407384],[687547351048,0xf88a1083b66980,0xf23a6101556143,0xf5a62183dd1045,0xf7203283d71906,0xf8942403c868cb,0xf70a3443e26851,65181842],[0x100e00d015009029,32775,0xf8aa2103e18981,0x559a61c3c90985,0xf8b284c040600c,0xf8c23603e2e917,0x55a23681568119]])) (
L [[0xf00802e026009,0xf09a4641492187],[0x30028040021015,0x524c33c1492882,0x523e65014938d0],[0x102d01202b020015,20529,63062476],[0x102100804403403e,15,0x52522101494181,0x52544643c20a12]])) (N (
L [[251715593,62327297],[0x102601300e009021,64,0xed8a5503b6494c,62286228],[0x101501400900e020,176166,0x503e55013ed14c],[0x102b02a02500e009,262201]]) (
L [[0x1040008043044009,22,0xf38a8443d22a01],[9009879465562126,0xf39280c3ce8a02],[0x100900a010001003,19,22155342],[688067461136,0x548a80815221c1]]))) (N (N (N (
L [[3024697217033,61917465],[6192518828003342,0x4f8051413a5144,0x4f8433813e08cb,20846932],[0x104002b01503e026,53256,0x4f8c41c13e2900,4578384692525322,0xec3a47403ea812],[2543157686293,0x4f9233c13e4149,20861136]]) (
L [[0x100300a02900e009,9290873338597459,20783168],[0x100300a009006039,1073917966,0xf97280815851c2,4616107391998093,64379022],[0x100500f026020014,258085]])) (
L [[2269135294485,0xf2886043b14940,0x52f860c3ca2883,0xf01261c14e0047,0xf29e2203ca5848,0x538414014e0849,0x53841483ca90d0,0xf1f265014e18d2],[0x100a00200903900e,32,0x538883c14e220e,0xf2a884c14e2993,63457819],[2268497743893,0xf13a10c13bb040,0x521621c14e3047,0x52005203bd1848,0x538e13c3cac1cc,0x52f873c14e40cf,0x533465014e48d0],[3299608760341,0x513450c14e5082,0x539834014e58cf,63465876]])) (N (
L [[0x101602604100d009,241693,0xee9c8143ba9204],[0x105900800902e00d,989999105,0xef2a47003f10dc,0xef3247c03f10df],[0x100e00700d026041,1511996391440,0xfc450413cc0c1,0xee6480c1450183,0xee5e8101450184,0x514064c3bca98f],[0x102000a041009010,38,0x514450414508c1,0x514050c141e1c1,0x51463143bcf9c3,0xef42530144f14b,0xef4a750145014f]]) (
L [[9008230684626953,0x52f6228154a187],[352509960,0xeae244813a0883],[0x100800e009015031,126982,0xfb202013a0883,0xeaea44813a0892],[4504012296720392,0x5492450154a913]])))) (N (N (N (N (
L [[0x100300900e012010,8,0x4f108243ae2a04,0xeb9283c13c4a0a],[8445348964003848,0x4f1880c13a9202],[0x102000903500d00f,553771018,0xeaea8081399182,0x4e9a80c1399183,20570308],[756501499913,61762050]]) (
L [[68887261193,0x503a7083b32a01],[0x100d02500903f001,270401,0xfae14403ef80f,0xfae05403ef813],[0x103f00102500e021,369172495],[963179982857,0x55d66343ba8a02]])) (
L [[0xf04102e03e,0x531e464149d884],[0x100100f026008028,77833,0xfe600814c5881,0x4ea622403ea845,0xfaa05014c28cd,0xf0b84603c670d7],[0x101201502d02800f,8193,0xec3a50014c8040,0x531600814c8881,0xef341103bfe843,0xef3612013a9807,0x53242283c00049,0xf1807303c2c8cb,0xf1a41403c6984f,0xf1ac1483c2e091,63302036],[0x100700e00902f02e,0x1023017016010035,241707,0xf1aa47c3c64215,63318562]])) (N (
L [[0x102901d04d014008,352374790,0xee8a4403ba20d0,0x50b4454142c911],[69273210900],[550527631369,62343617],[6196917025665033,0xedf48103b769c1]]) (
L [[687228358670,0xf5427403d4e981,64301467],[0x100304303903100e,2268061519882,0xf53a5083ae0840,0xf06a5103d2a983,0x53fc5143d31085,0xf3b072c3d3b886,0xf5525403d4a1cc,0xf5625503d570d2,64334228],[36878,0xf40080c3d4ea02],[0x100303100e04302b,25,0xf4088083cdb9c1,0x4f0e238152990c]]))) (N (N (
L [[6192655881236489,62126606],[0xf02500900e020,0xecd643014030cc,0xed0255014038cd],[0x2500f02003e009,0x501444014048cf,62138838],[0xf03f00900e020,0x501833413f18cc,0xed1253c3b3710d]]) (
L [[0x102004701202b009,3,0xf36a62414fb0c0,0x53f07603c0c94c,63818203],[0x100502b00f035025,18,0x53f424414fd086,63826193],[0x102602c00802b015,0x2502000d005012,0xfa401814fda04,0xfba52413eb886,0x52126303c0e98b,0x4fae04403e9011,0xf3722583ce0911],[0x100800100e014031,34,0x528a62c3ce3887,0xf39244414fe98c,0xf3a24543ce8114]])) (N (
L [[0xe00a02900900d,0xefbe80c3beb9c3,4552336831298052,21428369],[0x102b00800300d041,1073782793,0x51c28041470181,0x51c431803e9942],[0x100900800301004d,57406,0xefc2804145a1c1,4127047],[1157660685,62859777]]) (
L [[344134340628],[344134340628],[0x5300e04100d050,4767914066587793],[0xe00a043041010,63400456]])))))) (N (N (N (N (N (N (
L [[343614242826,0x4e4e5041393140,20529477],[343614238730,0x4e545081394940,20535622],[0x100a003023047009,22,61520387],[0x1002010007001008,1649653391375,0x4e5e4403aada0f,0xeaba4501398113,4100184]]) (
L [[1375161372680,0xf79241013ef884,21547283],[413189361672,0xee5244c1562084],[0x1014008009015031,6,0xf7a22103b641c0,0xf8281203dea904,0xf7de22813ed188,0xf82e24803f214b,0xf3e244c3e0c893],[0x100800d02b01502d,18,0xf7cc2183b661c0,0xfa41203df5106,0xf7b8230140f988,0xee624543e0e895,65083542]])) (
L [[0x1020008009012010,6,0x522680403f91c1,0x4e9480803f91c2,63015068],[0x1043020010023012,40963,0x522a804148a1c1,0x522a808148a1c2,0x5222348148b203,5387632767449301],[0x40004041009010,0xf06224c04151c1],[0x100e006020043041,22,0x523480c148ca02]])) (N (
L [[5630462244474913,62310733],[5912349135372320],[0x100e00f025040026,18,0xedbe4503b6da02],[0x102b02602500d009,4536576041023]]) (
L [[0x505300800d014,0x52906043b20940,0x529260c3d16883,0x54546201518987,0xf462338150884e,0x546634c3d1b910],[344553721866,0x51962043ada840,0xef722083d1c981,0xf47a5183d0b085,0xf43e21c3d00986,0x54205201507947,0x5468730150894c,0xf46273c150894f,64100498],[40981,0xec8a500151b040,0xf44a50c1513843,0x546e11c3d15044,0x5472120151c147,0xf4821383d1a9cc],[553725962,0x547e10813c7040,0x53961181520142]]))) (N (N (N (
L [[0x101301200a00300f,20481,0xeb1a5001399040,0x4e7e008139e941,0xeb9a50c3ade843,0xeb605103acd044,0x4e6e5143ae3085,0x4e645183ae3886,0xeb361201399007,0xeb801243ad6948,0x4e645283ae8149,0xebca530139914b,0xebfa5343af81cc,0xec1253c3b0384f,0xec185403b03050,0xec1c1481399151,0xec0054c3b08952,0xebda6503af4154],[0x100602b00f00d020,0x503102d012010,0x4f4c4603ae510c],[6474680428974094,0xff67603b00a02],[184606729,0xec1c80803ec982,0xec1a81003ec984,0x4f4685c13d2216,0x4f5286813d2a18,0x4f548803af921b,61835811]]) (
L [[5067100158873643,64385286],[0xa02701000300e,0xf9126203ce8a02,0xf8aa66c3e46a08],[0x103c00a00d003009,14,0x54be6383b83203,4184145],[956358665,0xf8bc84c157e212,65235483]])) (
L [[2267759550467],[553689091,20738112],[0x100501600d01502d,176142,0xf0ac41814dd086,4578444805318664,0x53162540411012,63080725],[69407428616,0xf25a4503c99113]])) (N (
L [[4535753936939,0xeed2238144798d,62638360],[412467941379,0x511e5383bb688c,62638291],[4879300964361,0xeeca4283bbf203,62654862],[352354317,0xef0a2541448891,62671125]]) (
L [[0x100a00900e010003,2267994443788,0x550460c03ec143,0xf60c80c15419c3,0x54cc4281541189,0x4e8c240146e88e],[688268570637,64510467],[0x100f00a00100800d,21,0x55022501514091],[0x800f026034009]])))) (N (N (N (N (
L [[0xa02100f03500d,0xeb4a7081399142,0x4ee670c13b90c3,0x4eea61813ba0c4,0xeb5614813bb147,61671828],[0x100900800f01600d,47,0xeb584843ad6a02],[69021532167,0x4ef671413a59c4,0x4efa13813be04b,20705361],[0xb003001007008,0xeb6835413bf9c6]]) (
L [[2267893800975,0xeaba80813c8182,22481288],[0x102101200f00e008,213040,0xfbe51803ef944,0xfb253003ec94a],[0x101201000f007001,553689091],[481388855310,22489365]])) (
L [[0x101501403402d008,8193,0x511010413e2140,0x4f881083bba881,0x52dc1101477843,0xf1202243c17045,0x52ec1383c571cc,0x52ec14414bc84f,0x52f214c14bc852],[2405433507849,0x52f884c14bd88a],[0x102600f04e00d009,33,0x513451814ab082,0x513412014be847,0xf16a62c14bf088,0x52fe34814be18c,21758356],[0x100700f02f03103e,9,0xf1628481494884,21760281]])) (N (
L [[0x100e00a04304c010,4,0x509680813e19c1,62425366],[0x100802b006035031,17092628,0x509a34013d998c,0xee2a44414270d1,0xee3245414278d5,21135576],[0x43041001010003,0xee4071414289c1],[0x104100a010001003,135235,62458066]]) (
L [[0x102600604300300e,536965136,0xf50a66c3d42203],[4503806087917582,0x54cc42414baa04,0xf512828153398a],[0x100d02901200400e,110598,0xfee63803fb98c,4512633081571612,64252189],[0x101000e009043044,131094,0x54d480c1534a02]]))) (N (N (
L [[0x100100800e009025,3986266595333,0x4f6023413d8088,0x4f6423813f990d,0x4fb47443b3090e],[0x3a02003e025009,0xecca43813fa90d],[0x101502502000900e,38,0xecd243c13e48cf,0xecda44013f60d0,20955476],[0x103e02b02500e009,0x103d03c01d052027,286788,0xfc85340409800,0xecc283413d900d,0x4ff483c13fc98f,0x4fe684813d8192,0xece256c13e9116]]) (
L [[2542704562197,0xf34230c1488843,0x53c861814f19c4,0x53ca5243cd2987,0xf352330148884c,0x53ce73414f30cd],[0x102500a005015009,61,0xf35a62014f1a04,0x4f9662c3bf6949,21971216],[0x2602500e014010,0xf35e7183cd3a03,0xfbe03c040980e,4545400418552015,0x53d434c03ef813],[0x100e006009043044,536961027,0x53d880c3ccea02]])) (N (
L [[6196573428281353,21074369],[0x100a039003042009,14,0xfcc5283be6987,0xefb074c3be89cf],[0x100304203902d009,2268061519873,0xeefa6103ace840,0x508a5183bc7085,0xef82520146d947,0xefc07303bec94c,21422415],[3161247191078,0xef2242413a09c1,0x5130458146e88f]]) (
L [[0x100a001008034010,2680395194433,0xf4b823c14cb208,0xf66a45c3d96914],[4604423245840,0x5402808155a1c1,0x556a2443c1ea08],[0x601b045029008,22102147],[0x100d02901401b008,21,0xf6bc2180402043,0xf6c62603da9896]]))))) (N (N (N (N (N (
L [[1236967424003,0x4e9e71413a71c4,20611150],[0x100a021010003001,18,20613198],[0x103e008005010028,2130790404097,0x4e8661813a0180,0x4ea844413a98d1,0xeaf245413a98d5],[282918303993864,61597973]]) (
L [[0x101b01400e015008,13,0x55aa21803ed943,64538901],[1374741889037,0x5592444156a110,22458648],[0x102901500a009008,57,0xf08a6183b91085,0xf8da2483e2c9cf],[1392541709,0xf8ce44c3e2c910,22460693]])) (
L [[0x100300f00d008001,49162],[0x100300601d00e001,33,0x4f6412c3c31201,21610706],[0x100a01000303e012,33,0xf0ca808149d982,21617032],[0x100600b00e010003,9289911333031946,0x525200803ef142,0xfbc5203c34a02,0x527a4301494988,0xefe623813a888d,0xf0da66c04a9850]])) (N (
L [[0x100f02500900e020,180242],[0x3b009008015025,0x506a424141a089,0x4e84438141a08e],[0x1008001026040052,0x2e00a02501200f,0x4fda32c141c88b,0xfa6040141d10b,0x4fda340141c890,0x4fda35c141d910,0x4e82768141e117,21096923],[0x100a00d00e009015,990007325,0x4fd223003ec80c,0x4fd224403eb811,0x507e444141f0d1,21096858]]) (
L [[4504149534191631,0x4e8480413b0981,0x53e681c14f9187],[0x100f03b00300800e,139297,0x549a70403ec941,0xfb251c03ef946,0xfb253015271c7,64121047],[1374624452624,0x549e25c03ec80e,22184215],[50389001,0xf4aa8083d28982,22186381]]))) (N (N (
L [[0x2500f02103e009,0xec5275813ea0cf],[5915304072876065,0x4faa33013ba880,0xec5a53c13eb0cd,20873620],[2611692613640,0xec6445013eb90a,0xec6a4743b1611c],[0x100100800e009025,3986031661099,0x4f6423413d9088,0x4f6423813ec90d,0x4fb47443b1c90e]]) (
L [[0x100d00702b00e031,3230117441541,0xf1444181494884,0xef0622403f6808,0xf2de24c3c9020e,0xf2cc4643cb9913],[0x100702f00902900e,65547,0xf248854044f981],[0x100100900d02d029,139272,0x53a445414e8914],[0xf02f03e00d,0xf2ea48014e991e]])) (N (
L [[9292934855852035,21354573],[0x104100d00903e003,33,0x517a710145f0c1,0x517c714145f8c5],[0x100a003044042009,81939,0xeee26101460040,0x518451c1460946,0xef625203bd6987,0x51885281461949,0x518c538146294c,0xef6a344146294f,0x518c5501464153],[1099679682573,0x519641413e19c1]]) (
L [[0x100e00a00803e044,176137,0x553c20813cc081,0xf62e83c3d8d20e,0xf63a84c3d90a12],[0x1009002008020015,17,0xf64c7301494148],[9290736956637205,0xf64c6043b28940,0xf65a20c3d94843,0xf6223403c20987],[2267910516737]])))) (N (N (N (N (
L [[0x100700200d008001,16,0xebba1483aec851,61802706],[0xf00300d008,0x4e784143af2a02,0xebbe4483aec90c],[0x100a00600d009008,41,0xebda8083af49c2,0xebe22643af110c],[0x100500100300800d,10]]) (
L [[550108336137,62556436],[0x101500700e03102d,34,0xf90a4181577886,0x55e023003f6808,0x4fcc4541577895],[0x102802000e009015,0x3b03103002d02b,0xedc280003ec800,0x4e7e20c03ec803,0x4e6422003ec808,0xfb20483e181cf,0x4e64348139f892,5950927431993618,65104283],[1580699021326,0x4e6480803ec982,0xfb276003ec989,4114851]])) (
L [[618609594378,0x52b810c14c3982,0x523e61c3c22986,0xf1f273c147f948,63461522],[86026,0x4fa05003ad0840,0x52ca10814cd141,0xf21a51414c0142,0x520a5183bd3846,0xf22e2303c88949],[1443243266058,0xf1b42143c1c843,0xf2325183c75105,0xf14e21c3c8e986,0xf2425303c62948,0xf2122483c7e9cf,63482130],[83927060,0x519410413e8940,0x524251414c5141]])) (N (
L [[550510989321,0xeea24543ba6911],[0x100d00a00e001003,20,0xeeaa348143284d],[0xe00a04d05200d],[0x103b00d00802802d,20481,0x50d44541434911]]) (
L [[688318906382,0x542e80c3d58a02],[0x100400e00d009039,1073782790,0xf54a7083cdd9c1,0xf40a80c3d5aa02,0xf4fa2383c1c98b,0xf5824640406011],[0x102300e010003043,1040318472,0xf58e80414f7181,0xf592364153b0c5],[687463215133,0xf5922443d66a09]]))) (N (N (
L [[2268279681034,0x4fc610813b3040,21006406],[2268279681034,0x4fcc10813c7040,21008454],[0x1015014026029008,6,62187797],[0x100f02001200900e,33]]) (
L [[0x30005009008014,0x53fe20814c5181,0xf3b411413ee982,0xf3ba6241490987,0xf3aa3443cf08ce],[69055033360,0xf3c07143cd39c1,22020174],[0x100d00600300e044,43,0xf35680413d91c1,0xf34680813d91c2,4545732246690246,4682082366402892],[2954988064782,0xf3c88183cec202]])) (N (
L [[0x100802600102d031,34,0x4fcc45413f3114],[0x103501002302b003,0xf00e001006,0x51ca60403eb141,0x51ce80414761c1,0x4f0c60803eb142,0x51da80814761c2,4624895967719621,4624907761529168,4624912056496468,0xefea56c3bf88d9],[0x1023019001028010,402743310,4624700546712065,0xeffa4743bfc919],[0x4300602b00e003,0x51e670414360c1,0x51e831413f31c3,0x503e54c14361c5,21471444]]) (
L [[0x100d00601b029008,86036,0xf6324543dbe911],[0x101000100d008003,0x4d044043041022,0x4fb06040409941,0xecc280413d91c1,0x4f647080409942,0x4fb061c0409947,4545733318322440,0xf7063643dc08d8,4337755],[5703951573005,0xf710808155d9c2,0xf71a8203dc49c8,0xf70223c041994d,4767843199662160,0xf72235c042b954,64792793],[0x104700d008009003,83,0xf6d67040444941,0x514070c03ec143,0xf6ec8143db6985,0xf73a5383dcc9c9,0xf70623c3dd098e,0xf7223543d74090,22112474]]))))))) (N (N (N (N (N (N (N (
L [[0xa00f00d008001,0xea8c808138d9c2,0xea96148138e9c3],[0x100300f00800500d,7,0xea80810138f1c4,0xea8c814138f9c5,20512850],[134254605,0xea648143aa7a04,0xea9681c3a9da06,0xeaa282c139020a],[343614242826,0x4e485041391940,20523333]]) (
L [[0x100e00a00d003041,9,0xf76a50413cc0c1,0xee6480c3df0983,0xebba31c3de0985,0xf7d28243df2989,0xff61443df698e],[1374439931913,0xf4526083ddc941,0xf7ec70c3df8943,0xebc23183de2984,0xf1d281c3c6c987,0xf7fa5303dfc9c8,0x545a1383d7608d,65014228],[962123272205,62478851],[0x101000a00100800d,81987,0xf1e282013e19c1,0xf7ba2503e02891,0xf8024583e04915,65038616]])) (
L [[0x2d026007008015,0x521861c1485887,0x521833c14869cc,0x521e34014871cf,21528658],[0x2e010020026014,62982611],[0x1040027010044026,587333640,4596441850915329,0x52224603c14a11],[0x100e02600102e040,196626,0xf05a47003ec0dc,0xfee78c03fb9e2]])) (N (
L [[8165798233280520,0xfc82803b55114],[0x500100602503f,0xedaa44013ff090],[604033032,0xed824440440011,0xed844500440014,0x50304643b68918,0x4f644743b6911b,0x4f8647c140c91e,21018912],[184602686]]) (
L [[344721510403,0x5410704150e141,0x543a51015048c4,0x543e714150f1c4,0xf1025241488946,0xf422534151004d,0xf42a34815108d1],[0x104300a00700e001,13,0x544670813f09c1,0x544c1343d0da02,0xf43a3481513891],[0x100501202303001f,59,0x54501081454841,0x4fba6081514882,0x541e1383d09045,0x541e14415151cf,0xf44e2483d108d1],[4467034427395,0x5456710141b1c1,0x545a13815161c5,64047314]]))) (N (N (N (
L [[845318870589441,61851728],[0x700a003009008,61860354],[0x100801200f035007,553779213,0xeaa631013991c2,0xeaa43143ab49c4,0x4e647183ab61c5,0xfa452403ec947,0xfa415803ec94e,0xfb216403e9017],[0xa00300e00900f,0x4e6461c139f981,0xec087403b009cf,0xfda5583af61d3,0xfa456403e9157,61819291]]) (
L [[0x100301000f007001,77834,0x4e8c13413b084c,22526034],[0x103402100904403e,47,0xf9442103e52981,0xf4048383d7010b,0xf8928483e0a9d2,22528281],[9010360501932070,0x4e8261c3d6c903,0x51304583e4f88a],[0x102602000b00e009,41006,0xf95461c3d5e903,0xf95c83814c808a,0xf8487483e59a10,65178139]])) (
L [[0x100e02000800a041,22,0x536c22014da887,0xf25c8383c6498a,0xf2628483c95a0f],[0x4102000900800a,0xeef4210144c081,0x52ea61814db886,0xf26a52014dc087,0xf27a73c3c9d9cc],[0x1004002040021015,17,21569859],[2267910516737]])) (N (
L [[0x100f00800300702b,16,0x505c60403ec941,0x505a60803ec942,0xfe655403f9951,0xeeda4603bb48d7],[481086701630,0x511680414451c1,4127047],[9007749279027243,0x511a8443bb9201,21262740],[550628405264,0x511e250144708f,0x511e2543bba914]]) (
L [[0x102600602100300f,94224,0x507e80c13a0983,0xfa4514153e8c5,0xfae14013a0989,64489883],[7600855264169992,0xf6024703d7e91b,22102301],[9288949159952399,0xeae280813a0982,20580744],[0x100a01000900300f,33,0xeaea80813a0982,0x550266c13a0988]])))) (N (N (N (N (
L [[687278686221,61671700],[0x100500300800f007,42],[2061701804040,0x4e9080c3ab8a02],[0x102100900d00800f,2199526613008,0xeaf28081399182,0x4ea880c1399183,0x4e7a624139e0c4]]) (
L [[0x102801200f02100d,47,4282708],[0x101202100f007001,1374607679491],[1237705592840,0x51124501571105],[0x100802600702e02d,139278,0xf8ea2183b6d9c0,5924177305651462,0x500a4543e3e895]])) (
L [[0x100a00d04301000e,135197,0x52b650813b90c1,0xf12a70814ae982,0x52c63103c4e202,0x52ac6203c4e947,0x52ca65014b20d2],[0x100901200e01001d,10,0x52cc80814a31c2,0x52704303c50a09,0xf14a86414b2115],[5067099504640016,0x52cc80814a2201,0x52b82503c54911,0xf14a45814b2914],[0x100e00d006030008,86036,0x52e241803fb803,0xf1684503c56913,21735702]])) (N (
L [[1511879110665,0xedf48143b729c1],[0x3b016003047009,0xedfc8143b83204],[0x104100a010001003,19,20570190],[0x102301002d015008,1023508481,0xee1e2583b84914]]) (
L [[0x100a003044043025,81939,0x4f645003adc840,0x54ba60c1488801,0xf4ce5143c12944,0x54bc61c13d9006,0xf04e5283d32949,0xf3526303cd598b,0xf4d65383d3494d,0xf4de3483d368d1,64194900],[2886369177614,0xf4ee80c3d36a01,0x541883c151fa0e,0xf4fa66c3d3ca12],[0x102600d008044043,0x1023022010006040,253995,0xf4fa4703d38a01,64223518],[2130538725379,22229202]]))) (N (N (
L [[0x1001012040021015,37,20932932],[0x102502100f00903e,68,0xeca275813f8110],[0x2502000f03e009,0xecaa75813f88cf],[0x100603b01500800e,13,0xeca446c3b2d114,0xecba4743b2c11c]]) (
L [[0x100202d029042008,9289980186742785,0xef122043b1a940,0xf00a10c3cc7042,0xf01a61014ee844,0xf20c7303c6098a,0xf32e13c3c9288e,0xf2ee1483c9e091,63699090],[2817750237197,0xf32248014e991e],[0x800f03902903e,0x527621014ef181,0x53be4643c80a12],[0x38005009015025,0x52222101488883,0x53c07143ccc904,0x5222238042314b,0x522223c14f090e,0x53c47403cce90f]])) (N (
L [[0x100900600800304d,65558,0xec2a80413d91c1,0xfd451c13d91c2],[1511879110665,0xeec481414211c1],[0x3b016003047009,0x51b4814146ca04],[50614281,0x503a7083b24a01]]) (
L [[5911524954656777,0xfae1301556187,0xf6a23683d9e919,64661786],[0x100d00e014026034,32803,0x555a24c03ec802,64669971],[0x102300901400e034,251686917,0x556035003e9005,0x53ae76c1558914],[0x103a00e034006008,82,4767715484584216,0xf6ba47c3d9891c,4100320]]))))) (N (N (N (N (N (
L [[0x100f00a010001003,33,20590669],[0xf02600102e008,0xeae245013a4110,20597015],[0x100400600a012010,39,0x4e9680413a51c1,4657613953982978],[0x1008009001035031,126991,0x4e6e34413a198c,0x4e6e35413a6911,61581589]]) (
L [[956354568,0xf86a5043b68940,0xf8042143c7e984,0xf20061c3e1c146,0xf8ca3443e01888,65224850],[687923209,0xf8a260c3af8840,0xf7241143d60884,0xf58621c3e29986,0xf8ba6343dca04a,65206735],[0x100d00e00a008039,262153,0x55a42180505141,0xf8d26243d77888,0x55a26383dcc08c,0x55a88483e3098f,0xf8da45c3e32a13],[5068268289216520,0xf7544183dd3086,0xf8d62583c96915]])) (
L [[0x101600d00802802d,352342017,0xf0a245413aa111],[8165042285457426,0xf0a48101497984,0x52608141497985,0x525e62814988c6,0x525e62c3c2aa0a,0xfba14414990cc],[1237504282627,0x525e510139c8c1,0x517e3143c2d1c4,0x525e52414999c5,0x50fe3283c2e9c9,0x50e21383bb788c],[0x101200100e00300d,23,0x526a430149a204,0x4ea223c3bb588e,63021136]])) (N (
L [[0x1023016001015025,241720,0x505022803f1145,0x505243c141408f,0x505474003f1010,62335191],[0x1001016010009015,0x102e02500e00a008,61,0x4fda6143b74982,0xfc4038141588b,0x50584401415890,62351510],[0x1001025015009010,43,0xfb20383b749c5,0xfbe03c14168ce,0x505c34803eb812,4126739],[6757942431084553,0xedca8141419204,62351878]]) (
L [[344168009737,64112917],[5154195701763,22163905],[2267910516737],[0x100d006030014008,21,0x54924541524111]]))) (N (N (
L [[0x1012025005020015,9,20863305],[0x100900700f02503e,47,0x4f8241013e6084,0x4f9a46403f1145],[0x100900800d03f040,21,0xec4c4443b1210c,0x4fa246c13e8114],[0x102500f02003e009,65,20879632]]) (
L [[2269135294485,0xf2b06043b16940,0xf2b220c3c5a982,0x538011c14be183,0xf2be1203c08987,0x53821243ca7888,0xf2c434014e1050,0x539a34814e1052,63474068],[9011116415967242,0x51462043ad4840,0x539e21814e7085,0x533821c3cb3986,0x538a53c14e21cc,0xf22a8503cb21cf],[2267910516737],[0x102f00b00903100e,57,4853745766559877,0xfbc26c3c8e216,5651939728247067]])) (N (
L [[69357064208,0xef4a45813a09c1],[963197014029,0xee4e8103b95a03],[0x100a00304d041025,81939,0x505050013b0840,0x515a5041456041,0x513e5101457182,0x51601181457945,0x51166201414146,0x51645281458949,0x5168538145994d,62736724],[5292490280968,62736897]]) (
L [[0x100304404700e009,22,0x552e848154b20e,64522771],[412468023304,0xf62445c1540883],[0xd00601b029008,0xf6324543d8c114],[4507174181351432,0xf63a4503d7f085]])))) (N (N (N (N (
L [[9290873405775887,0xeba280813c9182],[0x100705200f00d008,167971],[0x100a00300d008001,65543,0x4f30148139e051],[33607688,61778191]]) (
L [[4330216378377,62073104],[0x104303f02500100e,75,5050455],[0x103f005025009020,138076561423],[207282544654,0x55de62013f3202,65284616]])) (
L [[2955205939203,0x53287243b109c6,0x532a1383c1e9ca,63359186],[4099,0xf1c250c3c6e940,0xf15811c3c72944,0xef9812014cb147,0xf1d23303c5c948,0xf1e25383c7684e],[1237303165010,0xf1e04303c7a981],[335577101,0xf1f24403c7a10c,0xf2044583c7f913,63453463]])) (N (
L [[6193412567232521,0xee068103b83203],[0x42009001010003,21166529],[2267759550467],[0x100900102e041010,10,0x50c480814309c1,0xee924581431890]]) (
L [[0x102800e001043040,69665,0x54a26283cfe202,0x547e4483d3c90d],[3917177982990,0x542e80c3d50a02],[0x900a029039010,0x509680813e19c1,0xf5724581538090],[167809038,0xf41480c3d57202,0xf5728503d5ea0a,64358939]]))) (N (N (
L [[0x2502000f03e009,0xed1a75813ed0cf],[5915303989010464,0x501a33413f30cc,62163279],[151027726,0xed2c45013fc10f,0xed0c46c3b4191a,0xed324743b4811c],[2268279689219,0x502010c13b2840,20985927]]) (
L [[0x1044023003009043,90120,0xf35280413d9181,0x522261c03eb142,0xfac5503ce29d0],[0x100d00600e003044,139296,0xf33a80413d91c1,0xf33680813d91c2,4657887741778247,4360529],[2954988064782,63881730],[2199979569166,0xf3a08183ce8a03]])) (N (
L [[0x103e02300800d045,245769,0xefd280414679c1,0xfae51c13e19c2,0x519e6441448989,0x51ae6541465211,4644364022073877,21428377],[0x100100e00d02502b,38,0xfac0443bf79c7,0xfac05813c3111,21440790],[0x102f00503e02b025,73743,0x51ce4101473084,0x51d271814741c5,0x51ce43c147288f,0xfba56c1475119],[2405416767504,4624700588128705]]) (
L [[2130438144013,0xfee05c0409812,4805105278697751,4474913],[0x102600d008009025,302051333,0x4fb023c13ec084,0xf6d23543b3090f],[53256,0xf2924703db691b,0xf31a47c3db891e],[0x100101902900d008,21,0xf6f24443dba910,63531285]])))))) (N (N (N (N (N (N (
L [[0x100d00800f035007,0x101b01a01f01d019,28,0x4e6684003f9940,0x4e3644413990d1,0x4e684501399094,0x4e6405403e9015,0xeacc1583ab0915],[0xa00500100d008],[16994311,61524483],[8444318138298376,0x4e5e80c3aaea02]]) (
L [[0x100d006053014008,21,0x55924443e12910,22434072],[4055405469705,0xf84a8483e10989],[0x100900204700a00e,43,0x554883c1565a0e,65102355],[413004812296,0xf8524643dee884]])) (
L [[0x40043039010009,0xf06a8083c0d9c1,5387764837702147,63031842],[0x1004026001014010,10,0x52388083c0f9c1,0xfee5343c10a09,63031444],[218136640,0xf0804303c11907,0xf08444c148f910,0xf0924543c22914,21563675],[0x2d03102002b015,0xf09c3401491087]])) (N (
L [[0x103f02602500100e,307267],[0x3f02b02503e009,0x503835413f38d3],[889344009],[0x100f00203f025009,553779218,0x4fce10c3ac4840,0x503a518140e045,0x503812813f3848,62318675]]) (
L [[344134340628],[2267759595540],[343933005834,20947264],[3367891947536,0xf3c08083cd79c1,22020241]]))) (N (N (N (
L [[0x100a00b00300d008,57,0xec2280803e91c2],[0x100800502b00e025,973152257,0x4f6243413d808d,0xec2a43813d908e,20814289],[0x3a03b008025009,0x4f6a43813da10d],[0x100e00702003e041,118797,0x4f5e60813db8c1,0x4f706103b0ba02,20826628]]) (
L [[687245156361,0x554883c157ea0e,22540819],[0x100900a010001003,33,22546510],[0x100d00a00e001003,33,0xf96a348158204d],[0x3902900900e00a,0xf95a60413d5040,0xf9626183e5b085,0xf85073c3d5d887]])) (
L [[2336814870541,63555864],[0x100e01601500d02d,34,0xf0bc41814c5886,4578444805318664,0x53162540411012,0xf26e2603c2c915],[2336814870541,0xf2724603c9f915],[0x102d01202b020015,2,0xf288730147e148]])) (N (
L [[0x43041010003001,0x50c4710144a1c1,0x512c348144a9c5],[0xe00a00105200d,0x4e782443b90203],[234917904,0xef1a8103b90a00,0x512c8243ba4a05,0xeeca838144c20a,62687759],[0x100f00900d008003,570499088,0x513260403ec941,0x5136804144d1c1,0x513470803ec942,21287110]]) (
L [[0x101501203103000f,20481,0x4fd25001399040,0x550e50813a0842,0x550a110152b843,0x5514218141f885,0x550e51c13f4847,0x550e1241545848,0x551a140154604f,64516178],[5360991657993,64514335],[0x34004021040015,22321282],[69273210900]])))) (N (N (N (N (
L [[0xa01200800d005,0x4f0070c13a39c2,0xeb6a14413c0986,20713618],[0x100b002005007008,48,20718085],[0x1035010003023007,57353,4767970974904774,0x4ef88283adca09,0x4f0a84013c320f],[412367257614,0x4efc8243adea03,0xeb6882c3ae0a0a]]) (
L [[688318894094,0x55d08241403203],[0x100802600604b043,90126,0xf90260804d1141,0xebf231c1574a02,0xf8f28203e3a988],[962123272205,22499843],[68820398117,0x503a240140e88b,62073104]])) (
L [[1993083031560,0x530e4403c5e10c,0xf1824543c5e914,0x531446c3c63896],[0x102801601500d02d,139278,0xfaa02014c5886,0x530a2540407049,0xf1962603c2c915],[9291767279030293,0xeff210c139e840,0x521621c14c2847,0x531833c3bcb848,0x531a34014be1cf,21772692],[0x100700902f02e008,16,0xf19a47c3c6491c]])) (N (
L [[0x100603503400e008,237584,0xee524503b92910],[687211880461,0x50a624414291c1],[0x101f00d00900702d,570499080,0x50a862003ea808,0xee60450142a894,0xee62454142a895],[69675814922,0xee442143ac8840,0xee726183b9a946,0x50ae51c3b89887,0xee7a5303b86948,0xee8253c142c1cc,62538191]]) (
L [[0x102000e00d003044,34,0xec7680415359c1,0xf36680815359c2,4233543],[956354574,64266754],[0x1023009003010044,536928266,0xf5368043d4b9c1,22159810],[9010566609997838,0xf4a26283cec202]]))) (N (N (
L [[0x100c02b026021009,3849213567005,0x4ff88403b32a0d,0xecea45c13faa12,4319578],[2955474624521,62105876],[9289705560530953],[0x100d00e02c03e009,37,0xece235813fc215,0xecf246403eb8d9]]) (
L [[283742988132372,21989697],[8726342887624741,0x53e640c14f9083,0x4e8443814f908e],[0x1005009008015025,18,0xf36241013ef884,0xec7243c13ef88f],[550108286985,20818192]])) (N (
L [[0x101d00d03c00e009,42,0xee6c8103be7203,0xfbe7743bada06,4239843],[0x102100100904103e,3230067077172,0xeebe8143b9d203,0x51a24403bc0988],[962240499721,0xee7c8103be9203,4644496033642896],[0x100e01000a00d009,62,0xee848103bed203,4325524]]) (
L [[0x1012030029045008,2199342043137,0x556c1083b2e940,0x556e1103d46843,0xf0926283d2f886,0xf69e148155b04f,64665746],[550007509005,0xfae23803ed988,0xf6c24803da111e],[0x100f00a010001003,135186],[0x101501400d026029,587235335,0xfae1303c7a98b,0x557235414eb98c,64694549]]))))) (N (N (N (N (N (
L [[0x102000900800700f,2886721359905,0x4e8480813b0982,0xeada80c13b0983,0x4ec632813b10c4],[0x500102500d008,0xeb0245c0409817],[0xf00c008040026,61614595],[0x2c024009010023,61622552]]) (
L [[0x1009012008020015,5,0xf8e473014ef148],[0x1004012040021015,1,22470979],[0x5303900d008015,0xf8e4604140c140,0xf20261c3e04883,0xf8543403e07888],[2267910516737]])) (
L [[0x100a00d00e003012,33,0xeaf680c149f183,0xf0e2824149f189],[962123079693,21625347],[0x100102900a01000d,20,0xefee13413e19c7,0xf0da2503c3a891,21616789],[0x101601000e00d021,81921,0xf0c44141478141,21635474]])) (N (
L [[1099729993749,21105042],[0x1001040008015025,18,0x4f6423c13d908a,0x508435c3b0a90f],[282093703725093,0x503a240140e88b,62015760],[0x102502100c00900e,3,0x508464c13a0983]]) (
L [[963331121165,64125071],[2817649623053,0xf4b22443c10a0a,64153880],[687245123598,0xf3cc8103d31203,0x544e83015019cc,22190606],[0x105900900804400e,721510406,0xf4ca80403eb1c1,0xf3d284403eb191]]))) (N (N (
L [[5066894235402249,0x4fb611413c0880,0x4fba72c13ee0cb,0x4f8613813ef1cc,0xec8253c3b200ce,62011538],[0x101f00f00902503e,32],[3986769989641,0xec9243813f110d],[0x1020007009040043,2886587187203,0x4f6460813b10c1,0x4f6460c3b1ca02,0x4ec631c13eca03]]) (
L [[0x100900d00e008029,989941767,0xf0da2100505141,0xf0062203c62985,0xf2a24643c80212,0xf2fa4683cbc8da],[0x102b01400803e02e,251711493,0xf30224c149d884,63711507],[0x102600d040015028,151023621,0xf31245414eb0d5,0x53ae6683c7a999],[53256,0xf31a47c3ca491c]])) (N (
L [[0x101000a04100900d,5,0x519a7041466141,0x519631414671c3,0x515252c1446987,0xef72344146784e,21397650],[619565953086,0xef5c80414159c1,0x51986441447189],[0x100a023021045010,126989,0xef6480403e99c1,4543351701346513],[0x100a00301f023009,369156109,0xee288143bdb201,0x51a284c1468211,4231509]]) (
L [[4504012296720392,0xf6324503d91113],[2336814870541,0xf63e4543d8208c],[0x1030012040021015,1,22323523],[2200415817749,0xf0906043b2a940,0xf16261c1551047,0xf66e2203d99848,0xf6761403d44049,0xf6821483d9f0d0,22354130]])))) (N (N (N (N (
L [[5067649344106504,0x4e6471813c81c4],[302051336],[0x100a00301200f008,83890195,0x4f201083ac2940,0x4e6e51413cd943,0x4e6452813c8148,61843795],[0x101200900f007008,188461]]) (
L [[0x101000900e00d00f,553689091,0xeac2808139f982,0xf87266c139f988],[0x100700e009015031,1392738339,0xf91a4103e44884,0x55ea22803f6808,0xf9262483c2420f,0xf53a24c3e4b912,0xf86266c3ce8913],[0x3900801502d009,4853597590200393,0xf93444c157b1ce,62400788],[57353,0xf3fc8443d4fa10,0xf87a8583e48a15]])) (
L [[0x100500d00e01502d,43,0xf0e441814cf086,0x533c25403f6808,61595925],[0x100e00304100a009,22,0x5340848146ca0e],[687902728,63514904],[0xa021010003001,0x534e72814d31c9,0x535213814d404d]])) (N (
L [[0x503702800e00a,0xeeb25043aca840,0xeeac2143bae981,0xeec873c3ba5887],[0x100102d02900d008,21,0x50da4443bb0910,21197077],[5069504602308629,0x50e031014378c3,0x4f965241438948],[553652245,0x50e650c1439142,0x50ea11c143a046,0x50ee530143b04c]]) (
L [[1100149293076,0xef2231c3ae48c6,0x54ce52c153b8ca,64391636],[131092,0xf5125143d3d845,0x50981203d6b846,0xf5b21243c50948,0xf59a52c3d5e84b,0xf5c27383d6e84d],[687429701652,0xf46c8083d079c2,0xf5a26203c00947,0xf4fe12c3d70a08,0xf5ca1383c5298d,0xf5822403d7488e,64448593],[0x101f00a00804c00d,67,0xf5e680403ed9c1,4530155414268354,0xf5ca478041f89d]]))) (N (N (
L [[0x101202c00f00e009,41,0xed4445003eb8d4],[0x1026010025009001,0xe04304103f02b,0xec4282413e9203],[0x101603f02500e009,83890219,0xfc80040409840,0xfc85400403007,0x4f6434803fb951,0xecf435013d90d3,0xecf83543b4a9d4,4785447254669781],[5067580591079461,0x4f6422813ec084,0xfee04403f2010,0xed4e35c3b528d5,0xed563683b548d9,4137051]]) (
L [[0x100104300a04b010,16390,0x4fc880813e19c1,0x54062541432890,63908118],[0x1008026009010031,2336764317697,0xfa41303cf5887,0x540c34013ed18c,0xf3da44414ff0d1,0xf3e245414ff0d5],[0x504304400d003,0x54107041503941,0x541471015048c4,0x4f6451815059c5,0xf3d25343c14949,22044881],[0x104300a010001003,20,0xf3ea348143184d]])) (N (
L [[0x100e00302000901f,18,0xefe22383bb2908,0x51e84600419011,62917083],[9853342239027213,0xefea24003ea9c1,0xf00a474140f91c,62916894],[1443444711432,0xf018450147a906,0x51f02583c06915,21483798],[3161230323733,21485703]]) (
L [[0x100900800d003041,1191424029,0xf31a6100444941,0xf6e26143c97204,0xf74a6283dbd205,0x545a63c3dd4a0a,0xee424583dca8d5],[6474886570848269,0xf7008183d8e204,0x545a35c03f9010],[0x1043041010025001,13,0xf75e714141b203,0xf1ba8243dd99c6,0xfbe03c03fb80e,0xfbe04403f9010,0xfbe04c03fb812,0xfbe05403f9014,0xfee06003fb857,0xf7723643dda859],[0x100f005025009020,33710098,0x55825281560149,20887892]])))))))
def s25_h9 (i : Nat) : List Nat := s25_hT9.get [] i
def s25_k9 (j : Nat) : Bool := stOKF false s25_T s25_t 8 483 s25_st8 (s25_st9 j) (s25_h9 j)
set_option maxHeartbeats 0 in
lemma s25_c9_0 : sp s25_k9 32 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_1 : sp s25_k9 32 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_2 : sp s25_k9 32 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_3 : sp s25_k9 32 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_4 : sp s25_k9 32 128 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_5 : sp s25_k9 32 160 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_6 : sp s25_k9 32 192 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_7 : sp s25_k9 32 224 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_8 : sp s25_k9 32 256 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_9 : sp s25_k9 32 288 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_10 : sp s25_k9 32 320 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_11 : sp s25_k9 32 352 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_12 : sp s25_k9 32 384 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_13 : sp s25_k9 32 416 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_14 : sp s25_k9 32 448 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_15 : sp s25_k9 32 480 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_16 : sp s25_k9 32 512 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_17 : sp s25_k9 32 544 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c9_18 : sp s25_k9 19 576 := D (by decide +kernel)
lemma s25_C9 : sp s25_k9 595 0 := (rs s25_c9_0 (rs s25_c9_1 (rs s25_c9_2 (rs s25_c9_3 (rs s25_c9_4 (rs s25_c9_5 (rs s25_c9_6 (rs s25_c9_7 (rs s25_c9_8 (rs s25_c9_9 (rs s25_c9_10 (rs s25_c9_11 (rs s25_c9_12 (rs s25_c9_13 (rs s25_c9_14 (rs s25_c9_15 (rs s25_c9_16 (rs s25_c9_17 s25_c9_18))))))))))))))))))
lemma s25_I9 : LevelNF false s25_T 9 595 s25_st9 := levelStepF s25_B s25_W s25_I8 s25_C9
def s25_stT10 : BTree (Nat × Nat) := N (N (N (N (N (N (
L [(844562385887520,335564804),(0x4003002001120,81925),(0x99003002001006,335564804),(0x4099003002001,81925)]) (
L [(0x400309b002001,956383237),(0x4003002001095,335564811),(0x4003002001095,81925),(0x400309d002001,335564811)])) (
L [(0x40030020010b1,81925),(0x4003002001063,2986426373),(0x4061003002001,336261125),(0x4061003002001,2986426373)])) (N (
L [(0x4003002001007,335565119),(0x4146003002001,81925),(0x40030020011df,81925),(0x4003002001007,336855045)]) (
L [(0xc003002001063,81925),(844562386624611,335564804),(0x4003002001063,2030125061),(844562503307363,335564804)]))) (N (N (N (
L [(0x6100300d002001,335564804),(845318316888163,335564804),(0x900300d002001,335564804),(845321001246721,335564804)]) (
L [(0x400309d002001,2868985861),(0x40030020010c8,336191493),(0x40030020010c8,81925),(0x40030020010ca,2868985861)])) (
L [(0x5004003002001,82404),(0x4003012002001,335564810),(0x400309d002001,335564810),(0x400309b002001,336252933)])) (N (
L [(0x4003002001007,335564810),(844563962925063,335564804),(0x4003002001007,336261125),(0x4003002001007,2986426373)]) (
L [(0x4009003002001,336261125),(0x900309d002001,335564804),(0x9003012002001,335564804),(0x40031e6002001,81925)])))) (N (N (N (N (
L [(0x9003002001006,335564804),(855076482584582,335564804),(0x4003002001006,335564811),(855213921538054,335564804)]) (
L [(0x5004003002001,82331),(0xb004003002001,956383237),(0x3d00309d002001,335564804),(0x403d003002001,81925)])) (
L [(0x1e2004003002001,81925),(0x4003157002001,336252933),(0x4003157002001,81925),(0x5004003002001,82403)])) (N (
L [(0x4061002001007,81925),(844562386268167,335564804),(0x4003002001007,335564812),(844562386583559,335564804)]) (
L [(845661914271843,335564804),(0x4003002001063,6325092357),(0x4b003002001063,81925),(0x4003002001063,2868985861)]))) (N (N (N (
L [(0x400300d002001,335564811),(855214106091521,335564804),(0x400300d002001,336191493),(845662098825217,335564804)]) (
L [(0x4043003002001,81925),(0x4003012002001,335565096),(0x18b004003002001,81925),(0x4b003012002001,335564804)])) (
L [(0x406e002001063,81925),(0x406e003002001,81925),(0x5004003002001,41),(0x419d003002001,81925)])) (N (
L [(0x4003002001007,2868985861),(0x4003002001007,956383237),(0x61003002001063,335564804),(0x4061003002001,336252933)]) (
L [(0x40030ef002001,81925),(0x4003012002001,335564812),(0x400309d002001,335564812),(0x400309b002001,336261125)]))))) (N (N (N (N (N (
L [(845318316888070,335564804),(844562385891334,335564804),(0x61003002001006,335564804),(844562386268166,335564804)]) (
L [(0x4003012002001,335564811),(0x4003012002001,233477),(0x4003162002001,956383237),(0x4003162002001,81925)])) (
L [(0x5004003002001,233650),(0x6100309d002001,335564804),(0x61003012002001,335564804),(0x4003198002001,81925)])) (N (
L [(0x4143003002001,81925),(0x40030020011e0,81925),(0x41e1003002001,81925),(0x61003002001007,335564804)]) (
L [(0x9003002001063,335564804),(0x4003002001063,336261125),(0x4003002001063,335564811),(0x4003002001063,336191493)]))) (N (N (N (
L [(0x40030a2002001,81925),(0x1a100300d002001,335564804),(0x41a1003002001,81925),(855076667138049,335564804)]) (
L [(0x40030020010ca,81925),(0x4003012002001,336191493),(0x40031ea002001,81925),(0x43003012002001,335564804)])) (
L [(0x4061003002001,956383237),(851915386654819,335564804),(0x40030bc002001,81925),(0x6e003002001063,335564804)])) (N (
L [(0x4003002001007,335564811),(0x4003002001007,336191493),(0x4b003002001007,335564804),(0x4003002001007,336199685)]) (
L [(0x40030ee002001,336261125),(0x40030ee002001,81925),(0x5004003002001,82407),(0x40030ef002001,2030125061)])))) (N (N (N (N (
L [(0x4003002001006,336191493),(845661914271750,335564804),(0x4003002001006,336199685),(845318316888071,335564804)]) (
L [(0xc600309d002001,335564804),(0x40c6003002001,81925),(0x1e9004003002001,81925),(0x400309d002001,336191493)])) (
L [(0x4003016002001,2986426373),(0x5004016002001,729108),(0x4003016002001,81925),(0x5004016002001,20)])) (N (
L [(0x4003002001007,336252933),(0x4003002001007,2030125061),(0x9003002001007,335564804),(844563795152903,335564804)]) (
L [(0x4003002001063,956383237),(0x90030020010bd,335564804),(0x40030020010bd,81925),(0x4009003002001,2030125061)]))) (N (N (N (
L [(0x400300d002001,336199685),(856244713689095,335564804),(0x40030ac002001,81925),(0x40030020011de,81925)]) (
L [(0x4003012002001,336199685),(0x40030020011dc,81925),(0x40031eb002001,81925)])) (
L [(0x40030020011e5,81925),(0x4003002001063,7197507589),(0x414a003002001,81925),(0x4003002001063,335564812)])) (N (
L [(0x4003002001063,336252933),(0x4061003002001,2030125061),(0x4003002001063,335564810),(0x40030020010b1,335564810)]) (
L [(0x4009003002001,956383237),(0x4161003002001,81925),(0x4003199002001,81925),(0x5004003002001,82408)])))))
def s25_st10 (i : Nat) : List Nat := getW swAt (s25_stT10.get (0,0) i)
def s25_hT10 : BTree (List Nat) := N (N (N (N (N (N (
L [[0xf00d008001,0xea6c8103a999c4,0xea7e8143a9d1c5,0xea82818138d1c6,0xea8a824138d9c9,0x4e4272c138e9ca,0xea9216413911cc],[0xa003005001015,0xeaa68103aa7203,0x4e525183aaaa05,0x4e585241395148,0x4e5a534139594c,0x4e5c5483aac852],[844768544325639,0xea8a408138d8c2,0x4e24314138b8c4,0x4e623183aae9c5,0xeac27181399146,0x4e6c624139a947,0x4e70638139b94c,0xead074c1399151,0x4e641543ab61d4,0x4e7235813999d5,0xeadc35c139d1d6,0x4e64160139d9d7,0x4e7c7603aba0d8,0x4e7e1683abb859,20549723],[352403459,0xeaf2500139c040,0xeb022083abe881,0xeb0a51013a3844,0xeb1a5143ac5045,0xeb2e21c3ac9886,0x4ea452413a3849,0xeb32528139884a,0xeb3a5501398854]]) (
L [[687681392660,0xee425003b02840,0xf4166103e76981,0xf9fc2183e7d046,0xf9de61c14ed186,0xf9f81303d0498b,0x55666303e8008c],[1443444609027,0xfa0250413cb8c1,0xfa125143e839c1,0xfa287183e871c5,0x4fb051c3b068c7,0xfa2a23c3d5694b,0xf99a5403e18050,0xfa323543c80051,0xfa423643e8e8d7,0xf9f216c3e928da],[5912349068234755,0xfa525043b048c1,0xf69a6083e979c1,0xfa625103d10202,0xec223183e9a945,0xf40261c3b92946,0xf5625243d02a07,0xf7c612c3e6a94a,0xf8681343c6184c,0xf2081383e6894d,0xfa721403d5a94e,0xfa821483e9e851,0xfa9214c3ea28d2,0xfa9a5503e7e854],[550091444227,0xfaa26043b9a940,0xfaaa61c3e9c884,65689738]])) (
L [[5912349068234755,0x4ef45043cc88c1,0x526c5103b419c1,0x4ef4518149b945,0xf12231c3b3a9c6,0xf32c328149b149,0xf22e12c149b94a,0xf2b01343c1d84c,0x526e138149c94d,0xf332140149d14e,0xf3421483cce851,0x526e1503cd2853,63785300],[0x100d01400a00e010,9288743303262237,0x528660414a10c1,0x528a5083cd6a01,0xf36270814a1982,0x52a43103cdc202,0x52a631814a1985,0xf23252014aa186,0x52863303cdc989,0x4fcc6303cca90c,0xf0982403ca584d,0xf37a25414a2855,0xf38245414a18d5,0x52863603ce28d6,0x52da6683ce4999],[0x101501403402d008,553779202,0x511010413e2140,0x51de10c3c26881,0x4f8811414b7044,0xf29c11814b7885,0xf37822814b8088,0x52ec1443ce71ce,0x52f005014bb9d2,0x52ec1543ce8914,0xf3b035414bd095,0x52f21583cee115,0xf3be25c14bc857,0x530476c14bc858],[0x102000202d015028,33,0xecf2500139e840,0xf23210c1448081,0x53061183c3b044,0x530a12014c2086,0xf0ee1241485888,0x530c22c3c8e04a,0xf3ca3443cf21ce,0x52863483cf4911,0xf3dc14c14c71d2,0xf3d02503cf90d3,0x530a1543cf6114,0xf3f03543cfa895,0xf3fc1583cfc915,0xf3e62603cf7858,0x53142683cf0999,21762458]])) (N (
L [[16863235,0xef7c7143bc09c1,0x508e52c13d7947,0x5092140142408f,0xef8235c1425150,62793945],[352403459,0xecca5003ada840,0xef9c5103be4882,0xefaa5143be9045,0xefbe21c3bed886,0xefd01283bf0949,0xefe03383bf614a,62884180],[16863252,0x4eb05183bfa9c1],[844493918081045,0xef7c70c3bc29c1,0x500262c3bfc988,0x50b8538142d84e,0x50bc240142e98f,0xeffa2581418990,62916759]]) (
L [[2199040045076,0xf62a6083d6c941,0xf28a7243db6945,0xf72e130152604b,0xf1501383dcc94d,0xf73a1443cdc94e,0xf74a5503dd0853],[0x100304300700e001,1375647879178,0x4fc27083dc4a00,0xf68c80c3d911c3,0x506c7203dc3206,0xf64272c3dc2a0a,0xf7522603da2a0b,64835801],[0x100301002000d01d,69071872010,0x53d6504152a0c1,0x53fc508152a9c1,0xf64a7081500982,0x54ac3103da6202,0x54ae5343dd784d,0x53d6144152c050,0x4fcc6443dda091,0x53fc15414ff054,0xf7723583dda895,21555610],[0x1005001044003043,19,0xf77a60413d9141,0xf7828043ddf9c1,0x54c070813d9142,0xf65680c3d81983,0x54c471415308c5,0xf6fe7183db9946,0x53de61c1488947,0x4f645203af4848,0xf29252c152618a,0xf60263c3dd794c,0xf6e25403d94a0f,0x4fc63443dbe9d0,0x54bc64815319d1,0xf2965543dd6954,0xf78e3643de28d8,64899419]]))) (N (N (N (
L [[0x1015026025009020,8235,0x4f7e224139b0c0,0x4f8852c3b3b909,0xecfa4343b3c94c,0xed0e33c3b4090e,0xed1874c13e70d0,0xed1c35c13e90d6,0xed304603b4a0d8,62179675],[0x101200300102b00e,135200,0x4eb030c13930c1,0x4fa460c13d9143,0xed4880c3b4e9c3,0xed4c71413f08c5,0xed5871813ac0c6,0x4f6413813ad0c7,0xed5a34813d9052,0xed6235413f19d4,0x4f6455813f31d5,0x4fd056013f3957,0xed7256c3b5a8d9],[0x101501602500e021,8251,0x4e8251413b5883,0xed7a43413f4946,0x4fdc33c3b6090e,0x4fa435813f78d0,0xed983603b630d7,62286171],[0xf02102003e009,0x4e52204139a840,0x4fe421c13d9044,0x4eb033c13d904a,0xeda673c13d914f,0xedac74013fa0d0,0x4fec74413ac0d1,0xedb284813fb9d2,0xedba34c13d9053,0xedc235013fd9d3,0x4ffa75413fd9d4,0x4f6455813e90d6,0xedd23603b728d7,0x4ffe56813ff159,62351707]]) (
L [[167854083,0xeeb25003b1a840,0xfbca2183ee6981,0xfbd62303eee987],[618575994883,0x55d650413ce8c1,0xfbe22403ef69c1],[5912349068234755,0xfbea5043b1c8c1,0xeeba5183efc9c1,0xf1f6130157604b,0xf1f8138157684d,0xfbfa14414dc850,0xfbd214c3eff052],[481271259139,0xfc0670415770c1,0xfbe62443b1e8c7]])) (
L [[536911875,0xf51822413d7040],[9290048973365251,0x50fe2043aea840,0xf5226043d46941,0xf16c1143cce884,0xf38c2183cfe945,0x50fe21c14e8146,0xf0b62243c91888,0xf52a5403cb204b,0xf4388483d4d9d0,0xf5104643d3c0d9,0xf54266c3d4e95b],[9289706063872003,0xf54a60413c8040,0x53a85183ccc884,21932497],[0x100f02e00a026014,131154,0xf55661c13bc040,0x53b222c14ec04b,0xf416768140998b,21942747]])) (N (
L [[0x100101500d03e003,135188,0x50b851413958c1,0x50fe3183c0f1c5,0xf12242813959c6,0xf08a2383c3a94b,0x517a364145e050,63219993],[0x100a003045041009,318787585,0xf1348041416001,0x50807081415942,0xefa87101424944,0x516e61c143a8c6,0xf09262413a3048,0x5192544145c0cf,0xf13a7441465191,0x51525483c50a11,0x5056550145e153,0xf1525543c52994,0xf15a2641424956,0x519256c146915a],[0x100301500a03e010,553652244,0x509450c13968c1,0x50ba6103beb9c3,0x506261413968c5,0x511052014400c6,0x51385243c26988,0x517413813dd98b,0xf14a23c141584f,0x50ba3501425152,0x509415c1425056,0x51ac76c3c58897],[0x101601000a00d015,553660417,0xefa070c3bd0a01,0x4f786301448188,0xf15213c145904e,0xf1722603c5a856,0x50582683c5e999,21410202]]) (
L [[0x101501400e004021,567005275160598,0x55242141540082,0xf8d444c3e34910,0xf8e83543e36914,65247383],[0x100c03b008003015,33,0xf89220c3e3a981],[2267977699331,0xf8f26041399040,0x508a1143e26883,0x541e12c144f145,0xf90435c3e3e9d0,65284507],[86019,0x553050013ca040,0x5002510154c844,0x5536524154d049]])))) (N (N (N (N (
L [[0x1015003021008007,4101,0x4f1431413940c4,0x4e6451813c59c5,0x4ec86243ac81c6,0x4e64154139b94c,0x4e74758139c8d6,0x4f1a75c3afb0d7,0xebf83601399058,0xebfe16413c71d8,0x4e6416c13c785a],[0x100100301200f007,77829,0x4f20514139c982,0x4f2451813c89c5,0x4eaa51c13c99c6,0x4ef052c13ca188,0x4e7263413ca94c,0x4f2454413c8150,0x4f2c7503b008d4,0x4f1c7543b018d5,61876571],[0x101400100300d008,83914773,0xeacc60c3ab4182,0xec1241013cb8c4,0xeb3c714139d184,0xeb4a51c3ad01c6,0xec1a3283ae2188,0x4ede6283b0890a,0xec1e33c3ae118e,0x4e7463c3b0990f,0xec383543b0a855,0xec3435c3b0b857,0xec3a76413cc8d9,0xec3e76813cd0da,61878363],[0x100300101200f008,318787594,0xec4a7083b10982,0x4f205103b14a02,0xeb5251c1399146,0x4f365283b16988,0xec62634139b94c,0x4e6454413c814f,0x4f3874c3b008d3,0x4ede7543b010d5,61974874]]) (
L [[12298,0xee8a5003b0e840,0xfb662243ed6884],[0x101500301400d008,83,0xf4206043ba4940,0x536460c3ea6883,0xfa9c2183d07984,0xf41c620156f986,0x53566243ea7889,0xfaa02303d0698b,0xfada240157018c,0xfb024403eb80d0,0xfb524443ece8d1,0xfadc34c3eb7893,0xfb3e3543ec1113,0xfb3c2583ed5915,0xfb4025c3ed5116,0x55b02603ed6117,0xfb6a460156b0d8],[618609594388,0xfb7261c3ba79c0,0x50346243edf889],[0xa003020015014,0xeea67003b16840,0xfb8611c3e3a946,0xeeaa61c3ee3887,0xf8ec5243d52948,0xfaa25303d5314a,0xfb9a54c3ee494d,65704276]])) (
L [[1443444686851,0x534811013b7840,0xf45e22014d2845,0x52921243d19908,0x535812814bb949,0xf46c44814c714a,0x53640503d1e113],[5631698708496394,0xf2b210c1400881,0x536621c3c29084,0x50e622014da187,0xf32022c3cf6949,0xf48225c3d1f1ce,64104727],[50372629,0xed1a5003ae4840,0xf25a6083c98981,0xf2e250c3cae843,0xf49261814dc844,0xf3e25203c5d848,0xf44a1481416049],[536911875,0xf49e22413b8040,0xf4ae4403d29909,64143636]])) (N (
L [[2199040118787,0xeff25103bc4941,0xf08212c3c1e8c8,0xf0921343c2384c,0x51205383c2694d,0xf0aa2443c28850,0xf0ba5503c2c852],[0x1043010041003001,19,0x506c7083beea00,0xf01a7143beca04,0x512672014491c6,0x512e72c3c30a09,0xf07a8383c329cc,63129817],[0x102600100d009003,81935,0x505e50413950c1,0xf024714141b9c1,0x4e5471814390c6,0x51385403c3688f,63146201],[0x100300d009007001,5352561133551626,0x50707083c04a00,0xf00c8143bf31c4,0xf00a824144e9c8,62859724]]) (
L [[0x100a04303900300e,77825,0xf5e67043aad8c1,0xf7e27083df6982,0xf61260c3dfaa02,0x54de3143d9a203,0xf7f25203af6847,0xf73a6283dfe988,0xf7522303cb094b,0x4fc623414ff14c,0xf78a2383e0098d,0xf8127503e02954,0xf81a3643df29d6,0xf82a66c3e0895b],[0x100a043014010003,4125,0x53dc50415398c1,0x54ea310153a1c1,0xf83224413f4147,65071318],[20,0xf6b48083d9b1c2,0xebe21183dafa03,0xf0d211c3b5a946,0xf8426203c90947,0xf7541283e12a08,0xf78e12c3ddc94a,0xf1601383dea94b,0xf81a1443ce294e,0xf8527503e0e951],[0x100100e00d014003,10,0x54822443d779c1]]))) (N (N (N (
L [[0x1002020015014025,33,0x4f5e1083ad2840,0x4f6410c3b46182,0xee4a21013ec044,0xed345143b39045,0xeda05183b5d046,0x4f6412413d9048,0x4f641283b45189,0xed7812c3b9388a,0xece81303b6714b,0x4f641343b4e14c,0x4f6413c13d904e,0xee5a33c3b9488f,0xeddc1403b9890f,0xee347403b85150,0xee185443b78051,0xee6a1503b8e1d1,0xee803543b9c855,0xee7c35c3b9d857,0xee841643b9b858,0xee8a76413af8d9,0x4eb03683ba205a,0xee4416c3ba39da,62540123],[0x1003015014040026,2267893858314,0x4eb02083ad4840,0xeea68083ba79c2,0x4fe823413fa088,0xeeaa834140d1cd,0xedcc2403b7288e,0x503674c3b8e8d3,0x4fe87543b8f0d5,0xeeb25683b9a956,62501211],[0x101501403f025009,553656352,0x4fce10c3ad6840,0x50381183bae885,0xeec622c13f3849,0x4fce138140e04c,0xeed23403bb2890,0x50381443bb6910,0xee8a65c13e9097,0x4eb036c3bad858,62534107],[0x100a00301500e009,553803808,0x4eb02083ad8840,0xeef08083bba1c2,0x4eb02203b5b086,0xeeea8203bb89c8,0x4eb02343b5b889,0xeef2834140f1cd,0xede633c3b7488e,0xedd82443b790d0,0x504074c3b8f8d3,0x50427503b8f0d4,0xee807583b9c956,0xee7856c3bbe959,62515611]]) (
L [[5630186779443221,0xeef07003b2a840,0xf1bc1103dfe843,0xf84c4143e11085,0xfc8011c3e3c946,0xeef261c3f22087,0xf5225203c73848,0xf9725243e02049,0xfab25303d1094a,0xfc225343ebe1cc,0xfc941403f2384f,0xf6c04443d40091,0xfca25483f27052,0xfaba5503f0a953],[234893333,0xfc4a6043b2c840,0xf1d41143f2a884,0xfc5861c3d4c145,0xf81012c3f2d88a,0xfb3884c157d9d0,0xfcc83643f2f0d7,65792411],[352403459,0x5600500157f840,0x56045103f32883,0x56065143e05045,0xf8fc5243f35888,0xf538528158304a,0xfac25503f380ce],[0x100a01400300e009,71,0x50ec2043b2e840,0x54de20c3f27181,0xf81a2103f26983,0x560e21c3e07086,0xf81e2203f27987,0xfca06241584089,0x56126383e0808b,0xfce2838157d9ce,0xfcdc83c3f2f18f,0xfcde8403f2f990,0xfce08483f301d2,0xfad074c3eb3193,0xfcba6603ec3213,0xfaca66c3f36a18,0xfb0a86c3eb39db]])) (
L [[50335764,0xf6287143d699c1,0xf62a62013e9146,0xf63212c150094a,0x5286538150104e,64546897],[352403459,0xed3a5003aee840,0xefba2083c30881,0xf6441141485144,0xf6562183d92945,0x541a5243d97887,0xf3625283c5004a,0xf66c3483d9a0ce,64604500],[81930,0xed425003af0840,0xf36a5043c50841,0xf6841103d9f942,0xf6925143da3845,0xf6a01203ca1946,0xf6aa12c3da8949,64673932],[86019,0xed4a500151d040,0x5478510151d844,0x547c524151e849,64684305]])) (N (
L [[0xa001010015003,0x4f7c51c3bd89c1,0xf1f2244146904f,21436570],[0x100101000a00d015,3,0xefe670c3bda9c1,0xf0ba6203b38947,0x51486303c4098a,0x519213c3c4684e,0xf1fa1443c5e990,0x51ac6443c80891,0xf1e22583c76856,21438616],[5912211478458371,0xf20a50413938c1,0x50f03143c859c1,0xf21a51814759c5,0xf07a4203c889c6,0x51de5403c8a88e,0xf2325443c56051,0xf23a46013f30d8,0xf24a56c3c908d9],[0x101402d009008020,138210861077,0x4e6c22c13ad888,0xf25a4403c951ce,0xf2624503c97113,0xf2784543c9c0d5,0xf27645c3c9b897,63523290]]) (
L [[50372629,0xed925003afc840,0xf2da6083cbc981,0xf8e250c3dda843,0xf9526183c39044,0xf3ba5203c59848,0xf95a73c3dea049,65378386],[0x1014026015009003,32,0x50e42043afe840,0xf7742183dce883,0xf97051c1553087,0xf7ae2203e5e187,0xf8ca52c3e2988a,0x555674014dd94c,0xf97a56c3e5a0d9,65407387],[9008230684438548,0xf98a61c13cd840,0x555c5303e2b88a,22378961],[0x100f03400a03e014,135250,0xf99260413c8040,0x556421413e2045,0x556676c1409985]]))))) (N (N (N (N (N (
L [[2267826749441,0x4e6a50c13948c3,0x4e4c3103abc9c3,0xeaf671013aa944,0x4eae51413ab0c5,0x4eb03183abd1c5,0xeaf871813ac946,0x4eb4328139b1c9,0x4eb833013ad9cb,0x4ebc73c13ae8ce,0x4ec074413af8d0,0xeb42348139a852,0x4eaa14c13b21d2,0x4eca74c3ad18d3,0xeb4435013ab854,0x4eb215413b31d4,0x4ece7543ad20d5,0xeb4a55813aa856,0xeb5a55c3ad4857,0x4ed05603ad8858,0x4ed25643ad9059,0xeb5e5683ad585a,0xeb4c56c13ac85b],[0x100301000f007001,19,0xeafa80c3ac0a00,0x4e6871813b51c5,0xeb6e72813b59c8,0x4e347303add1cb,0x4e8c15013b0853,61728857],[0x1015003020007008,20481,0x4e4831413938c4,0x4e7a5183ac31c5,0x4e6c71c3ace1c6,0x4e7a54413b218e,0x4e7a1543ae21d3,0x4ede7583ae38d6,0x4ee075c3ae50d7,0x4ee2260139e858,0xeba84603ae80d8,0xebae16413bb9d8,0x4ef016c139f85a],[0x1003010012007001,20,0xeb228103acaa00,0x4ef27183ac49c5,0xebb282013bd1c8,0xebc88243aee9c9,0xebd073013c19cb,0xebd214813ad1cd,0xebda16013c3855,61835481]]) (
L [[86019,0xee725003b0a840,0xfa7a2103eac981,0xf5405143c77045,0xfa862283eb0187,0xf98052c3e0a04b,0xfacc35c3eb11d0,0xfada66c3eb60d9],[86026,0xee7a5003b0c840,0xf4525083eb8941,0xf98250c3e0a843,0xf4326103c63044,0xfa8c2143e8f045,0xfaf26183eba946,0xf90a51c3e15887,0xf5425203c79848,0xfa381283df4049,0xfada53c3ebe94c,0xfaca1483ec09cf,0xfb1214c3ec2892],[134303754,0xfb1a6043ba0940,0xf9ca50c3e1a843,0xfb2261c3e91086,0xfa502303d62949,0xfb324403ecb9ce,0xfb162583ece9d2,22462616],[50372629,0x4eba500156c840,0xf87210c3ed0981,0xf194110156d943,0x55ba1203ed2986,0x55bc1243d64948,0xfad61483ed49cf]])) (
L [[10,0xed125003ae0840,0xf3c25043c5e841,0xf39e5083ce4842,0xf2d25183cb3846,0xf25651c3c41847,0xf4104283d0208a,0xf41a52c3d0484b,0xf42a4343d0888d,0xf43a4503d0d88f],[0x100c009008003015,32,0xf34e22414ce987],[2199174262805,0xf44861c139e840,0x52ec52c3cd1889,0xf44c35c14cf9d0,64047515],[86019,0x4fe45003ae2840,0x50e651014d0844,0x534652414d1049,64025100]])) (N (
L [[352403459,0xecd25003adc840,0xf0122083c02881,0xf01c1141430144,0xf02e21c3c08945,0xf0381281434149,0xf0483383c0e94a,62990676],[687245103125,0xf05a8043c161c1,0xf06e8103c19203,0x50e452013ac146,0x50e81301439949,0x50ea134143f94c,0x50ec148144014d,21215570],[86019,0x51045001440840,0x51085101441844,0x510c5241442849],[68870557699,0x510e7143bca9c1,0x51105403c1c88e,21252311]]) (
L [[0x100601f01400e003,553734145,0x50f431413940c1,0xf70871815329c5,0xf29a52c3de6909,0x54bc234152b94c,0xf7aa3643de88d8,64932187],[0x100100a00e010014,135171,0x541a7083d70a01,0x51de5203d9f202,0x4fc662c3dcc989,0x54d01503dd684d,0x53da36c3dee894,21719515],[68937662467,0xf7207183d759c1,0xf7c223c13d9147,0xf7ca3541404851,22241498],[0xa001010014003,0x4fce51c3d7b9c1,0x54da1443df4890,22245595]]))) (N (N (N (
L [[167784469,0x4fe45003ad0840,0xecfa6083b40981,0x500050c3b56843,0x500251013da844,0xed7a61c3b60986,0xed0a5203b37848,0x50045243b5a049,0x50065483b78852],[2542771691552,0xedb243413fb8cd,0x500834013f30cf,0x4fa435814028d1,0xedf435c3b7b916,0xee083603b7f117,0xee1256c3b84118],[5912349454237699,0x501c11013b2040,0x50081241402845,0xee1e43c140784a,0xee304443b89110,0xee325501402854],[0x101501402500e009,553660448,0x4eb020813aa840,0x4eb023413ac088,0x4fe423c13e908e,0x4fcc74414099d0,0x50287503b8e8d4,0x4eb07543b8f8d5,62458203]]) (
L [[5912349068234755,0xfc0a5043b1d8c1,0xec823183f059c1,0xf7d612c3bb0946,0xf7d81343c6784c,0xfbca1403c6804e,0xfc1c1483f06851,65996883],[618643148803,0xfc226043b22840,0xfc3061c3efe885,66093195],[167858179,0x55e45001578840,0x55e81241579844],[687245135893,0xeee8700139f840,0xfc3261c3dfc844,0xfc482243f10049,0xf1c6128140f189,0xf96a52c3d4694a,0xfc527403f129cf,0xfc5e1583ebc1d3,0xfc6c35c3f198d6,0xfae266c3f1c959]])) (
L [[0x101402d029015008,131074,0xf0ba2043b4c940,0x50aa1103c92843,0xf55c1183c94984,0xf3562203d59086,0xf3c262c3b8c988,0x53046303d5c08c,0xf4522403d081ce,0xf4c825014d91d2,0xf5722543d3a114,0xf5824543d5e8d5,0xf5462583d4f856,0xf5962603d63858],[206175264788,0xf5a680c3d679c3,0x4fa46203d6b9c6,0xf5b26283c82949,0x4f6413814f594c,0x4f6414814a19d1,0x53da3543d6e8d2,0x53dc56014aa1d5],[5630186779443221,0xebb630013df840,0x53e011014f7843,0xf5c67143cd79c4,0xeb2e21813df846,0xf5ca51c3bc8986,0xf21252014fa048,0x53ea52413af849,0x53de1303c9e94a,0xf5d253c14f804d,0xf5e21483d76950,0xf5ea54c14fc952,64473428],[16789524,0xf5fa7183d679c1,0x53fc53013d9147,0xf60a2383d8188d,0x528a5441404851,0xf61a3603d848d5]])) (N (
L [[68820226051,0xf04c7143bd29c1,0x508e52c13d7947,0x50921403c6088f,0xf18a35c1425150,63326425],[0x1001010009015003,10,0xf19a2403bd49c1],[0x100a041047003009,77825,0xef1a5043aac8c1,0xf1a260c3bd69c1,0xf1b480c3c6b1c3,0xefdc8103be0984,0xf0468143bfe985,0xeb7a11c143b0c6,0xf1ba6243c2c988,0x51702383c3488a,0xf1ca6383c7094e,0x50945403c56890,0xf18a64c3c5a951,0x51bc7603c74958,0xf1e276c3c7695b],[0x100a041015010003,4138,0x506650413970c1,0x50ee31814219c1,0xf1ea24013de947]]) (
L [[5631767646076938,0x55386041396881,0x54d010c142e882,0xf87c214154e943,0xf74822814d1887,0xf91a7483e451ce,65308823],[50372629,0xed8a5003afa840,0xf7ba10c3e4a981,0x553e1103e2e943,0xf8d261c3e36986,0xf2fa5203c43848,0xf93273c1550049,65275986],[553689091,0xf93a21013c6840],[536956938,0x53fc10c139b840,0x55421241544987,0xf88823014e8149,0xf94a7483e521ce,65312920]])))) (N (N (N (N (
L [[0x100100a003035007,343731687444,0xead66103ab6182,0xec7241413ce8c5,0xeb5a51c139d985,0xec7e34013b818b,0x4f1a6403b21910,0xec8c1583b22855,0xec3a65c13cf097,0x4f3e36c3b1b858,61927899],[0x100500a00300100f,19,0xec926081399142,0xeca28083b269c2,0xea961101399143,0xeaea5103aad8c4,0xeab43143aa5045,0x4e645183abc145,0x4e7e5203ad8947,0x4e7a5243b2a988,0xebfa5283af684a,0xebb052c3adf04b,0x4e6e5303af908c,0xecb0634139914d,0x4e645383af988e,0xebaa53c3adf84f,0xec005403af8050,0xec0634c1399151,0x4f4e74c3b2c953,0xecb85503b010d4,0xec2a55813d41d4,0xec8a55c3b0e1d6,0xecc25643b2e859,0xec3056c3b2415a,61917595],[0x100a003012035007,335564801,0x4f5660c13970c2,0x4f5861413d5984,0x4ed251c13d68c6,0x4f1c64013d718b,0xec3a650139c094,0x4f1c36c3b30855,61931995],[0x100f00300100903e,135200,0x4eb031013948c1,0xecce71013d7944,0xecd471413ac0c5,0x4f6c71813ac0c6,0x4f5e14c13d784f,0x4f743503b368d3,0x4f7875413dd9d4,0x4f7a56413d7956,0xece256c13df15a]]) (
L [[1511962791956,0x4f2010c3edc981,0x503460c3ee8883],[0xa003021015014,0x533a5043b18840,0xfbb22083eea842,0xf98a50c3baa982,0xf98c5141571944,0x55c85343eaa94c,0xfaac5503eee953],[352403459,0x503650013ce040,0x55ce5281573145],[618609594371,0x53722143ee4981,0xfbc622c1572187]])) (
L [[553734154,0xf4b26041399040,0x528a10c3cf2982,0xf30c21814dd943,0xf4c073814a2849,0xf4862603d309d2],[553734154,0xf4ca50413c7040,0x537850814a1842,0x528611c3cc5085,0xf4d252c3c2c089,64108689],[50372629,0xed225003ae6840,0xf3d26083d36981,0xf3aa50c3cde843,0xf2f861814de844,0xf0f61203cba987,0x537c1243c9a948,0xf4ee1483d389cf,63998356],[86026,0xed2a5003ae8840,0xf3821083d3c941,0xf12c10c3cec942,0xf0fe1183d3e945,0xf24011c3c9c946,0xf50e1303d40949,64006542]])) (N (
L [[0x100a00301000902a,2199040114703,0x4fda50413960c1,0x508e50c3bcc9c1,0x50e63183bf51c3,0x513e138144f14d,0x4fda1403c3a94e,0x4f76640141d090,0x508e15c1423952,0x500235c3c3c897,0xf1027683c3e917,21307867],[0x102001000d009015,40963,0xefc670c3bce9c1,0x4fd2144145284e,0x4f786441453091,0x514e2683c42898,21307802],[0x1001016006015003,33,0x513c52c14541c5,0x515435c1454850],[0x100500104d003041,19,0x50606041455941,0xf11280414149c1,0x506c70813d7942,0xf036714142d945,0x516c718143a0c6,0x516e61c1456947,0x4f5e52013b0848,0x513e52c3c23989,0x5170340145294c,0x5156544145c9d0,0xf08a64c3c0c9d1,0x5164554145d154,63203675]]) (
L [[844493817434132,0xf6727083d7d9c1,0xed7251c3daa202,0xf74a6243c92948,0x523a6303cb298a,0xf7b25343de484d,0xf392640153c050,0xf8622443e16851,0xf82215014b6991,0xf86a1543e0a894,0xf8524583e1c895],[1443662684163,0x4f14314139c0c1,0x54f6714153d145,0x54f871813a0946,0x4e8253013a094b,0x4e8c1403dca88d,0xf87a35c1514051,0x4e8216c3e208d8,65153371],[5912349068234755,0x4ed65043cc88c1,0x54fc5103b609c1,0x4ed6518153f945,0x54fc5243de68c8,0xf72212c153f94a,0xf7621343c3784c,0x54fe138154014d,0xf89214013b014e,0xf8a21483e26851,0x54fe1503e2a853,65194324],[0x1020002031015030,33,0x4fd2500139b840,0x54fe20813a0842,0x550a110152b843,0xf73621c3dcd085,0x550e1281543049,0x514c23013f484c,0x534e74815440d2,0xf8bc34c1543853,0x54f82541543855,0xf8c245415448d5,0x551e1603e33056,0x55202683e2f898,22317466]]))) (N (N (N (
L [[0x102001403f02502b,135171,0x4f7a10813b4840,0x50461181411085,0x4e4c22c13ff048,0x4ffc134141204c,0x504a24014018cd,0x504c3441412051,0xee8a6501413894,0x4eb036c3bbe855,62538203],[206175297557,0xef0a7143bc09c4,0xef126241394988,0x4fda52c141794a,0x505614013d784f,0x506034c13d7853,0x50583501415854,0xef1a16414189d4,21076313],[5630186779447317,0x4ed610413b5840,0xef226043ac0881,0x506c10c3bca942,0x5070110141b943,0xef3a5143bcc944,0x5080124141b048,0x506c1303bd09ca,0xef4a53c142004d,0xef5a1483bd4950,0xef6254c1421952,62761300],[16863252,0x4eb05183bdd9c1]]) (
L [[1306055974915,0xeefa5003b30840,0xfc72504143b881,0xfcea2143f28981,0x504c21c3e0f086,0xfca861c3f1e147,0xfcf022c3e0f888],[687211556884,0x50445183f3e1c1,0xf1f01383e0d84b,66299985],[50417684,0x504e500139c040]])) (
L [[16863252,0xf6ca8043db19c1,0xf6d68103db6202,20627782],[844493884542996,0xf5fa7083d6b9c1,0xf21a5203d8a202,0x52466303db6989,0x52866403db984d,0x52a86441520891,64727189],[352403459,0xed525003af2840,0x54865103dbc882,0xf7025143dbf045,0xf71621c3dc3886,0xf0d01281523949,0xf71a5503c8a14a],[2199241441283,0x54947183d739c1,0x54961443dc988f,20984026]])) (N (
L [[0xa003020010014,0x52147083c9f9c1,0xf28a8243ca1202,0xf29a5343ca484d,0xf2aa2403ca8850,0x523014413f1990,0xf2ba2503cac854,0xf2ca7683cb0855,0x523a76c13f18db],[0x103102b02d015020,2,0x523c2203ca3105,0xf2d8738139b08c,0x52463483cb6911,0xf2f04503cb90d3,0xf2fe2603cbc915,20869274],[0x100100e00d014003,33,0x525836814959c6],[1374943236099,0x525a514139c8c1,0x50fe3183cc11c5,0x525a52c14971c6,0xf086238143f8cc,0x50e21443caa050,0xf3124643cc28d9,0x50e216c3cc68da]]) (
L [[0x1014030029015008,135170,0xf88a1083b66940,0xee326083e2c882,0x508a1103dec843,0xf99c1183ce6984,0x55226183e69086,0xf2d262c3dd3887,0xf90a2403e6c08c,0xf91c24c14d59d2,0xf9502503e4d113,0xf9b22543e58114,0xf9c24543e6e8d5,0xf9862583e5f856,0x55702603e73858],[2199375659011,0xf9d621c13ca040,0xf5525283e64949,65497428],[81941,0xee3a5003b00840,0xf9ee6183e78981],[335585283,0x502850013cb040]])))))
def s25_h10 (i : Nat) : List Nat := s25_hT10.get [] i
def s25_k10 (j : Nat) : Bool := stOKF false s25_T s25_t 9 595 s25_st9 (s25_st10 j) (s25_h10 j)
set_option maxHeartbeats 0 in
lemma s25_c10_0 : sp s25_k10 32 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c10_1 : sp s25_k10 32 32 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c10_2 : sp s25_k10 32 64 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c10_3 : sp s25_k10 32 96 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c10_4 : sp s25_k10 31 128 := D (by decide +kernel)
lemma s25_C10 : sp s25_k10 159 0 := (rs s25_c10_0 (rs s25_c10_1 (rs s25_c10_2 (rs s25_c10_3 s25_c10_4))))
lemma s25_I10 : LevelNF false s25_T 10 159 s25_st10 := levelStepF s25_B s25_W s25_I9 s25_C10
def s25_stT11 : BTree (Nat × Nat) := N (N (
L [(0x4003002001006,81925),(0x400300d002001,81925),(0x4003002001007,81925),(0x4061003002001,81925)]) (
L [(0x400309d002001,81925),(0x5004003002001,82078),(0x4003012002001,81925),(0x5004003002001,82080)])) (
L [(0x4003002001063,81925),(0x4009003002001,81925),(0x400309b002001,81925),(0xb004003002001,81925)])
def s25_st11 (i : Nat) : List Nat := getW swAt (s25_stT11.get (0,0) i)
def s25_hT11 : BTree (List Nat) := N (N (
L [[0,0xea6a3083a98842,0xea7a7083a9c942,0xea6e30c3a99843,0xea7e70c3a9d943,0xea6c3103a99044,0xea7c7103a9d144,0xea703143a9a045,0xea807143a9e145,0xea8a11c3aa0946,0xea9a1203aa4947,0xea8c1243aa9948,0xea9c1283aa5149,0xea9e12c3aaa14a,0xea8e1303aa894b,0xeaa01343aa594c,0xea901383aa914d,0xeaaa13c3aa614e,0xeaba1403aac94f,0xeaca1443ab0950,0xeacc1483ab5151,0xeabe14c3ab4952,0xeaac1503ab1953,61526356],[0,0xeada1083aa0840,0xeaea10c3ab8942,0xeadc1103abd943,0xeaec1143ab9144,0xeaee11c3abe145,0xeade1203abc947,0xeaf01243ab9948,0xeae01283abd149,0xeafa12c3aba14a,0xeb0a52c3ac08cb,0xeafe1303ac49cb,0xeb0e5303ac18cc,0xeafc1343ac59cc,0xeb0c5343ac10cd,0xeb001383ac51cd,0xeb105383ac20ce,0xeb1a13c3ac61ce,0xeb2a1403ac894f,0xeb3a1443acc950,0xeb3c1483ad1151,0xeb2e14c3ad0952,0xeb1c1503acd953,61641044],[21,0xeb4a5043a9a8c1,0xeb5a30c3ad49c1,0xeb6e70c3ad8943,0xeb7a5103adc8c4,0xeb8a3143ae11c4,0xea8a1183ae61c5,0xeb9a51c3ab6946,0xebaa1203ae8987,0xebba1243aec948,0xebca5283af0949,0xebda1303af494b,0xebea1343af894c,0xebfa5383afc94d,0xec0a5403b0094f,0xec1a5483b04852,0xec2a5503b08953],[3,0xeae25003aa4840,0xeba22043ae6841,0xebc41103b0c843,0xec441143b0e944,0xec561183b12945,0xec6621c3b17847,0xebe61203ac4987,0xec725243b1c049,0xec7a5283b0004a,0xec8a1343b221cc,0xec9e33c3b2484e,0xecac1403b289cf,0xecba7403b2d0d0,0xecd02443b32051,0xece04443b360d1,0xecee1483b391d1,0xecfc1503b3d853,62130516]]) (
L [[86036,0xeb2a5003aae840,0xeeb25043adc881,0xec8a5083bae981,0xec8c5103b8c943,0xed462183b8d145,0xeeca6183bb0946,0xecf25203b7a947,0xecf45283b7b149,0xeed27303b948cc,0xeed47383b950ce,0xeeda5403b9e94f,0xee7c5503bb8953],[40963,0xeb325003ab0840,0xed9a1083b02841,0xeeea1103b03043,0xecba6103bbc884,0xedbe1183b67045,0xedc01203b09847,0xef062243bbf849,0xec281283b84989,0xef0a1383bb684c,0xef162403bc304f,0xeee61443ba8990,0xeea47503bc60d4],[21,0xeb3a5003ab2840,0xef1a5043ae2881,0xec925083bc8981,0xee2a50c3b68843,0xecf05103b05044,0xedf85143b6d085,0xef205183ae4086,0xedb621c3bca186,0xec161203b7c947,0xeda81243b3a948,0xec985283b8c149,0xef2a5303b958cc,0xee543343bcd9cc,0xef347343bcc14d,0xee9073c3ba094f,0xef3a1483bc2950,0xef1054c3bd0952,0xee8a6503ba2154],[167854083,0xeb425003ab4840,0xef4a2103b06841,0xedac1143b38984,0xef502243b6b846,0xec201283b3a189,0xeea26343bd488d,0xef583503bd084e,62562772]])) (
L [[20,0xed0a5043a9b8c1,0xeb5a3083b459c1,0xed226083b46942,0xed388083b4a9c2,0xed3c7103ae30c4,0xed4a5143b508c5,0xea9a1183b561c5,0xebaa11c3aba946,0xed5a5203b0c947,0xec425243b58988,0xed725283b5a84a,0xed8252c3b5e84b,0xed8a5343b1494c,0xec6a5383afc04e,0xed9a5403b6494f,0xedaa5443b68851,0xedba54c3b6c8d2,62327124],[3,0xeaf25003aa8840,0xedca1083af4841,0xeb126083b74882,0xebf41103b60843,0xed8c1143b1d144,0xed5e1183b76945,0xebb61203b59886,0xede25243b5e049,0xec505283af404a,0xedf21383b7a84d,0xeca673c3b7f8cf,0xee0c3403b81050,0xee201443b849d0,0xece67443b8a0d1,0xee3614c3b8b852,0xee425503b8f054],[352333844,0xeb1a5003aaa840,0xee4a6043ad6881,0xee3e5143b3e944,0xee4e6183ad7886,0xecfe5283b8e949,0xee5a7343b948cd,0xee5e7383b958ce,62490964],[3,0xeb225003aac840,0xec886043b00841,0xee6a10c3b64842,0xeca260c3b9c883,0xed045103b0b044,0xee485143b71045,0xec0611c3b65846,0xee6e1203b21187,0xeca66203b9d888,0xee445243b72049,0xed085283b0c04a,0xee821383b9e84d,0xee861403ba40ce,0xee7e1443ba30d0,0xee9c3483ba5052,0xee9814c3ba89d2,0xeea674c3ba80d3,0xeeaa5503b99054]])
def s25_h11 (i : Nat) : List Nat := s25_hT11.get [] i
def s25_k11 (j : Nat) : Bool := stOKF false s25_T s25_t 10 159 s25_st10 (s25_st11 j) (s25_h11 j)
set_option maxHeartbeats 0 in
lemma s25_c11_0 : sp s25_k11 8 0 := D (by decide +kernel)
set_option maxHeartbeats 0 in
lemma s25_c11_1 : sp s25_k11 4 8 := D (by decide +kernel)
lemma s25_C11 : sp s25_k11 12 0 := (rs s25_c11_0 s25_c11_1)
lemma s25_I11 : LevelNF false s25_T 11 12 s25_st11 := levelStepF s25_B s25_W s25_I10 s25_C11
def s25_stT12 : BTree (Nat × Nat) := 
L [(0x5004003002001,20)]
def s25_st12 (i : Nat) : List Nat := getW swAt (s25_stT12.get (0,0) i)
def s25_hT12 : BTree (List Nat) := 
L [[0,0xea6a5003a98840,0xea7a5043a9c841,0xea8e5083aa0842,0xea7c50c3a9d043,0xea905103aa1044,0xea8a5143aa1845,0xea7e5183a9d846,0xea8c51c3aa2047,0xea805203a9e048,0xea9a5243aa4849,0xeaaa5283aa884a,0xeabc52c3aac84b,0xeaba5303aad04c,0xeaae5343aa984d,0xea9c5383aa504e]]
def s25_h12 (i : Nat) : List Nat := s25_hT12.get [] i
def s25_k12 (j : Nat) : Bool := stOKF false s25_T s25_t 11 12 s25_st11 (s25_st12 j) (s25_h12 j)
set_option maxHeartbeats 0 in
lemma s25_C12 : sp s25_k12 1 0 := D (by decide +kernel)
lemma s25_I12 : LevelNF false s25_T 12 1 s25_st12 := levelStepF s25_B s25_W s25_I11 s25_C12
lemma s25_L : LowN false s25_R s25_T 13 := lowSearchF s25_B s25_I12 (by omega) (by decide +kernel)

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

end
end PEqualNP.Outside.V_meta_79789__k13_aux

theorem PEqualNP.Outside.V_meta_79789__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366389999744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366389999744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79789__k13_aux.upper, PEqualNP.Outside.V_meta_79789__k13_aux.lower⟩
