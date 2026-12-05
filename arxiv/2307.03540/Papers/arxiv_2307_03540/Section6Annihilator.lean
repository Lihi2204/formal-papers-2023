module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Catino, Marzia Mazzotta, Paola
   Stefanelli, "Solutions of the Yang-Baxter equation and strong semilattices of skew braces",
   arXiv:2307.03540, https://arxiv.org/abs/2307.03540, DOI:
   https://doi.org/10.1007/s00009-024-02611-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.WeakBrace.DualExt
public import PaperLib.Algebra.SkewBrace.Series
public import PaperLib.Algebra.SkewBrace.Nilpotency
public import PaperLib.Algebra.LeftBrace.Basic
public import Papers.arxiv_2307_03540.Section1Basics
public import Papers.arxiv_2307_03540.Section2StructureYBE
public import Papers.arxiv_2307_03540.Section3IdealsQuotients

/-!
# Section 6 (Part I): Annihilator, Upper Annihilator Series, and Six-Element Example

Formalization of the first part of Section 6 ("Annihilator nilpotency of dual weak braces") of
Catino, Mazzotta, and Stefanelli (`arXiv:2307.03540`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `mulCenter`, `annihilatorSet`, `annihilator`, `annihilator_eq_socle_inf_mulCenter`,
  `mem_annihilator_iff_braceDot`, `annihilator_subset_fiberCenter`, `annihilator_eq_of_isIdeal`,
  `exC3Sym3_annihilator_strict_subset`: the annihilator $\mathrm{Ann}(S)$ as an ideal.
- `mk_mem_annihilator_iff`, `upperAnnSeries`, `mem_upperAnnSeries_succ_iff`,
  `IsAnnihilatorNilpotent`, `annihilatorNilpotencyIndex`, `IsAnnihilatorNilpotent.ideal`,
  `IsAnnihilatorNilpotent.quotient`: upper annihilator series and inheritance by ideals/quotients.
- `mem_annihilator_asWeakBrace_iff`, `mem_upperAnnSeries_asWeakBrace_iff`,
  `isAnnihilatorNilpotent_asWeakBrace_iff`, `centralNilpotencyIndex`,
  `annihilatorNilpotencyIndex_asWeakBrace`: bridge between skew brace central series and dual weak
  brace annihilator series.
- `ZMod6FlipBrace`, `zmod6_example_counterexample`, `zmod6Ideal`, `zmod6_example_repaired`:
  six-element brace extension counterexample and repaired ideal $\{0, 2, 4\}$.
-/

public section

namespace Papers.arxiv_2307_03540

open PaperLib

open WeakLeftBrace AddInverseSemigroup InverseSemigroup
open scoped Pointwise commutatorElement Papers.arxiv_2307_03540

/-! ### 1. The Annihilator of a Dual Weak Left Brace -/

section Annihilator

private lemma add_idem_eq_self' {S : Type*} [WeakLeftBrace S] {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) : AddInverseSemigroup.idem e = e := by
  have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  rw [AddInverseSemigroup.idem_eq_add_neg, AddInverseSemigroup.neg_eq_self_of_mem_idempotents hea,
    AddInverseSemigroup.mem_idempotents_iff.mp hea]

private lemma add_idem_comm_elt' {S : Type*} [WeakLeftBrace S] (a b : S) :
    AddInverseSemigroup.idem a + b = b + AddInverseSemigroup.idem a :=
  AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (WeakLeftBrace.isAddCliffordSemigroup S) _
    (AddInverseSemigroup.idem_mem_idempotents a) b

private lemma idem_addComm {S : Type*} [WeakLeftBrace S] (a b : S) :
    AddInverseSemigroup.idem (AddInverseSemigroup.addComm a b) =
      AddInverseSemigroup.idem a + AddInverseSemigroup.idem b := by
  rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg,
    WeakLeftBrace.idem_add, WeakLeftBrace.idem_add, WeakLeftBrace.idem_add,
    WeakLeftBrace.idem_neg, WeakLeftBrace.idem_neg, add_assoc (AddInverseSemigroup.idem a),
    AddInverseSemigroup.add_comm_of_idempotent (AddInverseSemigroup.idem_mem_idempotents b)
      (AddInverseSemigroup.idem_mem_idempotents a),
    ← add_assoc (AddInverseSemigroup.idem a), AddInverseSemigroup.idem_add_idem, add_assoc,
    AddInverseSemigroup.idem_add_idem]

private lemma socle_star_eq_neg' {S : Type*} [WeakLeftBrace S] (hD : IsDual S) {a : S}
    (ha : a ∈ socle S hD) : star a = -a := by
  calc star a = AddInverseSemigroup.idem (star a) + star a :=
        (AddInverseSemigroup.idem_add_self _).symm
    _ = (-a + a) + star a := by rw [hD.idem_star a, WeakLeftBrace.idem_eq_neg_add]
    _ = -a + (a + -a) := by
        rw [add_assoc, ((mem_socle_iff S hD).mp ha (star a)).1, WeakLeftBrace.mul_eq_add_lambdaFun,
          WeakLeftBrace.lambdaFun_star_self]
    _ = -a := by
        rw [← add_assoc, ← WeakLeftBrace.idem_eq_neg_add, ← WeakLeftBrace.idem_neg,
          AddInverseSemigroup.idem_add_self]

/-- Multiplicative center $\zeta(S, \circ) = \{a \in S \mid \forall b \in S,\,
a \circ b = b \circ a\}$ of a semigroup $(S, \circ)$. -/
def mulCenter (S : Type*) [Semigroup S] : Set S := {a : S | ∀ b : S, a * b = b * a}

theorem mulCenter_def (S : Type*) [Semigroup S] :
    mulCenter S = {a : S | ∀ b : S, a * b = b * a} := by rfl

@[simp, grind =] theorem mem_mulCenter_iff {S : Type*} [Semigroup S] {a : S} :
    a ∈ mulCenter S ↔ ∀ b : S, a * b = b * a := by rfl

/-- Underlying carrier set $\{a \in S \mid \forall b \in S,\, a + b = b + a \land
a + b = a \circ b \land a \circ b = b \circ a\}$ of the annihilator $\mathrm{Ann}(S)$. -/
def annihilatorSet (S : Type*) [WeakLeftBrace S] : Set S :=
  {a : S | ∀ b : S, a + b = b + a ∧ a + b = a * b ∧ a * b = b * a}

theorem annihilatorSet_def (S : Type*) [WeakLeftBrace S] :
    annihilatorSet S = {a : S | ∀ b : S, a + b = b + a ∧ a + b = a * b ∧ a * b = b * a} := by rfl

@[simp, grind =] theorem mem_annihilatorSet_iff {S : Type*} [WeakLeftBrace S] {a : S} :
    a ∈ annihilatorSet S ↔ ∀ b : S, a + b = b + a ∧ a + b = a * b ∧ a * b = b * a := by rfl

private lemma idem_add_mem_annihilatorSet {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (a : S)
    {x : S} (hx : x ∈ annihilatorSet S) :
    AddInverseSemigroup.idem a + x ∈ annihilatorSet S := by
  have ha := mem_add_idempotents_iff_mem_mul_idempotents.mp
    (AddInverseSemigroup.idem_mem_idempotents a)
  have his : ∀ c : S, AddInverseSemigroup.idem a + c = AddInverseSemigroup.idem a * c ∧
      AddInverseSemigroup.idem a * c = c * AddInverseSemigroup.idem a := fun c ↦
    ⟨((mem_socle_iff S hD).mp ((socle S hD).idempotent_mem ha) c).1, hD.toClifford _ ha c⟩
  have hxs : x ∈ socle S hD := (mem_socle_iff S hD).mpr fun c ↦ ⟨(hx c).2.1, (hx c).1⟩
  intro b
  have hs := (mem_socle_iff S hD).mp ((socle S hD).add_mem ((socle S hD).idempotent_mem ha) hxs) b
  exact ⟨hs.2, hs.1, by rw [(his x).1, mul_assoc, (hx b).2.2, ← mul_assoc, (his b).2, mul_assoc]⟩

/-- The **annihilator** $\mathrm{Ann}(S) = \mathrm{Soc}(S) \cap \zeta(S, \circ)$ of a dual weak
left brace $S$, bundled as a two-sided ideal of $S$. -/
def annihilator (S : Type*) [WeakLeftBrace S] (hD : IsDual S) : WeakLeftBrace.Ideal S where
  carrier := annihilatorSet S
  idempotents_subset' e he b :=
    have hs := (mem_socle_iff S hD).mp ((socle S hD).idempotent_mem he) b
    ⟨hs.2, hs.1, hD.toClifford e he b⟩
  add_mem' {x y} hx hy b := by
    have hxs : x ∈ socle S hD := (mem_socle_iff S hD).mpr fun c ↦ ⟨(hx c).2.1, (hx c).1⟩
    have hys : y ∈ socle S hD := (mem_socle_iff S hD).mpr fun c ↦ ⟨(hy c).2.1, (hy c).1⟩
    have hxy := (mem_socle_iff S hD).mp ((socle S hD).add_mem hxs hys) b
    exact ⟨hxy.2, hxy.1, by rw [(hx y).2.1, mul_assoc, (hy b).2.2, ← mul_assoc, (hx b).2.2,
      mul_assoc]⟩
  neg_mem' {x} hx b := by
    have hxs : x ∈ socle S hD := (mem_socle_iff S hD).mpr fun c ↦ ⟨(hx c).2.1, (hx c).1⟩
    have hneg := (mem_socle_iff S hD).mp ((socle S hD).neg_mem hxs) b
    have hcomm : star x * b = b * star x := by
      simpa only [star_mul, star_star] using (congrArg Star.star (hx (star b)).2.2).symm
    exact ⟨hneg.2, hneg.1, (socle_star_eq_neg' hD hxs) ▸ hcomm⟩
  lambda_mem' a {x} hx := by
    have heq : lambdaFun a x = AddInverseSemigroup.idem a + x := by
      rw [lambdaFun_apply, ← (hx a).2.2, ← (hx a).2.1, (hx a).1, ← add_assoc,
        ← WeakLeftBrace.idem_eq_neg_add]
    exact heq ▸ idem_add_mem_annihilatorSet hD a hx
  add_normal' a {x} hx := by
    have heq : -a + x + a = AddInverseSemigroup.idem a + x := by
      rw [add_assoc, (hx a).1, ← add_assoc, ← WeakLeftBrace.idem_eq_neg_add]
    exact heq ▸ idem_add_mem_annihilatorSet hD a hx
  mul_normal' a {x} hx := by
    have heq : star a * x * a = AddInverseSemigroup.idem a + x := by
      rw [mul_assoc, (hx a).2.2, ← mul_assoc, ← hD.idem_eq_star_mul,
        WeakLeftBrace.idem_add_eq_mul (mem_add_idempotents_iff_mem_mul_idempotents.mp
          (AddInverseSemigroup.idem_mem_idempotents a))]
    exact heq ▸ idem_add_mem_annihilatorSet hD a hx

@[simp, grind =] theorem coe_annihilator {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    (annihilator S hD : Set S) = annihilatorSet S := by rfl

@[simp, grind =] theorem mem_annihilator_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {a : S} : a ∈ annihilator S hD ↔ ∀ b : S, a + b = b + a ∧ a + b = a * b ∧ a * b = b * a := by
  rfl

/-- Equality $\mathrm{Ann}(S) = \mathrm{Soc}(S) \cap \zeta(S, \circ)$. -/
theorem annihilator_eq_socle_inf_mulCenter {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    (annihilator S hD : Set S) = (socle S hD : Set S) ∩ mulCenter S := by
  ext a; simp only [SetLike.mem_coe, mem_annihilator_iff, Set.mem_inter_iff, mem_socle_iff,
    mem_mulCenter_iff]
  exact ⟨fun h ↦ ⟨fun b ↦ ⟨(h b).2.1, (h b).1⟩, fun b ↦ (h b).2.2⟩,
    fun ⟨hs, hm⟩ b ↦ ⟨(hs b).2, (hs b).1, hm b⟩⟩

/-- Every annihilator element lies in the socle: $\mathrm{Ann}(S) \le \mathrm{Soc}(S)$. -/
theorem annihilator_le_socle {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    annihilator S hD ≤ socle S hD := fun _ ha ↦
  (mem_socle_iff S hD).mpr fun b ↦
    ⟨((mem_annihilator_iff hD).mp ha b).2.1, ((mem_annihilator_iff hD).mp ha b).1⟩

/-- Dot-product and additive-commutator characterization of `annihilator S hD`
(`rem_annS_puntino`). -/
theorem mem_annihilator_iff_braceDot {S : Type*} [WeakLeftBrace S] (hD : IsDual S) {a : S} :
    a ∈ annihilator S hD ↔ ∀ b : S,
      braceDot a b = AddInverseSemigroup.idem a + AddInverseSemigroup.idem b ∧
        braceDot b a = AddInverseSemigroup.idem a + AddInverseSemigroup.idem b ∧
        AddInverseSemigroup.addComm a b =
          AddInverseSemigroup.idem a + AddInverseSemigroup.idem b := by
  rw [mem_annihilator_iff]
  refine ⟨fun h b ↦ ⟨(braceDot_eq_idem_add_idem_iff_add_eq_mul hD a b).mpr (h b).2.1, ?_, ?_⟩,
    fun h b ↦ ?_⟩
  · rw [(braceDot_eq_idem_add_idem_iff_add_eq_mul hD b a).mpr
      ((h b).1.symm.trans ((h b).2.1.trans (h b).2.2))]
    exact AddInverseSemigroup.add_comm_of_idempotent
      (AddInverseSemigroup.idem_mem_idempotents b) (AddInverseSemigroup.idem_mem_idempotents a)
  · rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg,
      add_assoc (-a + -b), (h b).1, ← add_assoc (-a + -b) b a, add_assoc (-a) (-b) b,
      ← WeakLeftBrace.idem_eq_neg_add, add_assoc (-a), add_idem_comm_elt' b a,
      ← add_assoc (-a) a, ← WeakLeftBrace.idem_eq_neg_add]
  · have hab := (braceDot_eq_idem_add_idem_iff_add_eq_mul hD a b).mp (h b).1
    have hba := (braceDot_eq_idem_add_idem_iff_add_eq_mul hD b a).mp <| (h b).2.1.trans
      (AddInverseSemigroup.add_comm_of_idempotent (AddInverseSemigroup.idem_mem_idempotents a)
        (AddInverseSemigroup.idem_mem_idempotents b))
    have heq1 : (b + a) + AddInverseSemigroup.addComm a b = a + b := by
      calc (b + a) + AddInverseSemigroup.addComm a b
        _ = (b + a) + ((-a + -b) + (a + b)) := by
            rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg,
              add_assoc (-a + -b) a b]
        _ = ((b + a) + -(b + a)) + (a + b) := by
            rw [← AddInverseSemigroup.neg_add_rev b a, ← add_assoc]
        _ = AddInverseSemigroup.idem (b + a) + (a + b) := by
            rw [← AddInverseSemigroup.idem_eq_add_neg]
        _ = (AddInverseSemigroup.idem b + AddInverseSemigroup.idem a) + (a + b) := by
            rw [WeakLeftBrace.idem_add]
        _ = (AddInverseSemigroup.idem a + AddInverseSemigroup.idem b) + (a + b) := by
            rw [AddInverseSemigroup.add_comm_of_idempotent
              (AddInverseSemigroup.idem_mem_idempotents b)
              (AddInverseSemigroup.idem_mem_idempotents a)]
        _ = AddInverseSemigroup.idem (a + b) + (a + b) := by rw [← WeakLeftBrace.idem_add]
        _ = a + b := AddInverseSemigroup.idem_add_self (a + b)
    have heq2 : (b + a) + AddInverseSemigroup.addComm a b = b + a := by
      rw [(h b).2.2, AddInverseSemigroup.add_comm_of_idempotent
          (AddInverseSemigroup.idem_mem_idempotents a) (AddInverseSemigroup.idem_mem_idempotents b),
        ← WeakLeftBrace.idem_add, WeakLeftBrace.add_idem_self]
    have hadd := heq1.symm.trans heq2
    exact ⟨hadd, hab, hab.symm.trans (hadd.trans hba)⟩

section StrongSemilatticeAnnihilator
open WeakLeftBrace (StrongSemilattice)

private lemma add_of_le_left {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : α ≤ β)
    (a : B α) (b : B β) : (⟨α, a⟩ : StrongSemilattice ℬ) + ⟨β, b⟩ = ⟨α, a + ℬ.map h b⟩ :=
  StrongSemilattice.ext (inf_eq_left.mpr h) <| (by rintro _ rfl _ _; rw [ℬ.map_refl] :
    ∀ {γ} (heq : γ = α) (h₁ : γ ≤ α) (h₂ : γ ≤ β),
      HEq (ℬ.map h₁ a + ℬ.map h₂ b) (a + ℬ.map h b)) (inf_eq_left.mpr h) inf_le_left inf_le_right

private lemma mul_of_le_left' {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α β : Y} (h : α ≤ β)
    (a : B α) (b : B β) : (⟨α, a⟩ : StrongSemilattice ℬ) * ⟨β, b⟩ = ⟨α, a * ℬ.map h b⟩ :=
  StrongSemilattice.ext (inf_eq_left.mpr h) <| (by rintro _ rfl _ _; rw [ℬ.map_refl] :
    ∀ {γ} (heq : γ = α) (h₁ : γ ≤ α) (h₂ : γ ≤ β),
      HEq (ℬ.map h₁ a * ℬ.map h₂ b) (a * ℬ.map h b)) (inf_eq_left.mpr h) inf_le_left inf_le_right

private lemma heq_op_ss {Y : Type*} {B : Y → Type*} (op : ∀ γ, B γ → B γ → B γ) {α β : Y}
    (h : α = β) {u₀ v₀ : B α} {u₁ v₁ : B β} (hu : HEq u₀ u₁) (hv : HEq v₀ v₁) :
    HEq (op α u₀ v₀) (op β u₁ v₁) := by subst h; cases hu; cases hv; rfl

private lemma heq_map_ss {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] {ℬ : StrongSemilatticeBundle Y B} {α γ₁ γ₂ : Y}
    (h₁ : γ₁ ≤ α) (h₂ : γ₂ ≤ α) (h : γ₁ = γ₂) (x : B α) :
    HEq (ℬ.map h₁ x) (ℬ.map h₂ x) := by subst h; rfl

/-- Union of the fiber centers $\bigcup_{\alpha \in Y} \zeta(B_\alpha)$ inside
`StrongSemilattice ℬ`. -/
def fiberCenterSet {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) : Set (StrongSemilattice ℬ) :=
  {x : StrongSemilattice ℬ | x.val ∈ SkewLeftBrace.center (B x.idx)}

theorem fiberCenterSet_def {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    fiberCenterSet ℬ = {x : StrongSemilattice ℬ | x.val ∈ SkewLeftBrace.center (B x.idx)} := by
  rfl

@[simp, grind =] theorem mem_fiberCenterSet_iff {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) (x : StrongSemilattice ℬ) :
    x ∈ fiberCenterSet ℬ ↔ x.val ∈ SkewLeftBrace.center (B x.idx) := by rfl

/-- Characterization of the annihilator of a strong semilattice of skew left braces. -/
theorem StrongSemilattice.mem_annihilator_iff {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {x : StrongSemilattice ℬ} :
    x ∈ annihilator (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) ↔
      ∀ ⦃β : Y⦄ (h : β ≤ x.idx), ℬ.map h x.val ∈ SkewLeftBrace.center (B β) := by
  rcases x with ⟨α, a⟩; rw [Papers.arxiv_2307_03540.mem_annihilator_iff]
  refine ⟨fun h β hle ↦ SkewLeftBrace.mem_center_iff_eq.mpr fun b ↦ ?_, fun h ⟨β, b⟩ ↦ ?_⟩
  · have hy := h ⟨β, b⟩
    exact ⟨StrongSemilattice.mk_inj_iff.mp
        ((StrongSemilattice.mul_of_le (ℬ := ℬ) hle a b).symm.trans
          (hy.2.1.symm.trans (StrongSemilattice.add_of_le (ℬ := ℬ) hle a b))),
      StrongSemilattice.mk_inj_iff.mp ((StrongSemilattice.add_of_le (ℬ := ℬ) hle a b).symm.trans
        (hy.1.trans (add_of_le_left ℬ hle b a))),
      StrongSemilattice.mk_inj_iff.mp ((StrongSemilattice.mul_of_le (ℬ := ℬ) hle a b).symm.trans
        (hy.2.2.trans (mul_of_le_left' ℬ hle b a)))⟩
  · have hc := SkewLeftBrace.mem_center_iff_eq.mp (h inf_le_left) (ℬ.map inf_le_right b)
    refine ⟨StrongSemilattice.ext (inf_comm _ _) ?_,
      StrongSemilattice.ext rfl (heq_of_eq hc.1.symm), StrongSemilattice.ext (inf_comm _ _) ?_⟩
    · change HEq (ℬ.map inf_le_left a + ℬ.map inf_le_right b)
        (ℬ.map inf_le_left b + ℬ.map inf_le_right a)
      rw [hc.2.1]; exact heq_op_ss (fun _ ↦ (· + ·)) (inf_comm _ _)
        (heq_map_ss inf_le_right inf_le_left (inf_comm _ _) b)
        (heq_map_ss inf_le_left inf_le_right (inf_comm _ _) a)
    · change HEq (ℬ.map inf_le_left a * ℬ.map inf_le_right b)
        (ℬ.map inf_le_left b * ℬ.map inf_le_right a)
      rw [hc.2.2]; exact heq_op_ss (fun _ ↦ (· * ·)) (inf_comm _ _)
        (heq_map_ss inf_le_right inf_le_left (inf_comm _ _) b)
        (heq_map_ss inf_le_left inf_le_right (inf_comm _ _) a)

/-- Inclusion $\mathrm{Ann}(S) \subseteq \bigcup_{\alpha \in Y} \zeta(B_\alpha)$. -/
theorem annihilator_subset_fiberCenter {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {x : StrongSemilattice ℬ}
    (hx : x ∈ annihilator (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ)) :
    x.val ∈ SkewLeftBrace.center (B x.idx) := by
  have h0 := (StrongSemilattice.mem_annihilator_iff ℬ).mp hx le_rfl; rwa [ℬ.map_refl] at h0

/-- `fiberCenterSet ℬ` is an ideal carrier iff fiber centers form an invariant ideal family. -/
theorem fiberCenter_isIdeal_iff {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    (∃ I : WeakLeftBrace.Ideal (StrongSemilattice ℬ),
        (I : Set (StrongSemilattice ℬ)) = fiberCenterSet ℬ) ↔
      StrongSemilattice.IsInvariantIdealFamily ℬ (fun α ↦ SkewLeftBrace.center (B α)) := by
  rw [isInvariantIdealFamily_iff]
  refine ⟨fun ⟨I, hI⟩ α β h a ha ↦ ?_, fun hinv ↦ ?_⟩
  · have haI : (⟨α, a⟩ : StrongSemilattice ℬ) ∈ I :=
      SetLike.mem_coe.mp (hI.symm ▸ (mem_fiberCenterSet_iff ℬ ⟨α, a⟩).mpr ha)
    have hzI : (⟨β, (0 : B β)⟩ : StrongSemilattice ℬ) ∈ I := SetLike.mem_coe.mp
      (hI.symm ▸ (mem_fiberCenterSet_iff ℬ ⟨β, 0⟩).mpr (zero_mem (SkewLeftBrace.center (B β))))
    have hsum := I.add_mem haI hzI
    rwa [StrongSemilattice.add_of_le h, _root_.add_zero, ← SetLike.mem_coe, hI] at hsum
  · have hinv' := (isInvariantIdealFamily_iff ℬ (fun α ↦ SkewLeftBrace.center (B α))).mpr hinv
    exact ⟨idealOfInvariantFamily ℬ _ hinv',
      Set.ext fun x ↦ mem_idealOfInvariantFamily_iff ℬ _ hinv' x⟩

/-- If `{x | x.val ∈ SkewLeftBrace.center (B x.idx)}` is an ideal carrier of `StrongSemilattice ℬ`,
it equals `annihilator (StrongSemilattice ℬ) _`. -/
theorem annihilator_eq_of_isIdeal {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (hI : ∃ I : WeakLeftBrace.Ideal (StrongSemilattice ℬ),
      (I : Set (StrongSemilattice ℬ)) = {x | x.val ∈ SkewLeftBrace.center (B x.idx)}) :
    (annihilator (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) :
        Set (StrongSemilattice ℬ)) = {x | x.val ∈ SkewLeftBrace.center (B x.idx)} := by
  have hinv := (isInvariantIdealFamily_iff ℬ _).mp ((fiberCenter_isIdeal_iff ℬ).mp hI)
  ext x; exact ⟨fun hx ↦ annihilator_subset_fiberCenter ℬ hx, fun hx ↦ by
    rw [SetLike.mem_coe, StrongSemilattice.mem_annihilator_iff]; exact fun _ hle ↦ hinv hle hx⟩

/-- Strict inclusion $\mathrm{Ann}(S) \subsetneq \bigcup_{\alpha \in Y} \zeta(B_\alpha)$ for
`ExC3Sym3`. -/
theorem exC3Sym3_annihilator_strict_subset :
    ((annihilator ExC3Sym3 (StrongSemilattice.isDual exC3Sym3Bundle) : Set ExC3Sym3) ⊂
        {x : ExC3Sym3 | x.val ∈ SkewLeftBrace.center (ExC3Sym3Fiber x.idx)}) ∧
      (annihilator ExC3Sym3 (StrongSemilattice.isDual exC3Sym3Bundle) : Set ExC3Sym3) ≠
        {x : ExC3Sym3 | x.val ∈ SkewLeftBrace.center (ExC3Sym3Fiber x.idx)} := by
  obtain ⟨x, _, hx_not⟩ := ex_C3_sym3.2.2.2.2
  have hx_ctr : x ∈ SkewLeftBrace.center (ExC3Sym3Fiber true) :=
    SkewLeftBrace.mem_center_iff_eq.mpr fun b ↦
      ⟨TrivialSkewLeftBrace.ext rfl, TrivialSkewLeftBrace.ext (add_comm _ b.toAdd),
        TrivialSkewLeftBrace.ext (add_comm _ b.toAdd)⟩
  have hssub : (annihilator ExC3Sym3 (StrongSemilattice.isDual exC3Sym3Bundle) : Set ExC3Sym3) ⊂
      {x : ExC3Sym3 | x.val ∈ SkewLeftBrace.center (ExC3Sym3Fiber x.idx)} :=
    ⟨fun _ hx ↦ annihilator_subset_fiberCenter exC3Sym3Bundle hx,
      fun h ↦ hx_not (annihilator_le_socle _ (h hx_ctr))⟩
  exact ⟨hssub, hssub.ne⟩

end StrongSemilatticeAnnihilator

end Annihilator

/-! ### 2. Upper Annihilator Series and Annihilator Nilpotency -/

section UpperAnnihilatorSeries

private lemma weakBraceHom_map_addComm {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (a b : S) :
    f (AddInverseSemigroup.addComm a b) = AddInverseSemigroup.addComm (f a) (f b) :=
  AddInverseSemigroup.map_addComm f.toAddHom a b

private lemma mem_ideal_iff_mk_eq_mk_idem {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) {z a b : S}
    (hid : AddInverseSemigroup.idem z = AddInverseSemigroup.idem a + AddInverseSemigroup.idem b) :
    WeakLeftBrace.Ideal.Quotient.mk hD I z =
      AddInverseSemigroup.idem (WeakLeftBrace.Ideal.Quotient.mk hD I a) +
        AddInverseSemigroup.idem (WeakLeftBrace.Ideal.Quotient.mk hD I b) ↔ z ∈ I := by
  let q := WeakLeftBrace.Ideal.Quotient.mk hD I
  have hrhs : AddInverseSemigroup.idem (q a) + AddInverseSemigroup.idem (q b) =
      q (AddInverseSemigroup.idem a + AddInverseSemigroup.idem b) := by
    rw [← q.map_add_idem, ← q.map_add_idem, ← q.map_add]
  rw [hrhs, WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff, hid, WeakLeftBrace.idem_add,
    AddInverseSemigroup.idem_idem, AddInverseSemigroup.idem_idem, ← hid, ← WeakLeftBrace.idem_neg,
    WeakLeftBrace.add_idem_self]
  exact ⟨fun ⟨_, hm⟩ ↦ by simpa only [AddInverseSemigroup.neg_neg] using I.neg_mem hm,
    fun hz ↦ ⟨rfl, I.neg_mem hz⟩⟩

/-- Membership of a quotient class `Quotient.mk hD I a` in `annihilator (Quotient hD I) _`
characterized by dot products and additive commutators landing in `I`. -/
theorem mk_mem_annihilator_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) {a : S} :
    WeakLeftBrace.Ideal.Quotient.mk hD I a ∈
        annihilator (WeakLeftBrace.Ideal.Quotient hD I) (WeakLeftBrace.Ideal.Quotient.isDual hD I) ↔
      ∀ b : S, braceDot a b ∈ I ∧ braceDot b a ∈ I ∧ AddInverseSemigroup.addComm a b ∈ I := by
  let q := WeakLeftBrace.Ideal.Quotient.mk hD I; rw [mem_annihilator_iff_braceDot]
  have hba_id : ∀ b : S, AddInverseSemigroup.idem (braceDot b a) =
      AddInverseSemigroup.idem a + AddInverseSemigroup.idem b := fun b ↦ by
    rw [idem_braceDot hD b a]; exact AddInverseSemigroup.add_comm_of_idempotent
      (AddInverseSemigroup.idem_mem_idempotents b) (AddInverseSemigroup.idem_mem_idempotents a)
  refine ⟨fun h b ↦ ?_, fun h y ↦ ?_⟩
  · have hqb := h (q b)
    exact ⟨(mem_ideal_iff_mk_eq_mk_idem hD I (idem_braceDot hD a b)).mp
        (by simpa only [WeakLeftBraceHom.map_braceDot] using hqb.1),
      (mem_ideal_iff_mk_eq_mk_idem hD I (hba_id b)).mp
        (by simpa only [WeakLeftBraceHom.map_braceDot] using hqb.2.1),
      (mem_ideal_iff_mk_eq_mk_idem hD I (idem_addComm a b)).mp
        (by simpa only [weakBraceHom_map_addComm] using hqb.2.2)⟩
  · obtain ⟨b, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD I y
    exact ⟨by simpa only [WeakLeftBraceHom.map_braceDot] using
        (mem_ideal_iff_mk_eq_mk_idem hD I (idem_braceDot hD a b)).mpr (h b).1,
      by simpa only [WeakLeftBraceHom.map_braceDot] using
        (mem_ideal_iff_mk_eq_mk_idem hD I (hba_id b)).mpr (h b).2.1,
      by simpa only [weakBraceHom_map_addComm] using
        (mem_ideal_iff_mk_eq_mk_idem hD I (idem_addComm a b)).mpr (h b).2.2⟩

/-- The **upper annihilator series** $\mathrm{Ann}_k(S)$ of a dual weak left brace $S$. -/
def upperAnnSeries (S : Type*) [WeakLeftBrace S] (hD : IsDual S) : ℕ → WeakLeftBrace.Ideal S
  | 0 => ⊥
  | k + 1 =>
    idealComap (WeakLeftBrace.Ideal.Quotient.mk hD (upperAnnSeries S hD k))
      (annihilator (WeakLeftBrace.Ideal.Quotient hD (upperAnnSeries S hD k))
        (WeakLeftBrace.Ideal.Quotient.isDual hD (upperAnnSeries S hD k)))

@[simp, grind =] theorem upperAnnSeries_zero {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    upperAnnSeries S hD 0 = ⊥ := by rfl

theorem upperAnnSeries_succ {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (k : ℕ) :
    upperAnnSeries S hD (k + 1) =
      idealComap (WeakLeftBrace.Ideal.Quotient.mk hD (upperAnnSeries S hD k))
        (annihilator (WeakLeftBrace.Ideal.Quotient hD (upperAnnSeries S hD k))
          (WeakLeftBrace.Ideal.Quotient.isDual hD (upperAnnSeries S hD k))) := by rfl

/-- Step monotonicity $\mathrm{Ann}_k(S) \le \mathrm{Ann}_{k+1}(S)$. -/
theorem le_upperAnnSeries_succ {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (k : ℕ) :
    upperAnnSeries S hD k ≤ upperAnnSeries S hD (k + 1) := fun _ ha ↦ by
  rw [upperAnnSeries_succ, mem_idealComap]
  refine (annihilator _ _).idempotent_mem ?_
  rwa [← WeakLeftBraceHom.mem_ker (WeakLeftBrace.Ideal.Quotient.mk hD _),
    WeakLeftBrace.Ideal.Quotient.ker_mk]

/-- Monotonicity of `upperAnnSeries S hD`. -/
theorem upperAnnSeries_mono {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    Monotone (upperAnnSeries S hD) := monotone_nat_of_le_succ (le_upperAnnSeries_succ hD)

/-- Quotient correspondence $\mathrm{Ann}_{k+1}(S)/\mathrm{Ann}_k(S) =
\mathrm{Ann}(S/\mathrm{Ann}_k(S))$. -/
@[simp, grind =] theorem map_upperAnnSeries_succ {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (k : ℕ) :
    idealMapQuotient hD (upperAnnSeries S hD k) (upperAnnSeries S hD (k + 1)) =
      annihilator (WeakLeftBrace.Ideal.Quotient hD (upperAnnSeries S hD k))
        (WeakLeftBrace.Ideal.Quotient.isDual hD (upperAnnSeries S hD k)) := by
  ext q; obtain ⟨a, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD (upperAnnSeries S hD k) q
  rw [mem_idealMapQuotient_of_le hD (le_upperAnnSeries_succ hD k), upperAnnSeries_succ,
    mem_idealComap]

/-- Elementwise characterization of `upperAnnSeries S hD (k + 1)`. -/
theorem mem_upperAnnSeries_succ_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {k : ℕ} {a : S} :
    a ∈ upperAnnSeries S hD (k + 1) ↔ ∀ b : S,
      braceDot a b ∈ upperAnnSeries S hD k ∧
        braceDot b a ∈ upperAnnSeries S hD k ∧
        AddInverseSemigroup.addComm a b ∈ upperAnnSeries S hD k := by
  rw [upperAnnSeries_succ, mem_idealComap]; exact mk_mem_annihilator_iff hD (upperAnnSeries S hD k)

/-- First term of the upper annihilator series coincides with `annihilator S hD`. -/
@[simp, grind =] theorem upperAnnSeries_one {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    upperAnnSeries S hD 1 = annihilator S hD := by
  ext a; rw [mem_upperAnnSeries_succ_iff, mem_annihilator_iff_braceDot]
  refine forall_congr' fun b ↦ ?_
  rw [upperAnnSeries_zero, WeakLeftBrace.Ideal.mem_bot, WeakLeftBrace.Ideal.mem_bot,
    WeakLeftBrace.Ideal.mem_bot]
  have hba : braceDot b a ∈ InverseSemigroup.idempotents S ↔
      braceDot b a = AddInverseSemigroup.idem a + AddInverseSemigroup.idem b := by
    rw [braceDot_mem_idempotents_iff_eq_idem_add_idem hD b a,
      AddInverseSemigroup.add_comm_of_idempotent
        (AddInverseSemigroup.idem_mem_idempotents b) (AddInverseSemigroup.idem_mem_idempotents a)]
  have hc : AddInverseSemigroup.addComm a b ∈ InverseSemigroup.idempotents S ↔
      AddInverseSemigroup.addComm a b =
        AddInverseSemigroup.idem a + AddInverseSemigroup.idem b :=
    ⟨fun hc ↦ by rw [← add_idem_eq_self' hc, idem_addComm], fun hc ↦ by
      rw [hc, ← mem_add_idempotents_iff_mem_mul_idempotents]
      exact AddInverseSemigroup.add_mem_idempotents
        (AddInverseSemigroup.idem_mem_idempotents a) (AddInverseSemigroup.idem_mem_idempotents b)⟩
  rw [braceDot_mem_idempotents_iff_eq_idem_add_idem hD a b, hba, hc]

/-- A dual weak left brace $S$ is **annihilator nilpotent** if $\mathrm{Ann}_n(S) = S$ for some
$n \in \mathbb{N}$. -/
def IsAnnihilatorNilpotent (S : Type*) [WeakLeftBrace S] (hD : IsDual S) : Prop :=
  ∃ n : ℕ, upperAnnSeries S hD n = ⊤

theorem isAnnihilatorNilpotent_def (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    IsAnnihilatorNilpotent S hD = (∃ n : ℕ, upperAnnSeries S hD n = ⊤) := by rfl

@[simp, grind =] theorem isAnnihilatorNilpotent_iff (S : Type*) [WeakLeftBrace S]
    (hD : IsDual S) : IsAnnihilatorNilpotent S hD ↔ ∃ n : ℕ, upperAnnSeries S hD n = ⊤ := by rfl

/-- The **annihilator nilpotency index** of a dual weak left brace $S$. -/
noncomputable def annihilatorNilpotencyIndex (S : Type*) [WeakLeftBrace S] (hD : IsDual S) : ℕ :=
  sInf {n : ℕ | upperAnnSeries S hD n = ⊤}

theorem annihilatorNilpotencyIndex_def (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    annihilatorNilpotencyIndex S hD = sInf {n : ℕ | upperAnnSeries S hD n = ⊤} := by rfl

theorem upperAnnSeries_annihilatorNilpotencyIndex {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (hN : IsAnnihilatorNilpotent S hD) :
    upperAnnSeries S hD (annihilatorNilpotencyIndex S hD) = ⊤ :=
  Nat.sInf_mem (show Set.Nonempty {n : ℕ | upperAnnSeries S hD n = ⊤} from
    (isAnnihilatorNilpotent_iff S hD).mp hN)

theorem annihilatorNilpotencyIndex_le_of_eq_top {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {n : ℕ} (hn : upperAnnSeries S hD n = ⊤) : annihilatorNilpotencyIndex S hD ≤ n :=
  Nat.sInf_le hn

theorem upperAnnSeries_eq_top_iff_annihilatorNilpotencyIndex_le {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (hN : IsAnnihilatorNilpotent S hD) {n : ℕ} :
    upperAnnSeries S hD n = ⊤ ↔ annihilatorNilpotencyIndex S hD ≤ n :=
  ⟨annihilatorNilpotencyIndex_le_of_eq_top hD, fun hle ↦
    top_le_iff.mp ((upperAnnSeries_annihilatorNilpotencyIndex hD hN) ▸
      upperAnnSeries_mono hD hle)⟩

private lemma mem_upperAnnSeries_of_injective {T S : Type*} [WeakLeftBrace T] [WeakLeftBrace S]
    (hDT : IsDual T) (hDS : IsDual S) (f : WeakLeftBraceHom T S)
    (hf : Function.Injective f) (k : ℕ) {a : T}
    (ha : f a ∈ upperAnnSeries S hDS k) : a ∈ upperAnnSeries T hDT k := by
  induction k generalizing a with
  | zero =>
    rw [upperAnnSeries_zero, WeakLeftBrace.Ideal.mem_bot,
      InverseSemigroup.mem_idempotents_iff] at ha ⊢
    exact hf (f.map_mul a a ▸ ha)
  | succ k ih =>
    rw [mem_upperAnnSeries_succ_iff] at ha ⊢
    intro b; exact ⟨ih (by rw [WeakLeftBraceHom.map_braceDot]; exact (ha (f b)).1),
      ih (by rw [WeakLeftBraceHom.map_braceDot]; exact (ha (f b)).2.1),
      ih (by rw [weakBraceHom_map_addComm]; exact (ha (f b)).2.2)⟩

/-- Inheritance of `upperAnnSeries` membership along any weak sub-brace $H \le S$. -/
theorem mem_upperAnnSeries_weakSubbrace_of_mem {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (H : WeakSubbrace S) (k : ℕ) {a : H} (ha : (a : S) ∈ upperAnnSeries S hD k) :
    a ∈ upperAnnSeries H (WeakSubbrace.isDual_subtype hD H) k :=
  mem_upperAnnSeries_of_injective (WeakSubbrace.isDual_subtype hD H) hD H.subtype
    (WeakSubbrace.subtype_injective H) k (by rwa [WeakSubbrace.subtype_apply])

/-- Every weak sub-brace of an annihilator nilpotent dual weak brace is annihilator nilpotent. -/
theorem IsAnnihilatorNilpotent.weakSubbrace {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (H : WeakSubbrace S) (hN : IsAnnihilatorNilpotent S hD) :
    IsAnnihilatorNilpotent H (WeakSubbrace.isDual_subtype hD H) ∧
      annihilatorNilpotencyIndex H (WeakSubbrace.isDual_subtype hD H) ≤
        annihilatorNilpotencyIndex S hD := by
  have htop : upperAnnSeries H (WeakSubbrace.isDual_subtype hD H)
      (annihilatorNilpotencyIndex S hD) = ⊤ := eq_top_iff.mpr fun a _ ↦
    mem_upperAnnSeries_weakSubbrace_of_mem hD H _
      ((upperAnnSeries_annihilatorNilpotencyIndex hD hN) ▸ WeakLeftBrace.Ideal.mem_top _)
  exact ⟨⟨_, htop⟩, annihilatorNilpotencyIndex_le_of_eq_top _ htop⟩

/-- Every ideal $I$ of an annihilator nilpotent dual weak brace $S$ is annihilator nilpotent. -/
theorem IsAnnihilatorNilpotent.ideal {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (hN : IsAnnihilatorNilpotent S hD) :
    IsAnnihilatorNilpotent I (WeakLeftBrace.Ideal.isDual_subtype hD I) ∧
      annihilatorNilpotencyIndex I (WeakLeftBrace.Ideal.isDual_subtype hD I) ≤
        annihilatorNilpotencyIndex S hD := by
  have hinj : Function.Injective I.subtype := fun _ _ h ↦
    Subtype.ext (by simpa only [WeakLeftBrace.Ideal.subtype_apply] using h)
  have htop : upperAnnSeries I (WeakLeftBrace.Ideal.isDual_subtype hD I)
      (annihilatorNilpotencyIndex S hD) = ⊤ := eq_top_iff.mpr fun a _ ↦
    mem_upperAnnSeries_of_injective (WeakLeftBrace.Ideal.isDual_subtype hD I) hD I.subtype hinj _
      ((upperAnnSeries_annihilatorNilpotencyIndex hD hN) ▸
        WeakLeftBrace.Ideal.mem_top (I.subtype a))
  exact ⟨⟨_, htop⟩, annihilatorNilpotencyIndex_le_of_eq_top _ htop⟩

/-- Surjective weak left brace homomorphisms map `upperAnnSeries` forward. -/
theorem map_upperAnnSeries_le_of_surjective {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (hDT : IsDual T) {f : WeakLeftBraceHom S T}
    (hf : Function.Surjective f) (k : ℕ) {a : S} (ha : a ∈ upperAnnSeries S hDS k) :
    f a ∈ upperAnnSeries T hDT k := by
  induction k generalizing a with
  | zero =>
    rw [upperAnnSeries_zero, WeakLeftBrace.Ideal.mem_bot,
      InverseSemigroup.mem_idempotents_iff] at ha ⊢
    rw [← f.map_mul, ha]
  | succ k ih =>
    rw [mem_upperAnnSeries_succ_iff] at ha ⊢
    intro y; obtain ⟨b, rfl⟩ := hf y
    exact ⟨by rw [← WeakLeftBraceHom.map_braceDot]; exact ih (ha b).1,
      by rw [← WeakLeftBraceHom.map_braceDot]; exact ih (ha b).2.1,
      by rw [← weakBraceHom_map_addComm]; exact ih (ha b).2.2⟩

/-- Surjective homomorphic images of annihilator nilpotent dual weak braces are annihilator
nilpotent of index at most that of $S$. -/
theorem IsAnnihilatorNilpotent.of_surjective {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (hDT : IsDual T) {f : WeakLeftBraceHom S T}
    (hf : Function.Surjective f) (hN : IsAnnihilatorNilpotent S hDS) :
    IsAnnihilatorNilpotent T hDT ∧
      annihilatorNilpotencyIndex T hDT ≤ annihilatorNilpotencyIndex S hDS := by
  have htop : upperAnnSeries T hDT (annihilatorNilpotencyIndex S hDS) = ⊤ := by
    rw [eq_top_iff]; intro y _; obtain ⟨a, rfl⟩ := hf y
    exact map_upperAnnSeries_le_of_surjective hDS hDT hf _
      ((upperAnnSeries_annihilatorNilpotencyIndex hDS hN) ▸ WeakLeftBrace.Ideal.mem_top a)
  exact ⟨⟨_, htop⟩, annihilatorNilpotencyIndex_le_of_eq_top _ htop⟩

/-- Every quotient $S/I$ of an annihilator nilpotent dual weak brace $S$ is annihilator
nilpotent. -/
theorem IsAnnihilatorNilpotent.quotient {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : WeakLeftBrace.Ideal S) (hN : IsAnnihilatorNilpotent S hD) :
    IsAnnihilatorNilpotent (WeakLeftBrace.Ideal.Quotient hD I)
        (WeakLeftBrace.Ideal.Quotient.isDual hD I) ∧
      annihilatorNilpotencyIndex (WeakLeftBrace.Ideal.Quotient hD I)
          (WeakLeftBrace.Ideal.Quotient.isDual hD I) ≤
        annihilatorNilpotencyIndex S hD :=
  IsAnnihilatorNilpotent.of_surjective hD (WeakLeftBrace.Ideal.Quotient.isDual hD I)
    (WeakLeftBrace.Ideal.Quotient.mk_surjective hD I) hN

end UpperAnnihilatorSeries

/-! ### 3. Bridge between Skew Brace Central Series and Weak Brace Annihilator Series -/

section SkewBraceBridge

private lemma addComm_mem_ideal_iff {A : Type*} [SkewLeftBrace A] (I : SkewLeftBrace.Ideal A)
    (a b : A) : AddInverseSemigroup.addComm a b ∈ I ↔ a + b - a - b ∈ I := by
  have heq1 : a + b - a - b = (a + b) + AddInverseSemigroup.addComm a b + -(a + b) := by
    rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg,
      _root_.sub_eq_add_neg, _root_.sub_eq_add_neg]; symm; simp only [add_assoc]
    rw [← add_assoc a b (-(a + b)), add_neg_cancel, add_zero]
  have heq2 : AddInverseSemigroup.addComm a b = -(a + b) + (a + b - a - b) + -(-(a + b)) := by
    rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg, _root_.neg_neg,
      _root_.sub_eq_add_neg, _root_.sub_eq_add_neg]; symm; simp only [add_assoc]
    rw [← add_assoc a b, ← add_assoc (-(a + b)) (a + b), neg_add_cancel, zero_add]
  exact ⟨fun h ↦ heq1 ▸ I.add_conj_mem h (a + b), fun h ↦ heq2 ▸ I.add_conj_mem h (-(a + b))⟩

private lemma asWeakBrace_braceDot {A : Type*} [SkewLeftBrace A]
    (x y : SkewLeftBrace.AsWeakBrace A) : braceDot x y = ⟨SkewLeftBrace.star x.val y.val⟩ :=
  SkewLeftBrace.AsWeakBrace.ext (by
    rw [braceDot_apply, SkewLeftBrace.AsWeakBrace.val_sub, SkewLeftBrace.AsWeakBrace.val_add,
      SkewLeftBrace.AsWeakBrace.val_neg, SkewLeftBrace.AsWeakBrace.val_mul,
      SkewLeftBrace.star_apply])

private lemma asWeakBrace_addComm {A : Type*} [SkewLeftBrace A]
    (x y : SkewLeftBrace.AsWeakBrace A) :
    AddInverseSemigroup.addComm x y = ⟨AddInverseSemigroup.addComm x.val y.val⟩ :=
  SkewLeftBrace.AsWeakBrace.ext (by
    rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.addComm_def,
      AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.sub_eq_add_neg]
    simp only [SkewLeftBrace.AsWeakBrace.val_add, SkewLeftBrace.AsWeakBrace.val_neg])

/-- In `SkewLeftBrace.AsWeakBrace A`, `annihilator` agrees with `SkewLeftBrace.center A`. -/
theorem mem_annihilator_asWeakBrace_iff {A : Type*} [SkewLeftBrace A]
    {x : SkewLeftBrace.AsWeakBrace A} :
    x ∈ annihilator (SkewLeftBrace.AsWeakBrace A) (SkewLeftBrace.AsWeakBrace.isDual A) ↔
      x.val ∈ SkewLeftBrace.center A := by
  rw [mem_annihilator_iff, SkewLeftBrace.mem_center_iff_eq]
  exact ⟨fun h b ↦ have hb := h ⟨b⟩; ⟨(congrArg SkewLeftBrace.AsWeakBrace.val hb.2.1).symm,
      congrArg SkewLeftBrace.AsWeakBrace.val hb.1, congrArg SkewLeftBrace.AsWeakBrace.val hb.2.2⟩,
    fun h ⟨b⟩ ↦ have hb := h b; ⟨SkewLeftBrace.AsWeakBrace.ext hb.2.1,
      SkewLeftBrace.AsWeakBrace.ext hb.1.symm, SkewLeftBrace.AsWeakBrace.ext hb.2.2⟩⟩

/-- For every $k \in \mathbb{N}$, `upperAnnSeries (AsWeakBrace A) _ k` agrees with
`SkewLeftBrace.upperCentralSeries A k`. -/
theorem mem_upperAnnSeries_asWeakBrace_iff {A : Type*} [SkewLeftBrace A] (k : ℕ)
    {x : SkewLeftBrace.AsWeakBrace A} :
    x ∈ upperAnnSeries (SkewLeftBrace.AsWeakBrace A) (SkewLeftBrace.AsWeakBrace.isDual A) k ↔
      x.val ∈ SkewLeftBrace.upperCentralSeries A k := by
  induction k generalizing x with
  | zero =>
    rw [upperAnnSeries_zero, WeakLeftBrace.Ideal.mem_bot, SkewLeftBrace.upperCentralSeries_zero,
      SkewLeftBrace.Ideal.mem_bot, InverseSemigroup.mem_idempotents_iff,
      SkewLeftBrace.AsWeakBrace.ext_iff, SkewLeftBrace.AsWeakBrace.val_mul, mul_eq_left,
      SkewLeftBrace.one_eq_zero]
  | succ k ih =>
    rw [mem_upperAnnSeries_succ_iff, SkewLeftBrace.mem_upperCentralSeries_succ_iff]
    refine ⟨fun h ↦ ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩,
      fun ⟨h1, h2, h3⟩ ⟨b⟩ ↦ ⟨?_, ?_, ?_⟩⟩
    · have hm := ih.mp (h ⟨b⟩).1; rwa [asWeakBrace_braceDot] at hm
    · have hm := ih.mp (h ⟨b⟩).2.1; rwa [asWeakBrace_braceDot] at hm
    · have hm := ih.mp (h ⟨b⟩).2.2; rw [asWeakBrace_addComm] at hm
      exact (addComm_mem_ideal_iff _ x.val b).mp hm
    · rw [asWeakBrace_braceDot]; exact ih.mpr (h1 b)
    · rw [asWeakBrace_braceDot]; exact ih.mpr (h2 b)
    · rw [asWeakBrace_addComm]; exact ih.mpr ((addComm_mem_ideal_iff _ x.val b).mpr (h3 b))

/-- A skew left brace $A$ is centrally nilpotent iff `SkewLeftBrace.AsWeakBrace A` is
annihilator nilpotent. -/
theorem isAnnihilatorNilpotent_asWeakBrace_iff (A : Type*) [SkewLeftBrace A] :
    IsAnnihilatorNilpotent (SkewLeftBrace.AsWeakBrace A) (SkewLeftBrace.AsWeakBrace.isDual A) ↔
      SkewLeftBrace.IsCentrallyNilpotent A := by
  rw [isAnnihilatorNilpotent_iff, SkewLeftBrace.isCentrallyNilpotent_iff]
  refine exists_congr fun n ↦ ?_; rw [eq_top_iff, eq_top_iff]
  exact ⟨fun h a _ ↦ (mem_upperAnnSeries_asWeakBrace_iff n).mp
      (h (WeakLeftBrace.Ideal.mem_top (⟨a⟩ : SkewLeftBrace.AsWeakBrace A))),
    fun h ⟨a⟩ _ ↦ (mem_upperAnnSeries_asWeakBrace_iff n).mpr (h (SkewLeftBrace.Ideal.mem_top a))⟩

/-- Central nilpotency index of a skew left brace $A$. -/
noncomputable def centralNilpotencyIndex (A : Type*) [SkewLeftBrace A] : ℕ :=
  sInf {n : ℕ | SkewLeftBrace.upperCentralSeries A n = ⊤}

theorem centralNilpotencyIndex_def (A : Type*) [SkewLeftBrace A] :
    centralNilpotencyIndex A = sInf {n : ℕ | SkewLeftBrace.upperCentralSeries A n = ⊤} := by rfl

theorem upperCentralSeries_centralNilpotencyIndex {A : Type*} [SkewLeftBrace A]
    (hA : SkewLeftBrace.IsCentrallyNilpotent A) :
    SkewLeftBrace.upperCentralSeries A (centralNilpotencyIndex A) = ⊤ :=
  Nat.sInf_mem (show Set.Nonempty {n : ℕ | SkewLeftBrace.upperCentralSeries A n = ⊤} from
    (SkewLeftBrace.isCentrallyNilpotent_iff A).mp hA)

theorem upperCentralSeries_eq_top_iff_centralNilpotencyIndex_le {A : Type*} [SkewLeftBrace A]
    (hA : SkewLeftBrace.IsCentrallyNilpotent A) {n : ℕ} :
    SkewLeftBrace.upperCentralSeries A n = ⊤ ↔ centralNilpotencyIndex A ≤ n :=
  ⟨fun hn ↦ Nat.sInf_le hn, fun hle ↦ top_le_iff.mp
    ((upperCentralSeries_centralNilpotencyIndex hA) ▸ SkewLeftBrace.upperCentralSeries_mono hle)⟩

/-- Equality of annihilator nilpotency index of `AsWeakBrace A` and `centralNilpotencyIndex A`. -/
theorem annihilatorNilpotencyIndex_asWeakBrace (A : Type*) [SkewLeftBrace A] :
    annihilatorNilpotencyIndex (SkewLeftBrace.AsWeakBrace A) (SkewLeftBrace.AsWeakBrace.isDual A) =
      centralNilpotencyIndex A := by
  rw [annihilatorNilpotencyIndex_def, centralNilpotencyIndex_def]
  refine congrArg sInf (Set.ext fun n ↦ ?_); simp only [Set.mem_ofPred_eq, eq_top_iff]
  exact ⟨fun h a _ ↦ (mem_upperAnnSeries_asWeakBrace_iff n).mp
      (h (WeakLeftBrace.Ideal.mem_top (⟨a⟩ : SkewLeftBrace.AsWeakBrace A))),
    fun h ⟨a⟩ _ ↦ (mem_upperAnnSeries_asWeakBrace_iff n).mpr (h (SkewLeftBrace.Ideal.mem_top a))⟩

end SkewBraceBridge

/-! ### 4. Six-Element Brace Counterexample and Sharp Repair -/

section ZMod6Example

/-- Carrier of the six-element left brace $(\mathbb{Z}_6, +, \circ)$ with
$a \circ b = a + (-1)^a b$. -/
structure ZMod6FlipBrace where
  /-- Construct an element of `ZMod6FlipBrace` from `ZMod 6`. -/
  mk ::
  /-- Underlying residue in `ZMod 6`. -/
  val : ZMod 6
  deriving DecidableEq

namespace ZMod6FlipBrace

@[ext] theorem ext {x y : ZMod6FlipBrace} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Equivalence between `ZMod6FlipBrace` and `ZMod 6`. -/
@[expose] def equiv : ZMod6FlipBrace ≃ ZMod 6 := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem equiv_def : equiv = ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl
@[simp, grind =] theorem equiv_apply (x : ZMod6FlipBrace) : equiv x = x.val := by rfl
@[simp, grind =] theorem equiv_symm_apply (z : ZMod 6) : equiv.symm z = mk z := by rfl

/-- `Fintype` instance on `ZMod6FlipBrace` transferred from `ZMod 6`. -/
scoped instance instFintype : Fintype ZMod6FlipBrace := Fintype.ofEquiv (ZMod 6) equiv.symm
/-- `Nontrivial` instance on `ZMod6FlipBrace`. -/
scoped instance instNontrivial : Nontrivial ZMod6FlipBrace :=
  ⟨⟨mk 0, mk 1, fun h ↦ absurd (congrArg (fun x ↦ x.val.val) h) (by decide)⟩⟩

/-- Additive commutative group structure on `ZMod6FlipBrace` inherited from `ZMod 6`. -/
scoped instance instAddCommGroup : AddCommGroup ZMod6FlipBrace where
  zero := mk 0; add x y := mk (x.val + y.val); neg x := mk (-x.val); sub x y := mk (x.val - y.val)
  nsmul n x := mk (n • x.val); zsmul n x := mk (n • x.val)
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val); add_zero x := ext (add_zero x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := ext (_root_.sub_eq_add_neg x.val y.val)
  nsmul_zero x := ext (zero_nsmul x.val); nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val); zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm x y := ext (add_comm x.val y.val)

private lemma zmod6_even_add (x y : ZMod 6) : Even (x + y).val ↔ (Even x.val ↔ Even y.val) := by
  rw [ZMod.val_add, Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega

private lemma zmod6_even_neg (x : ZMod 6) : Even (-x).val ↔ Even x.val := by
  have h := zmod6_even_add x (-x)
  rw [add_neg_cancel, show (0 : ZMod 6).val = 0 from rfl] at h
  exact (by simpa using h : Even x.val ↔ Even (-x).val).symm

private lemma zmod6_even_flip (x y : ZMod 6) :
    Even (if x.val % 2 = 0 then y else -y).val ↔ Even y.val := by
  split_ifs <;> simp [zmod6_even_neg]

/-- Multiplicative group structure on `ZMod6FlipBrace` with $a \circ b = a + (-1)^a b$. -/
scoped instance instGroup : Group ZMod6FlipBrace where
  one := mk 0
  mul x y := mk (x.val + if x.val.val % 2 = 0 then y.val else -y.val)
  inv x := mk (if x.val.val % 2 = 0 then -x.val else x.val)
  mul_assoc a b c := ext (by
    have h : (a.val + if a.val.val % 2 = 0 then b.val else -b.val).val % 2 = 0 ↔
        (a.val.val % 2 = 0 ↔ b.val.val % 2 = 0) := by
      rw [← Nat.even_iff, zmod6_even_add, zmod6_even_flip, Nat.even_iff, Nat.even_iff]
    change (a.val + if a.val.val % 2 = 0 then b.val else -b.val) +
        (if (a.val + if a.val.val % 2 = 0 then b.val else -b.val).val % 2 = 0
          then c.val else -c.val) =
      a.val + if a.val.val % 2 = 0 then (b.val + if b.val.val % 2 = 0 then c.val else -c.val)
        else -(b.val + if b.val.val % 2 = 0 then c.val else -c.val)
    simp only [h]
    by_cases ha : a.val.val % 2 = 0 <;> by_cases hb : b.val.val % 2 = 0 <;>
      simp [ha, hb] <;> ring)
  one_mul a := ext (by
    change (0 : ZMod 6) + (if (0 : ℕ) % 2 = 0 then a.val else -a.val) = a.val; simp)
  mul_one a := ext (by change a.val + (if a.val.val % 2 = 0 then 0 else -0) = a.val; simp)
  inv_mul_cancel a := ext (by
    change (if a.val.val % 2 = 0 then -a.val else a.val) +
        (if (if a.val.val % 2 = 0 then -a.val else a.val).val % 2 = 0 then a.val else -a.val) = 0
    have hneg : (-a.val).val % 2 = 0 ↔ a.val.val % 2 = 0 := by
      rw [← Nat.even_iff, ← Nat.even_iff]; exact zmod6_even_neg a.val
    by_cases ha : a.val.val % 2 = 0 <;> simp [ha, hneg])

/-- Left brace structure on `ZMod6FlipBrace`. -/
scoped instance instLeftBrace : LeftBrace ZMod6FlipBrace where
  mul_add_add_self a b c := ext (by
    change a.val + (if a.val.val % 2 = 0 then b.val + c.val else -(b.val + c.val)) + a.val =
      (a.val + if a.val.val % 2 = 0 then b.val else -b.val) +
        (a.val + if a.val.val % 2 = 0 then c.val else -c.val)
    by_cases ha : a.val.val % 2 = 0 <;> simp [ha] <;> ring)

@[simp, grind =] theorem val_zero : (0 : ZMod6FlipBrace).val = 0 := by rfl
@[grind =] theorem val_one : (1 : ZMod6FlipBrace).val = 0 := by rfl
@[simp, grind =] theorem val_add (a b : ZMod6FlipBrace) : (a + b).val = a.val + b.val := by rfl
@[simp, grind =] theorem val_neg (a : ZMod6FlipBrace) : (-a).val = -a.val := by rfl
@[simp, grind =] theorem val_sub (a b : ZMod6FlipBrace) : (a - b).val = a.val - b.val := by rfl
@[simp, grind =] theorem val_mul (a b : ZMod6FlipBrace) :
    (a * b).val = a.val + if Even a.val.val then b.val else -b.val := by
  change a.val + (if a.val.val % 2 = 0 then b.val else -b.val) = _
  simp only [Nat.even_iff]
@[simp, grind =] theorem val_inv (a : ZMod6FlipBrace) :
    a⁻¹.val = if Even a.val.val then -a.val else a.val := by
  change (if a.val.val % 2 = 0 then -a.val else a.val) = _
  simp only [Nat.even_iff]

end ZMod6FlipBrace

open scoped ZMod6FlipBrace

/-- Counterexample showing that $\{0, 1, 2\} \subseteq \mathbb{Z}_6$ is not closed under
addition ($1 + 2 = 3 \notin \{0, 1, 2\}$) and is not a `SkewLeftBrace.Ideal` of
`ZMod6FlipBrace`. -/
theorem zmod6_example_counterexample :
    let S₀ : Set ZMod6FlipBrace := {(0 : ZMod6FlipBrace), ⟨1⟩, ⟨2⟩}
    (ZMod6FlipBrace.mk 1 + ZMod6FlipBrace.mk 2 ∉ S₀) ∧
      ¬ ∃ I : SkewLeftBrace.Ideal ZMod6FlipBrace, (I : Set ZMod6FlipBrace) = S₀ := by
  intro S₀
  have hnot : ZMod6FlipBrace.mk 1 + ZMod6FlipBrace.mk 2 ∉ S₀ := by
    rintro (h | h | h) <;>
      exact absurd (congrArg (fun x : ZMod6FlipBrace ↦ x.val.val) h) (by decide)
  refine ⟨hnot, fun ⟨I, hI⟩ ↦ hnot ?_⟩
  rw [← hI]; exact add_mem (SetLike.mem_coe.mp (hI.symm ▸ Or.inr (Or.inl rfl)))
    (SetLike.mem_coe.mp (hI.symm ▸ Or.inr (Or.inr rfl)))

private lemma zmod6_mem_ideal_iff_even (x : ZMod6FlipBrace) :
    (x.val = 0 ∨ x.val = 2 ∨ x.val = 4) ↔ Even x.val.val := by
  rw [Nat.even_iff]
  exact (by decide : ∀ v : ZMod 6, (v = 0 ∨ v = 2 ∨ v = 4) ↔ v.val % 2 = 0) x.val

/-- The genuine three-element ideal $I = \{0, 2, 4\}$ of `ZMod6FlipBrace`. -/
def zmod6Ideal : SkewLeftBrace.Ideal ZMod6FlipBrace where
  carrier := {x : ZMod6FlipBrace | x.val = 0 ∨ x.val = 2 ∨ x.val = 4}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := (zmod6_mem_ideal_iff_even _).mpr <|
    (ZMod6FlipBrace.zmod6_even_add x.val y.val).mpr
      (iff_of_true ((zmod6_mem_ideal_iff_even x).mp hx) ((zmod6_mem_ideal_iff_even y).mp hy))
  neg_mem' {x} hx := (zmod6_mem_ideal_iff_even _).mpr <|
    (ZMod6FlipBrace.zmod6_even_neg x.val).mpr ((zmod6_mem_ideal_iff_even x).mp hx)
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, zmod6_mem_ideal_iff_even, ZMod6FlipBrace.val_mul,
      ZMod6FlipBrace.zmod6_even_add]
    have hf : Even (if Even x.val.val then y.val else -y.val).val ↔ Even y.val.val := by
      split_ifs <;> simp [ZMod6FlipBrace.zmod6_even_neg]
    rw [hf]; exact iff_of_true ((zmod6_mem_ideal_iff_even x).mp hx)
      ((zmod6_mem_ideal_iff_even y).mp hy)
  inv_mem' {x} hx := by
    have he := (zmod6_mem_ideal_iff_even x).mp hx
    rw [Set.mem_ofPred_eq, zmod6_mem_ideal_iff_even, ZMod6FlipBrace.val_inv]
    simp [he, ZMod6FlipBrace.zmod6_even_neg]
  add_normal' {x} hx a := by
    rwa [Set.mem_ofPred_eq, add_comm a x, add_assoc, add_neg_cancel, add_zero]
  lambda_mem' a {x} hx := by
    have he := (zmod6_mem_ideal_iff_even x).mp hx
    rw [Set.mem_ofPred_eq, zmod6_mem_ideal_iff_even, SkewLeftBrace.lambdaFun_apply,
      ZMod6FlipBrace.val_add, ZMod6FlipBrace.val_neg, ZMod6FlipBrace.val_mul, neg_add_cancel_left]
    split_ifs <;> simp [he, ZMod6FlipBrace.zmod6_even_neg]
  star_right_mem' u hu a := by
    have he := (zmod6_mem_ideal_iff_even u).mp hu
    have h0 : SkewLeftBrace.star u a = 0 := ZMod6FlipBrace.ext (by
      rw [SkewLeftBrace.star_apply, ZMod6FlipBrace.val_sub, ZMod6FlipBrace.val_add,
        ZMod6FlipBrace.val_neg, ZMod6FlipBrace.val_mul, ZMod6FlipBrace.val_zero]; simp [he])
    exact h0 ▸ Or.inl rfl

@[simp, grind =] theorem mem_zmod6Ideal {x : ZMod6FlipBrace} :
    x ∈ zmod6Ideal ↔ x.val = 0 ∨ x.val = 2 ∨ x.val = 4 := by rfl

/-- Sharp repair of the $\mathbb{Z}_6$ example: $I = \{0, 2, 4\}$ is an ideal of `ZMod6FlipBrace`
whose own center and quotient center are both `⊤`, whereas $\zeta(B) = \bot$, so $B$ is neither
centrally nilpotent nor annihilator nilpotent. -/
theorem zmod6_example_repaired :
    SkewLeftBrace.center zmod6Ideal = ⊤ ∧
      SkewLeftBrace.IsCentrallyNilpotent zmod6Ideal ∧
      IsAnnihilatorNilpotent (SkewLeftBrace.AsWeakBrace zmod6Ideal)
        (SkewLeftBrace.AsWeakBrace.isDual zmod6Ideal) ∧
      SkewLeftBrace.center (ZMod6FlipBrace ⧸ zmod6Ideal.toAddSubgroup) = ⊤ ∧
      SkewLeftBrace.IsCentrallyNilpotent (ZMod6FlipBrace ⧸ zmod6Ideal.toAddSubgroup) ∧
      IsAnnihilatorNilpotent (SkewLeftBrace.AsWeakBrace (ZMod6FlipBrace ⧸ zmod6Ideal.toAddSubgroup))
        (SkewLeftBrace.AsWeakBrace.isDual _) ∧
      SkewLeftBrace.center ZMod6FlipBrace = ⊥ ∧
      ¬ SkewLeftBrace.IsCentrallyNilpotent ZMod6FlipBrace ∧
      ¬ IsAnnihilatorNilpotent (SkewLeftBrace.AsWeakBrace ZMod6FlipBrace)
        (SkewLeftBrace.AsWeakBrace.isDual ZMod6FlipBrace) := by
  have hI_ctr : SkewLeftBrace.center zmod6Ideal = ⊤ := by
    rw [eq_top_iff]; rintro ⟨a, ha⟩ _; rw [SkewLeftBrace.mem_center_iff_eq]; rintro ⟨b, hb⟩
    have hae := (zmod6_mem_ideal_iff_even a).mp ha
    have hbe := (zmod6_mem_ideal_iff_even b).mp hb
    have hmul : ∀ x y : ZMod6FlipBrace, Even x.val.val → x * y = x + y := fun x y hx ↦
      ZMod6FlipBrace.ext (by simp [hx])
    exact ⟨Subtype.ext (hmul a b hae), Subtype.ext (add_comm a b),
      Subtype.ext ((hmul a b hae).trans ((add_comm a b).trans (hmul b a hbe).symm))⟩
  have hI_cent : SkewLeftBrace.IsCentrallyNilpotent zmod6Ideal :=
    SkewLeftBrace.IsAbelian.isCentrallyNilpotent (hI_ctr : SkewLeftBrace.IsAbelian zmod6Ideal)
  have hQ_ctr : SkewLeftBrace.center (ZMod6FlipBrace ⧸ zmod6Ideal.toAddSubgroup) = ⊤ := by
    let q := SkewLeftBrace.Ideal.Quotient.mk zmod6Ideal
    rw [eq_top_iff]; intro x _; rw [SkewLeftBrace.mem_center_iff_eq]; intro y
    obtain ⟨a, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective zmod6Ideal x
    obtain ⟨b, rfl⟩ := SkewLeftBrace.Ideal.Quotient.mk_surjective zmod6Ideal y
    have hmul : ∀ u v : ZMod6FlipBrace, q u * q v = q u + q v := fun u v ↦ by
      rw [← map_mul, ← map_add]
      refine Quotient.sound' (QuotientAddGroup.leftRel_apply.mpr ?_)
      rw [SkewLeftBrace.Ideal.mem_toAddSubgroup, mem_zmod6Ideal, zmod6_mem_ideal_iff_even,
        ZMod6FlipBrace.val_add, ZMod6FlipBrace.val_neg, ZMod6FlipBrace.val_mul,
        ZMod6FlipBrace.val_add]
      by_cases hu : Even u.val.val
      · simp [hu]
      · have he : -(u.val + -v.val) + (u.val + v.val) = v.val + v.val := by ring
        simp only [hu, ↓reduceIte, he]; rw [ZMod6FlipBrace.zmod6_even_add]
    have hadd : q a + q b = q b + q a := by rw [← map_add, ← map_add, add_comm a b]
    exact ⟨hmul a b, hadd, (hmul a b).trans (hadd.trans (hmul b a).symm)⟩
  have hQ_cent : SkewLeftBrace.IsCentrallyNilpotent (ZMod6FlipBrace ⧸ zmod6Ideal.toAddSubgroup) :=
    SkewLeftBrace.IsAbelian.isCentrallyNilpotent
      (hQ_ctr : SkewLeftBrace.IsAbelian (ZMod6FlipBrace ⧸ zmod6Ideal.toAddSubgroup))
  have hB_ctr : SkewLeftBrace.center ZMod6FlipBrace = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hx1 := (SkewLeftBrace.mem_center_iff_eq.mp hx) (ZMod6FlipBrace.mk 1)
    have hx_even : Even x.val.val := by
      have hval := congrArg ZMod6FlipBrace.val hx1.1
      rw [ZMod6FlipBrace.val_mul, ZMod6FlipBrace.val_add] at hval
      by_contra hodd; simp only [hodd, ↓reduceIte] at hval
      exact absurd (congrArg ZMod.val (add_left_cancel hval)) (by decide)
    have h1_odd : ¬ Even (ZMod6FlipBrace.mk 1).val.val := fun ⟨k, hk⟩ ↦ by
      change (1 : ℕ) = k + k at hk; omega
    have h2x : x.val + x.val = 0 := by
      have hval := congrArg ZMod6FlipBrace.val hx1.2.2
      rw [ZMod6FlipBrace.val_mul, ZMod6FlipBrace.val_mul] at hval
      simp only [hx_even, ↓reduceIte, h1_odd] at hval
      change x.val + 1 = 1 + -x.val at hval
      have heq : x.val + x.val = (x.val + 1) - (1 + -x.val) := by ring
      rw [heq, hval, sub_self]
    have hx0 : x = 0 := ZMod6FlipBrace.ext <|
      (by decide : ∀ v : ZMod 6, v.val % 2 = 0 → v + v = 0 → v = 0)
        x.val (Nat.even_iff.mp hx_even) h2x
    exact SkewLeftBrace.Ideal.mem_bot.mpr hx0
  have hB_series : ∀ n : ℕ, SkewLeftBrace.upperCentralSeries ZMod6FlipBrace n = ⊥ := fun n ↦ by
    induction n with
    | zero => exact SkewLeftBrace.upperCentralSeries_zero
    | succ n ih =>
      ext x; rw [SkewLeftBrace.mem_upperCentralSeries_succ_iff, ih]
      simp only [SkewLeftBrace.Ideal.mem_bot]
      refine ⟨fun h ↦ SkewLeftBrace.Ideal.mem_bot.mp
        (hB_ctr ▸ SkewLeftBrace.mem_center_iff_star_eq_zero.mpr h), fun h ↦ ?_⟩
      subst h; exact SkewLeftBrace.mem_center_iff_star_eq_zero.mp (hB_ctr.symm ▸ zero_mem _)
  have hB_ncent : ¬ SkewLeftBrace.IsCentrallyNilpotent ZMod6FlipBrace := by
    rintro ⟨n, hn⟩; rw [hB_series n] at hn
    exact absurd (congrArg (fun x ↦ x.val.val) (SkewLeftBrace.Ideal.mem_bot.mp
      (hn.symm ▸ SkewLeftBrace.Ideal.mem_top (ZMod6FlipBrace.mk 1)))) (by decide)
  exact ⟨hI_ctr, hI_cent, (isAnnihilatorNilpotent_asWeakBrace_iff _).mpr hI_cent, hQ_ctr, hQ_cent,
    (isAnnihilatorNilpotent_asWeakBrace_iff _).mpr hQ_cent, hB_ctr, hB_ncent,
    fun h ↦ hB_ncent ((isAnnihilatorNilpotent_asWeakBrace_iff _).mp h)⟩

end ZMod6Example

end Papers.arxiv_2307_03540
