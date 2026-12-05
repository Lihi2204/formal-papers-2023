module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Gonz\'alez-De La Fuente, Alicia
   Nieto-Reyes, Pedro Ter\'an, "Statistical depth and support medians for fuzzy data",
   arXiv:2310.13478 (2023-10-20), https://arxiv.org/abs/2310.13478. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2310.13478/README.md.
-/

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Logic.ManyValued.FuzzySet

/-!
# Compact Convex Fuzzy Sets, Support Functions, and Zadeh Extensions

This module formalizes the foundational fuzzy-set objects of Luis González-De La Fuente, Alicia
Nieto-Reyes, and Pedro Terán (*Statistical depth and support medians for fuzzy data*,
`arXiv:2310.13478`, 2023-10-20, Section 2) on top of `ConvexBody` (`TauCeti`),
`ConvexBody.innerSupportFun` (`PaperLib.Geometry.Convex.SupportFunction`), and
`FuzzySet.alphaCut` (`PaperLib.Logic.ManyValued.FuzzySet`):

- **`FuzzyConvexBody E` ($\mathcal{F}_c(E)$)**: fuzzy sets $A : E \to [0, 1]$ whose
  $\alpha$-cuts $A_\alpha$ ($\alpha \in [0, 1]$) are nonempty, compact, convex subsets of a real
  finite-dimensional inner product space $E$ (`ConvexBody E`), including crisp indicator sets
  `FuzzyConvexBody.crisp`, singleton fuzzy points `FuzzyConvexBody.singleton`, and general
  triangular fuzzy numbers `FuzzyConvexBody.triangular` on `ℝ` for arbitrary $a \le b \le c$.
- **Support functions (`FuzzyConvexBody.supportFun`) and Ming continuity**: $s_A(u, \alpha) =
  \sup_{v \in A_\alpha} \langle u, v \rangle$ via `ConvexBody.innerSupportFun`, uniqueness
  (`FuzzyConvexBody.eq_iff_supportFun_eq_sphere`), left-continuity on $(0, 1]$ and
  right-continuity at $0$ (`FuzzyConvexBody.tendsto_supportFun_nhdsWithin_Iio`,
  `FuzzyConvexBody.tendsto_supportFun_nhdsWithin_Ioi_zero`), and the 1D interval-representation
  theorem constructing a `FuzzyConvexBody ℝ` from any nested left-continuous/right-at-$0$ interval
  family `[l α, u α]` (`FuzzyConvexBody.ofEndpointFamily`).
- **Zadeh's extension principle (`FuzzyConvexBody.zadehImage`)** for maps $f : E \to E$, built on
  `FuzzySet.extensionMembership` (`PaperLib.Logic.ManyValued.FuzzySet`), together with
  $\alpha$-cut preservation and `FuzzyConvexBody.zadehContinuousReal` on $\mathbb{R}$.

## Main declarations

- `FuzzyConvexBody`, `FuzzyConvexBody.alphaCutBody`,
  `FuzzyConvexBody.crisp`, `FuzzyConvexBody.singleton`,
  `FuzzyConvexBody.triangular`: fuzzy convex bodies and canonical constructions.
- `FuzzyConvexBody.supportFun`,
  `FuzzyConvexBody.eq_iff_supportFun_eq_sphere`,
  `FuzzyConvexBody.tendsto_supportFun_nhdsWithin_Iio`,
  `FuzzyConvexBody.tendsto_supportFun_nhdsWithin_Ioi_zero`,
  `endpointMembership`, `FuzzyConvexBody.ofEndpointFamily`: support-function API,
  Ming continuity, and 1D level-set construction.
- `FuzzyConvexBody.zadehMembership`, `FuzzyConvexBody.zadehImage`,
  `FuzzyConvexBody.zadehContinuousReal`: Zadeh's extension principle on $\mathcal{F}_c(E)$
  and $\mathcal{F}_c(\mathbb{R})$.

## Source correspondence

- `Median-20231020bis.tex` Section 2 (lines 161–194):
  - $\mathcal{K}_c(\mathbb{R}^p)$ and $\mathcal{F}_c(\mathbb{R}^p)$ (`ConvexBody`,
    `FuzzyConvexBody`), crisp $I_K$ (`FuzzyConvexBody.crisp`), support function
    $s_A(u, \alpha)$ (`FuzzyConvexBody.supportFun`), triangular fuzzy numbers $T(a, b, c)$
    (`FuzzyConvexBody.triangular`).
  - Section 2.1 (lines 190–194): `FuzzyConvexBody.zadehImage`,
    `FuzzyConvexBody.zadehContinuousReal`.
- Ming (1993) (cited lines 772, 793, 950, 954):
  `FuzzyConvexBody.tendsto_supportFun_nhdsWithin_Iio`,
  `FuzzyConvexBody.tendsto_supportFun_nhdsWithin_Ioi_zero`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2310_13478

section FuzzyConvexBodyDef

/-- A fuzzy set $A : E \to [0, 1]$ whose $\alpha$-levels $A_\alpha$ ($\alpha \in [0, 1]$) are
nonempty, compact, and convex subsets of $E$ (`ConvexBody E`), modeling $\mathcal{F}_c(E)$. -/
@[ext]
structure FuzzyConvexBody (E : Type*) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] where
  /-- The underlying membership function $E \to \mathbb{R}$. -/
  membership : E → ℝ
  /-- Membership values lie in `[0, 1]`. -/
  mem_Icc : ∀ x : E, membership x ∈ Set.Icc (0 : ℝ) 1
  /-- Every $\alpha$-level ($\alpha \in [0, 1]$) is compact. -/
  isCompact_alphaCut : ∀ α ∈ Set.Icc (0 : ℝ) 1,
    IsCompact (FuzzySet.alphaCut membership Set.univ α)
  /-- Every $\alpha$-level ($\alpha \in [0, 1]$) is nonempty. -/
  nonempty_alphaCut : ∀ α ∈ Set.Icc (0 : ℝ) 1,
    (FuzzySet.alphaCut membership Set.univ α).Nonempty
  /-- Every $\alpha$-level ($\alpha \in [0, 1]$) is convex. -/
  convex_alphaCut : ∀ α ∈ Set.Icc (0 : ℝ) 1,
    Convex ℝ (FuzzySet.alphaCut membership Set.univ α)

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Coercion from `FuzzyConvexBody E` to its membership function `E → ℝ`. -/
instance instCoeFunFuzzyConvexBody :
    CoeFun (FuzzyConvexBody E) (fun _ ↦ E → ℝ) where
  coe A := A.membership

/-- Definitional evaluation of a constructed `FuzzyConvexBody` membership function. -/
@[simp]
lemma fuzzyConvexBody_coe_mk (f : E → ℝ)
    (h1 : ∀ x : E, f x ∈ Set.Icc (0 : ℝ) 1)
    (h2 : ∀ α ∈ Set.Icc (0 : ℝ) 1, IsCompact (FuzzySet.alphaCut f Set.univ α))
    (h3 : ∀ α ∈ Set.Icc (0 : ℝ) 1, (FuzzySet.alphaCut f Set.univ α).Nonempty)
    (h4 : ∀ α ∈ Set.Icc (0 : ℝ) 1, Convex ℝ (FuzzySet.alphaCut f Set.univ α)) (x : E) :
    (FuzzyConvexBody.mk f h1 h2 h3 h4 : E → ℝ) x = f x := rfl

/-- The membership function of `A : FuzzyConvexBody E` is unit-interval-valued on `Set.univ`. -/
lemma FuzzyConvexBody.isUnitIntervalValued (A : FuzzyConvexBody E) :
    FuzzySet.IsUnitIntervalValued A Set.univ :=
  ⟨fun x _ ↦ A.mem_Icc x⟩

/-- Membership grades of `A : FuzzyConvexBody E` are nonnegative. -/
lemma FuzzyConvexBody.nonneg (A : FuzzyConvexBody E) (x : E) : 0 ≤ A x :=
  (A.mem_Icc x).1

/-- Membership grades of `A : FuzzyConvexBody E` are at most `1`. -/
lemma FuzzyConvexBody.le_one (A : FuzzyConvexBody E) (x : E) : A x ≤ 1 :=
  (A.mem_Icc x).2

/-- The $\alpha$-level of `A : FuzzyConvexBody E` at level `α : Set.Icc (0 : ℝ) 1`, bundled as a
`ConvexBody E`. -/
def FuzzyConvexBody.alphaCutBody (A : FuzzyConvexBody E) (α : Set.Icc (0 : ℝ) 1) :
    ConvexBody E where
  carrier := FuzzySet.alphaCut A Set.univ α.1
  convex' := A.convex_alphaCut α.1 α.2
  isCompact' := A.isCompact_alphaCut α.1 α.2
  nonempty' := A.nonempty_alphaCut α.1 α.2

/-- Structural unfolding of `FuzzyConvexBody.alphaCutBody`. -/
lemma FuzzyConvexBody.alphaCutBody_def (A : FuzzyConvexBody E) (α : Set.Icc (0 : ℝ) 1) :
    A.alphaCutBody α = ⟨FuzzySet.alphaCut A Set.univ α.1,
      A.convex_alphaCut α.1 α.2, A.isCompact_alphaCut α.1 α.2, A.nonempty_alphaCut α.1 α.2⟩ :=
  rfl

/-- The carrier set of `A.alphaCutBody α` is `FuzzySet.alphaCut A Set.univ α.1`. -/
@[simp, grind =]
lemma FuzzyConvexBody.coe_alphaCutBody (A : FuzzyConvexBody E) (α : Set.Icc (0 : ℝ) 1) :
    (A.alphaCutBody α : Set E) = FuzzySet.alphaCut A Set.univ α.1 :=
  rfl

/-- Membership in `A.alphaCutBody α` for `0 < α.1`. -/
@[simp, grind =]
lemma FuzzyConvexBody.mem_alphaCutBody_of_pos (A : FuzzyConvexBody E) {α : Set.Icc (0 : ℝ) 1}
    (hα : 0 < α.1) {x : E} :
    x ∈ A.alphaCutBody α ↔ α.1 ≤ A x := by
  change x ∈ FuzzySet.alphaCut A Set.univ α.1 ↔ _
  simp [FuzzySet.mem_alphaCut_of_pos hα]

/-- Zero-level $\alpha$-cut equals `closure {x : E | 0 < A x}`. -/
@[grind =]
lemma FuzzyConvexBody.coe_alphaCutBody_zero (A : FuzzyConvexBody E) :
    (A.alphaCutBody ⟨0, le_rfl, zero_le_one⟩ : Set E) = closure {x : E | 0 < A x} := by
  rw [FuzzyConvexBody.coe_alphaCutBody, FuzzySet.alphaCut_zero]
  congr 1; ext x; simp

/-- Antitonicity of `A.alphaCutBody` in the level parameter `α ∈ [0, 1]`. -/
lemma FuzzyConvexBody.alphaCutBody_antitone (A : FuzzyConvexBody E) :
    Antitone A.alphaCutBody := by
  intro α₁ α₂ hα
  change FuzzySet.alphaCut A Set.univ α₂.1 ⊆ FuzzySet.alphaCut A Set.univ α₁.1
  exact FuzzySet.alphaCut_antitone A Set.univ hα

/-- Two elements of `FuzzyConvexBody E` are equal if and only if all of their $\alpha$-cuts for
`α ∈ [0, 1]` coincide. -/
theorem FuzzyConvexBody.eq_iff_forall_alphaCutBody_eq {A B : FuzzyConvexBody E} :
    A = B ↔ ∀ α : Set.Icc (0 : ℝ) 1, A.alphaCutBody α = B.alphaCutBody α := by
  refine ⟨fun h α ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext x
  refine le_antisymm ?_ ?_
  · by_cases hx : A x = 0
    · rw [hx]; exact B.nonneg x
    · have hpos : 0 < A x := lt_of_le_of_ne (A.nonneg x) (Ne.symm hx)
      let α : Set.Icc (0 : ℝ) 1 := ⟨A x, hpos.le, A.le_one x⟩
      have hxA : x ∈ A.alphaCutBody α := (A.mem_alphaCutBody_of_pos hpos).mpr le_rfl
      rw [h α] at hxA
      exact (B.mem_alphaCutBody_of_pos hpos).mp hxA
  · by_cases hx : B x = 0
    · rw [hx]; exact A.nonneg x
    · have hpos : 0 < B x := lt_of_le_of_ne (B.nonneg x) (Ne.symm hx)
      let α : Set.Icc (0 : ℝ) 1 := ⟨B x, hpos.le, B.le_one x⟩
      have hxB : x ∈ B.alphaCutBody α := (B.mem_alphaCutBody_of_pos hpos).mpr le_rfl
      rw [← h α] at hxB
      exact (A.mem_alphaCutBody_of_pos hpos).mp hxB

end FuzzyConvexBodyDef

section CrispAndTriangular

variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E]

private lemma alphaCut_crisp_eq (K : ConvexBody E) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.alphaCut (fun x : E ↦ by classical exact if x ∈ (K : Set E) then (1 : ℝ) else 0)
      Set.univ α = (K : Set E) := by
  classical
  by_cases hpos : 0 < α
  · rw [FuzzySet.alphaCut_of_pos hpos]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    by_cases hx : x ∈ (K : Set E)
    · simp [hx, hα.2]
    · simp [hx, not_le.mpr hpos]
  · obtain rfl : α = 0 := le_antisymm (not_lt.mp hpos) hα.1
    rw [FuzzySet.alphaCut_zero]
    have hsupp : FuzzySet.fuzzySupport
        (fun x : E ↦ if x ∈ (K : Set E) then (1 : ℝ) else 0) Set.univ = (K : Set E) := by
      ext x
      simp only [FuzzySet.mem_fuzzySupport, Set.mem_univ, true_and]
      by_cases hx : x ∈ (K : Set E)
      · simp [hx]
      · simp [hx]
    rw [hsupp, K.isCompact.isClosed.closure_eq]

/-- Crisp fuzzy set `I_K` associated to a convex body `K : ConvexBody E`. -/
def FuzzyConvexBody.crisp (K : ConvexBody E) : FuzzyConvexBody E where
  membership x := by classical exact if x ∈ (K : Set E) then 1 else 0
  mem_Icc x := by classical split_ifs <;> norm_num
  isCompact_alphaCut α hα := by rw [alphaCut_crisp_eq K hα]; exact K.isCompact
  nonempty_alphaCut α hα := by rw [alphaCut_crisp_eq K hα]; exact K.nonempty
  convex_alphaCut α hα := by rw [alphaCut_crisp_eq K hα]; exact K.convex

/-- Definitional evaluation of `FuzzyConvexBody.crisp K` at `x`. -/
@[simp, grind =]
lemma FuzzyConvexBody.crisp_apply (K : ConvexBody E) (x : E) :
    FuzzyConvexBody.crisp K x = by classical exact if x ∈ (K : Set E) then 1 else 0 :=
  rfl

/-- Every $\alpha$-cut ($\alpha \in [0, 1]$) of `FuzzyConvexBody.crisp K` equals `K`. -/
@[simp, grind =]
lemma FuzzyConvexBody.alphaCutBody_crisp (K : ConvexBody E) (α : Set.Icc (0 : ℝ) 1) :
    (FuzzyConvexBody.crisp K).alphaCutBody α = K := by
  ext x
  change x ∈ FuzzySet.alphaCut (FuzzyConvexBody.crisp K) Set.univ α.1 ↔ x ∈ (K : Set E)
  rw [show (FuzzyConvexBody.crisp K : E → ℝ) =
      fun y : E ↦ by classical exact if y ∈ (K : Set E) then (1 : ℝ) else 0 from rfl,
    alphaCut_crisp_eq K α.2]

/-- Crisp singleton fuzzy set `I_{v}` for `v : E`. -/
def FuzzyConvexBody.singleton (v : E) : FuzzyConvexBody E :=
  FuzzyConvexBody.crisp ⟨{v}, convex_singleton v, isCompact_singleton, Set.singleton_nonempty v⟩

/-- Evaluation of `FuzzyConvexBody.singleton`. -/
@[simp, grind =]
lemma FuzzyConvexBody.singleton_apply (v x : E) :
    FuzzyConvexBody.singleton v x = by classical exact if x = v then 1 else 0 := by
  classical
  simp only [FuzzyConvexBody.singleton, FuzzyConvexBody.crisp_apply]
  change (if x ∈ ({v} : Set E) then (1 : ℝ) else 0) = if x = v then 1 else 0
  simp [Set.mem_singleton_iff]

/-- Every $\alpha$-cut of `FuzzyConvexBody.singleton v` is `{v}`. -/
@[grind =]
lemma FuzzyConvexBody.coe_alphaCutBody_singleton (v : E) (α : Set.Icc (0 : ℝ) 1) :
    ((FuzzyConvexBody.singleton v).alphaCutBody α : Set E) = {v} := by
  simp only [FuzzyConvexBody.singleton, FuzzyConvexBody.alphaCutBody_crisp]
  rfl

/-- Injectivity of `FuzzyConvexBody.singleton`. -/
lemma FuzzyConvexBody.singleton_injective :
    Function.Injective (FuzzyConvexBody.singleton (E := E)) := by
  intro u v h
  have h1 := congrArg (fun A : FuzzyConvexBody E ↦ A u) h
  classical
  simp only [FuzzyConvexBody.singleton_apply, ite_true] at h1
  by_contra hne
  simp [hne] at h1

/-- Membership function of a general triangular fuzzy number `T(a, b, c)` on `ℝ` for `a ≤ b ≤ c`,
supporting degenerate endpoints `a = b` or `b = c`. -/
def triangularMembershipGen (a b c x : ℝ) : ℝ :=
  if a < b ∧ x ∈ Set.Icc a b then (x - a) / (b - a)
  else if b < c ∧ x ∈ Set.Icc b c then (c - x) / (c - b)
  else if (a = b ∧ x ∈ Set.Icc a b) ∨ (b = c ∧ x ∈ Set.Icc b c) then 1
  else 0

/-- Evaluation formula for `triangularMembershipGen`. -/
@[simp, grind =]
lemma triangularMembershipGen_apply (a b c x : ℝ) :
    triangularMembershipGen a b c x =
      if a < b ∧ x ∈ Set.Icc a b then (x - a) / (b - a)
      else if b < c ∧ x ∈ Set.Icc b c then (c - x) / (c - b)
      else if (a = b ∧ x ∈ Set.Icc a b) ∨ (b = c ∧ x ∈ Set.Icc b c) then 1
      else 0 :=
  rfl

/-- `triangularMembershipGen a b c` takes values in `[0, 1]`. -/
lemma triangularMembershipGen_mem_Icc {a b c : ℝ} (x : ℝ) :
    triangularMembershipGen a b c x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [triangularMembershipGen_apply]
  split_ifs with h1 h2 h3
  · rw [Set.mem_Icc] at h1 ⊢
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  · rw [Set.mem_Icc] at h2 ⊢
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma alphaCut_triangularMembershipGen_eq_Icc {a b c α : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    FuzzySet.alphaCut (triangularMembershipGen a b c) Set.univ α =
      Set.Icc (a + α * (b - a)) (c - α * (c - b)) := by
  have hpos_step : ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 →
      {x : ℝ | γ ≤ triangularMembershipGen a b c x} =
        Set.Icc (a + γ * (b - a)) (c - γ * (c - b)) := by
    intro γ hγ0 hγ1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, triangularMembershipGen_apply]
    constructor
    · intro hx
      split_ifs at hx with h1 h2 h3
      · have hle : a + γ * (b - a) ≤ x := by
          have := (le_div_iff₀ (sub_pos.mpr h1.1)).mp hx; linarith
        have hre : x ≤ c - γ * (c - b) := by
          have : b ≤ c - γ * (c - b) := by nlinarith
          exact h1.2.2.trans this
        exact ⟨hle, hre⟩
      · have hre : x ≤ c - γ * (c - b) := by
          have := (le_div_iff₀ (sub_pos.mpr h2.1)).mp hx; linarith
        have hle : a + γ * (b - a) ≤ x := by
          have : a + γ * (b - a) ≤ b := by nlinarith
          exact this.trans h2.2.1
        exact ⟨hle, hre⟩
      · rcases h3 with ⟨rfl, hxab⟩ | ⟨rfl, hxbc⟩
        · have hx' : x = a := le_antisymm hxab.2 hxab.1
          subst hx'; exact ⟨by nlinarith, by nlinarith⟩
        · have hx' : x = b := le_antisymm hxbc.2 hxbc.1
          subst hx'; exact ⟨by nlinarith, by nlinarith⟩
      · linarith
    · rintro ⟨hxL, hxR⟩
      have hxab_range : a ≤ x ∧ x ≤ c := ⟨by nlinarith, by nlinarith⟩
      rcases lt_or_eq_of_le hab with hlt_ab | rfl
      · by_cases hxb : x ≤ b
        · have hcond : a < b ∧ a ≤ x ∧ x ≤ b := ⟨hlt_ab, hxab_range.1, hxb⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), le_div_iff₀ (sub_pos.mpr hlt_ab)]
          linarith
        · push Not at hxb
          have hbc_lt : b < c := lt_of_lt_of_le hxb hxab_range.2
          have hnot : ¬ (a < b ∧ a ≤ x ∧ x ≤ b) := fun h ↦ hxb.not_ge h.2.2
          have hcond2 : b < c ∧ b ≤ x ∧ x ≤ c := ⟨hbc_lt, hxb.le, hxab_range.2⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
            ite_eq_left_of_eq_true _ _ (eq_true hcond2), le_div_iff₀ (sub_pos.mpr hbc_lt)]
          linarith
      · rcases lt_or_eq_of_le hbc with hlt_bc | rfl
        · have hnot1 : ¬ (a < a ∧ a ≤ x ∧ x ≤ a) := fun h ↦ lt_irrefl a h.1
          have hcond2 : a < c ∧ a ≤ x ∧ x ≤ c := ⟨hlt_bc, hxab_range.1, hxab_range.2⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1),
            ite_eq_left_of_eq_true _ _ (eq_true hcond2), le_div_iff₀ (sub_pos.mpr hlt_bc)]
          linarith
        · have hxa : x = a := by nlinarith
          subst hxa
          simp only [lt_self_iff_false, false_and, ↓reduceIte, le_refl, and_self, or_self]
          exact hγ1
  by_cases hα : 0 < α
  · rw [FuzzySet.alphaCut_of_pos hα]
    simpa [Set.mem_univ] using hpos_step hα hα1
  · obtain rfl : α = 0 := le_antisymm (not_lt.mp hα) hα0
    rw [FuzzySet.alphaCut_zero, zero_mul, add_zero, zero_mul, sub_zero]
    have hsub : FuzzySet.fuzzySupport (triangularMembershipGen a b c) Set.univ ⊆ Set.Icc a c := by
      intro x hx
      rcases FuzzySet.mem_fuzzySupport.mp hx with ⟨_, hxpos⟩
      by_cases hge : 1 ≤ triangularMembershipGen a b c x
      · have hx1 : x ∈ Set.Icc (a + 1 * (b - a)) (c - 1 * (c - b)) :=
          (hpos_step zero_lt_one le_rfl).symm ▸ hge
        exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
      · have hle1 : triangularMembershipGen a b c x ≤ 1 := (triangularMembershipGen_mem_Icc x).2
        have hlt1 : triangularMembershipGen a b c x < 1 :=
          lt_of_le_of_ne hle1 fun h ↦ hge h.ge
        have hmem_self : x ∈ {y : ℝ | triangularMembershipGen a b c x ≤
            triangularMembershipGen a b c y} := Set.mem_ofPred_eq.mpr le_rfl
        rw [hpos_step hxpos hlt1.le] at hmem_self
        exact ⟨by nlinarith [hmem_self.1], by nlinarith [hmem_self.2]⟩
    refine le_antisymm (isClosed_Icc.closure_subset_iff.mpr hsub) ?_
    rcases lt_or_eq_of_le (hab.trans hbc) with hac | heq_ac
    · have hIoo : Set.Ioo a c ⊆ FuzzySet.fuzzySupport (triangularMembershipGen a b c) Set.univ := by
        intro x ⟨hax, hxc⟩
        refine FuzzySet.mem_fuzzySupport.mpr ⟨Set.mem_univ x, ?_⟩
        rcases lt_or_ge x b with hxb | hbx
        · have hlt_ab : a < b := hax.trans hxb
          rw [triangularMembershipGen_apply,
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hlt_ab, hax.le, hxb.le⟩)]
          exact div_pos (sub_pos.mpr hax) (sub_pos.mpr hlt_ab)
        · have hlt_bc : b < c := hbx.trans_lt hxc
          by_cases hx_eq : x = b
          · subst hx_eq
            rcases lt_or_eq_of_le hab with hlt_ab | rfl
            · rw [triangularMembershipGen_apply,
                ite_eq_left_of_eq_true _ _ (eq_true ⟨hlt_ab, hab, le_rfl⟩),
                div_self (sub_ne_zero.mpr hlt_ab.ne')]
              exact zero_lt_one
            · have hnot1 : ¬ (a < a ∧ a ∈ Set.Icc a a) := fun h ↦ lt_irrefl a h.1
              have hcond2 : a < c ∧ a ∈ Set.Icc a c := ⟨hlt_bc, le_rfl, hbc⟩
              rw [triangularMembershipGen_apply,
                ite_eq_right_of_eq_false _ _ (eq_false hnot1),
                ite_eq_left_of_eq_true _ _ (eq_true hcond2),
                div_self (sub_ne_zero.mpr hlt_bc.ne')]
              exact zero_lt_one
          · have hnot : ¬ (a < b ∧ x ∈ Set.Icc a b) := fun h ↦ hx_eq (le_antisymm h.2.2 hbx)
            have hcond : b < c ∧ x ∈ Set.Icc b c := ⟨hlt_bc, hbx, hxc.le⟩
            rw [triangularMembershipGen_apply,
              ite_eq_right_of_eq_false _ _ (eq_false hnot),
              ite_eq_left_of_eq_true _ _ (eq_true hcond)]
            exact div_pos (sub_pos.mpr hxc) (sub_pos.mpr hlt_bc)
      rw [← closure_Ioo hac.ne]
      exact closure_mono hIoo
    · have ha_eq_b : a = b := le_antisymm hab (heq_ac ▸ hbc)
      have hb_eq_c : b = c := le_antisymm hbc (heq_ac.symm ▸ hab)
      subst ha_eq_b; subst hb_eq_c
      rw [Set.Icc_self, Set.singleton_subset_iff]
      refine subset_closure (FuzzySet.mem_fuzzySupport.mpr ⟨Set.mem_univ a, ?_⟩)
      simp

/-- General triangular fuzzy number $T(a, b, c) \in \mathcal{F}_c(\mathbb{R})$ for
$a \le b \le c$. -/
def FuzzyConvexBody.triangular {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : FuzzyConvexBody ℝ where
  membership := triangularMembershipGen a b c
  mem_Icc := triangularMembershipGen_mem_Icc
  isCompact_alphaCut α hα := by
    rw [alphaCut_triangularMembershipGen_eq_Icc hab hbc hα.1 hα.2]
    exact isCompact_Icc
  nonempty_alphaCut α hα := by
    rw [alphaCut_triangularMembershipGen_eq_Icc hab hbc hα.1 hα.2]
    exact Set.nonempty_Icc.mpr (by nlinarith [hα.1, hα.2])
  convex_alphaCut α hα := by
    rw [alphaCut_triangularMembershipGen_eq_Icc hab hbc hα.1 hα.2]
    exact convex_Icc _ _

/-- Every $\alpha$-level ($\alpha \in [0, 1]$) of `FuzzyConvexBody.triangular hab hbc` is the closed
interval `[a + α * (b - a), c - α * (c - b)]`. -/
@[grind =]
lemma FuzzyConvexBody.coe_alphaCutBody_triangular {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (α : Set.Icc (0 : ℝ) 1) :
    ((FuzzyConvexBody.triangular hab hbc).alphaCutBody α : Set ℝ) =
      Set.Icc (a + α.1 * (b - a)) (c - α.1 * (c - b)) :=
  alphaCut_triangularMembershipGen_eq_Icc hab hbc α.2.1 α.2.2

/-- Non-vacuity witness: `FuzzyConvexBody ℝ` is inhabited by $T(0, 1, 2)$. -/
theorem exists_fuzzyConvexBody_real : ∃ A : FuzzyConvexBody ℝ, A 1 = 1 :=
  ⟨FuzzyConvexBody.triangular zero_le_one one_le_two, by simp [FuzzyConvexBody.triangular]⟩

/-- Non-tautology witness: a non-normalized constant function `fun _ ↦ 1/2` fails to have
nonempty `1`-cut and therefore does not belong to `FuzzyConvexBody ℝ`. -/
theorem not_nonempty_alphaCut_const_half :
    ¬ (FuzzySet.alphaCut (fun _ : ℝ ↦ (1 / 2 : ℝ)) Set.univ 1).Nonempty := by
  rw [FuzzySet.alphaCut_of_pos one_pos]
  rintro ⟨x, hx⟩
  simp only [Set.mem_ofPred_eq] at hx
  linarith [hx.2]

end CrispAndTriangular

section SupportFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function $s_A(u, \alpha) = \sup_{v \in A_\alpha} \langle u, v \rangle$ of
$A \in \mathcal{F}_c(E)$ evaluated at direction $u \in E$ and level $\alpha \in [0, 1]$. -/
def FuzzyConvexBody.supportFun (A : FuzzyConvexBody E) (u : E) (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  (A.alphaCutBody α).innerSupportFun u

/-- Definitional unfolding of `FuzzyConvexBody.supportFun`. -/
lemma FuzzyConvexBody.supportFun_def (A : FuzzyConvexBody E) (u : E) (α : Set.Icc (0 : ℝ) 1) :
    A.supportFun u α = (A.alphaCutBody α).innerSupportFun u :=
  rfl

/-- Every point `x ∈ A.alphaCutBody α` satisfies `inner ℝ x u ≤ A.supportFun u α`. -/
lemma FuzzyConvexBody.inner_le_supportFun (A : FuzzyConvexBody E) (u : E)
    {α : Set.Icc (0 : ℝ) 1} {x : E} (hx : x ∈ A.alphaCutBody α) :
    inner ℝ x u ≤ A.supportFun u α :=
  (A.alphaCutBody α).inner_le_innerSupportFun u hx

/-- Attainment of the support function at some point of `A.alphaCutBody α`. -/
lemma FuzzyConvexBody.exists_mem_inner_eq_supportFun (A : FuzzyConvexBody E) (u : E)
    (α : Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ A.alphaCutBody α, inner ℝ x u = A.supportFun u α :=
  (A.alphaCutBody α).exists_mem_inner_eq_innerSupportFun u

/-- Upper bound equivalence for `FuzzyConvexBody.supportFun`. -/
lemma FuzzyConvexBody.supportFun_le_iff {A : FuzzyConvexBody E} {u : E}
    {α : Set.Icc (0 : ℝ) 1} {c : ℝ} :
    A.supportFun u α ≤ c ↔ ∀ x ∈ A.alphaCutBody α, inner ℝ x u ≤ c :=
  ConvexBody.innerSupportFun_le_iff

/-- Positive homogeneity of `FuzzyConvexBody.supportFun` in the direction `u`. -/
lemma FuzzyConvexBody.supportFun_smul_of_nonneg (A : FuzzyConvexBody E) (u : E)
    (α : Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) :
    A.supportFun (c • u) α = c * A.supportFun u α :=
  (A.alphaCutBody α).innerSupportFun_smul_of_nonneg u hc

/-- Evaluating `A.supportFun` at `0 : E` gives `0`. -/
@[simp, grind =]
lemma FuzzyConvexBody.supportFun_zero (A : FuzzyConvexBody E) (α : Set.Icc (0 : ℝ) 1) :
    A.supportFun 0 α = 0 :=
  (A.alphaCutBody α).innerSupportFun_zero

/-- Antitonicity of `A.supportFun u` in the level parameter `α ∈ [0, 1]`. -/
lemma FuzzyConvexBody.supportFun_antitone (A : FuzzyConvexBody E) (u : E) :
    Antitone (A.supportFun u) := by
  intro α₁ α₂ hα
  exact FuzzyConvexBody.supportFun_le_iff.mpr fun x hx ↦
    A.inner_le_supportFun u (A.alphaCutBody_antitone hα hx)

/-- The radius `sup_{x ∈ A_0} ‖x‖` of the zero-level cut of `A : FuzzyConvexBody E`. -/
def FuzzyConvexBody.zeroRadius (A : FuzzyConvexBody E) : ℝ :=
  sSup ((‖·‖) '' (A.alphaCutBody ⟨0, le_rfl, zero_le_one⟩ : Set E))

/-- Definitional unfolding of `FuzzyConvexBody.zeroRadius`. -/
lemma FuzzyConvexBody.zeroRadius_def (A : FuzzyConvexBody E) :
    A.zeroRadius = sSup ((‖·‖) '' (A.alphaCutBody ⟨0, le_rfl, zero_le_one⟩ : Set E)) :=
  rfl

/-- Nonnegativity of `FuzzyConvexBody.zeroRadius`. -/
lemma FuzzyConvexBody.zeroRadius_nonneg (A : FuzzyConvexBody E) : 0 ≤ A.zeroRadius :=
  (A.alphaCutBody ⟨0, le_rfl, zero_le_one⟩).sSup_norm_image_nonneg

/-- Norm of every point in `A.alphaCutBody α` is bounded by `A.zeroRadius`. -/
lemma FuzzyConvexBody.norm_le_zeroRadius (A : FuzzyConvexBody E) {α : Set.Icc (0 : ℝ) 1}
    {x : E} (hx : x ∈ A.alphaCutBody α) : ‖x‖ ≤ A.zeroRadius := by
  have hx0 : x ∈ (A.alphaCutBody ⟨0, le_rfl, zero_le_one⟩ : Set E) :=
    A.alphaCutBody_antitone α.2.1 hx
  have hbdd : BddAbove ((‖·‖) '' (A.alphaCutBody ⟨0, le_rfl, zero_le_one⟩ : Set E)) :=
    ((A.alphaCutBody ⟨0, le_rfl, zero_le_one⟩).isCompact.image continuous_norm).bddAbove
  exact le_csSup hbdd ⟨x, hx0, rfl⟩

/-- Uniform Lipschitz bound in `u` for `FuzzyConvexBody.supportFun`:
`|A.supportFun u α - A.supportFun v α| ≤ A.zeroRadius * ‖u - v‖`. -/
lemma FuzzyConvexBody.abs_supportFun_sub_le (A : FuzzyConvexBody E) (u v : E)
    (α : Set.Icc (0 : ℝ) 1) :
    |A.supportFun u α - A.supportFun v α| ≤ A.zeroRadius * ‖u - v‖ := by
  have hstep : ∀ x y : E, A.supportFun x α - A.supportFun y α ≤ A.zeroRadius * ‖x - y‖ := by
    intro x y
    obtain ⟨z, hz, hzx⟩ := A.exists_mem_inner_eq_supportFun x α
    have hzy : inner ℝ z y ≤ A.supportFun y α := A.inner_le_supportFun y hz
    have hin : inner ℝ z (x - y) ≤ A.zeroRadius * ‖x - y‖ := by
      calc inner ℝ z (x - y) ≤ |inner ℝ z (x - y)| := le_abs_self _
        _ ≤ ‖z‖ * ‖x - y‖ := abs_real_inner_le_norm z (x - y)
        _ ≤ A.zeroRadius * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (A.norm_le_zeroRadius hz) (norm_nonneg _)
    rw [inner_sub_right] at hin
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hstep u v, by simpa [norm_sub_rev] using hstep v u⟩

/-- Uniform bound `|A.supportFun u α| ≤ A.zeroRadius * ‖u‖`. -/
lemma FuzzyConvexBody.abs_supportFun_le (A : FuzzyConvexBody E) (u : E)
    (α : Set.Icc (0 : ℝ) 1) : |A.supportFun u α| ≤ A.zeroRadius * ‖u‖ := by
  have h := A.abs_supportFun_sub_le u 0 α
  simpa using h

/-- Support function of a crisp singleton `I_{v}` is `inner ℝ v u`. -/
@[simp, grind =]
lemma FuzzyConvexBody.supportFun_singleton (v u : E) (α : Set.Icc (0 : ℝ) 1) :
    (FuzzyConvexBody.singleton v).supportFun u α = inner ℝ v u := by
  rw [FuzzyConvexBody.supportFun_def, ConvexBody.innerSupportFun_def,
    FuzzyConvexBody.coe_alphaCutBody_singleton, Set.image_singleton, csSup_singleton]

/-- On a complete real inner product space, inclusion of $\alpha$-cuts is characterized by
pointwise inequality of support functions on the unit sphere (or all directions). -/
theorem FuzzyConvexBody.coe_alphaCutBody_subset_iff_supportFun_le [CompleteSpace E]
    {A B : FuzzyConvexBody E} (α : Set.Icc (0 : ℝ) 1) :
    (A.alphaCutBody α : Set E) ⊆ (B.alphaCutBody α : Set E) ↔
      ∀ u : Metric.sphere (0 : E) 1, A.supportFun u α ≤ B.supportFun u α := by
  refine ⟨fun hsub u ↦ FuzzyConvexBody.supportFun_le_iff.mpr fun x hx ↦
      B.inner_le_supportFun u (hsub hx), fun hle ↦ ?_⟩
  change A.alphaCutBody α ≤ B.alphaCutBody α
  rw [ConvexBody.le_iff_forall_supportFun_le]
  intro f
  let u₀ : E := (InnerProductSpace.toDual ℝ E).symm f
  have hf_eq : f = InnerProductSpace.toDual ℝ E u₀ := by simp [u₀]
  rw [hf_eq, ← (A.alphaCutBody α).innerSupportFun_eq_supportFun_toDual u₀,
    ← (B.alphaCutBody α).innerSupportFun_eq_supportFun_toDual u₀]
  by_cases hu : u₀ = 0
  · simp [hu]
  · have hnorm : 0 < ‖u₀‖ := norm_pos_iff.mpr hu
    let u₁ : Metric.sphere (0 : E) 1 :=
      ⟨‖u₀‖⁻¹ • u₀, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
          inv_mul_cancel₀ hnorm.ne'])⟩
    have hu₀ : u₀ = ‖u₀‖ • (u₁ : E) := by
      simp [u₁, smul_smul, mul_inv_cancel₀ hnorm.ne']
    rw [hu₀, (A.alphaCutBody α).innerSupportFun_smul_of_nonneg u₁ hnorm.le,
      (B.alphaCutBody α).innerSupportFun_smul_of_nonneg u₁ hnorm.le]
    exact mul_le_mul_of_nonneg_left (hle u₁) hnorm.le

/-- Identification of elements of `FuzzyConvexBody E` by their support functions on
`Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1`. -/
theorem FuzzyConvexBody.eq_iff_supportFun_eq_sphere [CompleteSpace E]
    {A B : FuzzyConvexBody E} :
    A = B ↔ ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
      A.supportFun u α = B.supportFun u α := by
  rw [FuzzyConvexBody.eq_iff_forall_alphaCutBody_eq]
  refine ⟨fun h u α ↦ by rw [FuzzyConvexBody.supportFun_def, FuzzyConvexBody.supportFun_def, h α],
    fun h α ↦ ?_⟩
  apply le_antisymm
  · exact (FuzzyConvexBody.coe_alphaCutBody_subset_iff_supportFun_le α).mpr fun u ↦ (h u α).le
  · exact (FuzzyConvexBody.coe_alphaCutBody_subset_iff_supportFun_le α).mpr fun u ↦ (h u α).ge

/-- Specialization of `A.supportFun` at `u = 1 : ℝ` equals `sSup (A.alphaCutBody α : Set ℝ)`. -/
lemma FuzzyConvexBody.supportFun_one_eq_sSup (A : FuzzyConvexBody ℝ) (α : Set.Icc (0 : ℝ) 1) :
    A.supportFun 1 α = sSup (A.alphaCutBody α : Set ℝ) := by
  rw [FuzzyConvexBody.supportFun_def, ConvexBody.innerSupportFun_def]
  congr 1; ext y; simp

/-- Specialization `-A.supportFun (-1) α` equals `sInf (A.alphaCutBody α : Set ℝ)`. -/
lemma FuzzyConvexBody.neg_supportFun_neg_one_eq_sInf (A : FuzzyConvexBody ℝ)
    (α : Set.Icc (0 : ℝ) 1) :
    -A.supportFun (-1) α = sInf (A.alphaCutBody α : Set ℝ) := by
  rw [FuzzyConvexBody.supportFun_def, ConvexBody.innerSupportFun_def]
  have himg : (fun x : ℝ ↦ inner ℝ x (-1)) '' (A.alphaCutBody α : Set ℝ) =
      (fun x : ℝ ↦ -x) '' (A.alphaCutBody α : Set ℝ) := by
    ext y; simp
  rw [himg, Set.image_neg_eq_neg, Real.sSup_neg, neg_neg]

/-- In dimension one (`E = ℝ`), every $\alpha$-cut of `A : FuzzyConvexBody ℝ` is the closed interval
`Set.Icc (-A.supportFun (-1) α) (A.supportFun 1 α)`. -/
theorem FuzzyConvexBody.coe_alphaCutBody_real (A : FuzzyConvexBody ℝ) (α : Set.Icc (0 : ℝ) 1) :
    (A.alphaCutBody α : Set ℝ) = Set.Icc (-A.supportFun (-1) α) (A.supportFun 1 α) := by
  rw [A.neg_supportFun_neg_one_eq_sInf α, A.supportFun_one_eq_sSup α]
  exact eq_Icc_csInf_csSup_of_connected_bdd_closed
    ((A.alphaCutBody α).convex.isConnected (A.alphaCutBody α).nonempty)
    (A.alphaCutBody α).isCompact.bddBelow
    (A.alphaCutBody α).isCompact.bddAbove
    (A.alphaCutBody α).isCompact.isClosed

/-- In dimension one (`E = ℝ`), `-A.supportFun (-1) α ≤ A.supportFun 1 α`. -/
lemma FuzzyConvexBody.neg_supportFun_neg_one_le_supportFun_one (A : FuzzyConvexBody ℝ)
    (α : Set.Icc (0 : ℝ) 1) :
    -A.supportFun (-1) α ≤ A.supportFun 1 α := by
  obtain ⟨x, hx⟩ := (A.alphaCutBody α).nonempty
  rw [A.coe_alphaCutBody_real α, Set.mem_Icc] at hx
  exact hx.1.trans hx.2

/-- Support function of a general triangular fuzzy number $T(a, b, c)$ at $u = 1$ and $u = -1$. -/
@[simp, grind =]
lemma FuzzyConvexBody.supportFun_triangular_one {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (α : Set.Icc (0 : ℝ) 1) :
    (FuzzyConvexBody.triangular hab hbc).supportFun 1 α = c - α.1 * (c - b) := by
  rw [FuzzyConvexBody.supportFun_one_eq_sSup, FuzzyConvexBody.coe_alphaCutBody_triangular]
  exact csSup_Icc (by nlinarith [α.2.1, α.2.2])

/-- Support function of a general triangular fuzzy number $T(a, b, c)$ at $u = -1$. -/
@[simp, grind =]
lemma FuzzyConvexBody.supportFun_triangular_neg_one {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (α : Set.Icc (0 : ℝ) 1) :
    (FuzzyConvexBody.triangular hab hbc).supportFun (-1) α = -(a + α.1 * (b - a)) := by
  rw [← neg_inj, FuzzyConvexBody.neg_supportFun_neg_one_eq_sInf,
    FuzzyConvexBody.coe_alphaCutBody_triangular, neg_neg]
  exact csInf_Icc (by nlinarith [α.2.1, α.2.2])

end SupportFunction

section MingContinuityAndRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Left-continuity of `α ↦ A.supportFun u α` on `(0, 1]` (Ming 1993): for every `α ∈ (0, 1]`,
`Tendsto (A.supportFun u) (𝓝[<] α) (nhds (A.supportFun u α))`. -/
theorem FuzzyConvexBody.tendsto_supportFun_nhdsWithin_Iio (A : FuzzyConvexBody E) (u : E)
    {α : Set.Icc (0 : ℝ) 1} (hα : 0 < α.1) :
    Tendsto (A.supportFun u) (𝓝[<] α) (nhds (A.supportFun u α)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact ha.trans_le (A.supportFun_antitone u hβ.le)
  · -- By compactness of `A_β`, `⋂_{β < α} A_β = A_α`, so for `ε > 0`, some `β₀ < α` has
    -- `A_{β₀} ∩ {x | b ≤ inner ℝ x u} = ∅`.
    let F : {β : Set.Icc (0 : ℝ) 1 // β < α} → Set E :=
      fun β ↦ (A.alphaCutBody β.1 : Set E) ∩ {x : E | b ≤ inner ℝ x u}
    have hclosed_b : IsClosed {x : E | b ≤ inner ℝ x u} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    have hF_closed : ∀ β, IsClosed (F β) := fun β ↦
      (A.alphaCutBody β.1).isCompact.isClosed.inter hclosed_b
    have hF_compact : ∀ β, IsCompact (F β) := fun β ↦
      (A.alphaCutBody β.1).isCompact.inter_right hclosed_b
    have h_inter_empty : (⋂ β, F β) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Set.mem_iInter] at hx
      have hx_le : ∀ β : Set.Icc (0 : ℝ) 1, β < α → β.1 ≤ A x := by
        intro β hβα
        have hxβ := (hx ⟨β, hβα⟩).1
        by_cases hβ0 : 0 < β.1
        · exact (A.mem_alphaCutBody_of_pos hβ0).mp hxβ
        · linarith [(not_lt.mp hβ0), A.nonneg x]
      have hxα : α.1 ≤ A x := by
        by_contra! hlt
        let m : ℝ := max (A x) (α.1 / 2)
        have hm0 : 0 ≤ m := le_max_of_le_right (by positivity)
        have hm1 : m < α.1 := max_lt hlt (half_lt_self hα)
        let γ : ℝ := (m + α.1) / 2
        have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith [α.2.2]⟩
        have hγα : (⟨γ, hγ_mem⟩ : Set.Icc (0 : ℝ) 1) < α := by
          change γ < α.1; dsimp only [γ]; linarith
        have hAx_lt : A x < γ := by
          have hAx_le_m : A x ≤ m := le_max_left _ _
          dsimp only [γ]; linarith
        exact hAx_lt.not_ge (hx_le ⟨γ, hγ_mem⟩ hγα)
      have hx_cut : x ∈ A.alphaCutBody α := (A.mem_alphaCutBody_of_pos hα).mpr hxα
      have hx_b : b ≤ inner ℝ x u := (hx ⟨⟨α.1 / 2, by positivity, by linarith [α.2.2]⟩,
        by change α.1 / 2 < α.1; linarith⟩).2
      linarith [A.inner_le_supportFun u hx_cut]
    have h_exists_empty : ∃ β : {β : Set.Icc (0 : ℝ) 1 // β < α}, F β = ∅ := by
      by_contra! hne
      have hdir : Directed (· ⊇ ·) F := fun β₁ β₂ ↦
        ⟨⟨max β₁.1 β₂.1, max_lt β₁.2 β₂.2⟩,
          fun _ hx ↦ ⟨A.alphaCutBody_antitone (le_max_left _ _) hx.1, hx.2⟩,
          fun _ hx ↦ ⟨A.alphaCutBody_antitone (le_max_right _ _) hx.1, hx.2⟩⟩
      let β_base : {β : Set.Icc (0 : ℝ) 1 // β < α} :=
        ⟨⟨0, le_rfl, zero_le_one⟩, hα⟩
      have : Nonempty {β : Set.Icc (0 : ℝ) 1 // β < α} := ⟨β_base⟩
      obtain ⟨x₀, hx₀⟩ :=
        IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          F hdir hne hF_compact hF_closed
      rw [h_inter_empty] at hx₀
      exact hx₀
    obtain ⟨⟨β₀, hβ₀_lt⟩, hF_empty⟩ := h_exists_empty
    have h_lt_b : ∀ x ∈ A.alphaCutBody β₀, inner ℝ x u < b := fun x hx ↦ by
      by_contra! hbx
      have : x ∈ F ⟨β₀, hβ₀_lt⟩ := ⟨hx, hbx⟩
      rw [hF_empty] at this
      exact this
    filter_upwards [Ioo_mem_nhdsLT hβ₀_lt] with β hβ
    obtain ⟨xβ, hxβ_mem, hxβ_eq⟩ := A.exists_mem_inner_eq_supportFun u β
    have hxβ₀ : xβ ∈ A.alphaCutBody β₀ := A.alphaCutBody_antitone hβ.1.le hxβ_mem
    rw [← hxβ_eq]
    exact h_lt_b xβ hxβ₀

/-- Sequential left-continuity of `A.supportFun u` on `(0, 1]`. -/
theorem FuzzyConvexBody.tendsto_supportFun_seq_of_le (A : FuzzyConvexBody E) (u : E)
    {α : Set.Icc (0 : ℝ) 1} (hα : 0 < α.1)
    {seq : ℕ → Set.Icc (0 : ℝ) 1} (hle : ∀ n, seq n ≤ α)
    (hlim : Tendsto seq atTop (nhds α)) :
    Tendsto (fun n ↦ A.supportFun u (seq n)) atTop (nhds (A.supportFun u α)) := by
  have hcont : ContinuousWithinAt (A.supportFun u) (Set.Iic α) α := by
    have hIio := A.tendsto_supportFun_nhdsWithin_Iio u hα
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hIio
    obtain ⟨δ, hδ, hδ_spec⟩ := hIio ε hε
    refine ⟨δ, hδ, fun β hβ hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (show β ≤ α from hβ) with rfl | hlt
    · simpa using hε
    · exact hδ_spec hlt hdist
  exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hlim
    (Filter.Eventually.of_forall hle))

/-- Right-continuity of `α ↦ A.supportFun u α` at `0` (Ming 1993). -/
theorem FuzzyConvexBody.tendsto_supportFun_nhdsWithin_Ioi_zero (A : FuzzyConvexBody E) (u : E) :
    Tendsto (A.supportFun u) (𝓝[>] ⟨0, le_rfl, zero_le_one⟩)
      (nhds (A.supportFun u ⟨0, le_rfl, zero_le_one⟩)) := by
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := A.exists_mem_inner_eq_supportFun u α₀
    change x₀ ∈ (A.alphaCutBody ⟨0, le_rfl, zero_le_one⟩ : Set E) at hx₀
    rw [FuzzyConvexBody.coe_alphaCutBody_zero] at hx₀
    have hlt_x₀ : a < inner ℝ x₀ u := hx₀_eq.symm ▸ ha
    have hcont_inner : Continuous (fun y : E ↦ inner ℝ y u) :=
      continuous_id.inner continuous_const
    obtain ⟨y, hy_supp, hy_lt⟩ :=
      (Metric.mem_closure_iff.mp hx₀) _ (div_pos (sub_pos.mpr hlt_x₀)
        (by positivity : 0 < ‖u‖ + 1))
    rw [Set.mem_ofPred_eq] at hy_supp
    have hy_mem_cut : y ∈ A.alphaCutBody ⟨A y, hy_supp.le, A.le_one y⟩ :=
      (A.mem_alphaCutBody_of_pos hy_supp).mpr le_rfl
    have hy_gt : a < inner ℝ y u := by
      have hdiff : |inner ℝ x₀ u - inner ℝ y u| ≤ ‖x₀ - y‖ * ‖u‖ := by
        rw [← inner_sub_left]
        exact abs_real_inner_le_norm (x₀ - y) u
      rw [← dist_eq_norm] at hdiff
      have h1 : ‖u‖ < ‖u‖ + 1 := lt_add_one _
      have h2 : dist x₀ y * ‖u‖ < (inner ℝ x₀ u - a) := by
        calc dist x₀ y * ‖u‖ ≤ dist x₀ y * (‖u‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
          _ < ((inner ℝ x₀ u - a) / (‖u‖ + 1)) * (‖u‖ + 1) :=
              mul_lt_mul_of_pos_right hy_lt (by positivity)
          _ = inner ℝ x₀ u - a := div_mul_cancel₀ _ (by positivity)
      linarith [(abs_sub_le_iff.mp hdiff).1]
    let β₀ : Set.Icc (0 : ℝ) 1 := ⟨A y, hy_supp.le, A.le_one y⟩
    have hβ₀_pos : α₀ < β₀ := hy_supp
    filter_upwards [Ioo_mem_nhdsGT hβ₀_pos] with β hβ
    have hle : A.supportFun u β₀ ≤ A.supportFun u β := A.supportFun_antitone u hβ.2.le
    exact (hy_gt.trans_le (A.inner_le_supportFun u hy_mem_cut)).trans_le hle
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact (A.supportFun_antitone u hβ.le).trans_lt hb

/-- Sequential right-continuity of `A.supportFun u` at `0`. -/
theorem FuzzyConvexBody.tendsto_supportFun_seq_zero (A : FuzzyConvexBody E) (u : E)
    {seq : ℕ → Set.Icc (0 : ℝ) 1} (hlim : Tendsto seq atTop (nhds ⟨0, le_rfl, zero_le_one⟩)) :
    Tendsto (fun n ↦ A.supportFun u (seq n)) atTop
      (nhds (A.supportFun u ⟨0, le_rfl, zero_le_one⟩)) := by
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hcont : ContinuousWithinAt (A.supportFun u) Set.univ α₀ := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hIoi := A.tendsto_supportFun_nhdsWithin_Ioi_zero u
    rw [Metric.tendsto_nhdsWithin_nhds] at hIoi
    obtain ⟨δ, hδ, hδ_spec⟩ := hIoi ε hε
    refine ⟨δ, hδ, fun β _ hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (show α₀ ≤ β from β.2.1) with rfl | hgt
    · simpa using hε
    · exact hδ_spec hgt hdist
  exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hlim
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _))

end MingContinuityAndRepresentation

section OneDimRepresentation

private lemma neBot_nhdsWithin_Iio_Icc {α : Set.Icc (0 : ℝ) 1} (hα : 0 < α.1) :
    (𝓝[<] α).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (α.1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hα)
  let β : Set.Icc (0 : ℝ) 1 :=
    ⟨α.1 - δ, by linarith [min_le_right (ε / 2) (α.1 / 2)], by linarith [α.2.2]⟩
  refine ⟨β, ?_, ?_⟩
  · change β < α; exact Subtype.mk_lt_mk.mpr (by linarith)
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by change 0 < α.1 - β.1; linarith)]
    change α.1 - (α.1 - δ) < ε
    linarith [min_le_left (ε / 2) (α.1 / 2)]

private lemma neBot_nhdsWithin_Ioi_zero_Icc :
    (𝓝[>] (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let β : Set.Icc (0 : ℝ) 1 := ⟨δ, hδ.le, by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]⟩
  refine ⟨β, ?_, ?_⟩
  · change (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) < β
    exact Subtype.mk_lt_mk.mpr hδ
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by change (0 : ℝ) - δ < 0; linarith)]
    change -(0 - δ) < ε
    linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]

/-- Membership grade `sup {α ∈ (0, 1] | x ∈ [l α, u α]}` (with `0` inserted) associated to an
interval endpoint family `(l, u)`. -/
def endpointMembership (l u : Set.Icc (0 : ℝ) 1 → ℝ) (x : ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {α : ℝ | ∃ h : α ∈ Set.Ioc (0 : ℝ) 1,
    x ∈ Set.Icc (l ⟨α, h.1.le, h.2⟩) (u ⟨α, h.1.le, h.2⟩)})

/-- Definitional unfolding of `FuzzySet.endpointMembership`. -/
lemma endpointMembership_def (l u : Set.Icc (0 : ℝ) 1 → ℝ) (x : ℝ) :
    endpointMembership l u x = sSup (insert (0 : ℝ) {α : ℝ | ∃ h : α ∈ Set.Ioc (0 : ℝ) 1,
      x ∈ Set.Icc (l ⟨α, h.1.le, h.2⟩) (u ⟨α, h.1.le, h.2⟩)}) :=
  rfl

private lemma bddAbove_endpointMembership (l u : Set.Icc (0 : ℝ) 1 → ℝ) (x : ℝ) :
    BddAbove (insert (0 : ℝ) {α : ℝ | ∃ h : α ∈ Set.Ioc (0 : ℝ) 1,
      x ∈ Set.Icc (l ⟨α, h.1.le, h.2⟩) (u ⟨α, h.1.le, h.2⟩)}) :=
  ⟨1, by
    rintro α (rfl | ⟨h, _⟩)
    · exact zero_le_one
    · exact h.2⟩

/-- Values of `FuzzySet.endpointMembership` always lie in `Set.Icc 0 1`. -/
lemma endpointMembership_mem_Icc (l u : Set.Icc (0 : ℝ) 1 → ℝ) (x : ℝ) :
    endpointMembership l u x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csSup (bddAbove_endpointMembership l u x) (Set.mem_insert 0 _),
    csSup_le (Set.insert_nonempty _ _) (by
      rintro α (rfl | ⟨h, _⟩)
      · exact zero_le_one
      · exact h.2)⟩

private lemma alphaCut_endpointMembership_eq_Icc
    (l u : Set.Icc (0 : ℝ) 1 → ℝ)
    (hle : ∀ α, l α ≤ u α) (hl_mono : Monotone l) (hu_anti : Antitone u)
    (hl_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto l (𝓝[<] α) (nhds (l α)))
    (hu_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto u (𝓝[<] α) (nhds (u α)))
    (hl_zero : Tendsto l (𝓝[>] ⟨0, le_rfl, zero_le_one⟩) (nhds (l ⟨0, le_rfl, zero_le_one⟩)))
    (hu_zero : Tendsto u (𝓝[>] ⟨0, le_rfl, zero_le_one⟩) (nhds (u ⟨0, le_rfl, zero_le_one⟩)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    FuzzySet.alphaCut (endpointMembership l u) Set.univ α =
      Set.Icc (l ⟨α, hα⟩) (u ⟨α, hα⟩) := by
  have hcut_pos : ∀ (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1),
      FuzzySet.alphaCut (endpointMembership l u) Set.univ γ =
        Set.Icc (l ⟨γ, hγ.1.le, hγ.2⟩) (u ⟨γ, hγ.1.le, hγ.2⟩) := by
    intro γ hγ
    rw [FuzzySet.alphaCut_of_pos hγ.1]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_Icc]
    refine ⟨fun hx ↦ ?_,
      fun hx ↦ le_csSup (bddAbove_endpointMembership l u x) (Set.mem_insert_of_mem 0 ⟨hγ, hx⟩)⟩
    have hlt_mem : ∀ β : Set.Icc (0 : ℝ) 1, β < ⟨γ, hγ.1.le, hγ.2⟩ →
        l β ≤ x ∧ x ≤ u β := by
      intro β hβγ
      have hβ_lt : β.1 < endpointMembership l u x := lt_of_lt_of_le hβγ hx
      obtain ⟨δ, hδS, hβδ⟩ :=
        (lt_csSup_iff (bddAbove_endpointMembership l u x) (Set.insert_nonempty _ _)).mp hβ_lt
      rcases hδS with rfl | ⟨hδ_mem, hxδ⟩
      · exact (not_lt.mpr β.2.1 hβδ).elim
      · have hle_βδ : β ≤ ⟨δ, hδ_mem.1.le, hδ_mem.2⟩ := hβδ.le
        exact ⟨(hl_mono hle_βδ).trans hxδ.1, hxδ.2.trans (hu_anti hle_βδ)⟩
    have : (𝓝[<] (⟨γ, hγ.1.le, hγ.2⟩ : Set.Icc (0 : ℝ) 1)).NeBot :=
      neBot_nhdsWithin_Iio_Icc hγ.1
    refine ⟨?_, ?_⟩
    · refine le_of_tendsto (hl_left ⟨γ, hγ.1.le, hγ.2⟩ hγ.1) ?_
      filter_upwards [self_mem_nhdsWithin] with β hβ
      exact (hlt_mem β hβ).1
    · refine ge_of_tendsto (hu_left ⟨γ, hγ.1.le, hγ.2⟩ hγ.1) ?_
      filter_upwards [self_mem_nhdsWithin] with β hβ
      exact (hlt_mem β hβ).2
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    rw [FuzzySet.alphaCut_zero]
    have hsupp : FuzzySet.fuzzySupport (endpointMembership l u) Set.univ =
        ⋃ (β : ℝ) (hβ : β ∈ Set.Ioc (0 : ℝ) 1),
          Set.Icc (l ⟨β, hβ.1.le, hβ.2⟩) (u ⟨β, hβ.1.le, hβ.2⟩) := by
      ext x
      simp only [FuzzySet.mem_fuzzySupport, Set.mem_univ, true_and, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨β, hβS, h0β⟩ :=
          (lt_csSup_iff (bddAbove_endpointMembership l u x) (Set.insert_nonempty _ _)).mp hx
        rcases hβS with rfl | ⟨hβ_mem, hxβ⟩
        · exact (lt_irrefl 0 h0β).elim
        · exact ⟨β, hβ_mem, hxβ⟩
      · rintro ⟨β, hβ_mem, hxβ⟩
        exact lt_of_lt_of_le hβ_mem.1
          (le_csSup (bddAbove_endpointMembership l u x) (Set.mem_insert_of_mem 0 ⟨hβ_mem, hxβ⟩))
    rw [hsupp]
    have hsub : (⋃ (β : ℝ) (hβ : β ∈ Set.Ioc (0 : ℝ) 1),
        Set.Icc (l ⟨β, hβ.1.le, hβ.2⟩) (u ⟨β, hβ.1.le, hβ.2⟩)) ⊆
        Set.Icc (l α₀) (u α₀) := by
      rintro x ⟨_, ⟨β, rfl⟩, ⟨_, ⟨hβ_mem, rfl⟩, hxβ⟩⟩
      have h0β : α₀ ≤ ⟨β, hβ_mem.1.le, hβ_mem.2⟩ := hβ_mem.1.le
      exact ⟨(hl_mono h0β).trans hxβ.1, hxβ.2.trans (hu_anti h0β)⟩
    refine le_antisymm (isClosed_Icc.closure_subset_iff.mpr hsub) ?_
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hl_ev : ∀ᶠ β in 𝓝[>] α₀, l β < l α₀ + ε :=
      hl_zero.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    have hu_ev : ∀ᶠ β in 𝓝[>] α₀, u α₀ - ε < u β :=
      hu_zero.eventually (lt_mem_nhds (sub_lt_self _ hε))
    have : (𝓝[>] α₀).NeBot := neBot_nhdsWithin_Ioi_zero_Icc
    have hmem_nhds : ∀ᶠ β in 𝓝[>] α₀, α₀ < β := self_mem_nhdsWithin
    obtain ⟨β, hβ_gt, hl_lt, hu_gt⟩ := (hmem_nhds.and (hl_ev.and hu_ev)).exists
    have hβ_pos : 0 < β.1 := hβ_gt
    have hx_le_β : l β ≤ u β := hle β
    let y : ℝ := max (l β) (min x (u β))
    have hy_cut : y ∈ Set.Icc (l β) (u β) :=
      ⟨le_max_left _ _, max_le hx_le_β (min_le_right _ _)⟩
    have hy_union : y ∈ ⋃ (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1),
        Set.Icc (l ⟨γ, hγ.1.le, hγ.2⟩) (u ⟨γ, hγ.1.le, hγ.2⟩) :=
      Set.mem_iUnion.mpr ⟨β.1, Set.mem_iUnion.mpr ⟨⟨hβ_pos, β.2.2⟩, hy_cut⟩⟩
    refine ⟨y, hy_union, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hl0_le : l α₀ ≤ x := hx.1
    have hx_le_u0 : x ≤ u α₀ := hx.2
    have hl_ge_l0 : l α₀ ≤ l β := hl_mono β.2.1
    have hu_le_u0 : u β ≤ u α₀ := hu_anti β.2.1
    by_cases h1 : x < l β
    · have hy_eq : y = l β := by simp [y, h1.le.trans hx_le_β, h1.le]
      rw [hy_eq]; constructor <;> linarith
    · push Not at h1
      by_cases h2 : u β < x
      · have hy_eq : y = u β := by simp [y, h2.le, hx_le_β]
        rw [hy_eq]; constructor <;> linarith
      · push Not at h2
        have hy_eq : y = x := by simp [y, h1, h2]
        rw [hy_eq]; simp [hε]
  · exact hcut_pos α ⟨hα0, hα.2⟩

/-- Construct a `FuzzyConvexBody ℝ` from an interval family `[l α, u α]` (`α ∈ [0, 1]`) satisfying
`l ≤ u`, `Monotone l`, `Antitone u`, left-continuity at `0 < α.1`, and right-continuity at `0`. -/
def FuzzyConvexBody.ofEndpointFamily
    (l u : Set.Icc (0 : ℝ) 1 → ℝ)
    (hle : ∀ α, l α ≤ u α)
    (hl_mono : Monotone l) (hu_anti : Antitone u)
    (hl_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 →
      Tendsto l (𝓝[<] α) (nhds (l α)))
    (hu_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 →
      Tendsto u (𝓝[<] α) (nhds (u α)))
    (hl_zero : Tendsto l (𝓝[>] ⟨0, le_rfl, zero_le_one⟩)
      (nhds (l ⟨0, le_rfl, zero_le_one⟩)))
    (hu_zero : Tendsto u (𝓝[>] ⟨0, le_rfl, zero_le_one⟩)
      (nhds (u ⟨0, le_rfl, zero_le_one⟩))) :
    FuzzyConvexBody ℝ where
  membership := endpointMembership l u
  mem_Icc := endpointMembership_mem_Icc l u
  isCompact_alphaCut α hα := by
    rw [alphaCut_endpointMembership_eq_Icc l u hle hl_mono hu_anti
      hl_left hu_left hl_zero hu_zero hα]
    exact isCompact_Icc
  nonempty_alphaCut α hα := by
    rw [alphaCut_endpointMembership_eq_Icc l u hle hl_mono hu_anti
      hl_left hu_left hl_zero hu_zero hα]
    exact Set.nonempty_Icc.mpr (hle ⟨α, hα⟩)
  convex_alphaCut α hα := by
    rw [alphaCut_endpointMembership_eq_Icc l u hle hl_mono hu_anti
      hl_left hu_left hl_zero hu_zero hα]
    exact convex_Icc _ _

/-- The $\alpha$-cuts of `FuzzyConvexBody.ofEndpointFamily` equal `[l α, u α]`. -/
@[grind =]
lemma FuzzyConvexBody.coe_alphaCutBody_ofEndpointFamily
    (l u : Set.Icc (0 : ℝ) 1 → ℝ)
    (hle : ∀ α, l α ≤ u α)
    (hl_mono : Monotone l) (hu_anti : Antitone u)
    (hl_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto l (𝓝[<] α) (nhds (l α)))
    (hu_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto u (𝓝[<] α) (nhds (u α)))
    (hl_zero : Tendsto l (𝓝[>] ⟨0, le_rfl, zero_le_one⟩) (nhds (l ⟨0, le_rfl, zero_le_one⟩)))
    (hu_zero : Tendsto u (𝓝[>] ⟨0, le_rfl, zero_le_one⟩) (nhds (u ⟨0, le_rfl, zero_le_one⟩)))
    (α : Set.Icc (0 : ℝ) 1) :
    ((FuzzyConvexBody.ofEndpointFamily l u hle hl_mono hu_anti
        hl_left hu_left hl_zero hu_zero).alphaCutBody α : Set ℝ) =
      Set.Icc (l α) (u α) := by
  change FuzzySet.alphaCut (endpointMembership l u) Set.univ α.1 = Set.Icc (l α) (u α)
  exact alphaCut_endpointMembership_eq_Icc l u hle hl_mono hu_anti hl_left hu_left
    hl_zero hu_zero α.2

/-- Support function of `FuzzyConvexBody.ofEndpointFamily` at `1` is `u α`. -/
@[simp, grind =]
lemma FuzzyConvexBody.supportFun_one_ofEndpointFamily
    (l u : Set.Icc (0 : ℝ) 1 → ℝ)
    (hle : ∀ α, l α ≤ u α)
    (hl_mono : Monotone l) (hu_anti : Antitone u)
    (hl_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto l (𝓝[<] α) (nhds (l α)))
    (hu_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto u (𝓝[<] α) (nhds (u α)))
    (hl_zero : Tendsto l (𝓝[>] ⟨0, le_rfl, zero_le_one⟩) (nhds (l ⟨0, le_rfl, zero_le_one⟩)))
    (hu_zero : Tendsto u (𝓝[>] ⟨0, le_rfl, zero_le_one⟩) (nhds (u ⟨0, le_rfl, zero_le_one⟩)))
    (α : Set.Icc (0 : ℝ) 1) :
    (FuzzyConvexBody.ofEndpointFamily l u hle hl_mono hu_anti
        hl_left hu_left hl_zero hu_zero).supportFun 1 α = u α := by
  rw [FuzzyConvexBody.supportFun_one_eq_sSup,
    FuzzyConvexBody.coe_alphaCutBody_ofEndpointFamily]
  exact csSup_Icc (hle α)

/-- Support function of `FuzzyConvexBody.ofEndpointFamily` at `-1` is `-l α`. -/
@[simp, grind =]
lemma FuzzyConvexBody.supportFun_neg_one_ofEndpointFamily
    (l u : Set.Icc (0 : ℝ) 1 → ℝ)
    (hle : ∀ α, l α ≤ u α)
    (hl_mono : Monotone l) (hu_anti : Antitone u)
    (hl_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto l (𝓝[<] α) (nhds (l α)))
    (hu_left : ∀ α : Set.Icc (0 : ℝ) 1, 0 < α.1 → Tendsto u (𝓝[<] α) (nhds (u α)))
    (hl_zero : Tendsto l (𝓝[>] ⟨0, le_rfl, zero_le_one⟩) (nhds (l ⟨0, le_rfl, zero_le_one⟩)))
    (hu_zero : Tendsto u (𝓝[>] ⟨0, le_rfl, zero_le_one⟩) (nhds (u ⟨0, le_rfl, zero_le_one⟩)))
    (α : Set.Icc (0 : ℝ) 1) :
    (FuzzyConvexBody.ofEndpointFamily l u hle hl_mono hu_anti
        hl_left hu_left hl_zero hu_zero).supportFun (-1) α = -l α := by
  rw [← neg_inj, FuzzyConvexBody.neg_supportFun_neg_one_eq_sInf,
    FuzzyConvexBody.coe_alphaCutBody_ofEndpointFamily, neg_neg]
  exact csInf_Icc (hle α)

end OneDimRepresentation

section ZadehExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Zadeh's extension principle membership function $f(A)(t) = \sup\{A(y) : f(y) = t\}$ built on
`FuzzySet.extensionMembership`. -/
def FuzzyConvexBody.zadehMembership (A : FuzzyConvexBody E) (f : E → E) (t : E) : ℝ :=
  FuzzySet.extensionMembership A Set.univ f t

/-- Definitional unfolding of `FuzzyConvexBody.zadehMembership`. -/
lemma FuzzyConvexBody.zadehMembership_def (A : FuzzyConvexBody E) (f : E → E) (t : E) :
    A.zadehMembership f t = FuzzySet.extensionMembership A Set.univ f t :=
  rfl

private lemma isClosed_superlevel_fuzzyConvexBody (A : FuzzyConvexBody E) {c : ℝ} (hc : 0 < c) :
    IsClosed {x : E | x ∈ (Set.univ : Set E) ∧ c ≤ A x} := by
  by_cases hc1 : c ≤ 1
  · let α : Set.Icc (0 : ℝ) 1 := ⟨c, hc.le, hc1⟩
    have h_eq : {x : E | x ∈ (Set.univ : Set E) ∧ c ≤ A x} = (A.alphaCutBody α : Set E) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      exact (A.mem_alphaCutBody_of_pos (α := α) hc).symm
    rw [h_eq]
    exact (A.alphaCutBody α).isCompact.isClosed
  · have h_empty : {x : E | x ∈ (Set.univ : Set E) ∧ c ≤ A x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr ((A.le_one x).trans_lt (not_le.mp hc1))
    rw [h_empty]
    exact isClosed_empty

/-- For a continuous map `f : E → E`, every $\alpha$-cut (`α ∈ [0, 1]`) of `A.zadehMembership f`
equals `f '' (A.alphaCutBody α)`. -/
theorem FuzzyConvexBody.alphaCut_zadehMembership_eq_image (A : FuzzyConvexBody E) {f : E → E}
    (hf : Continuous f) (α : Set.Icc (0 : ℝ) 1) :
    FuzzySet.alphaCut (A.zadehMembership f) Set.univ α.1 = f '' (A.alphaCutBody α : Set E) := by
  change FuzzySet.alphaCut (FuzzySet.extensionMembership A Set.univ f) Set.univ α.1 =
    f '' FuzzySet.alphaCut A Set.univ α.1
  exact FuzzySet.alphaCut_extensionMembership_eq_image_of_isClosed_superlevel isClosed_univ
    (A.isCompact_alphaCut 0 ⟨le_rfl, zero_le_one⟩) A.isUnitIntervalValued
    (fun c hc ↦ isClosed_superlevel_fuzzyConvexBody A hc) hf.continuousOn α.2.1

/-- For a continuous map `f : E → E` preserving convexity of the $\alpha$-levels of `A`, Zadeh's
extension defines `A.zadehImage f : FuzzyConvexBody E`. -/
def FuzzyConvexBody.zadehImage (A : FuzzyConvexBody E) {f : E → E} (hf : Continuous f)
    (hconv : ∀ α : Set.Icc (0 : ℝ) 1, Convex ℝ (f '' (A.alphaCutBody α : Set E))) :
    FuzzyConvexBody E where
  membership := A.zadehMembership f
  mem_Icc t := by
    rw [FuzzyConvexBody.zadehMembership_def]
    by_cases hne : (Set.univ ∩ f ⁻¹' {t}).Nonempty
    · rw [FuzzySet.extensionMembership_of_nonempty hne]
      obtain ⟨y, hy⟩ := hne
      refine ⟨(A.nonneg y).trans (le_csSup ?_ ⟨y, hy, rfl⟩),
        csSup_le (Set.Nonempty.image A ⟨y, hy⟩) ?_⟩
      · exact A.isUnitIntervalValued.bddAbove_image.mono (Set.image_mono Set.inter_subset_left)
      · rintro _ ⟨z, _, rfl⟩
        exact A.le_one z
    · rw [FuzzySet.extensionMembership_of_not_nonempty hne]
      exact ⟨le_rfl, zero_le_one⟩
  isCompact_alphaCut α hα := by
    rw [A.alphaCut_zadehMembership_eq_image hf ⟨α, hα⟩]
    exact (A.alphaCutBody ⟨α, hα⟩).isCompact.image hf
  nonempty_alphaCut α hα := by
    rw [A.alphaCut_zadehMembership_eq_image hf ⟨α, hα⟩]
    exact (A.alphaCutBody ⟨α, hα⟩).nonempty.image f
  convex_alphaCut α hα := by
    rw [A.alphaCut_zadehMembership_eq_image hf ⟨α, hα⟩]
    exact hconv ⟨α, hα⟩

/-- Every $\alpha$-cut of `A.zadehImage f hf hconv` equals `f '' A.alphaCutBody α`. -/
@[grind =]
lemma FuzzyConvexBody.coe_alphaCutBody_zadehImage (A : FuzzyConvexBody E) {f : E → E}
    (hf : Continuous f)
    (hconv : ∀ α : Set.Icc (0 : ℝ) 1, Convex ℝ (f '' (A.alphaCutBody α : Set E)))
    (α : Set.Icc (0 : ℝ) 1) :
    ((A.zadehImage hf hconv).alphaCutBody α : Set E) = f '' (A.alphaCutBody α : Set E) :=
  A.alphaCut_zadehMembership_eq_image hf α

/-- On `ℝ`, every continuous function `f : ℝ → ℝ` automatically maps intervals to convex sets,
giving Zadeh's extension `A.zadehContinuousReal f hf : FuzzyConvexBody ℝ`. -/
def FuzzyConvexBody.zadehContinuousReal (A : FuzzyConvexBody ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    FuzzyConvexBody ℝ :=
  A.zadehImage hf fun α ↦ by
    have hconn : IsConnected (A.alphaCutBody α : Set ℝ) :=
      (A.alphaCutBody α).convex.isConnected (A.alphaCutBody α).nonempty
    exact (hconn.image f hf.continuousOn).isPreconnected.convex

/-- Every $\alpha$-cut of `A.zadehContinuousReal f hf` equals `f '' A.alphaCutBody α`. -/
@[grind =]
lemma FuzzyConvexBody.coe_alphaCutBody_zadehContinuousReal (A : FuzzyConvexBody ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (α : Set.Icc (0 : ℝ) 1) :
    ((A.zadehContinuousReal f hf).alphaCutBody α : Set ℝ) = f '' (A.alphaCutBody α : Set ℝ) :=
  A.alphaCut_zadehMembership_eq_image hf α

end ZadehExtension

end Papers.arxiv_2310_13478
