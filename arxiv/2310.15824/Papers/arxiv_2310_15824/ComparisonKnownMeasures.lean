module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Bunyod U. Abraev,
   "A new set of Gibbs measures for the SOS model on a Cayley tree", arXiv:2310.15824 (v1),
   https://arxiv.org/abs/2310.15824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15824.MultipleGibbsTheorem1
public import Papers.arxiv_2310_15824.BoundaryCaseTheorem2
public import PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree

/-!
# Relation of the Measures $\mu_{h,l}$ to Known Gibbs Measures (Section 3)

Formalizes Section 3 (`\label{Res1}`) of Muzaffar M. Rahmatullaev and Bunyod U. Abraev,
*"A new set of Gibbs measures for the SOS model on a Cayley tree"* (`arXiv:2310.15824v1`),
lines 356–434 (Definitions 1–2 and Equations (20)–(23)):

1. **Translation-invariant regime ($a = c$, Equation (20), lines 358–379)**:
   when $a = c$ (and hence $d = b$), System (6) forces $h_2 = l_2$
   (`translationInvariant_regime_eq_components`) and reduces to $h = k f(h, \theta)$
   (`translationInvariant_regime_iff_eq20`), which has a unique solution for $\theta > 1$
   (`existsUnique_eq20_of_one_lt`) and at least three solutions—inducing three distinct
   translation-invariant splitting Gibbs measures on $\Gamma^k$—for $0 < \theta < 1$ when
   $k f'(h_2^*, \theta) > 1$ (`exists_three_solutions_eq20_of_deriv_gt_one`,
   `exists_three_translationInvariant_gibbsMeasures`).
2. **Group representation $G_k$, subgroup $G_k^{(2)}$, and Definitions 1–2 (lines 381–418)**:
   models the free product $G_k = (\mathbb{Z}/2\mathbb{Z})^{*(k+1)}$, its $(k + 1)$-regular Cayley
   tree $\Gamma^k$, and the index-$2$ normal subgroup $G_k^{(2)}$ via
   `Group.InvolutionFreeProduct`, `SimpleGraph.involutionCayleyTree`, and
   `Group.evenParitySubgroup`, formalizes Definition 1 (`IsSubgroupPeriodicField`) and Definition 2
   (`IsSubgroupPeriodicGibbsMeasure`), and proves that for $a = d = 0$ System (6) reduces to
   Equations (21)–(22), yielding only translation-invariant solutions for $0 < \theta < 1$ and at
   least three distinct $G_k^{(2)}$-periodic splitting Gibbs measures on $\Gamma^k$ when
   $\theta > 1$ and $g'(h_2^*) < -1$ (`exists_three_evenWordPeriodic_gibbsMeasures`).
3. **System (23) ($a = c + 2, d = b + 2$, lines 420–434), non-TI bridge, and witnesses**:
   establishes normalization invariance (`not_isSubgroupPeriodicGibbsMeasure_top_of_ne_ne_root`),
   proves the sharp equivalence `eq23_muHL_top_periodic_iff` (`h₂ = l₂` iff translation-invariant)
   and `theorem_eq23_new_non_translation_invariant_measures` (under $h_2^* \ne k f(h_2^*, \theta)$,
   producing three distinct splitting Gibbs measures with at least one non-translation-invariant),
   constructs explicit $\Gamma^4$ witnesses (`eq23_new_measures_witness`,
   `eq23_cayleyTree_gibbsMeasures_witness` with two genuinely non-TI measures outside
   Rahmatullaev–Abraev 2020; the third fixed point $x_3$ may be TI), and exhibits
   `eq23_ti_counterexample` at $(k, c, b, \theta) = (5, 1, 2, 3/10)$ where $\psi'(h_2^*) > 1$ yet
   every System (23) solution is translation-invariant outside Rahmatullaev–Abraev 2020.

## Main declarations

- `Papers.«arxiv-2310.15824».translationInvariant_regime_iff_eq20`
- `Papers.«arxiv-2310.15824».CayleyFreeGroup`, `Papers.«arxiv-2310.15824».cayleyTreeGraph`,
  `Papers.«arxiv-2310.15824».evenWordSubgroup`
- `Papers.«arxiv-2310.15824».IsSubgroupPeriodicField`,
  `Papers.«arxiv-2310.15824».IsSubgroupPeriodicGibbsMeasure`,
  `Papers.«arxiv-2310.15824».not_isSubgroupPeriodicGibbsMeasure_top_of_ne_ne_root`
- `Papers.«arxiv-2310.15824».exists_three_evenWordPeriodic_gibbsMeasures`,
  `Papers.«arxiv-2310.15824».exists_three_translationInvariant_gibbsMeasures`
- `Papers.«arxiv-2310.15824».eq23_iff_solvesReducedTwoStateSystem`,
  `Papers.«arxiv-2310.15824».eq23_sol_ti_iff`,
  `Papers.«arxiv-2310.15824».eq23_muHL_top_periodic_iff`,
  `Papers.«arxiv-2310.15824».theorem_eq23_new_non_translation_invariant_measures`
- `Papers.«arxiv-2310.15824».eq23_new_measures_witness`,
  `Papers.«arxiv-2310.15824».eq23_cayleyTree_gibbsMeasures_witness`,
  `Papers.«arxiv-2310.15824».eq23_ti_counterexample`
-/

@[expose] public section

open SimpleGraph Finset Filter Topology

namespace Papers.arxiv_2310_15824

/-! ### Translation-Invariant Gibbs Measures ($a = c$, Equation (20)) -/

section TranslationInvariantRegime

private noncomputable def sosOneDimBound (θ : ℝ) : ℝ :=
  max |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)| + 1

private theorem sosOneDimBound_nonneg (θ : ℝ) : 0 ≤ sosOneDimBound θ := by
  dsimp only [sosOneDimBound]
  linarith [le_max_left |Real.log (2 * θ / (θ ^ 2 + 1))| |Real.log (1 / θ)|,
    abs_nonneg (Real.log (2 * θ / (θ ^ 2 + 1)))]

private theorem abs_sosOneDimMap_le_sosOneDimBound {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    |sosOneDimMap θ x| ≤ sosOneDimBound θ :=
  abs_sosOneDimMap_le hθ x

/-- A boundary field $h : V \to \mathrm{SpinState}\ q \to \mathbb{R}$ is translation-invariant
(constant across all vertices) if $h_x = h_y$ for all $x, y \in V$ (`Abraev_B.U.tex` line 358). -/
def IsConstantBoundaryField {V : Type*} (q : ℕ) (h : V → SpinState q → ℝ) : Prop :=
  ∀ x y : V, h x = h y

/-- When $\bar{h} = \bar{l}$, the two-valued tree field `twoValuedTreeField` is constant across
all non-root vertices $x, y \in V \setminus \{x^0\}$. -/
theorem twoValuedTreeField_eq_const_of_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (root : V) (θ : ℝ) (a c : ℕ) (rootLabel : Bool)
    (hVec : Fin 2 → ℝ) {x y : V} (hx : x ≠ root) (hy : y ≠ root) :
    twoValuedTreeField hG root θ a c rootLabel hVec hVec x =
      twoValuedTreeField hG root θ a c rootLabel hVec hVec y := by
  rw [twoValuedTreeField_of_ne_root hG root θ a c rootLabel hVec hVec hx,
    twoValuedTreeField_of_ne_root hG root θ a c rootLabel hVec hVec hy]
  simp only [ite_self]

/-- When $a = c$ and $a + b = k$, System (6) (`SolvesReducedTwoStateSystem θ a b a b h₂ l₂`)
forces $h_2 = l_2$ (`Abraev_B.U.tex` lines 361–369). -/
theorem translationInvariant_regime_eq_components {θ : ℝ} {a b : ℕ} {h₂ l₂ : ℝ}
    (hsys : SolvesReducedTwoStateSystem θ a b a b h₂ l₂) :
    h₂ = l₂ := by
  rcases hsys with ⟨hh, hl⟩
  linarith

/-- Equivalence between System (6) at $a = c$ ($a + b = k$) and the single translation-invariant
fixed-point equation $h = k f(h, \theta)$ of Equation (20) (`Abraev_B.U.tex` line 371). -/
theorem translationInvariant_regime_iff_eq20 {θ : ℝ} {k a b : ℕ} (hab : a + b = k)
    (h₂ l₂ : ℝ) :
    SolvesReducedTwoStateSystem θ a b a b h₂ l₂ ↔
      h₂ = l₂ ∧ h₂ = (k : ℝ) * sosOneDimMap θ h₂ := by
  have hk_cast : (k : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast hab.symm
  constructor
  · intro hsys
    have heq : h₂ = l₂ := translationInvariant_regime_eq_components hsys
    subst heq
    refine ⟨rfl, ?_⟩
    rcases hsys with ⟨hh, _⟩
    rw [hk_cast]
    linarith
  · rintro ⟨rfl, hh⟩
    rw [hk_cast] at hh
    refine ⟨by linarith, by linarith⟩

/-- For $\theta > 1$ and $k \ge 1$, the map $h \mapsto k f(h, \theta)$ is strictly decreasing,
so Equation (20) admits a unique solution (`Abraev_B.U.tex` line 374). -/
theorem existsUnique_eq20_of_one_lt {θ : ℝ} (hθ : 1 < θ) {k : ℕ} (hk : 1 ≤ k) :
    ∃! h : ℝ, h = (k : ℝ) * sosOneDimMap θ h := by
  have hθ₀ : 0 < θ := lt_trans zero_lt_one hθ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hanti : StrictAnti (fun h : ℝ ↦ (k : ℝ) * sosOneDimMap θ h) :=
    (strictAnti_sosOneDimMap hθ).const_mul hk_pos
  let R := (k : ℝ) * sosOneDimBound θ
  have hR : 0 ≤ R := mul_nonneg (le_of_lt hk_pos) (sosOneDimBound_nonneg θ)
  have hcont : ContinuousOn (fun x : ℝ ↦ (k : ℝ) * sosOneDimMap θ x - x) (Set.Icc (-R) R) :=
    ((continuous_const.mul (continuous_sosOneDimMap hθ₀)).sub continuous_id).continuousOn
  have h_left : (0 : ℝ) ≤ (k : ℝ) * sosOneDimMap θ (-R) - (-R) := by
    have hb := (abs_le.mp (abs_sosOneDimMap_le_sosOneDimBound hθ₀ (-R))).1
    have : -(k : ℝ) * sosOneDimBound θ ≤ (k : ℝ) * sosOneDimMap θ (-R) := by nlinarith
    dsimp only [R]; linarith
  have h_right : (k : ℝ) * sosOneDimMap θ R - R ≤ 0 := by
    have hb := (abs_le.mp (abs_sosOneDimMap_le_sosOneDimBound hθ₀ R)).2
    have : (k : ℝ) * sosOneDimMap θ R ≤ (k : ℝ) * sosOneDimBound θ := by nlinarith
    dsimp only [R]; linarith
  obtain ⟨h₀, _, hh₀⟩ :=
    intermediate_value_Icc' (by linarith : -R ≤ R) hcont (⟨h_right, h_left⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  refine ⟨h₀, (sub_eq_zero.mp hh₀).symm, ?_⟩
  intro y hy
  rcases lt_trichotomy y h₀ with hlt | rfl | hgt
  · linarith [hanti hlt]
  · rfl
  · linarith [hanti hgt]

/-- For $0 < \theta < 1$, if $h_2^*$ is a fixed point of $g(h) = k f(h, \theta)$ with
$k f'(h_2^*, \theta) > 1$, then Equation (20) admits at least three distinct solutions
(`Abraev_B.U.tex` lines 375–379, recovering Rozikov–Suhov 2006). -/
theorem exists_three_solutions_eq20_of_deriv_gt_one {θ : ℝ} (hθ₀ : 0 < θ)
    {k : ℕ} (hk : 1 ≤ k) {h_star : ℝ}
    (hfix : h_star = (k : ℝ) * sosOneDimMap θ h_star)
    (hderiv : 1 < (k : ℝ) * sosOneDimDeriv θ h_star) :
    ∃ h₁ h₂ h₃ : ℝ,
      h₁ < h₂ ∧ h₂ < h₃ ∧
      h₁ = (k : ℝ) * sosOneDimMap θ h₁ ∧
      h₂ = (k : ℝ) * sosOneDimMap θ h₂ ∧
      h₃ = (k : ℝ) * sosOneDimMap θ h₃ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun x ↦ (k : ℝ) * sosOneDimMap θ x
  let g' : ℝ → ℝ := fun x ↦ (k : ℝ) * sosOneDimDeriv θ x
  have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦
    (hasDerivAt_sosOneDimMap hθ₀ x).const_mul (k : ℝ)
  have hg_cont : Continuous g := continuous_const.mul (continuous_sosOneDimMap hθ₀)
  have hg_bound : ∀ x : ℝ, |g x| ≤ (k : ℝ) * sosOneDimBound θ := by
    intro x
    dsimp only [g]
    rw [abs_mul, abs_of_pos hk_pos]
    exact mul_le_mul_of_nonneg_left (abs_sosOneDimMap_le_sosOneDimBound hθ₀ x) (le_of_lt hk_pos)
  obtain ⟨h₃, h₁, h12, h23, hf3, hf1⟩ :=
    exists_three_fixedPoints_of_deriv_gt_one hg_cont hg_bound hfix.symm
      (hg_hasDeriv h_star) hderiv
  exact ⟨h₁, h_star, h₃, h12, h23, hf1.symm, hfix, hf3.symm⟩

end TranslationInvariantRegime

/-! ### Group Representation $G_k$, Subgroup $G_k^{(2)}$, and Periodic Measures
(Equations (21)–(22)) -/

section PeriodicRegime

/-- The group $G_k = (\mathbb{Z}/2\mathbb{Z})^{*(k+1)}$, realized via the canonical
`Group.InvolutionFreeProduct (Fin (k + 1))` (`Abraev_B.U.tex` line 381). -/
abbrev CayleyFreeGroup (k : ℕ) : Type :=
  Group.InvolutionFreeProduct (Fin (k + 1))

/-- The $(k + 1)$-regular Cayley tree $\Gamma^k$ of $G_k$ with respect to its $k + 1$ involution
generators (`SimpleGraph.involutionCayleyTree (Fin (k + 1))`, `Abraev_B.U.tex` line 383). -/
abbrev cayleyTreeGraph (k : ℕ) : SimpleGraph (CayleyFreeGroup k) :=
  SimpleGraph.involutionCayleyTree (Fin (k + 1))

theorem isRegularOfDegree_cayleyTreeGraph (k : ℕ) :
    (cayleyTreeGraph k).IsRegularOfDegree (k + 1) := by
  simpa [Fintype.card_fin] using SimpleGraph.isRegularOfDegree_involutionCayleyTree
    (α := Fin (k + 1))

theorem isCayleyTree_cayleyTreeGraph {k : ℕ} (hk : 1 ≤ k) :
    IsCayleyTree (cayleyTreeGraph k) k :=
  ⟨hk, SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1)),
    isRegularOfDegree_cayleyTreeGraph k⟩

/-- The normal subgroup $G_k^{(2)} \trianglelefteq G_k$ of words of even length
(`Group.evenParitySubgroup (Fin (k + 1))`, `Abraev_B.U.tex` line 390). -/
noncomputable abbrev evenWordSubgroup (k : ℕ) : Subgroup (CayleyFreeGroup k) :=
  Group.evenParitySubgroup (Fin (k + 1))

theorem evenWordSubgroup_adj_xor (k : ℕ) {u v : CayleyFreeGroup k}
    (hadj : (cayleyTreeGraph k).Adj u v) :
    u ∈ evenWordSubgroup k ↔ v ∉ evenWordSubgroup k := by
  obtain ⟨i, rfl⟩ := SimpleGraph.involutionCayleyTree_adj.mp hadj
  have hiff := Group.not_mem_evenParitySubgroup_mul_involutionGen_iff u i
  exact ⟨fun hu hv ↦ (hiff.mp hv) hu, fun hnot ↦ Classical.byContradiction fun hu ↦
    hnot (hiff.mpr hu)⟩

/-- **Definition 1 (`Abraev_B.U.tex` lines 385–387)**: a family of boundary fields
$h = \{h_x, x \in G_k\}$ is $\bar{G}_k$-periodic (for a subgroup $\bar{G}_k \le G_k$) if
$h_{y x} = h_x$ for all $x \in G_k$ and $y \in \bar{G}_k$. -/
def IsSubgroupPeriodicField {k q : ℕ} (H : Subgroup (CayleyFreeGroup k))
    (h : CayleyFreeGroup k → SpinState q → ℝ) : Prop :=
  ∀ (x : CayleyFreeGroup k) {y : CayleyFreeGroup k}, y ∈ H → h (y * x) = h x

/-- $G_k$-periodic boundary fields are precisely translation-invariant (constant) boundary fields
(`Abraev_B.U.tex` line 386). -/
theorem isSubgroupPeriodicField_top_iff_const {k q : ℕ}
    (h : CayleyFreeGroup k → SpinState q → ℝ) :
    IsSubgroupPeriodicField (⊤ : Subgroup (CayleyFreeGroup k)) h ↔
      IsConstantBoundaryField q h := by
  constructor
  · intro hper x y
    have hmem : x * y⁻¹ ∈ (⊤ : Subgroup (CayleyFreeGroup k)) := Subgroup.mem_top _
    have := hper y hmem
    simpa [mul_assoc] using this
  · intro hconst x y _
    exact hconst (y * x) x

/-- **Definition 2 (`Abraev_B.U.tex` lines 388–389)**: a splitting Gibbs measure $\mu$ on the
Cayley tree $\Gamma^k = (G_k, \mathrm{cayleyTreeGraph}\ k)$ rooted at `root` is $\bar{G}_k$-periodic
if it corresponds to a $\bar{G}_k$-periodic boundary field satisfying Equation (2) on
$G_k \setminus \{\mathrm{root}\}$. -/
def IsSubgroupPeriodicGibbsMeasure {k q : ℕ} (root : CayleyFreeGroup k) (J β : ℝ)
    (H : Subgroup (CayleyFreeGroup k))
    (μ : MeasureTheory.Measure (FullConfig (CayleyFreeGroup k) q)) : Prop :=
  ∃ h : CayleyFreeGroup k → SpinState q → ℝ,
    IsSubgroupPeriodicField H h ∧
    SatisfiesBoundaryEqNeRoot (SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1)))
      q root (Real.exp (J * β)) h ∧
    IsSplittingGibbsMeasureNeRoot (SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1)))
      q root J β h μ

/-- The $G_k^{(2)}$-periodic boundary field alternating between `hVec` on even-length words
$x \in G_k^{(2)}$ and `lVec` on odd-length words $x \notin G_k^{(2)}$. -/
noncomputable def evenWordPeriodicField (k q : ℕ) (hVec lVec : SpinState q → ℝ) :
    CayleyFreeGroup k → SpinState q → ℝ := by
  classical
  exact fun x ↦ if x ∈ evenWordSubgroup k then hVec else lVec

theorem evenWordPeriodicField_isPeriodic (k q : ℕ) (hVec lVec : SpinState q → ℝ) :
    IsSubgroupPeriodicField (evenWordSubgroup k) (evenWordPeriodicField k q hVec lVec) := by
  classical
  intro x y hy
  dsimp only [evenWordPeriodicField]
  have hiff : y * x ∈ evenWordSubgroup k ↔ x ∈ evenWordSubgroup k :=
    (evenWordSubgroup k).mul_mem_cancel_left hy
  by_cases hx : x ∈ evenWordSubgroup k
  · simp [hx, hiff.mpr hx]
  · have hyx : y * x ∉ evenWordSubgroup k := fun h ↦ hx (hiff.mp h)
    simp [hx, hyx]

theorem evenWordPeriodicField_not_top_periodic (k q : ℕ) {hVec lVec : SpinState q → ℝ}
    (hne : hVec ≠ lVec) :
    ¬IsSubgroupPeriodicField (⊤ : Subgroup (CayleyFreeGroup k))
      (evenWordPeriodicField k q hVec lVec) := by
  classical
  rw [isSubgroupPeriodicField_top_iff_const]
  intro hconst
  have h1 : (1 : CayleyFreeGroup k) ∈ evenWordSubgroup k := (evenWordSubgroup k).one_mem
  let a₀ : CayleyFreeGroup k := Group.involutionGen ⟨0, Nat.succ_pos k⟩
  have ha0 : a₀ ∉ evenWordSubgroup k := by
    have hiff := Group.not_mem_evenParitySubgroup_mul_involutionGen_iff
      (1 : CayleyFreeGroup k) ⟨0, Nat.succ_pos k⟩
    rw [one_mul] at hiff
    exact fun hm ↦ (hiff.mp hm) h1
  have heq := hconst 1 a₀
  dsimp only [evenWordPeriodicField] at heq
  simp only [h1, ↓reduceIte, ha0] at heq
  exact hne heq

/-- When $a = d = 0$ (and hence $b = c = k$), System (6)
(`SolvesReducedTwoStateSystem θ 0 k k 0 h₂ l₂`) is equivalent to System (21)–(22):
$h_2 = k f(l_2, \theta)$ and $l_2 = k f(h_2, \theta)$ (`Abraev_B.U.tex` lines 391–407). -/
theorem evenPeriodic_regime_iff_eq22 (θ : ℝ) (k : ℕ) (h₂ l₂ : ℝ) :
    SolvesReducedTwoStateSystem θ 0 k k 0 h₂ l₂ ↔
      h₂ = (k : ℝ) * sosOneDimMap θ l₂ ∧ l₂ = (k : ℝ) * sosOneDimMap θ h₂ := by
  simp [solvesReducedTwoStateSystem_iff]

/-- Every solution of System (22) satisfies the iterated fixed-point equation
$h_2 = g(g(h_2)) = \psi(h_2)$ where $g(h) = k f(h, \theta)$ (`Abraev_B.U.tex` line 411). -/
theorem evenPeriodic_regime_implies_iterated {θ : ℝ} {k : ℕ} {h₂ l₂ : ℝ}
    (hsys : SolvesReducedTwoStateSystem θ 0 k k 0 h₂ l₂) :
    h₂ = (k : ℝ) * sosOneDimMap θ ((k : ℝ) * sosOneDimMap θ h₂) := by
  obtain ⟨hh, hl⟩ := (evenPeriodic_regime_iff_eq22 θ k h₂ l₂).mp hsys
  conv_lhs => rw [hh]
  rw [hl]

/-- For $0 < \theta < 1$, $g(h) = k f(h, \theta)$ is strictly increasing, so System (22) has only
translation-invariant solutions $h_2 = l_2$ (`Abraev_B.U.tex` line 413). -/
theorem evenPeriodic_regime_eq_components_of_lt_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {k : ℕ} (hk : 1 ≤ k) {h₂ l₂ : ℝ}
    (hsys : SolvesReducedTwoStateSystem θ 0 k k 0 h₂ l₂) :
    h₂ = l₂ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmono : StrictMono (fun x : ℝ ↦ (k : ℝ) * sosOneDimMap θ x) :=
    (strictMono_sosOneDimMap hθ₀ hθ₁).const_mul hk_pos
  obtain ⟨hh, hl⟩ := (evenPeriodic_regime_iff_eq22 θ k h₂ l₂).mp hsys
  rcases lt_trichotomy h₂ l₂ with hlt | rfl | hgt
  · have : (k : ℝ) * sosOneDimMap θ h₂ < (k : ℝ) * sosOneDimMap θ l₂ := hmono hlt
    linarith
  · rfl
  · have : (k : ℝ) * sosOneDimMap θ l₂ < (k : ℝ) * sosOneDimMap θ h₂ := hmono hgt
    linarith

/-- For $\theta > 1$, at the unique fixed point $h_2^* = g(h_2^*)$, the derivative of $g \circ g$
satisfies $(g \circ g)'(h_2^*) = (g'(h_2^*))^2 > 1 \iff g'(h_2^*) < -1$ (`Abraev_B.U.tex`
lines 415–417). -/
theorem iterated_tiMap_deriv_gt_one_iff {θ : ℝ} (hθ : 1 < θ) {k : ℕ} (hk : 1 ≤ k)
    {h_star : ℝ} (hfix : h_star = (k : ℝ) * sosOneDimMap θ h_star) :
    1 < ((k : ℝ) * sosOneDimDeriv θ ((k : ℝ) * sosOneDimMap θ h_star)) *
        ((k : ℝ) * sosOneDimDeriv θ h_star) ↔
      (k : ℝ) * sosOneDimDeriv θ h_star < -1 := by
  rw [← hfix]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hderiv_neg : (k : ℝ) * sosOneDimDeriv θ h_star < 0 := by
    have hneg : sosOneDimDeriv θ h_star < 0 := by
      rw [sosOneDimDeriv_def]
      have hθ₀ : 0 < θ := lt_trans zero_lt_one hθ
      have hnum : -(Real.exp h_star * (θ ^ 2 - 1)) < 0 := by
        have : 0 < θ ^ 2 - 1 := by nlinarith
        nlinarith [Real.exp_pos h_star]
      have hden : 0 < (Real.exp h_star + 2 * θ) * (θ ^ 2 + θ * Real.exp h_star + 1) := by positivity
      exact div_neg_of_neg_of_pos hnum hden
    nlinarith
  set D := (k : ℝ) * sosOneDimDeriv θ h_star
  constructor
  · intro hsq
    nlinarith
  · intro hlt
    nlinarith

/-- For $\theta > 1$, if $g'(h_2^*) < -1$ at the unique fixed point $h_2^* = g(h_2^*)$, then
System (22) admits at least three distinct solutions (`Abraev_B.U.tex` line 418, recovering
Proposition 4.3 of Rozikov–Suhov 2006). -/
theorem exists_three_solutions_eq22_of_deriv_lt_neg_one {θ : ℝ} (hθ : 1 < θ) {k : ℕ} (hk : 1 ≤ k)
    {h_star : ℝ} (hfix : h_star = (k : ℝ) * sosOneDimMap θ h_star)
    (hderiv : (k : ℝ) * sosOneDimDeriv θ h_star < -1) :
    ∃ p₁ p₂ p₃ : ℝ × ℝ,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      SolvesReducedTwoStateSystem θ 0 k k 0 p₁.1 p₁.2 ∧
      SolvesReducedTwoStateSystem θ 0 k k 0 p₂.1 p₂.2 ∧
      SolvesReducedTwoStateSystem θ 0 k k 0 p₃.1 p₃.2 := by
  have hθ₀ : 0 < θ := lt_trans zero_lt_one hθ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun x ↦ (k : ℝ) * sosOneDimMap θ x
  let G : ℝ → ℝ := fun x ↦ g (g x)
  let G' : ℝ → ℝ := fun x ↦ ((k : ℝ) * sosOneDimDeriv θ (g x)) * ((k : ℝ) * sosOneDimDeriv θ x)
  have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g ((k : ℝ) * sosOneDimDeriv θ x) x := fun x ↦
    (hasDerivAt_sosOneDimMap hθ₀ x).const_mul (k : ℝ)
  have hG_hasDeriv : ∀ x : ℝ, HasDerivAt G (G' x) x := fun x ↦
    (hg_hasDeriv (g x)).comp x (hg_hasDeriv x)
  have hg_cont : Continuous g := continuous_const.mul (continuous_sosOneDimMap hθ₀)
  have hG_cont : Continuous G := hg_cont.comp hg_cont
  have hG_bound : ∀ x : ℝ, |G x| ≤ (k : ℝ) * sosOneDimBound θ := by
    intro x
    dsimp only [G, g]
    rw [abs_mul, abs_of_pos hk_pos]
    exact mul_le_mul_of_nonneg_left (abs_sosOneDimMap_le_sosOneDimBound hθ₀ _) (le_of_lt hk_pos)
  have hG_fix : G h_star = h_star := by
    dsimp only [G, g]
    rw [← hfix, ← hfix]
  have hG_deriv : 1 < G' h_star := by
    dsimp only [G', g]
    exact (iterated_tiMap_deriv_gt_one_iff hθ hk hfix).mpr hderiv
  obtain ⟨x₃, x₁, h12, h23, hG3, hG1⟩ :=
    exists_three_fixedPoints_of_deriv_gt_one hG_cont hG_bound hG_fix (hG_hasDeriv h_star) hG_deriv
  refine ⟨(x₁, g x₁), (h_star, g h_star), (x₃, g x₃), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; exact ne_of_lt h12 (congrArg Prod.fst heq)
  · intro heq; exact ne_of_lt (lt_trans h12 h23) (congrArg Prod.fst heq)
  · intro heq; exact ne_of_lt h23 (congrArg Prod.fst heq)
  · exact (evenPeriodic_regime_iff_eq22 θ k x₁ (g x₁)).mpr ⟨hG1.symm, rfl⟩
  · exact (evenPeriodic_regime_iff_eq22 θ k h_star (g h_star)).mpr ⟨hG_fix.symm, rfl⟩
  · exact (evenPeriodic_regime_iff_eq22 θ k x₃ (g x₃)).mpr ⟨hG3.symm, rfl⟩

/-- The $G_k^{(2)}$-periodic reduced boundary field on $G_k$ taking $(0, h_2, 0)$ on even-length
words and $(0, l_2, 0)$ on odd-length words. -/
noncomputable def evenWordReducedField (k : ℕ) (h₂ l₂ : ℝ) :
    CayleyFreeGroup k → SpinState 2 → ℝ :=
  evenWordPeriodicField k 2
    (twoStateFieldExt (fun i : Fin 2 ↦ if i = 0 then 0 else h₂))
    (twoStateFieldExt (fun i : Fin 2 ↦ if i = 0 then 0 else l₂))

private theorem evenWord_non_root_odd_even {k : ℕ} (hk : 1 ≤ k) :
    ∃ u_odd u_even : CayleyFreeGroup k,
      u_odd ≠ 1 ∧ u_odd ∉ evenWordSubgroup k ∧
      u_even ≠ 1 ∧ u_even ∈ evenWordSubgroup k := by
  let i₀ : Fin (k + 1) := ⟨0, by omega⟩
  let i₁ : Fin (k + 1) := ⟨1, by omega⟩
  let u_odd : CayleyFreeGroup k := Group.involutionGen i₀
  let u_even : CayleyFreeGroup k := Group.involutionGen i₀ * Group.involutionGen i₁
  have hu_odd_notMem : u_odd ∉ evenWordSubgroup k := by
    have hiff := Group.not_mem_evenParitySubgroup_mul_involutionGen_iff
      (1 : CayleyFreeGroup k) i₀
    rw [one_mul] at hiff
    exact fun hm ↦ (hiff.mp hm) (evenWordSubgroup k).one_mem
  have hu_even_ne : u_even ≠ 1 := by
    intro heq
    have hmul := congrArg (fun g ↦ Group.involutionGen i₀ * g) heq
    dsimp only [u_even] at hmul
    rw [← mul_assoc, Group.involutionGen_sq, one_mul, mul_one] at hmul
    have hinj := congrArg Fin.val (Group.involutionGen_injective hmul.symm)
    simp [i₀, i₁] at hinj
  exact ⟨u_odd, u_even, Group.involutionGen_ne_one i₀, hu_odd_notMem, hu_even_ne,
    (Group.not_mem_evenParitySubgroup_mul_involutionGen_iff u_odd i₁).mpr hu_odd_notMem⟩

/-- On the Cayley tree $\Gamma^k$ ($k \ge 1$) rooted at $1 \in G_k$, `evenWordReducedField k h₂ l₂`
satisfies Equation (2) on $G_k \setminus \{1\}$ if and only if $(h_2, l_2)$ solves System (21)–(22)
(`Abraev_B.U.tex` lines 390–407). -/
theorem evenWordReducedField_satisfiesBoundaryEqNeRoot_iff {k : ℕ} (hk : 1 ≤ k)
    (θ h₂ l₂ : ℝ) :
    SatisfiesBoundaryEqNeRoot (SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))) 2 1 θ
        (evenWordReducedField k h₂ l₂) ↔
      SolvesReducedTwoStateSystem θ 0 k k 0 h₂ l₂ := by
  classical
  let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))
  have hred : ∀ u : CayleyFreeGroup k,
      reducedField (evenWordReducedField k h₂ l₂ u) =
        if u ∈ evenWordSubgroup k then (fun i : Fin 2 ↦ if i = 0 then 0 else h₂)
        else (fun i : Fin 2 ↦ if i = 0 then 0 else l₂) := by
    intro u
    dsimp only [evenWordReducedField, evenWordPeriodicField]
    split_ifs <;> simp
  rw [satisfiesBoundaryEqNeRoot_def, evenPeriodic_regime_iff_eq22]
  constructor
  · intro hsat
    obtain ⟨u_odd, u_even, hu_odd_ne, hu_odd_notMem, hu_even_ne, hu_even_mem⟩ :=
      evenWord_non_root_odd_even hk
    have hcard_even : (hTree.childrenFinset 1 u_even).card = k :=
      hTree.card_childrenFinset_ne_root (isRegularOfDegree_cayleyTreeGraph k) 1 hu_even_ne
    have hcard_odd : (hTree.childrenFinset 1 u_odd).card = k :=
      hTree.card_childrenFinset_ne_root (isRegularOfDegree_cayleyTreeGraph k) 1 hu_odd_ne
    have heq_even := congrFun (hsat u_even hu_even_ne) 1
    rw [hred u_even] at heq_even
    simp only [hu_even_mem, ↓reduceIte, Finset.sum_apply] at heq_even
    have hchildren_even : ∀ y ∈ hTree.childrenFinset 1 u_even,
        sosStepMap 2 θ (reducedField (evenWordReducedField k h₂ l₂ y)) 1 =
          sosOneDimMap θ l₂ := by
      intro y hy
      have hy_notMem := (evenWordSubgroup_adj_xor k ((hTree.mem_childrenFinset_iff).mp hy).adj).mp
        hu_even_mem
      rw [hred y]
      simp only [hy_notMem, ↓reduceIte, sosStepMap_two_zero_second]
    rw [Finset.sum_congr rfl hchildren_even, Finset.sum_const, hcard_even, nsmul_eq_mul]
      at heq_even
    simp only [one_ne_zero, ↓reduceIte] at heq_even
    have heq_odd := congrFun (hsat u_odd hu_odd_ne) 1
    rw [hred u_odd] at heq_odd
    simp only [hu_odd_notMem, ↓reduceIte, Finset.sum_apply] at heq_odd
    have hchildren_odd : ∀ y ∈ hTree.childrenFinset 1 u_odd,
        sosStepMap 2 θ (reducedField (evenWordReducedField k h₂ l₂ y)) 1 =
          sosOneDimMap θ h₂ := by
      intro y hy
      have hadj := ((hTree.mem_childrenFinset_iff).mp hy).adj
      have hy_mem : y ∈ evenWordSubgroup k :=
        Classical.byContradiction fun hn ↦ hu_odd_notMem ((evenWordSubgroup_adj_xor k hadj).mpr hn)
      rw [hred y]
      simp only [hy_mem, ↓reduceIte, sosStepMap_two_zero_second]
    rw [Finset.sum_congr rfl hchildren_odd, Finset.sum_const, hcard_odd, nsmul_eq_mul]
      at heq_odd
    simp only [one_ne_zero, ↓reduceIte] at heq_odd
    exact ⟨heq_even, heq_odd⟩
  · rintro ⟨hh, hl⟩ x hx
    have hcard : (hTree.childrenFinset 1 x).card = k :=
      hTree.card_childrenFinset_ne_root (isRegularOfDegree_cayleyTreeGraph k) 1 hx
    rw [hred x]
    by_cases hx_mem : x ∈ evenWordSubgroup k
    · simp only [hx_mem, ↓reduceIte]
      have hch : ∀ y ∈ hTree.childrenFinset 1 x,
          sosStepMap 2 θ (reducedField (evenWordReducedField k h₂ l₂ y)) =
            sosStepMap 2 θ (fun i : Fin 2 ↦ if i = 0 then 0 else l₂) := by
        intro y hy
        have hy_not := (evenWordSubgroup_adj_xor k ((hTree.mem_childrenFinset_iff).mp hy).adj).mp
          hx_mem
        rw [hred y]
        simp only [hy_not, ↓reduceIte]
      rw [Finset.sum_congr rfl hch, Finset.sum_const, hcard]
      funext i
      match i with
      | 0 => simp [sosStepMap_two_zero_first]
      | 1 => simp [sosStepMap_two_zero_second, nsmul_eq_mul, hh]
    · simp only [hx_mem, ↓reduceIte]
      have hch : ∀ y ∈ hTree.childrenFinset 1 x,
          sosStepMap 2 θ (reducedField (evenWordReducedField k h₂ l₂ y)) =
            sosStepMap 2 θ (fun i : Fin 2 ↦ if i = 0 then 0 else h₂) := by
        intro y hy
        have hadj := ((hTree.mem_childrenFinset_iff).mp hy).adj
        have hy_mem : y ∈ evenWordSubgroup k :=
          Classical.byContradiction fun hn ↦ hx_mem ((evenWordSubgroup_adj_xor k hadj).mpr hn)
        rw [hred y]
        simp only [hy_mem, ↓reduceIte]
      rw [Finset.sum_congr rfl hch, Finset.sum_const, hcard]
      funext i
      match i with
      | 0 => simp [sosStepMap_two_zero_first]
      | 1 => simp [sosStepMap_two_zero_second, nsmul_eq_mul, hl]

/-- For $\theta = e^{J\beta} > 1$ and $k \ge 1$, if $g'(h_2^*) < -1$ at the fixed point
$h_2^* = k f(h_2^*, \theta)$, there exist at least three pairwise distinct $G_k^{(2)}$-periodic
splitting Gibbs measures on $\Gamma^k$ (`Abraev_B.U.tex` lines 414–418). -/
theorem exists_three_evenWordPeriodic_gibbsMeasures {k : ℕ} (hk : 1 ≤ k) (J β : ℝ)
    (hθ : 1 < Real.exp (J * β)) {h_star : ℝ}
    (hfix : h_star = (k : ℝ) * sosOneDimMap (Real.exp (J * β)) h_star)
    (hderiv : (k : ℝ) * sosOneDimDeriv (Real.exp (J * β)) h_star < -1) :
    ∃ μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig (CayleyFreeGroup k) 2),
      IsSubgroupPeriodicGibbsMeasure 1 J β (evenWordSubgroup k) μ₁ ∧
      IsSubgroupPeriodicGibbsMeasure 1 J β (evenWordSubgroup k) μ₂ ∧
      IsSubgroupPeriodicGibbsMeasure 1 J β (evenWordSubgroup k) μ₃ ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  classical
  let θ := Real.exp (J * β)
  let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))
  obtain ⟨p₁, p₂, p₃, hne12, hne13, hne23, hs1, hs2, hs3⟩ :=
    exists_three_solutions_eq22_of_deriv_lt_neg_one hθ hk hfix hderiv
  let mkField : ℝ × ℝ → CayleyFreeGroup k → SpinState 2 → ℝ :=
    fun p ↦ evenWordReducedField k p.1 p.2
  have hnorm : ∀ p : ℝ × ℝ, ∀ x : CayleyFreeGroup k, x ≠ 1 →
      mkField p x (Fin.last 2) = 0 := by
    intro p x _
    dsimp only [mkField, evenWordReducedField, evenWordPeriodicField]
    split_ifs <;> exact twoStateFieldExt_last _
  have hper : ∀ p : ℝ × ℝ, IsSubgroupPeriodicField (evenWordSubgroup k) (mkField p) :=
    fun p ↦ evenWordPeriodicField_isPeriodic k 2 _ _
  have hsat₁ := (evenWordReducedField_satisfiesBoundaryEqNeRoot_iff hk θ p₁.1 p₁.2).mpr hs1
  have hsat₂ := (evenWordReducedField_satisfiesBoundaryEqNeRoot_iff hk θ p₂.1 p₂.2).mpr hs2
  have hsat₃ := (evenWordReducedField_satisfiesBoundaryEqNeRoot_iff hk θ p₃.1 p₃.2).mpr hs3
  have hinj : ∀ {q₁ q₂ : ℝ × ℝ},
      SatisfiesBoundaryEqNeRoot hTree 2 1 θ (mkField q₁) →
      SatisfiesBoundaryEqNeRoot hTree 2 1 θ (mkField q₂) →
      splittingGibbsMeasureNeRoot hTree 2 1 J β (mkField q₁) =
        splittingGibbsMeasureNeRoot hTree 2 1 J β (mkField q₂) →
      q₁ = q₂ := by
    intro q₁ q₂ hsq₁ hsq₂ hμ
    obtain ⟨u_odd, u_even, hu_odd_ne, hu_odd_notMem, hu_even_ne, hu_even_mem⟩ :=
      evenWord_non_root_odd_even hk
    have heq_even := congrFun (congrArg reducedField
      (splittingGibbsMeasureNeRoot_injective hTree 2 1 J β hsq₁ hsq₂ (hnorm q₁) (hnorm q₂)
        hμ hu_even_ne)) 1
    have heq_odd := congrFun (congrArg reducedField
      (splittingGibbsMeasureNeRoot_injective hTree 2 1 J β hsq₁ hsq₂ (hnorm q₁) (hnorm q₂)
        hμ hu_odd_ne)) 1
    dsimp only [mkField, evenWordReducedField, evenWordPeriodicField] at heq_even heq_odd
    simp only [hu_even_mem, ↓reduceIte, reducedField_twoStateFieldExt, one_ne_zero] at heq_even
    simp only [hu_odd_notMem, ↓reduceIte, reducedField_twoStateFieldExt, one_ne_zero] at heq_odd
    exact Prod.ext heq_even heq_odd
  refine ⟨splittingGibbsMeasureNeRoot hTree 2 1 J β (mkField p₁),
    splittingGibbsMeasureNeRoot hTree 2 1 J β (mkField p₂),
    splittingGibbsMeasureNeRoot hTree 2 1 J β (mkField p₃),
    ⟨mkField p₁, hper p₁, hsat₁,
      isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hTree 2 1 J β _ hsat₁⟩,
    ⟨mkField p₂, hper p₂, hsat₂,
      isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hTree 2 1 J β _ hsat₂⟩,
    ⟨mkField p₃, hper p₃, hsat₃,
      isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hTree 2 1 J β _ hsat₃⟩,
    fun hμ ↦ hne12 (hinj hsat₁ hsat₂ hμ),
    fun hμ ↦ hne13 (hinj hsat₁ hsat₃ hμ),
    fun hμ ↦ hne23 (hinj hsat₂ hsat₃ hμ)⟩

/-- For $k \ge 1$ and $\theta = e^{J\beta}$, if $k f'(h_2^*, \theta) > 1$ at a fixed point
$h_2^* = k f(h_2^*, \theta)$, there exist at least three pairwise distinct translation-invariant
($G_k$-periodic) splitting Gibbs measures on $\Gamma^k$ (`Abraev_B.U.tex` lines 375–379). -/
theorem exists_three_translationInvariant_gibbsMeasures {k : ℕ} (hk : 1 ≤ k) (J β : ℝ)
    {h_star : ℝ} (hfix : h_star = (k : ℝ) * sosOneDimMap (Real.exp (J * β)) h_star)
    (hderiv : 1 < (k : ℝ) * sosOneDimDeriv (Real.exp (J * β)) h_star) :
    ∃ μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig (CayleyFreeGroup k) 2),
      IsSubgroupPeriodicGibbsMeasure 1 J β ⊤ μ₁ ∧
      IsSubgroupPeriodicGibbsMeasure 1 J β ⊤ μ₂ ∧
      IsSubgroupPeriodicGibbsMeasure 1 J β ⊤ μ₃ ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  classical
  let θ := Real.exp (J * β)
  let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))
  obtain ⟨x₁, x₂, x₃, h12, h23, hf1, hf2, hf3⟩ :=
    exists_three_solutions_eq20_of_deriv_gt_one (Real.exp_pos (J * β)) hk hfix hderiv
  let mkConst : ℝ → CayleyFreeGroup k → SpinState 2 → ℝ :=
    fun x _ ↦ twoStateFieldExt (fun i : Fin 2 ↦ if i = 0 then 0 else x)
  have heq_even : ∀ x : ℝ, mkConst x = evenWordReducedField k x x := by
    intro x
    funext u
    dsimp only [mkConst, evenWordReducedField, evenWordPeriodicField]
    split_ifs <;> rfl
  have hper : ∀ x : ℝ, IsSubgroupPeriodicField (⊤ : Subgroup (CayleyFreeGroup k)) (mkConst x) :=
    fun x ↦ (isSubgroupPeriodicField_top_iff_const _).mpr fun _ _ ↦ rfl
  have hsat : ∀ x : ℝ, x = (k : ℝ) * sosOneDimMap θ x →
      SatisfiesBoundaryEqNeRoot hTree 2 1 θ (mkConst x) := by
    intro x hx
    rw [heq_even x]
    exact (evenWordReducedField_satisfiesBoundaryEqNeRoot_iff hk θ x x).mpr
      ((evenPeriodic_regime_iff_eq22 θ k x x).mpr ⟨hx, hx⟩)
  have hnorm : ∀ x : ℝ, ∀ u : CayleyFreeGroup k, u ≠ 1 → mkConst x u (Fin.last 2) = 0 :=
    fun _ _ _ ↦ twoStateFieldExt_last _
  have hinj : ∀ {y₁ y₂ : ℝ},
      SatisfiesBoundaryEqNeRoot hTree 2 1 θ (mkConst y₁) →
      SatisfiesBoundaryEqNeRoot hTree 2 1 θ (mkConst y₂) →
      splittingGibbsMeasureNeRoot hTree 2 1 J β (mkConst y₁) =
        splittingGibbsMeasureNeRoot hTree 2 1 J β (mkConst y₂) →
      y₁ = y₂ := by
    intro y₁ y₂ hs₁ hs₂ hμ
    let u₀ : CayleyFreeGroup k := Group.involutionGen ⟨0, by omega⟩
    have hu₀_ne : u₀ ≠ 1 := Group.involutionGen_ne_one _
    have heq := congrFun (congrArg reducedField
      (splittingGibbsMeasureNeRoot_injective hTree 2 1 J β hs₁ hs₂ (hnorm y₁) (hnorm y₂)
        hμ hu₀_ne)) 1
    simpa [mkConst, reducedField_twoStateFieldExt] using heq
  have hs1 := hsat x₁ hf1
  have hs2 := hsat x₂ hf2
  have hs3 := hsat x₃ hf3
  refine ⟨splittingGibbsMeasureNeRoot hTree 2 1 J β (mkConst x₁),
    splittingGibbsMeasureNeRoot hTree 2 1 J β (mkConst x₂),
    splittingGibbsMeasureNeRoot hTree 2 1 J β (mkConst x₃),
    ⟨mkConst x₁, hper x₁, hs1,
      isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hTree 2 1 J β _ hs1⟩,
    ⟨mkConst x₂, hper x₂, hs2,
      isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hTree 2 1 J β _ hs2⟩,
    ⟨mkConst x₃, hper x₃, hs3,
      isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hTree 2 1 J β _ hs3⟩,
    fun hμ ↦ ne_of_lt h12 (hinj hs1 hs2 hμ),
    fun hμ ↦ ne_of_lt (lt_trans h12 h23) (hinj hs1 hs3 hμ),
    fun hμ ↦ ne_of_lt h23 (hinj hs2 hs3 hμ)⟩

private def shiftFieldLast {V : Type*} {m : ℕ} (h : V → SpinState m → ℝ) :
    V → SpinState m → ℝ :=
  fun x s ↦ h x s - h x (Fin.last m)

private theorem reducedField_shiftFieldLast {V : Type*} {m : ℕ} (h : V → SpinState m → ℝ)
    (x : V) :
    reducedField (shiftFieldLast h x) = reducedField (h x) := by
  funext i; simp [reducedField_def, shiftFieldLast]

private theorem boltzmannWeight_shiftFieldLast {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (m : ℕ) (root : V) (J β : ℝ) (h : V → SpinState m → ℝ) {n : ℕ}
    (σ : BallConfig hG m root n) :
    boltzmannWeight hG m root J β (shiftFieldLast h) σ =
      Real.exp (-∑ x : {x : V // x ∈ hG.sphereFinset root n}, h x.1 (Fin.last m)) *
        boltzmannWeight hG m root J β h σ := by
  simp only [boltzmannWeight_def, shiftFieldLast, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  rw [← Real.exp_add]; congr 1; ring

private theorem finiteVolumeGibbsMeasure_shiftFieldLast {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) (m : ℕ) (root : V) (J β : ℝ)
    (h : V → SpinState m → ℝ) (n : ℕ) :
    finiteVolumeGibbsMeasure hG m root J β (shiftFieldLast h) n =
      finiteVolumeGibbsMeasure hG m root J β h n := by
  classical
  have hZ : partitionFunction hG m root J β (shiftFieldLast h) n =
      Real.exp (-∑ x : {x : V // x ∈ hG.sphereFinset root n}, h x.1 (Fin.last m)) *
        partitionFunction hG m root J β h n := by
    rw [partitionFunction_def, partitionFunction_def]
    simp_rw [boltzmannWeight_shiftFieldLast]
    rw [← Finset.mul_sum]
  have hpmf : finiteVolumeGibbsPMF hG m root J β (shiftFieldLast h) n =
      finiteVolumeGibbsPMF hG m root J β h n := by
    ext σ; simp only [finiteVolumeGibbsPMF_apply]; congr 1
    rw [boltzmannWeight_shiftFieldLast, hZ]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  rw [finiteVolumeGibbsMeasure_def, finiteVolumeGibbsMeasure_def, hpmf]

private theorem isSplittingGibbsMeasureNeRoot_shiftFieldLast_iff {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) (m : ℕ) (root : V) (J β : ℝ)
    (h : V → SpinState m → ℝ) (μ : MeasureTheory.Measure (FullConfig V m)) :
    IsSplittingGibbsMeasureNeRoot hG m root J β (shiftFieldLast h) μ ↔
      IsSplittingGibbsMeasureNeRoot hG m root J β h μ := by
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨h1, fun n hn ↦ by rw [h2 n hn, finiteVolumeGibbsMeasure_shiftFieldLast]⟩

/-- Any normalized boundary field satisfying Equation (2) on $G_k \setminus \{1\}$ that takes
distinct values at two non-root vertices induces a non-translation-invariant splitting Gibbs measure
(not $G_k$-periodic). -/
theorem not_isSubgroupPeriodicGibbsMeasure_top_of_ne_ne_root {k : ℕ} (J β : ℝ)
    {h_field : CayleyFreeGroup k → SpinState 2 → ℝ}
    (hsat : SatisfiesBoundaryEqNeRoot (SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1)))
      2 1 (Real.exp (J * β)) h_field)
    (hnorm : ∀ x : CayleyFreeGroup k, x ≠ 1 → h_field x (Fin.last 2) = 0)
    {xH xL : CayleyFreeGroup k} (hxH : xH ≠ 1) (hxL : xL ≠ 1)
    (hne : h_field xH ≠ h_field xL) :
    ¬IsSubgroupPeriodicGibbsMeasure 1 J β ⊤
      (splittingGibbsMeasureNeRoot (SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1)))
        2 1 J β h_field) := by
  let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))
  rintro ⟨h', hper', hsat', hsgm'⟩
  let h'' := shiftFieldLast h'
  have hper'' : IsSubgroupPeriodicField ⊤ h'' := by
    intro x y hy; funext s; simp only [h'', shiftFieldLast]; rw [hper' x hy]
  have hsat'' : SatisfiesBoundaryEqNeRoot hTree 2 1 (Real.exp (J * β)) h'' := by
    dsimp only [hTree, h'']
    simpa only [satisfiesBoundaryEqNeRoot_def, reducedField_shiftFieldLast] using hsat'
  have hsgm'' : IsSplittingGibbsMeasureNeRoot hTree 2 1 J β h''
      (splittingGibbsMeasureNeRoot hTree 2 1 J β h_field) :=
    (isSplittingGibbsMeasureNeRoot_shiftFieldLast_iff hTree 2 1 J β h' _).mpr hsgm'
  have hμ_eq : splittingGibbsMeasureNeRoot hTree 2 1 J β h'' =
      splittingGibbsMeasureNeRoot hTree 2 1 J β h_field :=
    (existsUnique_splittingGibbsMeasureNeRoot hTree 2 1 J β h'' hsat'').unique
      (isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hTree 2 1 J β h'' hsat'') hsgm''
  have hnorm'' : ∀ x : CayleyFreeGroup k, x ≠ 1 → h'' x (Fin.last 2) = 0 :=
    fun x _ ↦ sub_self _
  have hH_eq := splittingGibbsMeasureNeRoot_injective hTree 2 1 J β hsat'' hsat hnorm'' hnorm
    hμ_eq hxH
  have hL_eq := splittingGibbsMeasureNeRoot_injective hTree 2 1 J β hsat'' hsat hnorm'' hnorm
    hμ_eq hxL
  have hconst := (isSubgroupPeriodicField_top_iff_const h'').mp hper''
  exact hne (hH_eq.symm.trans ((hconst xH xL).trans hL_eq))

end PeriodicRegime

/-! ### Non-Translation-Invariant Regime ($a = c + 2, d = b + 2$, Equation (23)) -/

section NonTranslationInvariantRegime

/-- Equivalence between System (6) at $a = c + 2, d = b + 2$ and System (23)
(`Abraev_B.U.tex` lines 421–429). -/
theorem eq23_iff_solvesReducedTwoStateSystem (θ : ℝ) (c b : ℕ) (h₂ l₂ : ℝ) :
    SolvesReducedTwoStateSystem θ (c + 2) b c (b + 2) h₂ l₂ ↔
      h₂ = ((c : ℝ) + 2) * sosOneDimMap θ h₂ + (b : ℝ) * sosOneDimMap θ l₂ ∧
        l₂ = (c : ℝ) * sosOneDimMap θ h₂ + ((b : ℝ) + 2) * sosOneDimMap θ l₂ := by
  simp [solvesReducedTwoStateSystem_iff, Nat.cast_add]

/-- When $h_2 = 2 f(h_2, \theta)$ and $l_2 = 2 f(l_2, \theta)$ simultaneously hold, System (23)
reduces to $c f(h_2, \theta) + b f(l_2, \theta) = 0$ (the regime of Rahmatullaev–Abraev 2020,
`Abraev_B.U.tex` line 430). -/
theorem eq23_abrayev2020_specialization {θ : ℝ} {c b : ℕ} {h₂ l₂ : ℝ}
    (hh_two : h₂ = 2 * sosOneDimMap θ h₂) (hl_two : l₂ = 2 * sosOneDimMap θ l₂) :
    SolvesReducedTwoStateSystem θ (c + 2) b c (b + 2) h₂ l₂ ↔
      (c : ℝ) * sosOneDimMap θ h₂ + (b : ℝ) * sosOneDimMap θ l₂ = 0 := by
  rw [eq23_iff_solvesReducedTwoStateSystem]
  constructor
  · rintro ⟨hh, _⟩
    linarith
  · intro hzero
    refine ⟨by linarith, by linarith⟩

/-- Helper polynomial equation satisfied by $u = \exp(x)$ whenever $x = 2 f(x, 1 / 10)$. -/
theorem two_mul_sosOneDimMap_one_tenth_poly {x : ℝ}
    (heq : x = 2 * sosOneDimMap (1 / 10) x) :
    (Real.exp x + 1 / 5) ^ 2 - Real.exp x * (101 / 100 + 1 / 10 * Real.exp x) ^ 2 = 0 := by
  rw [sosOneDimMap_def] at heq
  have hlog : Real.log (((Real.exp x + 2 * (1 / 10)) /
      ((1 / 10) ^ 2 + (1 / 10) * Real.exp x + 1)) ^ 2) = Real.log (Real.exp x) := by
    rw [Real.log_pow, Real.log_exp]
    norm_num
    linarith
  have harg_pos : 0 < ((Real.exp x + 2 * (1 / 10)) /
      ((1 / 10) ^ 2 + (1 / 10) * Real.exp x + 1)) ^ 2 := by
    have hnum : 0 < Real.exp x + 2 * (1 / 10) := by positivity
    have hden : 0 < (1 / 10 : ℝ) ^ 2 + (1 / 10) * Real.exp x + 1 := by positivity
    exact sq_pos_of_pos (div_pos hnum hden)
  have harg_eq : ((Real.exp x + 2 * (1 / 10)) /
      ((1 / 10) ^ 2 + (1 / 10) * Real.exp x + 1)) ^ 2 = Real.exp x :=
    Real.log_injOn_pos harg_pos (Real.exp_pos x) hlog
  have hden_ne : ((1 / 10 : ℝ) ^ 2 + (1 / 10) * Real.exp x + 1) ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  rw [div_pow, div_eq_iff hden_ne] at harg_eq
  linarith

/-- No pair $(u, v)$ of positive reciprocals ($u \cdot v = 1$) can simultaneously solve the
polynomial equation $(t + 1/5)^2 - t (101/100 + t/10)^2 = 0$. -/
theorem no_reciprocal_roots_one_tenth_poly {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u * v = 1)
    (hpu : (u + 1 / 5) ^ 2 - u * (101 / 100 + 1 / 10 * u) ^ 2 = 0)
    (hpv : (v + 1 / 5) ^ 2 - v * (101 / 100 + 1 / 10 * v) ^ 2 = 0) : False := by
  suffices hmain : ∀ a b : ℝ, 1 ≤ a → 0 < b → a * b = 1 →
      (a + 1 / 5) ^ 2 - a * (101 / 100 + 1 / 10 * a) ^ 2 = 0 →
      (b + 1 / 5) ^ 2 - b * (101 / 100 + 1 / 10 * b) ^ 2 = 0 → False by
    by_cases hu1 : 1 ≤ u
    · exact hmain u v hu1 hv huv hpu hpv
    · push Not at hu1
      have hv1 : 1 ≤ v := by nlinarith
      exact hmain v u hv1 hu (by linarith) hpv hpu
  intro a b ha1 hb0 hab hpa hpb
  by_cases ha79 : a ≤ 79
  · have hid : (a + 1 / 5) ^ 2 - a * (101 / 100 + 1 / 10 * a) ^ 2 =
        (a - 1) * (a * (197 / 250 - 1 / 100 * a) + 1679 / 10000) + 2079 / 10000 := by ring
    have h1 : 0 ≤ a - 1 := by linarith
    have h2 : 0 ≤ a * (197 / 250 - 1 / 100 * a) + 1679 / 10000 := by nlinarith
    nlinarith
  · push Not at ha79
    have hb_lt : b < 1 / 79 := by nlinarith
    have hb_sq : (1 / 25 : ℝ) < (b + 1 / 5) ^ 2 := by nlinarith
    have hb_rhs : b * (101 / 100 + 1 / 10 * b) ^ 2 < 1 / 25 := by nlinarith
    linarith

/-- Any fixed point $x = \psi(x)$ at $c = 1, b = 1, \theta = 1 / 10$ violates
$x = 2 f(x, 1 / 10)$, so it yields a solution outside the Rahmatullaev–Abraev 2020 locus. -/
theorem fixedPoint_eq23_ne_two_mul {x : ℝ} (hfix : psiMap (1 / 10) 3 1 1 3 x = x) :
    x ≠ 2 * sosOneDimMap (1 / 10) x := by
  intro htwo
  have hsol := (solvesReducedTwoStateSystem_iff_psiMap_fixedPoint
    (by decide : (1 : ℕ) ≠ 0) x (phiMap (1 / 10) 3 1 1 3 x)).mpr ⟨hfix, rfl⟩
  rw [show (3 : ℕ) = 1 + 2 from rfl, eq23_iff_solvesReducedTwoStateSystem] at hsol
  rcases hsol with ⟨hh, hl⟩
  norm_num at hh hl
  have hphi : phiMap (1 / 10) 3 1 1 3 x = -x := by linarith
  have hneg_two : -x = 2 * sosOneDimMap (1 / 10) (-x) := by
    rw [← hphi]
    linarith
  have huv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact no_reciprocal_roots_one_tenth_poly (Real.exp_pos x) (Real.exp_pos (-x)) huv
    (two_mul_sosOneDimMap_one_tenth_poly htwo)
    (two_mul_sosOneDimMap_one_tenth_poly hneg_two)

/-- For $b \ne 0$ and $c + b + 2 = k$, a solution $(h_2, l_2)$ of System (23) is
translation-invariant ($h_2 = l_2$) if and only if $h_2 = k f(h_2, \theta)$ solves Equation (20).
-/
theorem eq23_sol_ti_iff {θ : ℝ} {k c b : ℕ} (hcb : c + b + 2 = k) (hb : b ≠ 0) {h₂ l₂ : ℝ}
    (hsys : SolvesReducedTwoStateSystem θ (c + 2) b c (b + 2) h₂ l₂) :
    h₂ = l₂ ↔ h₂ = (k : ℝ) * sosOneDimMap θ h₂ := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hk_cast : (k : ℝ) = (c : ℝ) + (b : ℝ) + 2 := by exact_mod_cast hcb.symm
  rcases (eq23_iff_solvesReducedTwoStateSystem θ c b h₂ l₂).mp hsys with ⟨hh, hl⟩
  constructor
  · intro heq
    subst heq
    rw [hk_cast]
    linarith
  · intro hti
    rw [hk_cast] at hti
    have hfl : sosOneDimMap θ l₂ = sosOneDimMap θ h₂ :=
      mul_left_cancel₀ hb_ne (by linarith)
    linarith

/-- For System (23) ($a = c + 2, d = b + 2$, $b \ne 0$, $c + b + 2 = k$), the two-valued tree
labeling with `rootIsH = true` attains both `true` ($\bar{h}$) and `false` ($\bar{l}$) on
$V \setminus \{x^0\}$, including when $c = 0$. -/
theorem eq23_exists_non_root_both_labels {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {k c b : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (root : V)
    (hcb : c + b + 2 = k) (hb : b ≠ 0) :
    (∃ xH : V, xH ≠ root ∧ twoValuedTreeLabel hG root (c + 2) c true xH = true) ∧
      (∃ xL : V, xL ≠ root ∧ twoValuedTreeLabel hG root (c + 2) c true xL = false) := by
  classical
  have hroot_card : (hG.childrenFinset root root).card = k + 1 :=
    hG.card_childrenFinset_root hreg root
  let e := (hG.childrenFinset root root).equivFin
  have ha_le : c + 2 ≤ (hG.childrenFinset root root).card := by omega
  let xH := (e.symm (Fin.castLE ha_le ⟨0, Nat.succ_pos _⟩)).1
  have hxH_child : xH ∈ hG.childrenFinset root root :=
    (e.symm (Fin.castLE ha_le ⟨0, Nat.succ_pos _⟩)).2
  have hxH_ne : xH ≠ root := ((hG.mem_childrenFinset_iff).mp hxH_child).ne_root
  have hxH_lbl : twoValuedTreeLabel hG root (c + 2) c true xH = true := by
    rw [twoValuedTreeLabel_of_mem_childrenFinset hG root hxH_child]
    simp [xH, e, twoValuedTreeLabel_root]
  have hcard_false :
      ((hG.childrenFinset root xH).filter
        (fun y ↦ !(twoValuedTreeLabel hG root (c + 2) c true y = true))).card = b := by
    rw [card_childrenFinset_filter_not_twoValuedTreeLabel hG root hreg
      (by omega : (c + 2) + b = k) (by omega : c + (b + 2) = k) true hxH_ne, hxH_lbl]
    simp
  obtain ⟨xL, hxL_mem⟩ := Finset.card_pos.mp
    (by rw [hcard_false]; exact Nat.pos_of_ne_zero hb)
  rcases Finset.mem_filter.mp hxL_mem with ⟨hxL_child, hxL_lbl⟩
  have hxL_false : twoValuedTreeLabel hG root (c + 2) c true xL = false := by
    cases hlbl : twoValuedTreeLabel hG root (c + 2) c true xL <;> simp_all
  exact ⟨⟨xH, hxH_ne, hxH_lbl⟩,
    ⟨xL, ((hG.mem_childrenFinset_iff).mp hxL_child).ne_root, hxL_false⟩⟩

/-- For $b \ne 0$ and $c + b + 2 = k$, any solution $(h_2, l_2)$ of System (23) with $h_2 \ne l_2$
induces a non-translation-invariant splitting Gibbs measure $\mu_{h,l}$ on $\Gamma^k$. -/
theorem eq23_not_top_periodic_of_ne {k c b : ℕ} (J β : ℝ) (hcb : c + b + 2 = k) (hb : b ≠ 0)
    {h₂ l₂ : ℝ}
    (hsys : SolvesReducedTwoStateSystem (Real.exp (J * β)) (c + 2) b c (b + 2) h₂ l₂)
    (hne : h₂ ≠ l₂) :
    ¬IsSubgroupPeriodicGibbsMeasure 1 J β ⊤
      (muHL (SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))) 1 J β (c + 2) c true
        (fun i : Fin 2 ↦ if i = 0 then 0 else h₂)
        (fun i : Fin 2 ↦ if i = 0 then 0 else l₂)) := by
  let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))
  let hreg := isRegularOfDegree_cayleyTreeGraph k
  let hVec : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else h₂
  let lVec : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else l₂
  let h_field := twoValuedTreeField hTree 1 (Real.exp (J * β)) (c + 2) c true hVec lVec
  have hsol2 := (solvesTwoStateSystem_invariantSubspaceI_iff (Real.exp (J * β))
    (c + 2) b c (b + 2) h₂ l₂).mpr hsys
  have hsat := twoValuedTreeField_satisfiesBoundaryEq hTree 1 hreg
    (by omega : (c + 2) + b = k) (by omega : c + (b + 2) = k) true hsol2
  have hsat_ne : SatisfiesBoundaryEqNeRoot hTree 2 1 (Real.exp (J * β)) h_field :=
    fun x _ ↦ hsat x
  have hnorm : ∀ x : CayleyFreeGroup k, x ≠ 1 → h_field x (Fin.last 2) = 0 :=
    fun x _ ↦ twoValuedTreeField_last hTree 1 _ (c + 2) c true hVec lVec x
  obtain ⟨⟨xH, hxH_ne, hxH_lbl⟩, ⟨xL, hxL_ne, hxL_lbl⟩⟩ :=
    eq23_exists_non_root_both_labels hTree hreg 1 hcb hb
  have hne_field : h_field xH ≠ h_field xL := by
    intro heq
    have h1 := congrFun (congrArg reducedField heq) 1
    dsimp only [h_field] at h1
    rw [twoValuedTreeField_of_ne_root hTree 1 _ _ _ _ _ _ hxH_ne,
      twoValuedTreeField_of_ne_root hTree 1 _ _ _ _ _ _ hxL_ne] at h1
    simp only [hxH_lbl, ↓reduceIte, hxL_lbl, Bool.false_eq_true, reducedField_twoStateFieldExt,
      hVec, lVec, one_ne_zero] at h1
    exact hne h1
  rw [muHL_def, ← splittingGibbsMeasureNeRoot_eq_splittingGibbsMeasure hTree 2 1 J β h_field hsat]
  exact not_isSubgroupPeriodicGibbsMeasure_top_of_ne_ne_root J β hsat_ne hnorm
    hxH_ne hxL_ne hne_field

/-- Any equal-component solution $h_2 = l_2$ of System (23) ($c + b + 2 = k$) induces a
translation-invariant ($G_k$-periodic) splitting Gibbs measure $\mu_{h,l}$ on $\Gamma^k$. -/
theorem eq23_top_periodic_of_eq {k c b : ℕ} (J β : ℝ) (hcb : c + b + 2 = k) (rootIsH : Bool)
    {h₂ : ℝ}
    (hsys : SolvesReducedTwoStateSystem (Real.exp (J * β)) (c + 2) b c (b + 2) h₂ h₂) :
    IsSubgroupPeriodicGibbsMeasure 1 J β ⊤
      (muHL (SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))) 1 J β (c + 2) c rootIsH
        (fun i : Fin 2 ↦ if i = 0 then 0 else h₂)
        (fun i : Fin 2 ↦ if i = 0 then 0 else h₂)) := by
  classical
  let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))
  let hreg := isRegularOfDegree_cayleyTreeGraph k
  let θ := Real.exp (J * β)
  let hVec : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else h₂
  let mkConst : CayleyFreeGroup k → SpinState 2 → ℝ := fun _ ↦ twoStateFieldExt hVec
  have hti : h₂ = (k : ℝ) * sosOneDimMap θ h₂ := by
    have hk_cast : (k : ℝ) = (c : ℝ) + (b : ℝ) + 2 := by exact_mod_cast hcb.symm
    rcases (eq23_iff_solvesReducedTwoStateSystem θ c b h₂ h₂).mp hsys with ⟨hh, _⟩
    rw [hk_cast]
    linarith
  have hper : IsSubgroupPeriodicField ⊤ mkConst :=
    (isSubgroupPeriodicField_top_iff_const mkConst).mpr fun _ _ ↦ rfl
  have hsat_ne : SatisfiesBoundaryEqNeRoot hTree 2 1 θ mkConst := by
    intro x hx
    have hcard : (hTree.childrenFinset 1 x).card = k :=
      hTree.card_childrenFinset_ne_root hreg 1 hx
    simp only [mkConst, reducedField_twoStateFieldExt]
    rw [Finset.sum_const, hcard]
    funext i
    dsimp only [hVec]
    match i with
    | 0 => simp [sosStepMap_two_zero_first]
    | 1 =>
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Pi.smul_apply, nsmul_eq_mul,
        sosStepMap_two_zero_second]
      exact hti
  have hsol2 := (solvesTwoStateSystem_invariantSubspaceI_iff θ (c + 2) b c (b + 2) h₂ h₂).mpr hsys
  have hsgm := isSplittingGibbsMeasure_muHL hTree 1 hreg J β
    (by omega : (c + 2) + b = k) (by omega : c + (b + 2) = k) rootIsH hsol2
  refine ⟨mkConst, hper, hsat_ne, hsgm.1, fun n hn ↦ ?_⟩
  rw [hsgm.2 n]
  have hbw : ∀ τ : BallConfig hTree 2 1 n,
      boltzmannWeight hTree 2 1 J β
          (twoValuedTreeField hTree 1 θ (c + 2) c rootIsH hVec hVec) τ =
        boltzmannWeight hTree 2 1 J β mkConst τ := by
    intro τ
    rw [boltzmannWeight_def, boltzmannWeight_def]
    congr 2
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu1 : u.1 ≠ 1 := by
      intro heq
      have hlen := (hTree.mem_sphereFinset_iff).mp u.2
      rw [heq, (cayleyTreeGraph k).vertexLength_self] at hlen
      omega
    rw [twoValuedTreeField_of_ne_root hTree 1 _ _ _ _ _ _ hu1]
    simp [mkConst]
  have hpmf : finiteVolumeGibbsPMF hTree 2 1 J β
        (twoValuedTreeField hTree 1 θ (c + 2) c rootIsH hVec hVec) n =
      finiteVolumeGibbsPMF hTree 2 1 J β mkConst n := by
    ext τ
    simp only [finiteVolumeGibbsPMF_apply]
    rw [partitionFunction_def, partitionFunction_def]
    simp_rw [hbw]
  rw [finiteVolumeGibbsMeasure_def, finiteVolumeGibbsMeasure_def, hpmf]

/-- Sharp translation-invariance characterization for System (23) ($b \ne 0, c + b + 2 = k$):
$\mu_{h,l}$ is $G_k$-periodic (translation-invariant) if and only if $h_2 = l_2$. -/
theorem eq23_muHL_top_periodic_iff {k c b : ℕ} (J β : ℝ) (hcb : c + b + 2 = k) (hb : b ≠ 0)
    {h₂ l₂ : ℝ}
    (hsys : SolvesReducedTwoStateSystem (Real.exp (J * β)) (c + 2) b c (b + 2) h₂ l₂) :
    IsSubgroupPeriodicGibbsMeasure 1 J β ⊤
        (muHL (SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))) 1 J β (c + 2) c true
          (fun i : Fin 2 ↦ if i = 0 then 0 else h₂)
          (fun i : Fin 2 ↦ if i = 0 then 0 else l₂)) ↔
      h₂ = l₂ := by
  constructor
  · intro hper; by_contra hne
    exact eq23_not_top_periodic_of_ne J β hcb hb hsys hne hper
  · rintro rfl; exact eq23_top_periodic_of_eq J β hcb true hsys

/-- Under Theorem 1's hypotheses for System (23) ($a = c + 2, d = b + 2, b \ne 0, c + b + 2 = k$)
together with the non-TI condition $h_2^* \ne k f(h_2^*, e^{J\beta})$, $\Gamma^k$ admits at least
three pairwise distinct splitting Gibbs measures $\mu_1, \mu_2, \mu_3$ with $\mu_1$ genuinely
non-translation-invariant (`Abraev_B.U.tex` lines 420–434). -/
theorem theorem_eq23_new_non_translation_invariant_measures {k c b : ℕ} (hk : 1 ≤ k) (J β : ℝ)
    (hcb : c + b + 2 = k) (hb : b ≠ 0) {h₂_star : ℝ}
    (hfix : psiMap (Real.exp (J * β)) (c + 2) b c (b + 2) h₂_star = h₂_star)
    (hderiv : 1 < psiDeriv (Real.exp (J * β)) (c + 2) b c (b + 2) h₂_star)
    (hnonTI : h₂_star ≠ (k : ℝ) * sosOneDimMap (Real.exp (J * β)) h₂_star) :
    let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))
    ∃ (h₁ h₂ h₃ : CayleyFreeGroup k → SpinState 2 → ℝ)
      (μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig (CayleyFreeGroup k) 2)),
      IsSplittingGibbsMeasure hTree 2 1 J β h₁ μ₁ ∧
      IsSplittingGibbsMeasure hTree 2 1 J β h₂ μ₂ ∧
      IsSplittingGibbsMeasure hTree 2 1 J β h₃ μ₃ ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
      ¬IsSubgroupPeriodicGibbsMeasure 1 J β ⊤ μ₁ := by
  dsimp only
  let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))
  let hreg := (isCayleyTree_cayleyTreeGraph hk).2.2
  let θ := Real.exp (J * β)
  obtain ⟨h₂₁, h₂₂, h22_lt, h21_gt, hfix₁, hfix₂⟩ :=
    exists_three_fixedPoints_psiMap (Real.exp_pos (J * β)) hb hfix hderiv
  let mkSol {x : ℝ} (hx : psiMap θ (c + 2) b c (b + 2) x = x) :=
    (solvesReducedTwoStateSystem_iff_psiMap_fixedPoint hb x _).mpr ⟨hx, rfl⟩
  let vec : ℝ → Fin 2 → ℝ := fun x i ↦ if i = 0 then 0 else x
  let mkTwo {x : ℝ} (hx : psiMap θ (c + 2) b c (b + 2) x = x) :=
    (solvesTwoStateSystem_invariantSubspaceI_iff θ (c + 2) b c (b + 2) _ _).mpr (mkSol hx)
  let mkF (x : ℝ) := twoValuedTreeField hTree 1 θ (c + 2) c true
    (vec x) (vec (phiMap θ (c + 2) b c (b + 2) x))
  let mkM (x : ℝ) := muHL hTree 1 J β (c + 2) c true
    (vec x) (vec (phiMap θ (c + 2) b c (b + 2) x))
  have mkSgm {x : ℝ} (hx : psiMap θ (c + 2) b c (b + 2) x = x) :
      IsSplittingGibbsMeasure hTree 2 1 J β (mkF x) (mkM x) :=
    isSplittingGibbsMeasure_muHL hTree 1 hreg J β (by omega) (by omega) true (mkTwo hx)
  obtain ⟨hxH, hxL⟩ := eq23_exists_non_root_both_labels hTree hreg 1 hcb hb
  have mkNe {x y : ℝ} (hx : psiMap θ (c + 2) b c (b + 2) x = x)
      (hy : psiMap θ (c + 2) b c (b + 2) y = y) (hxy : x ≠ y) : mkM x ≠ mkM y := fun hμ ↦
    hxy (by simpa [vec] using congrFun (muHL_injective hTree 1 hreg J β (by omega) (by omega)
      true hxH hxL (mkTwo hx) (mkTwo hy) hμ).1 1)
  have hne_star := (eq23_sol_ti_iff hcb hb (mkSol hfix)).not.mpr hnonTI
  refine ⟨mkF h₂_star, mkF h₂₁, mkF h₂₂, mkM h₂_star, mkM h₂₁, mkM h₂₂,
    mkSgm hfix, mkSgm hfix₁, mkSgm hfix₂, mkNe hfix hfix₁ (ne_of_lt h21_gt),
    mkNe hfix hfix₂ (ne_of_gt h22_lt), mkNe hfix₁ hfix₂ (ne_of_gt (lt_trans h22_lt h21_gt)),
    eq23_not_top_periodic_of_ne J β hcb hb (mkSol hfix) hne_star⟩

private theorem exp1_bounds : (163 / 60 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 1631 / 600 := by
  refine ⟨?_, ?_⟩
  · have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      one_pow] at hs
    norm_num at hs; exact hs
  · have hb := Real.exp_bound (x := 1) (by norm_num) (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      one_pow, abs_one] at hb
    rw [abs_le] at hb; norm_num at hb; linarith [hb.2]

private theorem exp_rat_lt {p q : ℕ} (hq : q ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (h : (1631 / 600 : ℝ) ^ p < r ^ q) : Real.exp ((p : ℝ) / q) < r := by
  have hpow : (Real.exp ((p : ℝ) / q)) ^ q < r ^ q := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq),
      show (p : ℝ) = (p : ℝ) * 1 from (mul_one _).symm, Real.exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) exp1_bounds.2 p) h
  by_contra hle; push Not at hle
  exact not_lt_of_ge (pow_le_pow_left₀ hr hle q) hpow

private theorem lt_exp_rat {p q : ℕ} (hq : q ≠ 0) {r : ℝ}
    (h : r ^ q < (163 / 60 : ℝ) ^ p) : r < Real.exp ((p : ℝ) / q) := by
  have hpow : r ^ q < (Real.exp ((p : ℝ) / q)) ^ q := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq),
      show (p : ℝ) = (p : ℝ) * 1 from (mul_one _).symm, Real.exp_nat_mul]
    exact lt_of_lt_of_le h (pow_le_pow_left₀ (by positivity) exp1_bounds.1 p)
  by_contra hle; push Not at hle
  exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle q) hpow

private theorem exp_neg_rat_lt {p q : ℕ} (hq : q ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (h : ((163 / 60 : ℝ) ^ p)⁻¹ < r ^ q) : Real.exp (-(p : ℝ) / q) < r := by
  have hpow : (Real.exp (-(p : ℝ) / q)) ^ q < r ^ q := by
    have hmul : (q : ℝ) * (-(p : ℝ) / q) = -((p : ℝ) * 1) := by
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq; field_simp
    rw [← Real.exp_nat_mul, hmul, Real.exp_neg, Real.exp_nat_mul]
    exact lt_of_le_of_lt
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) exp1_bounds.1 p)) h
  by_contra hle; push Not at hle
  exact not_lt_of_ge (pow_le_pow_left₀ hr hle q) hpow

private theorem lt_exp_neg_rat {p q : ℕ} (hq : q ≠ 0) {r : ℝ}
    (h : r ^ q < ((1631 / 600 : ℝ) ^ p)⁻¹) : r < Real.exp (-(p : ℝ) / q) := by
  have hpow : r ^ q < (Real.exp (-(p : ℝ) / q)) ^ q := by
    have hmul : (q : ℝ) * (-(p : ℝ) / q) = -((p : ℝ) * 1) := by
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq; field_simp
    rw [← Real.exp_nat_mul, hmul, Real.exp_neg, Real.exp_nat_mul]
    exact lt_of_lt_of_le h
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) exp1_bounds.2 p))
  by_contra hle; push Not at hle
  exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle q) hpow

private theorem witness_f_one_bounds :
    (41 / 50 : ℝ) < sosOneDimMap (1 / 10) 1 ∧ sosOneDimMap (1 / 10) 1 < 103 / 125 := by
  have ⟨he_lo, he_hi⟩ := exp1_bounds
  refine ⟨?_, ?_⟩
  · rw [sosOneDimMap_def, Real.lt_log_iff_exp_lt (by positivity)]
    have hlt := exp_rat_lt (p := 41) (q := 50) (r := 91 / 40) (by decide) (by norm_num)
      (by norm_num)
    have hratio : (91 / 40 : ℝ) <
        (Real.exp 1 + 2 * (1 / 10)) / ((1 / 10) ^ 2 + (1 / 10) * Real.exp 1 + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    exact lt_trans (by simpa using hlt) hratio
  · rw [sosOneDimMap_def, Real.log_lt_iff_lt_exp (by positivity)]
    have hratio :
        (Real.exp 1 + 2 * (1 / 10)) / ((1 / 10) ^ 2 + (1 / 10) * Real.exp 1 + 1) < 2277 / 1000 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hlt := lt_exp_rat (p := 103) (q := 125) (r := 2277 / 1000) (by decide) (by norm_num)
    exact lt_trans hratio (by simpa using hlt)

private theorem witness_f_23_20_bounds :
    (37 / 40 : ℝ) < sosOneDimMap (1 / 10) (23 / 20) ∧
    sosOneDimMap (1 / 10) (23 / 20) < 1 := by
  have hexp23_lo : (63 / 20 : ℝ) < Real.exp (23 / 20 : ℝ) := by
    simpa using lt_exp_rat (p := 23) (q := 20) (r := 63 / 20) (by decide) (by norm_num)
  have hexp23_hi : Real.exp (23 / 20 : ℝ) < 317 / 100 := by
    simpa using exp_rat_lt (p := 23) (q := 20) (r := 317 / 100) (by decide) (by norm_num)
      (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [sosOneDimMap_def, Real.lt_log_iff_exp_lt (by positivity)]
    have hlt := exp_rat_lt (p := 37) (q := 40) (r := 101 / 40) (by decide) (by norm_num)
      (by norm_num)
    have hratio : (101 / 40 : ℝ) < (Real.exp (23 / 20 : ℝ) + 2 * (1 / 10)) /
        ((1 / 10) ^ 2 + (1 / 10) * Real.exp (23 / 20 : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    exact lt_trans (by simpa using hlt) hratio
  · rw [sosOneDimMap_def, Real.log_lt_iff_lt_exp (by positivity)]
    have hratio : (Real.exp (23 / 20 : ℝ) + 2 * (1 / 10)) /
        ((1 / 10) ^ 2 + (1 / 10) * Real.exp (23 / 20 : ℝ) + 1) < 163 / 60 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    exact lt_of_lt_of_le hratio exp1_bounds.1

private theorem eq23_witness_exists_fixedPoint :
    ∃ h_star ∈ Set.Icc (1 : ℝ) (23 / 20), psiMap (1 / 10) 3 1 1 3 h_star = h_star := by
  have ⟨hθ₀, hθ₁⟩ : (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨hf1_lo, hf1_hi⟩ := witness_f_one_bounds
  obtain ⟨hf23_lo, hf23_hi⟩ := witness_f_23_20_bounds
  have hcont : Continuous (fun x : ℝ ↦ psiMap (1 / 10) 3 1 1 3 x - x) :=
    (continuous_psiMap hθ₀ (by decide : (1 : ℕ) ≠ 0)).sub continuous_id
  have hf_neg89_lt : sosOneDimMap (1 / 10) (-89 / 25) < -37 / 25 := by
    rw [sosOneDimMap_def, Real.log_lt_iff_lt_exp (by positivity)]
    have hexp_neg89 : Real.exp (-89 / 25 : ℝ) < 1 / 35 := by
      simpa using exp_neg_rat_lt (p := 89) (q := 25) (r := 1 / 35) (by decide) (by norm_num)
        (by norm_num)
    have hratio : (Real.exp (-89 / 25 : ℝ) + 2 * (1 / 10)) /
        ((1 / 10) ^ 2 + (1 / 10) * Real.exp (-89 / 25 : ℝ) + 1) < 160 / 707 := by
      rw [div_lt_iff₀ (by positivity)]; linarith [Real.exp_pos (-89 / 25 : ℝ)]
    have hlt37 : (160 / 707 : ℝ) < Real.exp (-37 / 25 : ℝ) := by
      simpa using lt_exp_neg_rat (p := 37) (q := 25) (r := 160 / 707) (by decide) (by norm_num)
    exact lt_trans hratio hlt37
  have hf_neg91_gt : (-79 / 50 : ℝ) < sosOneDimMap (1 / 10) (-91 / 20) := by
    rw [sosOneDimMap_def, Real.lt_log_iff_exp_lt (by positivity)]
    have hexp_neg79 : Real.exp (-79 / 50 : ℝ) < 207 / 1000 := by
      simpa using exp_neg_rat_lt (p := 79) (q := 50) (r := 207 / 1000) (by decide) (by norm_num)
        (by norm_num)
    have h91 : (1 / 96 : ℝ) < Real.exp (-91 / 20 : ℝ) := by
      simpa using lt_exp_neg_rat (p := 91) (q := 20) (r := 1 / 96) (by decide) (by norm_num)
    have hratio : (207 / 1000 : ℝ) < (Real.exp (-91 / 20 : ℝ) + 2 * (1 / 10)) /
        ((1 / 10) ^ 2 + (1 / 10) * Real.exp (-91 / 20 : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    exact lt_trans hexp_neg79 hratio
  have hleft : psiMap (1 / 10) 3 1 1 3 1 - 1 ≤ 0 := by
    have hphi_le : phiMap (1 / 10) 3 1 1 3 1 ≤ -89 / 25 := by rw [phiMap_def]; norm_num; linarith
    have hf_phi := lt_of_le_of_lt ((strictMono_sosOneDimMap hθ₀ hθ₁).monotone hphi_le) hf_neg89_lt
    rw [psiMap_def]; norm_num; linarith
  have hright : (0 : ℝ) ≤ psiMap (1 / 10) 3 1 1 3 (23 / 20) - 23 / 20 := by
    have hphi_ge : (-91 / 20 : ℝ) ≤ phiMap (1 / 10) 3 1 1 3 (23 / 20) := by
      rw [phiMap_def]; norm_num; linarith
    have hf_phi := lt_of_lt_of_le hf_neg91_gt ((strictMono_sosOneDimMap hθ₀ hθ₁).monotone hphi_ge)
    rw [psiMap_def]; norm_num; linarith
  obtain ⟨h_star, hh_mem, hh_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 23 / 20)
    hcont.continuousOn (⟨hleft, hright⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  exact ⟨h_star, hh_mem, sub_eq_zero.mp hh_eq⟩

private theorem eq23_witness_phi_le {h_star : ℝ} (hh_mem : h_star ∈ Set.Icc (1 : ℝ) (23 / 20)) :
    phiMap (1 / 10) 3 1 1 3 h_star ≤ -31 / 10 := by
  have hf_lo : (41 / 50 : ℝ) ≤ sosOneDimMap (1 / 10) h_star := le_of_lt <|
    lt_of_lt_of_le witness_f_one_bounds.1
      ((strictMono_sosOneDimMap (by norm_num) (by norm_num)).monotone hh_mem.1)
  have := hh_mem.2; rw [phiMap_def]; norm_num; linarith

private theorem eq23_witness_deriv_gt_one {h_star : ℝ}
    (hh_mem : h_star ∈ Set.Icc (1 : ℝ) (23 / 20)) :
    1 < psiDeriv (1 / 10) 3 1 1 3 h_star := by
  have hexp23_hi : Real.exp (23 / 20 : ℝ) ≤ 317 / 100 := le_of_lt <| by
    simpa using exp_rat_lt (p := 23) (q := 20) (r := 317 / 100) (by decide) (by norm_num)
      (by norm_num)
  have hexp_lo : (163 / 60 : ℝ) ≤ Real.exp h_star :=
    le_trans exp1_bounds.1 (Real.exp_le_exp.mpr hh_mem.1)
  have hexp_hi : Real.exp h_star ≤ 317 / 100 :=
    le_trans (Real.exp_le_exp.mpr hh_mem.2) hexp23_hi
  have hd1 : (7 / 10 : ℝ) < sosOneDimDeriv (1 / 10) h_star := by
    have hquad : 0 ≤ (Real.exp h_star - 163 / 60) * (317 / 100 - Real.exp h_star) :=
      mul_nonneg (by linarith) (by linarith)
    rw [sosOneDimDeriv_def, lt_div_iff₀ (by positivity)]
    nlinarith
  have hexp_phi_le : Real.exp (phiMap (1 / 10) 3 1 1 3 h_star) ≤ 1 / 22 := by
    have hle22 : Real.exp (-31 / 10 : ℝ) ≤ 1 / 22 := le_of_lt <| by
      simpa using exp_neg_rat_lt (p := 31) (q := 10) (r := 1 / 22) (by decide) (by norm_num)
        (by norm_num)
    exact le_trans (Real.exp_le_exp.mpr (eq23_witness_phi_le hh_mem)) hle22
  have hexp_phi_pos := Real.exp_pos (phiMap (1 / 10) 3 1 1 3 h_star)
  have hd2_lt : sosOneDimDeriv (1 / 10) (phiMap (1 / 10) 3 1 1 3 h_star) < 19 / 100 := by
    rw [sosOneDimDeriv_def, div_lt_iff₀ (by positivity)]
    nlinarith
  set d₁ := sosOneDimDeriv (1 / 10) h_star
  set d₂ := sosOneDimDeriv (1 / 10) (phiMap (1 / 10) 3 1 1 3 h_star)
  have hm : (7 / 10 : ℝ) * (3 - 8 * d₂) ≤ d₁ * (3 - 8 * d₂) :=
    mul_le_mul_of_nonneg_right (le_of_lt hd1) (by linarith)
  rw [psiDeriv_def]; norm_num; linarith

private theorem eq23_witness_pair_props {x : ℝ} (hfix : psiMap (1 / 10) 3 1 1 3 x = x) :
    let y := phiMap (1 / 10) 3 1 1 3 x
    SolvesReducedTwoStateSystem (1 / 10) (1 + 2) 1 1 (1 + 2) x y ∧
      SolvesReducedTwoStateSystem (1 / 10) (1 + 2) 1 1 (1 + 2) y x ∧
      x ≠ 2 * sosOneDimMap (1 / 10) x ∧ y ≠ 2 * sosOneDimMap (1 / 10) y := by
  intro y
  have hsol : SolvesReducedTwoStateSystem (1 / 10) (1 + 2) 1 1 (1 + 2) x y :=
    (solvesReducedTwoStateSystem_iff_psiMap_fixedPoint
      (by decide : (1 : ℕ) ≠ 0) x y).mpr ⟨hfix, rfl⟩
  have hsol_swap : SolvesReducedTwoStateSystem (1 / 10) (1 + 2) 1 1 (1 + 2) y x :=
    ⟨by linarith [hsol.2], by linarith [hsol.1]⟩
  have hfix_y : psiMap (1 / 10) 3 1 1 3 y = y :=
    ((solvesReducedTwoStateSystem_iff_psiMap_fixedPoint
      (by decide : (1 : ℕ) ≠ 0) y x).mp hsol_swap).1
  exact ⟨hsol, hsol_swap, fixedPoint_eq23_ne_two_mul hfix, fixedPoint_eq23_ne_two_mul hfix_y⟩

/-- Concrete witness for Section 3 (`Abraev_B.U.tex` lines 420–434): for $k = 4, c = 1, b = 1$
($a = c + 2 = 3, d = b + 2 = 3$) and $\theta = 1/10$, System (23) admits at least three distinct
solutions $p_1, p_2, p_3$—with $p_1 = (h^*, l^*)$ and $p_2 = (l^*, h^*)$ strictly non-TI
($p_i.1 \ne p_i.2$)—and every coordinate violates $x = 2 f(x, \theta)$ (outside Rahmatullaev–Abraev
2020). (The third fixed point $p_3$ may be translation-invariant.) -/
theorem eq23_new_measures_witness :
    let θ : ℝ := 1 / 10
    ∃ p₁ p₂ p₃ : ℝ × ℝ,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      SolvesReducedTwoStateSystem θ (1 + 2) 1 1 (1 + 2) p₁.1 p₁.2 ∧
      SolvesReducedTwoStateSystem θ (1 + 2) 1 1 (1 + 2) p₂.1 p₂.2 ∧
      SolvesReducedTwoStateSystem θ (1 + 2) 1 1 (1 + 2) p₃.1 p₃.2 ∧
      p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
      p₁.1 ≠ 2 * sosOneDimMap θ p₁.1 ∧ p₁.2 ≠ 2 * sosOneDimMap θ p₁.2 ∧
      p₂.1 ≠ 2 * sosOneDimMap θ p₂.1 ∧ p₂.2 ≠ 2 * sosOneDimMap θ p₂.2 ∧
      p₃.1 ≠ 2 * sosOneDimMap θ p₃.1 ∧ p₃.2 ≠ 2 * sosOneDimMap θ p₃.2 := by
  dsimp only
  obtain ⟨h_star, hh_mem, hfix⟩ := eq23_witness_exists_fixedPoint
  have hderiv : 1 < psiDeriv (1 / 10) 3 1 1 3 h_star := eq23_witness_deriv_gt_one hh_mem
  obtain ⟨x₃, _, _, h23, hf3, _⟩ :=
    exists_three_fixedPoints_psiMap (by norm_num : (0 : ℝ) < 1 / 10)
      (by decide : (1 : ℕ) ≠ 0) hfix hderiv
  set l_star := phiMap (1 / 10) 3 1 1 3 h_star
  have hphi_le : l_star ≤ -31 / 10 := eq23_witness_phi_le hh_mem
  have hlt : l_star < h_star := by linarith [hh_mem.1]
  obtain ⟨hs1, hs2, h1_ne, hl_ne⟩ := eq23_witness_pair_props hfix
  obtain ⟨hs3, _, h3_ne, h3p_ne⟩ := eq23_witness_pair_props hf3
  refine ⟨(h_star, l_star), (l_star, h_star), (x₃, phiMap (1 / 10) 3 1 1 3 x₃),
    fun heq ↦ ne_of_gt hlt (congrArg Prod.fst heq),
    fun heq ↦ ne_of_lt h23 (congrArg Prod.fst heq),
    fun heq ↦ ne_of_lt (lt_trans hlt h23) (congrArg Prod.fst heq),
    hs1, hs2, hs3, ne_of_gt hlt, ne_of_lt hlt,
    h1_ne, hl_ne, hl_ne, h1_ne, h3_ne, h3p_ne⟩

end NonTranslationInvariantRegime

/-! ### Concrete Cayley-Tree Splitting Gibbs Measure Witnesses ($\Gamma^4$ and $\Gamma^{512}$) -/

section ConcreteCayleyTreeWitnesses

/-- End-to-end instantiation of Theorem 1 (`\label{TH1}`) on the canonical $5$-regular Cayley tree
$\Gamma^4$ (`cayleyTreeGraph 4`): at $(a, b, c, d) = (1, 3, 3, 1)$, $J = 1$, and
$\beta = \ln(1/10)$ ($\theta = 1/10$), there exist at least three pairwise distinct splitting Gibbs
measures on `FullConfig (CayleyFreeGroup 4) 2`. -/
theorem theorem1_cayleyTree_gibbsMeasures_witness :
    let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin 5)
    let β : ℝ := Real.log (1 / 10)
    ∃ (h₁ h₂ h₃ : CayleyFreeGroup 4 → SpinState 2 → ℝ)
      (μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig (CayleyFreeGroup 4) 2)),
      IsSplittingGibbsMeasure hTree 2 1 1 β h₁ μ₁ ∧ IsSplittingGibbsMeasure hTree 2 1 1 β h₂ μ₂ ∧
      IsSplittingGibbsMeasure hTree 2 1 1 β h₃ μ₃ ∧ μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  dsimp only
  obtain ⟨h_star, hfix, hderiv, _⟩ := theorem1_joint_nonvacuity_witness
  have hexp : Real.exp (1 * Real.log (1 / 10)) = 1 / 10 := by
    rw [one_mul, Real.exp_log (by norm_num)]
  refine theorem1_three_splittingGibbsMeasures
    (SimpleGraph.isTree_involutionCayleyTree (Fin 5)) (by decide : 1 ≤ 4)
    (isRegularOfDegree_cayleyTreeGraph 4) 1 1 (Real.log (1 / 10))
    (by decide : 1 + 3 = 4) (by decide : 3 + 1 = 4) (by decide : 3 ≠ 0) (h₂_star := h_star)
    ?_ ?_
  · rwa [hexp]
  · rwa [hexp]

/-- End-to-end instantiation of Theorem 2 (`\label{thm2}`) on the canonical $5$-regular Cayley tree
$\Gamma^4$ (`cayleyTreeGraph 4`): at $b = 0, c = 1, d = 3$ ($a = 4$), $J = 1$, and
$\beta = \ln(1/100)$ ($\theta = 1/100 < \theta_c(3)$), there exist at least three pairwise distinct
splitting Gibbs measures on `FullConfig (CayleyFreeGroup 4) 2`. -/
theorem theorem2_cayleyTree_gibbsMeasures_witness :
    let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin 5)
    let β : ℝ := Real.log (1 / 100)
    ∃ (h₁ h₂ h₃ : CayleyFreeGroup 4 → SpinState 2 → ℝ)
      (μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig (CayleyFreeGroup 4) 2)),
      IsSplittingGibbsMeasure hTree 2 1 1 β h₁ μ₁ ∧ IsSplittingGibbsMeasure hTree 2 1 1 β h₂ μ₂ ∧
      IsSplittingGibbsMeasure hTree 2 1 1 β h₃ μ₃ ∧ μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  dsimp only
  obtain ⟨htc, h_star, hhs_pos, hhs, hc_in, _⟩ := theorem2_joint_nonvacuity_witness
  have hexp : Real.exp (1 * Real.log (1 / 100)) = 1 / 100 := by
    rw [one_mul, Real.exp_log (by norm_num)]
  have hhs' : (4 : ℝ) * sosOneDimMap (Real.exp (1 * Real.log (1 / 100))) h_star = h_star := by
    rwa [hexp]
  have hthm := theorem2_of_pos_fixedPoint
    (SimpleGraph.isTree_involutionCayleyTree (Fin 5)) (by decide : 2 ≤ 4)
    (isRegularOfDegree_cayleyTreeGraph 4) 1 1 (Real.log (1 / 100)) (by decide : 1 + 3 = 4)
    hhs_pos hhs'
  have h1 : Real.exp (1 * Real.log (1 / 100)) < thetaC 3 := by rwa [hexp]
  have h2 : ((1 : ℕ) : ℝ) ∈ Set.Ioo (criticalC1 (Real.exp (1 * Real.log (1 / 100))) 4 3 h_star)
      (criticalC2 (Real.exp (1 * Real.log (1 / 100))) 4 3 h_star) := by
    rw [hexp, Nat.cast_one]
    exact hc_in
  exact hthm.2.2 ⟨h1, h2⟩

/-- End-to-end instantiation of Section 3 Equation (23) on the canonical $5$-regular Cayley tree
$\Gamma^4$ (`cayleyTreeGraph 4`): at $c = 1, b = 1$ ($a = 3, d = 3$), $J = 1$, and
$\beta = \ln(1/10)$, there exist three pairwise distinct splitting Gibbs measures $\mu_1, \mu_2,
\mu_3$ on `FullConfig (CayleyFreeGroup 4) 2` outside Rahmatullaev–Abraev 2020, with $\mu_1$ and
$\mu_2$ explicitly non-translation-invariant (the third fixed point $x_3$ may be TI). -/
theorem eq23_cayleyTree_gibbsMeasures_witness :
    let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin 5)
    let β : ℝ := Real.log (1 / 10)
    ∃ (h₁ h₂ h₃ : CayleyFreeGroup 4 → SpinState 2 → ℝ)
      (μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig (CayleyFreeGroup 4) 2)),
      IsSplittingGibbsMeasure hTree 2 1 1 β h₁ μ₁ ∧
      IsSplittingGibbsMeasure hTree 2 1 1 β h₂ μ₂ ∧
      IsSplittingGibbsMeasure hTree 2 1 1 β h₃ μ₃ ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
      ¬IsSubgroupPeriodicGibbsMeasure 1 1 β ⊤ μ₁ ∧
      ¬IsSubgroupPeriodicGibbsMeasure 1 1 β ⊤ μ₂ := by
  dsimp only
  let hTree := SimpleGraph.isTree_involutionCayleyTree (Fin 5)
  let hreg := isRegularOfDegree_cayleyTreeGraph 4
  let β : ℝ := Real.log (1 / 10)
  have hexp : Real.exp (1 * β) = 1 / 10 := by
    dsimp only [β]; rw [one_mul, Real.exp_log (by norm_num)]
  obtain ⟨p₁, p₂, p₃, hne12, hne13, hne23, hs1, hs2, hs3, hp1, hp2, _⟩ :=
    eq23_new_measures_witness
  rw [← hexp] at hs1 hs2 hs3
  let vec : ℝ → Fin 2 → ℝ := fun x i ↦ if i = 0 then 0 else x
  let mkTwo {p : ℝ × ℝ}
      (hp : SolvesReducedTwoStateSystem (Real.exp (1 * β)) (1 + 2) 1 1 (1 + 2) p.1 p.2) :=
    (solvesTwoStateSystem_invariantSubspaceI_iff _ 3 1 1 3 _ _).mpr hp
  let mkF (p : ℝ × ℝ) :=
    twoValuedTreeField hTree 1 (Real.exp (1 * β)) 3 1 true (vec p.1) (vec p.2)
  let mkM (p : ℝ × ℝ) := muHL hTree 1 1 β 3 1 true (vec p.1) (vec p.2)
  have mkSgm {p : ℝ × ℝ}
      (hp : SolvesReducedTwoStateSystem (Real.exp (1 * β)) (1 + 2) 1 1 (1 + 2) p.1 p.2) :
      IsSplittingGibbsMeasure hTree 2 1 1 β (mkF p) (mkM p) :=
    isSplittingGibbsMeasure_muHL hTree 1 hreg 1 β (by decide) (by decide) true (mkTwo hp)
  obtain ⟨hxH, hxL⟩ := eq23_exists_non_root_both_labels hTree hreg 1
    (by decide : 1 + 1 + 2 = 4) (by decide : (1 : ℕ) ≠ 0)
  have mkNe {p q : ℝ × ℝ}
      (hp : SolvesReducedTwoStateSystem (Real.exp (1 * β)) (1 + 2) 1 1 (1 + 2) p.1 p.2)
      (hq : SolvesReducedTwoStateSystem (Real.exp (1 * β)) (1 + 2) 1 1 (1 + 2) q.1 q.2)
      (hpq : p ≠ q) : mkM p ≠ mkM q := fun hμ ↦
    let heq := muHL_injective hTree 1 hreg 1 β (by decide) (by decide) true hxH hxL
      (mkTwo hp) (mkTwo hq) hμ
    hpq (Prod.ext (by simpa [vec] using congrFun heq.1 1)
      (by simpa [vec] using congrFun heq.2 1))
  exact ⟨mkF p₁, mkF p₂, mkF p₃, mkM p₁, mkM p₂, mkM p₃, mkSgm hs1, mkSgm hs2, mkSgm hs3,
    mkNe hs1 hs2 hne12, mkNe hs1 hs3 hne13, mkNe hs2 hs3 hne23,
    eq23_not_top_periodic_of_ne 1 β (by decide : 1 + 1 + 2 = 4) (by decide : (1 : ℕ) ≠ 0) hs1 hp1,
    eq23_not_top_periodic_of_ne 1 β (by decide : 1 + 1 + 2 = 4) (by decide : (1 : ℕ) ≠ 0) hs2 hp2⟩

/-- Counterexample showing that Theorem 1's instability condition $\psi'(h_2^*) > 1$ together with
$h_2 \ne 2 f(h_2, \theta), l_2 \ne 2 f(l_2, \theta)$ does not by itself rule out translation
invariance: at $(k, c, b) = (5, 1, 2)$ ($a = 3, d = 4$) and $\theta = 3/10$, there exists
$h_2^* \in [-1, 0]$ with $\psi'(h_2^*) > 1$, yet every solution of System (23) satisfies
$h_2 = l_2$, lies outside Rahmatullaev–Abraev 2020, and induces a $G_5$-periodic (TI) measure. -/
theorem eq23_ti_counterexample :
    let θ : ℝ := Real.exp (1 * Real.log (3 / 10))
    let β : ℝ := Real.log (3 / 10)
    (1 + 2 + 2 = 5) ∧ (2 : ℕ) ≠ 0 ∧
    (∃ h₂_star ∈ Set.Icc (-1 : ℝ) 0,
      psiMap θ 3 2 1 4 h₂_star = h₂_star ∧ 1 < psiDeriv θ 3 2 1 4 h₂_star) ∧
    (∀ h₂ l₂ : ℝ, SolvesReducedTwoStateSystem θ 3 2 1 4 h₂ l₂ →
      h₂ = l₂ ∧ h₂ ≠ 2 * sosOneDimMap θ h₂ ∧ l₂ ≠ 2 * sosOneDimMap θ l₂ ∧
      ∀ rootIsH : Bool, IsSubgroupPeriodicGibbsMeasure 1 1 β ⊤
        (muHL (SimpleGraph.isTree_involutionCayleyTree (Fin 6)) 1 1 β 3 1 rootIsH
          (fun i : Fin 2 ↦ if i = 0 then 0 else h₂)
          (fun i : Fin 2 ↦ if i = 0 then 0 else l₂))) := by
  dsimp only
  let β : ℝ := Real.log (3 / 10)
  have hθ_eq : Real.exp (1 * β) = 3 / 10 := by
    dsimp only [β]; rw [one_mul, Real.exp_log (by norm_num)]
  have hd_lt_half : ∀ x : ℝ, 2 * sosOneDimDeriv (3 / 10) x < 1 := fun x ↦ by
    have hexp : 0 < Real.exp x := Real.exp_pos x
    rw [sosOneDimDeriv_def, mul_div_assoc', div_lt_iff₀ (by positivity), one_mul]
    nlinarith [sq_nonneg (12 * Real.exp x - 11)]
  have hmono : StrictMono (fun x : ℝ ↦ x - 2 * sosOneDimMap (3 / 10) x) := by
    refine strictMono_of_deriv_pos fun x ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ t - 2 * sosOneDimMap (3 / 10) t)
        (1 - 2 * sosOneDimDeriv (3 / 10) x) x :=
      (hasDerivAt_id x).sub ((hasDerivAt_sosOneDimMap (by norm_num) x).const_mul 2)
    rw [hd.deriv]; linarith [hd_lt_half x]
  have hf0_pos : 0 < sosOneDimMap (3 / 10) 0 := by
    rw [sosOneDimMap_def, Real.log_pos_iff (by positivity)]; norm_num
  have hexp_neg1_lo : (600 / 1631 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]; exact le_trans (by norm_num) (inv_anti₀ (Real.exp_pos 1) exp1_bounds.2)
  have hexp_neg1_hi : Real.exp (-1) ≤ 60 / 163 := by
    rw [Real.exp_neg]; exact le_trans (inv_anti₀ (by norm_num) exp1_bounds.1) (by norm_num)
  have hf_neg1_lt : 5 * sosOneDimMap (3 / 10) (-1) < -1 := by
    have hratio : (Real.exp (-1) + 2 * (3 / 10)) /
        ((3 / 10) ^ 2 + (3 / 10) * Real.exp (-1) + 1) < 409 / 500 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hp := pow_lt_pow_left₀ hratio (by positivity) (by decide : 5 ≠ 0)
    rw [sosOneDimMap_def, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
      Real.log_lt_iff_lt_exp (by positivity)]
    exact lt_of_lt_of_le (lt_trans hp (by norm_num)) hexp_neg1_lo
  have hcont : ContinuousOn (fun x : ℝ ↦ 5 * sosOneDimMap (3 / 10) x - x) (Set.Icc (-1) 0) :=
    ((continuous_const.mul (continuous_sosOneDimMap (by norm_num))).sub
      continuous_id).continuousOn
  obtain ⟨h₂_star, hh_mem, hh_zero⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    hcont (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have hh_fix : h₂_star = 5 * sosOneDimMap (3 / 10) h₂_star := by linarith
  have hphi : phiMap (3 / 10) 3 2 1 4 h₂_star = h₂_star := by
    rw [phiMap_def]; push_cast; linarith
  have hpsi : psiMap (3 / 10) 3 2 1 4 h₂_star = h₂_star := by
    rw [psiMap_def, hphi]; push_cast; linarith
  have hexp_lo : (1 / 3 : ℝ) ≤ Real.exp h₂_star :=
    le_trans (by norm_num) (le_trans hexp_neg1_lo (Real.exp_le_exp.mpr hh_mem.1))
  have hexp_hi : Real.exp h₂_star ≤ 1 := by simpa using Real.exp_le_exp.mpr hh_mem.2
  have hd_gt : (1 / 5 : ℝ) < sosOneDimDeriv (3 / 10) h₂_star := by
    rw [sosOneDimDeriv_def, lt_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp h₂_star - 1 / 3)
      (by linarith : (0 : ℝ) ≤ 1 - Real.exp h₂_star)]
  have hderiv : 1 < psiDeriv (3 / 10) 3 2 1 4 h₂_star := by
    rw [psiDeriv_def, hphi]; push_cast
    nlinarith [mul_pos (by linarith : 0 < 5 * sosOneDimDeriv (3 / 10) h₂_star - 1)
      (by linarith [hd_lt_half h₂_star] : 0 < 1 - 2 * sosOneDimDeriv (3 / 10) h₂_star)]
  refine ⟨by decide, by decide, ⟨h₂_star, hh_mem, by rwa [hθ_eq], by rwa [hθ_eq]⟩, ?_⟩
  intro h₂ l₂ hsys
  rw [hθ_eq] at hsys; rcases hsys with ⟨hh, hl⟩; push_cast at hh hl
  have heq : h₂ = l₂ := hmono.injective (by linarith)
  have hne_two : h₂ ≠ 2 * sosOneDimMap (3 / 10) h₂ :=
    fun h2 ↦ by rw [show h₂ = 0 by linarith] at h2; linarith
  have hne_l : l₂ ≠ 2 * sosOneDimMap (3 / 10) l₂ := by rwa [← heq]
  refine ⟨heq, by rwa [hθ_eq], by rwa [hθ_eq], fun rootIsH ↦ ?_⟩
  rw [← heq]
  exact eq23_top_periodic_of_eq 1 β (by decide : 1 + 2 + 2 = 5) rootIsH
    (by rw [hθ_eq]; exact ⟨by linarith, by linarith⟩)

/-- Joint non-vacuity witness for `exists_three_evenWordPeriodic_gibbsMeasures` on $\Gamma^{512}$:
at $J = 1$ and $\beta = \ln(21/20)$ ($\theta = 21/20 > 1$), there exist at least three pairwise
distinct $G_{512}^{(2)}$-periodic splitting Gibbs measures. -/
theorem evenWordPeriodic_cayleyTree_gibbsMeasures_witness :
    let β : ℝ := Real.log (21 / 20)
    ∃ μ₁ μ₂ μ₃ : MeasureTheory.Measure (FullConfig (CayleyFreeGroup 512) 2),
      IsSubgroupPeriodicGibbsMeasure 1 1 β (evenWordSubgroup 512) μ₁ ∧
      IsSubgroupPeriodicGibbsMeasure 1 1 β (evenWordSubgroup 512) μ₂ ∧
      IsSubgroupPeriodicGibbsMeasure 1 1 β (evenWordSubgroup 512) μ₃ ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ := by
  dsimp only
  obtain ⟨h_star, hfix, hderiv, _, _⟩ := theorem1_abs_deriv_counterexample
  let θ := Real.exp (1 * Real.log (21 / 20))
  have hθ : 1 < θ := by
    dsimp only [θ]; rw [one_mul, Real.exp_log (by norm_num)]; norm_num
  have hphi : phiMap θ 256 256 256 256 h_star = h_star := by
    rw [phiMap_def]; push_cast; ring
  have hfix' : h_star = (512 : ℝ) * sosOneDimMap θ h_star := by
    rw [psiMap_def, hphi] at hfix; push_cast at hfix ⊢; linarith
  have hderiv' : (512 : ℝ) * sosOneDimDeriv θ h_star < -1 := by
    rw [psiDeriv_def, hphi] at hderiv; push_cast at hderiv ⊢; linarith
  exact exists_three_evenWordPeriodic_gibbsMeasures (by decide : 1 ≤ 512) 1 (Real.log (21 / 20))
    hθ hfix' hderiv'

end ConcreteCayleyTreeWitnesses

end Papers.arxiv_2310_15824
