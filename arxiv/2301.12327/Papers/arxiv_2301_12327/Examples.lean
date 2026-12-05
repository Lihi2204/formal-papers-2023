/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Generalized Ordinal Nash Games: Variational Approach", arXiv:2301.12327,
   https://arxiv.org/abs/2301.12327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12327/README.md.
-/
module

public import Papers.arxiv_2301_12327.Defs
public import Papers.arxiv_2301_12327.VariationalCharacterization
public import Papers.arxiv_2301_12327.Existence
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Example 3.7 and Concrete Finite-Dimensional Euclidean Instantiations

This module formalizes Example 3.7 of Bueno, Cotrina, and García, *Generalized Ordinal Nash
Games: Variational Approach* (`arXiv:2301.12327`, Subsection 3.2, lines 314–327), together with
explicit specializations of the paper's main theorems to the concrete Euclidean product spaces
$\prod_{\nu \in \iota} \mathbb{R}^{n_\nu}$ (`PiLp 2 (fun ν ↦ EuclideanSpace ℝ (Fin (n ν)))`):

1. **Example 3.7**: Two-player game on $X_1 = X_2 = [-1, 1]$ with constant constraints
   $K_\nu(x^{-\nu}) = [-1, 1]$ and preference relation $x \succeq_\nu y \iff x^\nu \ge y^\nu$.
   - All hypotheses of Theorem 3.6 (`exists_isGeneralizedOrdinalNashEquilibrium`) are verified
     (`example3_7_exists_equilibrium`).
   - The joint profile $(1, 1)$ is explicitly proved to be the unique generalized ordinal Nash
     equilibrium (`example3_7_isGeneralizedOrdinalNashEquilibrium_one`,
     `example3_7_unique_equilibrium`).
   - For the associated Scalzo (2022, §4.3) better-than correspondence
     $Q_\nu(x) = \{z^\nu \in X_\nu : (z^\nu, x^{-\nu}) \succeq_\nu x\} = [-1, 1] \cap [x^\nu,
     \infty)$, we prove $Q_\nu(x)$ can be empty on $\mathbb{R}^2$ (`example3_7_Q_empty_of_gt_one`)
     and fails the uniform lower-section property across convex combinations
     (`example3_7_Q_not_uniform_quasiconcave`), explaining why Scalzo (2022, Theorem 3) does not
     apply while Theorem 3.6 does.
2. **Concrete Euclidean product specializations (`\prod_{\nu \in \iota} \mathbb{R}^{n_\nu}`)**:
   - `isGeneralizedOrdinalNashEquilibrium_of_mem_svip_euclidean`: Theorem 3.1 on
     `PiLp 2 (fun ν ↦ EuclideanSpace ℝ (Fin (n ν)))`.
   - `mem_svip_of_isGeneralizedOrdinalNashEquilibrium_euclidean`: Theorem 3.2 on
     `PiLp 2 (fun ν ↦ EuclideanSpace ℝ (Fin (n ν)))`.
   - `exists_isGeneralizedOrdinalNashEquilibrium_euclidean`: Theorem 3.6 on
     `PiLp 2 (fun ν ↦ EuclideanSpace ℝ (Fin (n ν)))` for dimensions `n ν ≥ 1`.
   - `exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn_euclidean`: Corollary 3.8 on
     `PiLp 2 (fun ν ↦ EuclideanSpace ℝ (Fin (n ν)))` for dimensions `n ν ≥ 1`.

## Main declarations

- `Papers.arxiv_2301_12327.example3_7_pref`, `Papers.arxiv_2301_12327.example3_7_X`,
  `Papers.arxiv_2301_12327.example3_7_K`, `Papers.arxiv_2301_12327.example3_7_Q`:
  data of Example 3.7.
- `Papers.arxiv_2301_12327.example3_7_exists_equilibrium`,
  `Papers.arxiv_2301_12327.example3_7_isGeneralizedOrdinalNashEquilibrium_one`,
  `Papers.arxiv_2301_12327.example3_7_unique_equilibrium`: equilibrium existence via
  Theorem 3.6 and exact characterization of $(1, 1)$ in Example 3.7.
- `Papers.arxiv_2301_12327.example3_7_Q_not_uniform_quasiconcave`: failure of uniform
  quasiconcavity for $Q_\nu$ in Example 3.7.
- `Papers.arxiv_2301_12327.exists_isGeneralizedOrdinalNashEquilibrium_euclidean`: Theorem 3.6
  specialized to $\prod_{\nu \in \iota} \mathbb{R}^{n_\nu}$ with $n_\nu \ge 1$.

## Source correspondence

- `main.tex`, Example 3.7 (lines 314–327):
  `example3_7_pref`, `example3_7_X`, `example3_7_K`, `example3_7_Q`,
  `example3_7_strictUpperContour_eq`, `example3_7_Q_eq`, `example3_7_exists_equilibrium`,
  `example3_7_isGeneralizedOrdinalNashEquilibrium_one`, `example3_7_unique_equilibrium`,
  `example3_7_Q_empty_of_gt_one`, and `example3_7_Q_not_uniform_quasiconcave`.
- `main.tex`, Sections 2–3 ($\mathbb{R}^n = \prod_{\nu \in I} \mathbb{R}^{n_\nu}$):
  `EuclideanProductSpace`, `isGeneralizedOrdinalNashEquilibrium_of_mem_svip_euclidean`,
  `mem_svip_of_isGeneralizedOrdinalNashEquilibrium_euclidean`,
  `exists_isGeneralizedOrdinalNashEquilibrium_euclidean`, and
  `exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn_euclidean`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12327

section Example3_7

/-- Two-player Euclidean strategy space $\mathbb{R} \times \mathbb{R}$ for Example 3.7. -/
abbrev Example3_7Space := PiLp 2 (fun _ : Fin 2 ↦ ℝ)

/-- Preference relation $x \succeq_\nu y \iff x^\nu \ge y^\nu$ from Example 3.7. -/
def example3_7_pref (ν : Fin 2) (x y : Example3_7Space) : Prop :=
  y ν ≤ x ν

/-- Strategy sets $X_1 = X_2 = [-1, 1]$ from Example 3.7. -/
def example3_7_X (_ν : Fin 2) : Set ℝ :=
  Set.Icc (-1 : ℝ) 1

/-- Constant constraint correspondences $K_\nu(x^{-\nu}) = X_\nu = [-1, 1]$ from Example 3.7. -/
def example3_7_K (_ν : Fin 2) (_w : RivalProfile (fun _ : Fin 2 ↦ ℝ) _ν) : Set ℝ :=
  Set.Icc (-1 : ℝ) 1

/-- Scalzo (2022, §4.3) better-than correspondence
$Q_\nu(x) = \{z^\nu \in X_\nu : (z^\nu, x^{-\nu}) \succeq_\nu x\}$ from Example 3.7. -/
def example3_7_Q (ν : Fin 2) (x : Example3_7Space) : Set ℝ :=
  {z ∈ example3_7_X ν | example3_7_pref ν (combineStrategy ν z (rivalOf x ν)) x}

/-- In Example 3.7, player $\nu$'s strict upper contour set is $U_\nu^s(x) = (x^\nu, \infty)$. -/
theorem example3_7_strictUpperContour_eq (ν : Fin 2) (x : Example3_7Space) :
    strictUpperContour example3_7_pref ν x = Set.Ioi (x ν) := by
  ext z
  simp only [mem_strictUpperContour_iff, strictPref_iff, example3_7_pref,
    insertStrategy_apply_self, Set.mem_Ioi, not_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- Closed-form expression $Q_\nu(x) = [-1, 1] \cap [x^\nu, \infty)$ in Example 3.7. -/
theorem example3_7_Q_eq (ν : Fin 2) (x : Example3_7Space) :
    example3_7_Q ν x = Set.Icc (-1 : ℝ) 1 ∩ Set.Ici (x ν) := by
  ext z
  simp [example3_7_Q, example3_7_X, example3_7_pref]

/-- Existence of a generalized ordinal Nash equilibrium in Example 3.7 via Theorem 3.6
(`exists_isGeneralizedOrdinalNashEquilibrium`). -/
theorem example3_7_exists_equilibrium :
    ∃ xHat : Example3_7Space,
      IsGeneralizedOrdinalNashEquilibrium example3_7_K example3_7_pref xHat := by
  refine exists_isGeneralizedOrdinalNashEquilibrium
    (X := example3_7_X) (K := example3_7_K) (pref := example3_7_pref)
    (fun _ ↦ ⟨0, by simp [example3_7_X]⟩)
    (fun _ ↦ convex_Icc (-1 : ℝ) 1)
    (fun _ ↦ isCompact_Icc)
    (fun _ _ ↦ Set.Subset.rfl)
    (fun _ _ ↦ ⟨0, by simp [example3_7_K]⟩)
    (fun _ _ ↦ isClosed_Icc)
    (fun _ _ ↦ convex_Icc (-1 : ℝ) 1)
    (fun ν ↦ ?_)
    (fun ν ↦ ?_)
    (fun ν x ↦ ?_)
    (fun ν x ↦ ?_)
    (fun ν ↦ ?_)
  · rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
    intro U _
    by_cases hsub : Set.Icc (-1 : ℝ) 1 ⊆ U
    · have heq : example3_7_K ν ⁻¹' Set.Iic U = Set.univ := by
        ext w; simp [example3_7_K, hsub]
      rw [heq]; exact isOpen_univ
    · have heq : example3_7_K ν ⁻¹' Set.Iic U = ∅ := by
        ext w; simp [example3_7_K, hsub]
      rw [heq]; exact isOpen_empty
  · rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U _
    by_cases hne : (Set.Icc (-1 : ℝ) 1 ∩ U).Nonempty
    · have heq : {w : RivalProfile (fun _ : Fin 2 ↦ ℝ) ν |
          (example3_7_K ν w ∩ U).Nonempty} = Set.univ := by
        ext w; simp [example3_7_K, hne]
      rw [heq]; exact isOpen_univ
    · have heq : {w : RivalProfile (fun _ : Fin 2 ↦ ℝ) ν |
          (example3_7_K ν w ∩ U).Nonempty} = ∅ := by
        ext w; simp [example3_7_K, hne]
      rw [heq]; exact isOpen_empty
  · rw [example3_7_strictUpperContour_eq]
    exact convex_Ioi (x ν)
  · rw [example3_7_strictUpperContour_eq]
    exact isOpen_Ioi
  · refine lowerHemicontinuous_strictUpperContour_of_isOpen ?_
    have heq : {p : Example3_7Space × Example3_7Space |
        strictPref example3_7_pref ν p.1 p.2} =
        {p : Example3_7Space × Example3_7Space | p.2 ν < p.1 ν} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, strictPref_iff, example3_7_pref, not_le]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
    rw [heq]
    exact isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) ν).comp continuous_snd)
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) ν).comp continuous_fst)

/-- The profile $\hat{x} = (1, 1)$ is a generalized ordinal Nash equilibrium of Example 3.7. -/
theorem example3_7_isGeneralizedOrdinalNashEquilibrium_one :
    IsGeneralizedOrdinalNashEquilibrium example3_7_K example3_7_pref
      (WithLp.toLp 2 ![1, 1]) := by
  rw [isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour]
  refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
  · fin_cases ν <;> simp [example3_7_K]
  · rw [example3_7_strictUpperContour_eq, Set.disjoint_left]
    intro z hzU hzK
    simp only [Set.mem_Ioi] at hzU
    simp only [example3_7_K, Set.mem_Icc] at hzK
    fin_cases ν <;> simp at hzU <;> linarith [hzK.2]

/-- Uniqueness of the generalized ordinal Nash equilibrium $\hat{x} = (1, 1)$ in Example 3.7. -/
theorem example3_7_unique_equilibrium {xHat : Example3_7Space}
    (hx : IsGeneralizedOrdinalNashEquilibrium example3_7_K example3_7_pref xHat) :
    xHat = WithLp.toLp 2 ![1, 1] := by
  rw [isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour] at hx
  rcases hx with ⟨hxK, hdisj⟩
  have hcoord : ∀ ν : Fin 2, xHat ν = 1 := by
    intro ν
    have hmem : xHat ν ∈ Set.Icc (-1 : ℝ) 1 := hxK ν
    have hnot_lt : ¬ xHat ν < 1 := by
      intro hlt
      have h1U : (1 : ℝ) ∈ strictUpperContour example3_7_pref ν xHat := by
        rw [example3_7_strictUpperContour_eq]
        exact hlt
      have h1K : (1 : ℝ) ∈ example3_7_K ν (rivalOf xHat ν) := by
        simp [example3_7_K]
      exact Set.disjoint_left.mp (hdisj ν) h1U h1K
    linarith [hmem.2]
  ext ν
  fin_cases ν
  · simpa using hcoord 0
  · simpa using hcoord 1

/-- In Example 3.7, $Q_0(x)$ can be empty on $\mathbb{R}^2$: e.g., $Q_0(2, 0) = \emptyset$. -/
theorem example3_7_Q_empty_of_gt_one :
    example3_7_Q 0 (WithLp.toLp 2 ![2, 0]) = ∅ := by
  rw [example3_7_Q_eq]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hz hge
  change (2 : ℝ) ≤ z at hge
  linarith [hz.2]

/-- Obstruction to Scalzo (2022, Definition 5) uniform quasiconcavity in Example 3.7:
the endpoints $z_1 = -1, z_2 = 1 \in X_0$ satisfy $z_2 \in Q_0(1, 0)$, yet their convex
combination $z = \frac{1}{2}(-1) + \frac{1}{2}(1) = 0 \in \mathrm{conv}\{-1, 1\}$ satisfies
$0 \notin Q_0(1, 0)$. -/
theorem example3_7_Q_not_uniform_quasiconcave :
    ∃ (z₁ z₂ z : ℝ),
      z₁ ∈ example3_7_X 0 ∧
      z₂ ∈ example3_7_X 0 ∧
      z ∈ convexHull ℝ ({z₁, z₂} : Set ℝ) ∧
      ∃ x : Example3_7Space,
        x ∈ GameTheory.piLpStrategySet example3_7_X ∧
        z₂ ∈ example3_7_Q 0 x ∧
        z ∉ example3_7_Q 0 x := by
  refine ⟨-1, 1, 0, by simp [example3_7_X], by simp [example3_7_X], ?_,
    WithLp.toLp 2 ![1, 0], fun ν ↦ ?_, ?_, ?_⟩
  · have hconv : Convex ℝ (convexHull ℝ ({(-1 : ℝ), 1} : Set ℝ)) := convex_convexHull ℝ _
    have hmem1 : (-1 : ℝ) ∈ convexHull ℝ ({(-1 : ℝ), 1} : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have hmem2 : (1 : ℝ) ∈ convexHull ℝ ({(-1 : ℝ), 1} : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have hcomb := hconv hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    convert hcomb using 1
    norm_num
  · fin_cases ν <;> simp [example3_7_X]
  · rw [example3_7_Q_eq]
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    change (1 : ℝ) ≤ 1
    exact le_rfl
  · rw [example3_7_Q_eq]
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, not_and]
    intro _ hge
    change (1 : ℝ) ≤ 0 at hge
    linarith

end Example3_7

section EuclideanInstantiations

/-- The joint Euclidean product space $\mathbb{R}^n = \prod_{\nu \in \iota} \mathbb{R}^{n_\nu}$
with $\ell^2$ inner product, where player $\nu$ controls $x^\nu \in \mathbb{R}^{n_\nu}$. -/
abbrev EuclideanProductSpace {ι : Type*} (n : ι → ℕ) : Type _ :=
  PiLp 2 (fun ν : ι ↦ EuclideanSpace ℝ (Fin (n ν)))

/-- **Theorem 3.1 on $\prod_{\nu \in \iota} \mathbb{R}^{n_\nu}$**: every solution of
$\mathrm{SVIP}(N_0, K)$ is a generalized ordinal Nash equilibrium. -/
theorem isGeneralizedOrdinalNashEquilibrium_of_mem_svip_euclidean
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    {K : ∀ ν, RivalProfile (fun ν ↦ EuclideanSpace ℝ (Fin (n ν))) ν →
      Set (EuclideanSpace ℝ (Fin (n ν)))}
    {pref : ι → EuclideanProductSpace n → EuclideanProductSpace n → Prop}
    (hK_ne : ∀ ν w, (K ν w).Nonempty)
    (hU_open : ∀ ν x, IsOpen (strictUpperContour pref ν x))
    {xHat : EuclideanProductSpace n}
    (hx : xHat ∈ svipSet (nonzeroNormalConeMap pref) (jointConstraint K)) :
    IsGeneralizedOrdinalNashEquilibrium K pref xHat :=
  isGeneralizedOrdinalNashEquilibrium_of_mem_svip_nonzeroNormalConeMap hK_ne hU_open hx

/-- **Theorem 3.2 on $\prod_{\nu \in \iota} \mathbb{R}^{n_\nu}$**: every generalized ordinal
Nash equilibrium solves $\mathrm{SVIP}(N_0, K)$. -/
theorem mem_svip_of_isGeneralizedOrdinalNashEquilibrium_euclidean
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    {K : ∀ ν, RivalProfile (fun ν ↦ EuclideanSpace ℝ (Fin (n ν))) ν →
      Set (EuclideanSpace ℝ (Fin (n ν)))}
    {pref : ι → EuclideanProductSpace n → EuclideanProductSpace n → Prop}
    (hK_ne : ∀ ν w, (K ν w).Nonempty)
    (hK_closed : ∀ ν w, IsClosed (K ν w))
    (hK_conv : ∀ ν w, Convex ℝ (K ν w))
    (hU_conv : ∀ ν x, Convex ℝ (strictUpperContour pref ν x))
    (hx_cl : ∀ ν x, x ν ∈ closure (strictUpperContour pref ν x))
    {xHat : EuclideanProductSpace n}
    (hgne : IsGeneralizedOrdinalNashEquilibrium K pref xHat) :
    xHat ∈ svipSet (nonzeroNormalConeMap pref) (jointConstraint K) :=
  mem_svip_nonzeroNormalConeMap_of_isGeneralizedOrdinalNashEquilibrium
    hK_ne hK_closed hK_conv hU_conv hx_cl hgne

/-- **Theorem 3.6 on $\prod_{\nu \in \iota} \mathbb{R}^{n_\nu}$ ($n_\nu \ge 1$)**: existence of a
generalized ordinal Nash equilibrium on finite-dimensional Euclidean product spaces. -/
theorem exists_isGeneralizedOrdinalNashEquilibrium_euclidean
    {ι : Type*} [Finite ι] [DecidableEq ι] {n : ι → ℕ} [∀ ν, NeZero (n ν)]
    {X : ∀ ν, Set (EuclideanSpace ℝ (Fin (n ν)))}
    {K : ∀ ν, RivalProfile (fun ν ↦ EuclideanSpace ℝ (Fin (n ν))) ν →
      Set (EuclideanSpace ℝ (Fin (n ν)))}
    {pref : ι → EuclideanProductSpace n → EuclideanProductSpace n → Prop}
    (hX_ne : ∀ ν, (X ν).Nonempty)
    (hX_conv : ∀ ν, Convex ℝ (X ν))
    (hX_comp : ∀ ν, IsCompact (X ν))
    (hK_sub : ∀ ν w, K ν w ⊆ X ν)
    (hK_ne : ∀ ν w, (K ν w).Nonempty)
    (hK_closed : ∀ ν w, IsClosed (K ν w))
    (hK_conv : ∀ ν w, Convex ℝ (K ν w))
    (hK_uhc : ∀ ν, UpperHemicontinuous (K ν))
    (hK_lhc : ∀ ν, LowerHemicontinuous (K ν))
    (hU_conv : ∀ ν x, Convex ℝ (strictUpperContour pref ν x))
    (hU_open : ∀ ν x, IsOpen (strictUpperContour pref ν x))
    (hU_lhc : ∀ ν, LowerHemicontinuous (strictUpperContour pref ν)) :
    ∃ xHat : EuclideanProductSpace n, IsGeneralizedOrdinalNashEquilibrium K pref xHat :=
  exists_isGeneralizedOrdinalNashEquilibrium
    hX_ne hX_conv hX_comp hK_sub hK_ne hK_closed hK_conv hK_uhc hK_lhc hU_conv hU_open hU_lhc

/-- **Corollary 3.8 on $\prod_{\nu \in \iota} \mathbb{R}^{n_\nu}$ ($n_\nu \ge 1$)**:
Arrow–Debreu existence theorem for generalized Nash equilibria with continuous quasiconcave
utility functions $\theta_\nu$. -/
theorem exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn_euclidean
    {ι : Type*} [Finite ι] [DecidableEq ι] {n : ι → ℕ} [∀ ν, NeZero (n ν)]
    {X : ∀ ν, Set (EuclideanSpace ℝ (Fin (n ν)))}
    {K : ∀ ν, RivalProfile (fun ν ↦ EuclideanSpace ℝ (Fin (n ν))) ν →
      Set (EuclideanSpace ℝ (Fin (n ν)))}
    {θ : ι → EuclideanProductSpace n → ℝ}
    (hX_ne : ∀ ν, (X ν).Nonempty)
    (hX_conv : ∀ ν, Convex ℝ (X ν))
    (hX_comp : ∀ ν, IsCompact (X ν))
    (hK_sub : ∀ ν w, K ν w ⊆ X ν)
    (hK_ne : ∀ ν w, (K ν w).Nonempty)
    (hK_closed : ∀ ν w, IsClosed (K ν w))
    (hK_conv : ∀ ν w, Convex ℝ (K ν w))
    (hK_uhc : ∀ ν, UpperHemicontinuous (K ν))
    (hK_lhc : ∀ ν, LowerHemicontinuous (K ν))
    (hθ_cont : ∀ ν, Continuous (θ ν))
    (hθ_qc : ∀ ν w,
      QuasiconcaveOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin (n ν)) ↦
        θ ν (combineStrategy ν y w))) :
    ∃ xHat : EuclideanProductSpace n,
      IsGeneralizedOrdinalNashEquilibrium K (utilityPref θ) xHat :=
  exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn
    hX_ne hX_conv hX_comp hK_sub hK_ne hK_closed hK_conv hK_uhc hK_lhc hθ_cont hθ_qc

end EuclideanInstantiations

end Papers.arxiv_2301_12327
