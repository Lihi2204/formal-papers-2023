module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Ertai Luo, Stanley Bak, Yifan
   Sun, "On the Difficulty of Intersection Checking with Polynomial Zonotopes", arXiv:2305.09901
   (v1), https://arxiv.org/abs/2305.09901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09901/README.md.
-/

public import Papers.arxiv_2305_09901.Optimization
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevOddBounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Overapproximate-and-Split Refinement, Non-Monotonicity, and Chebyshev Unboundedness

Formalizes the zonotope overapproximation, domain-splitting operator, non-monotonicity
counterexample, and Chebyshev unboundedness lower bound from Section 4 of `arXiv:2305.09901v1`:
- **Zonotope overapproximation**: `PolynomialZonotope.zonotopeApprox` shifts the center by half of
  each even-exponent dependent generator and retains half-length generators for even terms and
  full-length generators for odd terms, enclosing the original polynomial zonotope.
- **Domain splitting**: `PolynomialZonotope.splitWithSign`, `PolynomialZonotope.splitLeft`, and
  `PolynomialZonotope.splitRight` bisect a chosen dependent factor $\alpha_s \in [-1, 1]$ into
  left and right sub-domains, preserving the exact union of represented sets.
- **Non-monotonicity of overapproximation**: the 1-dimensional quadratic polynomial zonotope
  `pzNonMono` ($\alpha^2$ for $\alpha \in [-1, 1]$) has zero overapproximation error prior to
  splitting, whereas bisecting $\alpha \in [-1, 1]$ into $[-1, 0] \cup [0, 1]$ introduces a
  linear term whose zonotope overapproximation strictly enlarges the enclosure to $[-1/4, 1]$.
- **Unbounded overapproximation error**: the family `chebyshevOddPZ l` representing the odd
  Chebyshev polynomials $T_{2l+1}(\alpha)$ on $[-1, 1]$ remains contained in $[-1, 1]$ while its
  zonotope overapproximation grows at least as $2^{2l} - 1 \to \infty$ in $\ell_1$ Hausdorff
  distance.

## Main declarations

- `Zonotope.toSetLp_nonempty`, `Zonotope.isCompact_toSetLp`: nonemptiness and compactness of
  $\ell_1$-embedded zonotopes.
- `PolynomialZonotope.zonotopeApprox`, `PolynomialZonotope.subset_zonotopeApprox`,
  `PolynomialZonotope.toSetLp_subset_zonotopeApprox`: zonotope enclosure of a polynomial
  zonotope.
- `PolynomialZonotope.splitTerms`, `PolynomialZonotope.splitWithSign`,
  `PolynomialZonotope.splitLeft`, `PolynomialZonotope.splitRight`,
  `PolynomialZonotope.sum_splitTerms_eq_of_zero`,
  `PolynomialZonotope.exists_exp_ne_zero_of_splitWithSign`,
  `PolynomialZonotope.exists_col_le_of_splitWithSign`,
  `PolynomialZonotope.splitWithSign_eval`,
  `PolynomialZonotope.toSet_eq_splitLeft_union_splitRight`,
  `PolynomialZonotope.toSetLp_eq_splitLeft_union_splitRight`: factor bisection and exact union
  decomposition.
- `pzNonMono`, `pzNonMono_toSet_eq`, `pzNonMono_zonotopeApprox_toSet_eq`,
  `pzNonMono_splitLeft_zonotopeApprox_toSet_eq`,
  `pzNonMono_splitRight_zonotopeApprox_toSet_eq`, `pzNonMono_zonotopeApprox_ssubset_union`,
  `pzNonMono_hausdorffDist_lt`: strict degradation of zonotope overapproximation under splitting.
- `chebyshevOddPZ`, `chebyshevOddPZ_eval`, `chebyshevOddPZ_toSet_subset`,
  `chebyshevOddPZ_hausdorffDist_ge`, `chebyshevOddPZ_hausdorffDist_unbounded`,
  `tendsto_chebyshevOddPZ_hausdorffDist`: exponential divergence of zonotope overapproximation
  error on odd Chebyshev polynomials.

## Source correspondence

- `polynomial_zonotope_refinement.tex`
  (Section 4, `arXiv:2305.09901v1`):
  - Definition 4: `PolynomialZonotope.zonotopeApprox`,
    `PolynomialZonotope.subset_zonotopeApprox`,
    `PolynomialZonotope.toSetLp_subset_zonotopeApprox`.
  - Split operator and Proposition 1: `PolynomialZonotope.splitTerms`,
    `PolynomialZonotope.splitWithSign`, `PolynomialZonotope.splitLeft`,
    `PolynomialZonotope.splitRight`, `PolynomialZonotope.splitWithSign_eval`,
    `PolynomialZonotope.toSet_eq_splitLeft_union_splitRight`,
    `PolynomialZonotope.toSetLp_eq_splitLeft_union_splitRight`.
  - Proposition 2: `pzNonMono`, `pzNonMono_toSet_eq`,
    `pzNonMono_zonotopeApprox_toSet_eq`, `pzNonMono_splitLeft_zonotopeApprox_toSet_eq`,
    `pzNonMono_splitRight_zonotopeApprox_toSet_eq`, `pzNonMono_zonotopeApprox_ssubset_union`,
    `pzNonMono_hausdorffDist_lt`.
  - Proposition 3: `chebyshevOddPZ`, `chebyshevOddPZ_eval`,
    `chebyshevOddPZ_toSet_subset`, `chebyshevOddPZ_hausdorffDist_ge`,
    `chebyshevOddPZ_hausdorffDist_unbounded`, `tendsto_chebyshevOddPZ_hausdorffDist`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2305_09901

/-! ### Zonotope $\ell_1$ Compactness and Hausdorff Distance Helpers -/

namespace Zonotope

/-- Every `Z.toSetLp` is nonempty in `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem toSetLp_nonempty {n p : ℕ} (Z : Zonotope n p) : Z.toSetLp.Nonempty :=
  Z.toSet_nonempty.image _

/-- Every `Z.toSetLp` is compact in `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
theorem isCompact_toSetLp {n p : ℕ} (Z : Zonotope n p) : IsCompact Z.toSetLp :=
  Z.isCompact.image (PiLp.continuous_toLp 1 (fun _ : Fin n ↦ ℝ))

end Zonotope

private lemma ite_dec_eq {α : Type*} (P : Prop) (d₁ d₂ : Decidable P) (a b : α) :
    @ite α P d₁ a b = @ite α P d₂ a b := by
  cases d₁ with
  | isFalse h1 => cases d₂ with | isFalse _ => rfl | isTrue h2 => exact absurd h2 h1
  | isTrue h1 => cases d₂ with | isFalse h2 => exact absurd h1 h2 | isTrue _ => rfl

private lemma piLp_one_fin_one_dist_eq (x y : PiLp 1 (fun _ : Fin 1 ↦ ℝ)) :
    dist x y = |x 0 - y 0| := by
  rw [PiLp.dist_eq_of_L1]; simp [Real.dist_eq]

private lemma hausdorffDist_self_eq_zero {α : Type*} [PseudoMetricSpace α] (S : Set α) :
    Metric.hausdorffDist S S = 0 :=
  le_antisymm
    (Metric.hausdorffDist_le_of_mem_dist le_rfl
      (fun x hx ↦ ⟨x, hx, by simp⟩) (fun y hy ↦ ⟨y, hy, by simp⟩))
    Metric.hausdorffDist_nonneg

private lemma le_hausdorffDist_of_forall_le_dist {α : Type*} [PseudoMetricSpace α]
    {S T : Set α} (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    (hT_bdd : Bornology.IsBounded T) {z : α} (hz : z ∈ T) (c : ℝ)
    (hc : ∀ x ∈ S, c ≤ dist z x) :
    c ≤ Metric.hausdorffDist S T := by
  have hinf : c ≤ Metric.infDist z S := (Metric.le_infDist hS_ne).mpr hc
  have hne_top : Metric.hausdorffEDist T S ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨z, hz⟩ hS_ne hT_bdd hS_bdd
  have hle : Metric.infDist z S ≤ Metric.hausdorffDist S T := by
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hz hne_top
  exact hinf.trans hle

/-! ### Definition 4: Zonotope Overapproximation of a Polynomial Zonotope -/

namespace PolynomialZonotope

/-- Zonotope overapproximation $\mathcal{Z}_{\mathrm{approx}}(\mathcal{PZ})$ of a sparse
polynomial zonotope `pz`: shifts the center by half of each even-exponent dependent generator,
keeps independent generators unchanged, and scales even-exponent dependent generators by $1/2$. -/
noncomputable def zonotopeApprox {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    Zonotope n (q + h) where
  center := pz.center +
    ∑ i : Fin h,
      @ite _ (∀ k : Fin r, Even (pz.exp k i)) (Classical.propDecidable _)
        ((1 / 2 : ℝ) • pz.depCol i) 0
  gen := Matrix.of fun l idx ↦
    Fin.addCases (fun j : Fin q ↦ pz.indepGen l j)
      (fun i : Fin h ↦
        @ite _ (∀ k : Fin r, Even (pz.exp k i)) (Classical.propDecidable _)
          ((1 / 2 : ℝ) * pz.depGen l i) (pz.depGen l i)) idx

lemma zonotopeApprox_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.zonotopeApprox =
      { center := pz.center +
          ∑ i : Fin h,
            @ite _ (∀ k : Fin r, Even (pz.exp k i)) (Classical.propDecidable _)
              ((1 / 2 : ℝ) • pz.depCol i) 0
        gen := Matrix.of fun l idx ↦
          Fin.addCases (fun j : Fin q ↦ pz.indepGen l j)
            (fun i : Fin h ↦
              @ite _ (∀ k : Fin r, Even (pz.exp k i)) (Classical.propDecidable _)
                ((1 / 2 : ℝ) * pz.depGen l i) (pz.depGen l i)) idx } := rfl

@[simp, grind =]
lemma zonotopeApprox_center {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.zonotopeApprox.center =
      pz.center +
        ∑ i : Fin h,
          @ite _ (∀ k : Fin r, Even (pz.exp k i)) (Classical.propDecidable _)
            ((1 / 2 : ℝ) • pz.depCol i) 0 := rfl

@[simp, grind =]
lemma zonotopeApprox_gen {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (l : Fin n) (idx : Fin (q + h)) :
    pz.zonotopeApprox.gen l idx =
      Fin.addCases (fun j : Fin q ↦ pz.indepGen l j)
        (fun i : Fin h ↦
          @ite _ (∀ k : Fin r, Even (pz.exp k i)) (Classical.propDecidable _)
            ((1 / 2 : ℝ) * pz.depGen l i) (pz.depGen l i)) idx := rfl

/-- Soundness of zonotope overapproximation: every point of `pz.toSet` belongs to
`pz.zonotopeApprox.toSet`. -/
theorem subset_zonotopeApprox {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.toSet ⊆ pz.zonotopeApprox.toSet := by
  classical
  intro x hx
  obtain ⟨α, β, hα, hβ, rfl⟩ := (pz.mem_toSet_iff x).mp hx
  have hmon_abs : ∀ i : Fin h, |pz.monomial α i| ≤ 1 := fun i ↦ by
    rw [pz.monomial_def, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ ?_
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hα k))
  have hmon_nonneg : ∀ i : Fin h, (∀ k : Fin r, Even (pz.exp k i)) → 0 ≤ pz.monomial α i := by
    intro i heven
    rw [pz.monomial_def]
    refine Finset.prod_nonneg fun k _ ↦ ?_
    rcases heven k with ⟨m, hm⟩
    rw [hm, ← two_mul, pow_mul]
    exact pow_nonneg (sq_nonneg (α k)) m
  let γ : Fin (q + h) → ℝ :=
    Fin.addCases β fun i : Fin h ↦
      if (∀ k : Fin r, Even (pz.exp k i)) then 2 * pz.monomial α i - 1 else pz.monomial α i
  refine (pz.zonotopeApprox.mem_toSet_iff _).mpr ⟨γ, fun idx ↦ ?_, ?_⟩
  · induction idx using Fin.addCases with
    | left j => simp only [γ, Fin.addCases_left]; exact hβ j
    | right i =>
      simp only [γ, Fin.addCases_right]
      split_ifs with heven
      · have h0 := hmon_nonneg i heven
        have h1 := (abs_le.mp (hmon_abs i)).2
        rw [Set.mem_Icc]; constructor <;> linarith
      · exact abs_le.mp (hmon_abs i)
  · ext l
    rw [Zonotope.eval_apply, pz.zonotopeApprox_center, pz.eval_apply]
    simp only [Pi.add_apply, Finset.sum_apply, apply_ite (fun v : Fin n → ℝ ↦ v l),
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul, depCol_apply]
    rw [Fin.sum_univ_add]
    have hq_sum :
        (∑ j : Fin q, γ (Fin.castAdd h j) * pz.zonotopeApprox.gen l (Fin.castAdd h j)) =
          ∑ j : Fin q, β j * pz.indepGen l j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [γ]
    have hh_sum :
        (∑ i : Fin h,
          @ite ℝ (∀ k : Fin r, Even (pz.exp k i)) (Classical.propDecidable _)
            ((1 / 2 : ℝ) * pz.depGen l i) 0) +
          (∑ i : Fin h, γ (Fin.natAdd q i) * pz.zonotopeApprox.gen l (Fin.natAdd q i)) =
          ∑ i : Fin h, pz.monomial α i * pz.depGen l i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [γ, Fin.addCases_right, pz.zonotopeApprox_gen]
      rw [ite_dec_eq (∀ k : Fin r, Even (pz.exp k i)) _ (Classical.propDecidable _)]
      split_ifs <;> ring
    linarith

/-- Soundness of zonotope overapproximation in the $\ell_1$-normed embedding. -/
theorem toSetLp_subset_zonotopeApprox {n r h q : ℕ} (pz : PolynomialZonotope n r h q) :
    pz.toSetLp ⊆ pz.zonotopeApprox.toSetLp :=
  Set.image_mono pz.subset_zonotopeApprox

/-! ### Split Operator and Exact Union Decomposition -/

/-- List of `(i, ξ)` pairs indexing the non-constant monomial terms arising when expanding factor
`s : Fin r` via the binomial substitution $\alpha_s \mapsto \sigma (1 + \alpha_s) / 2$. -/
def splitTerms {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) :
    List (Fin h × ℕ) :=
  (List.finRange h).flatMap fun i ↦
    ((List.range (pz.exp s i + 1)).filter fun ξ ↦
      decide (∃ k : Fin r, (if k = s then ξ else pz.exp k i) ≠ 0)).map fun ξ ↦ (i, ξ)

lemma splitTerms_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) :
    pz.splitTerms s =
      (List.finRange h).flatMap fun i ↦
        ((List.range (pz.exp s i + 1)).filter fun ξ ↦
          decide (∃ k : Fin r, (if k = s then ξ else pz.exp k i) ≠ 0)).map
          fun ξ ↦ (i, ξ) := rfl

private lemma mem_splitTerms_iff {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r)
    (p : Fin h × ℕ) :
    p ∈ pz.splitTerms s ↔
      p.2 ≤ pz.exp s p.1 ∧ ∃ k : Fin r, (if k = s then p.2 else pz.exp k p.1) ≠ 0 := by
  simp only [splitTerms, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ξ, ⟨hξ, hex⟩, rfl⟩; exact ⟨Nat.lt_succ_iff.mp hξ, hex⟩
  · rintro ⟨hξ, hex⟩; exact ⟨p.1, p.2, ⟨Nat.lt_succ_of_le hξ, hex⟩, Prod.ext rfl rfl⟩

/-- Half-domain polynomial zonotope obtained by substituting
$\alpha_s \mapsto \sigma (1 + \alpha_s) / 2$ along factor `s : Fin r`. -/
noncomputable def splitWithSign {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (s : Fin r) (σ : ℝ) :
    PolynomialZonotope n r (pz.splitTerms s).length q where
  center := pz.center + ∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1),
    if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then
      ((σ ^ pz.exp s i * ((pz.exp s i).choose ξ : ℝ)) / (2 : ℝ) ^ pz.exp s i) • pz.depCol i
    else 0
  depGen := Matrix.of fun l idx ↦
    let p := (pz.splitTerms s)[idx]
    ((σ ^ pz.exp s p.1 * ((pz.exp s p.1).choose p.2 : ℝ)) / (2 : ℝ) ^ pz.exp s p.1) *
      pz.depGen l p.1
  indepGen := pz.indepGen
  exp := Matrix.of fun k idx ↦
    let p := (pz.splitTerms s)[idx]
    if k = s then p.2 else pz.exp k p.1

lemma splitWithSign_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) (σ : ℝ) :
    pz.splitWithSign s σ =
      { center := pz.center + ∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1),
          if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then
            ((σ ^ pz.exp s i * ((pz.exp s i).choose ξ : ℝ)) / (2 : ℝ) ^ pz.exp s i) •
              pz.depCol i
          else 0
        depGen := Matrix.of fun l idx ↦
          let p := (pz.splitTerms s)[idx]
          ((σ ^ pz.exp s p.1 * ((pz.exp s p.1).choose p.2 : ℝ)) / (2 : ℝ) ^ pz.exp s p.1) *
            pz.depGen l p.1
        indepGen := pz.indepGen
        exp := Matrix.of fun k idx ↦
          let p := (pz.splitTerms s)[idx]
          if k = s then p.2 else pz.exp k p.1 } := rfl

@[simp, grind =]
lemma splitWithSign_center {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) (σ : ℝ) :
    (pz.splitWithSign s σ).center =
      pz.center + ∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1),
        if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then
          ((σ ^ pz.exp s i * ((pz.exp s i).choose ξ : ℝ)) / (2 : ℝ) ^ pz.exp s i) •
            pz.depCol i
        else 0 := rfl

@[simp, grind =]
lemma splitWithSign_depGen {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) (σ : ℝ)
    (l : Fin n) (idx : Fin (pz.splitTerms s).length) :
    (pz.splitWithSign s σ).depGen l idx =
      let p := (pz.splitTerms s)[idx]
      ((σ ^ pz.exp s p.1 * ((pz.exp s p.1).choose p.2 : ℝ)) / (2 : ℝ) ^ pz.exp s p.1) *
        pz.depGen l p.1 := rfl

@[simp, grind =]
lemma splitWithSign_indepGen {n r h q : ℕ} (pz : PolynomialZonotope n r h q)
    (s : Fin r) (σ : ℝ) :
    (pz.splitWithSign s σ).indepGen = pz.indepGen := rfl

@[simp, grind =]
lemma splitWithSign_exp {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) (σ : ℝ)
    (k : Fin r) (idx : Fin (pz.splitTerms s).length) :
    (pz.splitWithSign s σ).exp k idx =
      let p := (pz.splitTerms s)[idx]
      if k = s then p.2 else pz.exp k p.1 := rfl

/-- Right half-domain ($\alpha_s \in [0, 1]$, via $\alpha_s \mapsto (1 + \alpha_s) / 2$)
obtained by splitting `pz` along factor `s : Fin r`. -/
noncomputable def splitLeft {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) :
    PolynomialZonotope n r (pz.splitTerms s).length q :=
  pz.splitWithSign s 1

lemma splitLeft_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) :
    pz.splitLeft s = pz.splitWithSign s 1 := rfl

/-- Left half-domain ($\alpha_s \in [-1, 0]$, via $\alpha_s \mapsto -(1 + \alpha_s) / 2$)
obtained by splitting `pz` along factor `s : Fin r`. -/
noncomputable def splitRight {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) :
    PolynomialZonotope n r (pz.splitTerms s).length q :=
  pz.splitWithSign s (-1)

lemma splitRight_def {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) :
    pz.splitRight s = pz.splitWithSign s (-1) := rfl

private lemma list_sum_filter_map {α : Type*} (l : List α) (p : α → Bool) (g : α → ℝ) :
    ((l.filter p).map g).sum = (l.map fun x ↦ if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih => cases hp : p a <;> simp [hp, ih]

private lemma list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private lemma list_sum_range (n : ℕ) (g : ℕ → ℝ) :
    ((List.range n).map g).sum = ∑ ξ ∈ Finset.range n, g ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Summation over `pz.splitTerms s` agrees with the double sum over `(i, ξ)` whenever terms with
all-zero post-split exponents vanish. -/
theorem sum_splitTerms_eq_of_zero {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r)
    (f : Fin h → ℕ → ℝ)
    (hf : ∀ i ξ, (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) → f i ξ = 0) :
    (∑ idx : Fin (pz.splitTerms s).length,
      f (pz.splitTerms s)[idx].1 (pz.splitTerms s)[idx].2) =
      ∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1), f i ξ := by
  let g : Fin h × ℕ → ℝ := fun p ↦ f p.1 p.2
  have h1 : (∑ idx : Fin (pz.splitTerms s).length, g (pz.splitTerms s)[idx]) =
      ((pz.splitTerms s).map g).sum := by simp
  change (∑ idx : Fin (pz.splitTerms s).length, g (pz.splitTerms s)[idx]) = _
  rw [h1, splitTerms, list_sum_flatMap]
  have hfin : ∀ φ : Fin h → ℝ, ((List.finRange h).map φ).sum = ∑ i : Fin h, φ i := fun φ ↦ by
    simp [Fin.sum_univ_def]
  rw [hfin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [List.map_map, Function.comp_def, g]
  rw [list_sum_filter_map, list_sum_range]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  by_cases hex : ∃ k : Fin r, (if k = s then ξ else pz.exp k i) ≠ 0
  · simp [hex]
  · have hall : ∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0 := by
      push Not at hex; exact hex
    simp [hex, hf i ξ hall]

/-- Every dependent column of `pz.splitWithSign s σ` has at least one nonzero exponent. -/
theorem exists_exp_ne_zero_of_splitWithSign {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (s : Fin r) (σ : ℝ)
    (idx : Fin (pz.splitTerms s).length) :
    ∃ k : Fin r, (pz.splitWithSign s σ).exp k idx ≠ 0 := by
  have hmem := (mem_splitTerms_iff pz s (pz.splitTerms s)[idx]).mp (List.getElem_mem idx.isLt)
  simpa [splitWithSign_exp] using hmem.2

/-- Every dependent column of `pz.splitWithSign s σ` is dominated coordinatewise by some
dependent exponent column of `pz`. -/
theorem exists_col_le_of_splitWithSign {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (s : Fin r) (σ : ℝ)
    (idx : Fin (pz.splitTerms s).length) :
    ∃ i : Fin h, ∀ k : Fin r, (pz.splitWithSign s σ).exp k idx ≤ pz.exp k i := by
  have hmem := (mem_splitTerms_iff pz s (pz.splitTerms s)[idx]).mp (List.getElem_mem idx.isLt)
  refine ⟨(pz.splitTerms s)[idx].1, fun k ↦ ?_⟩
  rw [splitWithSign_exp]
  split_ifs with hks
  · subst hks; exact hmem.1
  · exact le_rfl

/-- Exact evaluation identity for `pz.splitWithSign s σ`: evaluating at `(α, β)` coincides with
evaluating `pz` at `(Function.update α s (σ * (1 + α s) / 2), β)`. -/
theorem splitWithSign_eval {n r h q : ℕ} (pz : PolynomialZonotope n r h q) (s : Fin r) (σ : ℝ)
    (α : Fin r → ℝ) (β : Fin q → ℝ) :
    (pz.splitWithSign s σ).eval α β =
      pz.eval (Function.update α s (σ * (1 + α s) / 2)) β := by
  let α' : Fin r → ℝ := Function.update α s (σ * (1 + α s) / 2)
  have hbinom : ∀ i : Fin h,
      pz.monomial α' i =
        ∑ ξ ∈ Finset.range (pz.exp s i + 1),
          ((σ ^ pz.exp s i * ((pz.exp s i).choose ξ : ℝ)) / (2 : ℝ) ^ pz.exp s i) *
            ∏ k : Fin r, α k ^ (if k = s then ξ else pz.exp k i) := by
    intro i
    let d : ℕ := pz.exp s i
    rw [pz.monomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    have hrest :
        ∏ k ∈ Finset.univ.erase s, α' k ^ pz.exp k i =
          ∏ k ∈ Finset.univ.erase s, α k ^ pz.exp k i :=
      Finset.prod_congr rfl fun k hk ↦ by
        dsimp only [α']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hs_eq : α' s = (σ / 2) * (α s + 1) := by
      simp only [α', Function.update_self]; ring
    have hpow_add : (α s + 1) ^ d =
        ∑ ξ ∈ Finset.range (d + 1), (d.choose ξ : ℝ) * α s ^ ξ := by
      rw [add_pow]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_; simp [mul_comm]
    have hpow_s : α' s ^ d =
        ∑ ξ ∈ Finset.range (d + 1),
          ((σ ^ d * (d.choose ξ : ℝ)) / (2 : ℝ) ^ d) * α s ^ ξ := by
      rw [hs_eq, mul_pow, div_pow, hpow_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_; ring
    rw [hrest, hpow_s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hprod_ξ :
        α s ^ ξ * ∏ k ∈ Finset.univ.erase s, α k ^ pz.exp k i =
          ∏ k : Fin r, α k ^ (if k = s then ξ else pz.exp k i) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k ↦ α k ^ (if k = s then ξ else pz.exp k i)) (Finset.mem_univ s)]
      simp only [↓reduceIte]; congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right fun h ↦ (Finset.ne_of_mem_erase hk h).elim]
    rw [mul_assoc, hprod_ξ]
  ext l
  rw [eval_apply, splitWithSign_center, splitWithSign_indepGen, eval_apply]
  simp only [Pi.add_apply, Finset.sum_apply, apply_ite (fun v : Fin n → ℝ ↦ v l),
    Pi.zero_apply, Pi.smul_apply, smul_eq_mul, depCol_apply]
  let term : Fin h → ℕ → ℝ := fun i ξ ↦
    ((σ ^ pz.exp s i * ((pz.exp s i).choose ξ : ℝ)) / (2 : ℝ) ^ pz.exp s i) *
      (∏ k : Fin r, α k ^ (if k = s then ξ else pz.exp k i)) * pz.depGen l i
  have hcenter_eq :
      (∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1),
        if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then
          ((σ ^ pz.exp s i * ((pz.exp s i).choose ξ : ℝ)) / (2 : ℝ) ^ pz.exp s i) *
            pz.depGen l i
        else 0) =
      ∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1),
        if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then term i ξ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
    split_ifs with hz
    · have hprod1 : (∏ k : Fin r, α k ^ (if k = s then ξ else pz.exp k i)) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by rw [hz k, pow_zero]
      dsimp only [term]; rw [hprod1, mul_one]
    · rfl
  have hdep_eq :
      (∑ idx : Fin (pz.splitTerms s).length,
        (pz.splitWithSign s σ).monomial α idx * (pz.splitWithSign s σ).depGen l idx) =
      ∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1),
        if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then 0 else term i ξ := by
    have hidx : ∀ idx : Fin (pz.splitTerms s).length,
        (pz.splitWithSign s σ).monomial α idx * (pz.splitWithSign s σ).depGen l idx =
          (fun i ξ ↦ if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then 0 else term i ξ)
            (pz.splitTerms s)[idx].1 (pz.splitTerms s)[idx].2 := by
      intro idx
      obtain ⟨k₀, hk₀⟩ := pz.exists_exp_ne_zero_of_splitWithSign s σ idx
      rw [splitWithSign_exp] at hk₀
      have hnot : ¬ ∀ k : Fin r,
          (if k = s then (pz.splitTerms s)[idx].2 else pz.exp k (pz.splitTerms s)[idx].1) = 0 :=
        fun h ↦ hk₀ (h k₀)
      dsimp only; rw [ite_eq_right fun h ↦ (hnot h).elim]
      simp only [monomial_def, splitWithSign_exp, splitWithSign_depGen, term]; ring
    simp_rw [hidx]
    exact pz.sum_splitTerms_eq_of_zero s
      (fun i ξ ↦ if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then 0 else term i ξ)
      fun i ξ hz ↦ by simp [hz]
  have hcomb :
      (∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1),
        if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then term i ξ else 0) +
      (∑ i : Fin h, ∑ ξ ∈ Finset.range (pz.exp s i + 1),
        if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then 0 else term i ξ) =
      ∑ i : Fin h, pz.monomial α' i * pz.depGen l i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hsplit_sum :
        (∑ ξ ∈ Finset.range (pz.exp s i + 1),
          ((if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then term i ξ else 0) +
           (if (∀ k : Fin r, (if k = s then ξ else pz.exp k i) = 0) then 0 else term i ξ))) =
        ∑ ξ ∈ Finset.range (pz.exp s i + 1), term i ξ :=
      Finset.sum_congr rfl fun ξ _ ↦ by split_ifs <;> ring
    rw [hsplit_sum, hbinom i, Finset.sum_mul]
  rw [hcenter_eq, hdep_eq, add_assoc (pz.center l), hcomb]

/-- **Exact split union identity**: bisecting factor `s` decomposes `pz.toSet` as the union
`(pz.splitLeft s).toSet ∪ (pz.splitRight s).toSet`. -/
theorem toSet_eq_splitLeft_union_splitRight {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (s : Fin r) :
    pz.toSet = (pz.splitLeft s).toSet ∪ (pz.splitRight s).toSet := by
  ext x
  simp only [Set.mem_union, mem_toSet_iff]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    rcases le_total 0 (α s) with hs | hs
    · left
      let α' : Fin r → ℝ := Function.update α s (2 * α s - 1)
      refine ⟨α', β, fun k ↦ ?_, hβ, ?_⟩
      · by_cases hk : k = s
        · subst hk; simp only [α', Function.update_self, Set.mem_Icc]
          have h1 := (hα k).2; constructor <;> linarith
        · simp only [α', Function.update_of_ne hk]; exact hα k
      · rw [splitLeft_def, splitWithSign_eval]; congr 1; ext k
        by_cases hk : k = s
        · subst hk; simp only [α', Function.update_self]; ring
        · simp only [α', Function.update_of_ne hk]
    · right
      let α' : Fin r → ℝ := Function.update α s (-2 * α s - 1)
      refine ⟨α', β, fun k ↦ ?_, hβ, ?_⟩
      · by_cases hk : k = s
        · subst hk; simp only [α', Function.update_self, Set.mem_Icc]
          have h1 := (hα k).1; constructor <;> linarith
        · simp only [α', Function.update_of_ne hk]; exact hα k
      · rw [splitRight_def, splitWithSign_eval]; congr 1; ext k
        by_cases hk : k = s
        · subst hk; simp only [α', Function.update_self]; ring
        · simp only [α', Function.update_of_ne hk]
  · rintro (⟨α, β, hα, hβ, rfl⟩ | ⟨α, β, hα, hβ, rfl⟩)
    · rw [splitLeft_def, splitWithSign_eval]
      refine ⟨Function.update α s (1 * (1 + α s) / 2), β, fun k ↦ ?_, hβ, rfl⟩
      by_cases hk : k = s
      · subst hk; simp only [Function.update_self, Set.mem_Icc]
        have h1 := (hα k).1; have h2 := (hα k).2; constructor <;> linarith
      · simp only [Function.update_of_ne hk]; exact hα k
    · rw [splitRight_def, splitWithSign_eval]
      refine ⟨Function.update α s ((-1) * (1 + α s) / 2), β, fun k ↦ ?_, hβ, rfl⟩
      by_cases hk : k = s
      · subst hk; simp only [Function.update_self, Set.mem_Icc]
        have h1 := (hα k).1; have h2 := (hα k).2; constructor <;> linarith
      · simp only [Function.update_of_ne hk]; exact hα k

/-- **Exact split union identity in $\ell_1$**: bisecting factor `s` decomposes `pz.toSetLp` as
`(pz.splitLeft s).toSetLp ∪ (pz.splitRight s).toSetLp`. -/
theorem toSetLp_eq_splitLeft_union_splitRight {n r h q : ℕ}
    (pz : PolynomialZonotope n r h q) (s : Fin r) :
    pz.toSetLp = (pz.splitLeft s).toSetLp ∪ (pz.splitRight s).toSetLp := by
  simp only [toSetLp_def, pz.toSet_eq_splitLeft_union_splitRight s, Set.image_union]

end PolynomialZonotope

/-! ### Proposition 2: Non-Monotonicity of Zonotope Overapproximation Under Splitting -/

/-- One-dimensional quadratic polynomial zonotope
$\mathcal{PZ} = \{\alpha^2 \mid \alpha \in [-1, 1]\}$ demonstrating non-monotonicity of zonotope
overapproximation under splitting. -/
def pzNonMono : PolynomialZonotope 1 1 1 0 where
  center := ![0]
  depGen := Matrix.of fun _ _ ↦ 1
  indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
  exp := Matrix.of fun _ _ ↦ 2

lemma pzNonMono_def :
    pzNonMono =
      { center := ![0]
        depGen := Matrix.of fun _ _ ↦ 1
        indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
        exp := Matrix.of fun _ _ ↦ 2 } := rfl

@[simp, grind =]
lemma pzNonMono_center : pzNonMono.center = ![0] := rfl

@[simp, grind =]
lemma pzNonMono_depGen (l : Fin 1) (i : Fin 1) : pzNonMono.depGen l i = 1 := rfl

@[simp, grind =]
lemma pzNonMono_indepGen (l : Fin 1) (j : Fin 0) : pzNonMono.indepGen l j = Fin.elim0 j := rfl

@[simp, grind =]
lemma pzNonMono_exp (k : Fin 1) (i : Fin 1) : pzNonMono.exp k i = 2 := rfl

private lemma pzNonMono_eval_zero (α : Fin 1 → ℝ) (β : Fin 0 → ℝ) :
    pzNonMono.eval α β 0 = (α 0) ^ 2 := by
  simp [PolynomialZonotope.eval_apply, PolynomialZonotope.monomial_def]

/-- Exact represented interval $[0, 1]$ of `pzNonMono`. -/
theorem pzNonMono_toSet_eq :
    pzNonMono.toSet = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc 0 1} := by
  ext x
  simp only [PolynomialZonotope.mem_toSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨α, β, hα, _, rfl⟩
    rw [pzNonMono_eval_zero]; have h1 := (hα 0).1; have h2 := (hα 0).2
    exact ⟨sq_nonneg _, by nlinarith⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨![Real.sqrt (x 0)], Fin.elim0, fun k ↦ ?_, fun j ↦ Fin.elim0 j, ?_⟩
    · fin_cases k; change -1 ≤ Real.sqrt (x 0) ∧ Real.sqrt (x 0) ≤ 1
      exact ⟨by linarith [Real.sqrt_nonneg (x 0)], Real.sqrt_le_one.mpr hx1⟩
    · ext l; fin_cases l
      change pzNonMono.eval ![Real.sqrt (x 0)] Fin.elim0 0 = x 0
      rw [pzNonMono_eval_zero]; simp [Real.sq_sqrt hx0]

/-- Exact represented interval $[0, 1]$ of `pzNonMono.zonotopeApprox` prior to splitting. -/
theorem pzNonMono_zonotopeApprox_toSet_eq :
    pzNonMono.zonotopeApprox.toSet = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc 0 1} := by
  have heven : ∀ k : Fin 1, Even (pzNonMono.exp k 0) := fun _ ↦ ⟨1, rfl⟩
  have heval : ∀ γ : Fin (0 + 1) → ℝ,
      pzNonMono.zonotopeApprox.eval γ 0 = 1 / 2 + γ 0 * (1 / 2) := fun γ ↦ by
    rw [Zonotope.eval_apply, pzNonMono.zonotopeApprox_center]
    simp only [Pi.add_apply, pzNonMono_center, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, PolynomialZonotope.depCol_apply, pzNonMono_depGen,
      Fin.sum_univ_one, ite_eq_left heven, Fin.sum_univ_add, Fin.sum_univ_zero, zero_add,
      pzNonMono.zonotopeApprox_gen, Fin.addCases_right]
    have hidx : Fin.natAdd 0 (0 : Fin 1) = 0 := rfl
    rw [hidx]; ring
  ext x
  simp only [Zonotope.mem_toSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [heval]; have h1 := (hγ 0).1; have h2 := (hγ 0).2; constructor <;> linarith
  · rintro ⟨hx0, hx1⟩
    refine ⟨fun _ ↦ 2 * x 0 - 1, fun _ ↦ ⟨by linarith, by linarith⟩, ?_⟩
    ext l; fin_cases l
    change pzNonMono.zonotopeApprox.eval (fun _ ↦ 2 * x 0 - 1) 0 = x 0
    rw [heval]; ring

/-- Exact represented interval $[-1/4, 1]$ of the zonotope overapproximation of
`pzNonMono.splitLeft 0`. -/
theorem pzNonMono_splitLeft_zonotopeApprox_toSet_eq :
    (pzNonMono.splitLeft 0).zonotopeApprox.toSet =
      {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 / 4 : ℝ) 1} := by
  let i0 : Fin (pzNonMono.splitTerms 0).length := ⟨0, by decide⟩
  let i1 : Fin (pzNonMono.splitTerms 0).length := ⟨1, by decide⟩
  have hnot_even0 : ¬ ∀ k : Fin 1, Even ((pzNonMono.splitLeft 0).exp k i0) := by
    intro h; have h0 := h 0; have hexp0 : (pzNonMono.splitLeft 0).exp 0 i0 = 1 := rfl
    rw [hexp0] at h0; rcases h0 with ⟨m, hm⟩; omega
  have heven1 : ∀ k : Fin 1, Even ((pzNonMono.splitLeft 0).exp k i1) := by
    intro k; fin_cases k; exact ⟨1, rfl⟩
  have hcenter0 : (pzNonMono.splitLeft 0).center 0 = 1 / 4 := by
    rw [PolynomialZonotope.splitLeft_def, PolynomialZonotope.splitWithSign_center]
    simp only [Pi.add_apply, pzNonMono_center, Matrix.cons_val_zero, Finset.sum_apply,
      pzNonMono_exp]
    rw [Fin.sum_univ_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]; norm_num
  have hdep0 : (pzNonMono.splitLeft 0).depGen 0 i0 = 1 / 2 := by
    rw [PolynomialZonotope.splitLeft_def, PolynomialZonotope.splitWithSign_depGen]
    have hp : (pzNonMono.splitTerms 0)[i0] = (0, 1) := rfl
    rw [hp]; norm_num
  have hdep1 : (pzNonMono.splitLeft 0).depGen 0 i1 = 1 / 4 := by
    rw [PolynomialZonotope.splitLeft_def, PolynomialZonotope.splitWithSign_depGen]
    have hp : (pzNonMono.splitTerms 0)[i1] = (0, 2) := rfl
    rw [hp]; norm_num
  let e : Fin 2 ≃ Fin (pzNonMono.splitTerms 0).length := finCongr (by decide)
  have he0 : e 0 = i0 := rfl
  have he1 : e 1 = i1 := rfl
  have heval : ∀ γ : Fin (0 + (pzNonMono.splitTerms 0).length) → ℝ,
      (pzNonMono.splitLeft 0).zonotopeApprox.eval γ 0 =
        3 / 8 + γ (Fin.natAdd 0 i0) * (1 / 2) + γ (Fin.natAdd 0 i1) * (1 / 8) := fun γ ↦ by
    rw [Zonotope.eval_apply, (pzNonMono.splitLeft 0).zonotopeApprox_center]
    simp only [Pi.add_apply, hcenter0, Finset.sum_apply,
      apply_ite (fun v : Fin 1 → ℝ ↦ v 0), Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      PolynomialZonotope.depCol_apply]
    rw [← Equiv.sum_comp e, Fin.sum_univ_two, he0, he1,
      ite_eq_right hnot_even0, ite_eq_left heven1, hdep1]
    rw [Fin.sum_univ_add, Fin.sum_univ_zero, zero_add, ← Equiv.sum_comp e, Fin.sum_univ_two,
      he0, he1]
    simp only [(pzNonMono.splitLeft 0).zonotopeApprox_gen, Fin.addCases_right,
      ite_eq_right hnot_even0, ite_eq_left heven1, hdep0, hdep1]
    ring
  ext x
  simp only [Zonotope.mem_toSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [heval]
    have h0l := (hγ (Fin.natAdd 0 i0)).1; have h0u := (hγ (Fin.natAdd 0 i0)).2
    have h1l := (hγ (Fin.natAdd 0 i1)).1; have h1u := (hγ (Fin.natAdd 0 i1)).2
    constructor <;> linarith
  · rintro ⟨hx0, hx1⟩
    refine ⟨fun _ ↦ (8 * x 0 - 3) / 5, fun _ ↦ ⟨by linarith, by linarith⟩, ?_⟩
    ext l; fin_cases l
    change (pzNonMono.splitLeft 0).zonotopeApprox.eval (fun _ ↦ (8 * x 0 - 3) / 5) 0 = x 0
    rw [heval]; ring

private lemma pzNonMono_splitRight_eq_splitLeft :
    pzNonMono.splitRight 0 = pzNonMono.splitLeft 0 := by
  have hneg : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  ext
  · simp only [PolynomialZonotope.splitRight_def, PolynomialZonotope.splitLeft_def,
      PolynomialZonotope.splitWithSign_center, pzNonMono_exp, hneg, hone]
  · simp only [PolynomialZonotope.splitRight_def, PolynomialZonotope.splitLeft_def,
      PolynomialZonotope.splitWithSign_depGen, pzNonMono_exp, hneg, hone]
  · rfl
  · rfl

/-- Exact represented interval $[-1/4, 1]$ of the zonotope overapproximation of
`pzNonMono.splitRight 0`. -/
theorem pzNonMono_splitRight_zonotopeApprox_toSet_eq :
    (pzNonMono.splitRight 0).zonotopeApprox.toSet =
      {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 / 4 : ℝ) 1} := by
  rw [pzNonMono_splitRight_eq_splitLeft, pzNonMono_splitLeft_zonotopeApprox_toSet_eq]

/-- Strict enclosure degradation under splitting: `pzNonMono.zonotopeApprox.toSet` is a proper
subset of `(pzNonMono.splitLeft 0).zonotopeApprox.toSet ∪
(pzNonMono.splitRight 0).zonotopeApprox.toSet`. -/
theorem pzNonMono_zonotopeApprox_ssubset_union :
    pzNonMono.zonotopeApprox.toSet ⊂
      (pzNonMono.splitLeft 0).zonotopeApprox.toSet ∪
        (pzNonMono.splitRight 0).zonotopeApprox.toSet := by
  rw [pzNonMono_zonotopeApprox_toSet_eq, pzNonMono_splitLeft_zonotopeApprox_toSet_eq,
    pzNonMono_splitRight_zonotopeApprox_toSet_eq, Set.union_self]
  refine ⟨fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩, fun hsub ↦ ?_⟩
  have hmem : (![-1 / 4] : Fin 1 → ℝ) ∈
      {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 / 4 : ℝ) 1} := by
    change (-1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) 1; norm_num
  have hmem' := hsub hmem
  change (-1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 at hmem'
  rw [Set.mem_Icc] at hmem'; linarith

/-- Strict Hausdorff distance increase under splitting: the $\ell_1$ Hausdorff distance from
`pzNonMono.toSetLp` to its unsplit zonotope overapproximation is strictly smaller than to the
union of the split zonotope overapproximations. -/
theorem pzNonMono_hausdorffDist_lt :
    Metric.hausdorffDist pzNonMono.toSetLp pzNonMono.zonotopeApprox.toSetLp <
      Metric.hausdorffDist pzNonMono.toSetLp
        ((pzNonMono.splitLeft 0).zonotopeApprox.toSetLp ∪
          (pzNonMono.splitRight 0).zonotopeApprox.toSetLp) := by
  have heq : pzNonMono.toSetLp = pzNonMono.zonotopeApprox.toSetLp := by
    simp only [PolynomialZonotope.toSetLp_def, Zonotope.toSetLp_def, pzNonMono_toSet_eq,
      pzNonMono_zonotopeApprox_toSet_eq]
  rw [heq, hausdorffDist_self_eq_zero pzNonMono.zonotopeApprox.toSetLp]
  let S := pzNonMono.zonotopeApprox.toSetLp
  let T := (pzNonMono.splitLeft 0).zonotopeApprox.toSetLp ∪
    (pzNonMono.splitRight 0).zonotopeApprox.toSetLp
  have hS_ne : S.Nonempty := pzNonMono.zonotopeApprox.toSetLp_nonempty
  have hS_bdd : Bornology.IsBounded S := pzNonMono.zonotopeApprox.isCompact_toSetLp.isBounded
  have hT_bdd : Bornology.IsBounded T :=
    ((pzNonMono.splitLeft 0).zonotopeApprox.isCompact_toSetLp.union
      (pzNonMono.splitRight 0).zonotopeApprox.isCompact_toSetLp).isBounded
  let zLp : PiLp 1 (fun _ : Fin 1 ↦ ℝ) := (WithLp.equiv 1 (Fin 1 → ℝ)).symm ![-1 / 4]
  have hzT : zLp ∈ T := by
    left; rw [Zonotope.mem_toSetLp_iff, pzNonMono_splitLeft_zonotopeApprox_toSet_eq]
    change (-1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) 1; norm_num
  have hdist : (1 / 4 : ℝ) ≤ Metric.hausdorffDist S T := by
    refine le_hausdorffDist_of_forall_le_dist hS_ne hS_bdd hT_bdd hzT (1 / 4) fun xLp hxLp ↦ ?_
    have hx : WithLp.equiv 1 (Fin 1 → ℝ) xLp ∈ pzNonMono.zonotopeApprox.toSet :=
      (pzNonMono.zonotopeApprox.mem_toSetLp_iff xLp).mp hxLp
    rw [pzNonMono_zonotopeApprox_toSet_eq] at hx
    rw [piLp_one_fin_one_dist_eq]
    have hx0 : 0 ≤ xLp 0 := hx.1
    have hz0 : zLp 0 = -1 / 4 := rfl
    rw [hz0, abs_of_nonpos (by linarith)]; linarith
  linarith

/-! ### Proposition 3: Exponential Unboundedness on Odd Chebyshev Polynomials -/

/-- One-dimensional sparse polynomial zonotope representing the odd Chebyshev polynomial
$T_{2l+1}(\alpha)$ for $\alpha \in [-1, 1]$. -/
noncomputable def chebyshevOddPZ (l : ℕ) : PolynomialZonotope 1 1 (l + 1) 0 where
  center := ![0]
  depGen := Matrix.of fun _ i ↦ (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i.1 + 1)
  indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
  exp := Matrix.of fun _ i ↦ 2 * i.1 + 1

lemma chebyshevOddPZ_def (l : ℕ) :
    chebyshevOddPZ l =
      { center := ![0]
        depGen := Matrix.of fun _ i ↦ (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i.1 + 1)
        indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
        exp := Matrix.of fun _ i ↦ 2 * i.1 + 1 } := rfl

@[simp, grind =]
lemma chebyshevOddPZ_center (l : ℕ) : (chebyshevOddPZ l).center = ![0] := rfl

@[simp, grind =]
lemma chebyshevOddPZ_depGen (l : ℕ) (m : Fin 1) (i : Fin (l + 1)) :
    (chebyshevOddPZ l).depGen m i =
      (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i.1 + 1) := rfl

@[simp, grind =]
lemma chebyshevOddPZ_indepGen (l : ℕ) (m : Fin 1) (j : Fin 0) :
    (chebyshevOddPZ l).indepGen m j = Fin.elim0 j := rfl

@[simp, grind =]
lemma chebyshevOddPZ_exp (l : ℕ) (k : Fin 1) (i : Fin (l + 1)) :
    (chebyshevOddPZ l).exp k i = 2 * i.1 + 1 := rfl

private lemma sum_range_two_mul (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (2 * n), f m =
      (∑ i ∈ Finset.range n, f (2 * i)) + ∑ i ∈ Finset.range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(by omega : 2 * (n + 1) = (2 * n + 1) + 1), Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Evaluation of `chebyshevOddPZ l` at `(α, β)` equals $(T_{2l+1})(\alpha_0)$. -/
theorem chebyshevOddPZ_eval (l : ℕ) (α : Fin 1 → ℝ) (β : Fin 0 → ℝ) :
    (chebyshevOddPZ l).eval α β 0 = (Polynomial.Chebyshev.T ℝ (2 * l + 1)).eval (α 0) := by
  rw [PolynomialZonotope.eval_apply]
  simp only [chebyshevOddPZ_center, Matrix.cons_val_zero, PolynomialZonotope.monomial_def,
    chebyshevOddPZ_exp, Fin.prod_univ_one, chebyshevOddPZ_depGen, zero_add]
  have hβ0 : (∑ j : Fin 0, β j * (chebyshevOddPZ l).indepGen 0 j) = 0 := by simp
  rw [hβ0, add_zero]
  have hcomm :
      (∑ i : Fin (l + 1),
        (α 0) ^ (2 * i.1 + 1) * (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i.1 + 1)) =
      ∑ i ∈ Finset.range (l + 1),
        (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i + 1) * (α 0) ^ (2 * i + 1) := by
    have hmul :
        (∑ i : Fin (l + 1),
          (α 0) ^ (2 * i.1 + 1) * (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i.1 + 1)) =
        ∑ i : Fin (l + 1),
          (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i.1 + 1) * (α 0) ^ (2 * i.1 + 1) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hmul, Fin.sum_univ_eq_sum_range (fun i ↦
      (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i + 1) * (α 0) ^ (2 * i + 1))]
  have hnat : (2 * (l : ℤ) + 1).natAbs = 2 * l + 1 := by omega
  rw [hcomm, Polynomial.eval_eq_sum_range, Polynomial.Chebyshev.natDegree_T,
    hnat, (by omega : (2 * l + 1 : ℕ) + 1 = 2 * (l + 1)), sum_range_two_mul]
  have heven_zero :
      (∑ i ∈ Finset.range (l + 1),
        (Polynomial.Chebyshev.T ℝ (2 * l + 1)).coeff (2 * i) * (α 0) ^ (2 * i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Polynomial.Chebyshev.coeff_T_two_mul_add_one_two_mul l i, zero_mul]
  rw [heven_zero, zero_add]

/-- Every point of `(chebyshevOddPZ l).toSet` lies in $[-1, 1]$. -/
theorem chebyshevOddPZ_toSet_subset (l : ℕ) :
    (chebyshevOddPZ l).toSet ⊆ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  intro x hx
  obtain ⟨α, _, hα, _, rfl⟩ := ((chebyshevOddPZ l).mem_toSet_iff x).mp hx
  rw [Set.mem_ofPred_eq, chebyshevOddPZ_eval]
  simpa using (Polynomial.Chebyshev.eval_T_eq_cos_arccos (2 * l + 1) (hα 0)).symm ▸
    Real.cos_mem_Icc (((2 * l + 1 : ℕ) : ℝ) * Real.arccos (α 0))

/-- Exponential lower bound $(2^{2l} - 1) \le d_H(\mathcal{PZ}_l,
\mathcal{Z}_{\mathrm{approx}}(\mathcal{PZ}_l))$ on the $\ell_1$ Hausdorff overapproximation error
of `chebyshevOddPZ l`. -/
theorem chebyshevOddPZ_hausdorffDist_ge (l : ℕ) :
    (2 : ℝ) ^ (2 * l) - 1 ≤
      Metric.hausdorffDist (chebyshevOddPZ l).toSetLp
        (chebyshevOddPZ l).zonotopeApprox.toSetLp := by
  let iLast : Fin (l + 1) := ⟨l, Nat.lt_succ_self l⟩
  let γ : Fin (0 + (l + 1)) → ℝ := fun idx ↦ if idx = Fin.natAdd 0 iLast then 1 else 0
  have hγ : ∀ idx : Fin (0 + (l + 1)), γ idx ∈ Set.Icc (-1 : ℝ) 1 := fun idx ↦ by
    dsimp only [γ]; split_ifs <;> constructor <;> norm_num
  let z : Fin 1 → ℝ := (chebyshevOddPZ l).zonotopeApprox.eval γ
  have hz_mem : z ∈ (chebyshevOddPZ l).zonotopeApprox.toSet := ⟨γ, hγ, rfl⟩
  have hnot_even : ∀ i : Fin (l + 1), ¬ ∀ k : Fin 1, Even ((chebyshevOddPZ l).exp k i) := by
    intro i h; have hi := h 0; rw [chebyshevOddPZ_exp] at hi
    exact (Nat.not_even_iff_odd.mpr ⟨i.1, rfl⟩) hi
  have hz0 : z 0 = (2 : ℝ) ^ (2 * l) := by
    simp only [z, Zonotope.eval_apply, (chebyshevOddPZ l).zonotopeApprox_center, Pi.add_apply,
      chebyshevOddPZ_center, Matrix.cons_val_zero, ite_eq_right (hnot_even _), Pi.zero_apply,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [Fin.sum_univ_add (a := 0) (b := l + 1), Fin.sum_univ_zero, zero_add]
    have hiff : ∀ i : Fin (l + 1), Fin.natAdd 0 i = Fin.natAdd 0 iLast ↔ i = iLast := fun i ↦
      ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ h ▸ rfl⟩
    have hgen :
        (∑ i : Fin (l + 1),
          γ (Fin.natAdd 0 i) * (chebyshevOddPZ l).zonotopeApprox.gen 0 (Fin.natAdd 0 i)) =
        ∑ i : Fin (l + 1),
          if i = iLast then (chebyshevOddPZ l).depGen 0 i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [γ, (chebyshevOddPZ l).zonotopeApprox_gen, Fin.addCases_right,
        ite_eq_right (hnot_even i), hiff i]
      split_ifs <;> simp
    rw [hgen, Finset.sum_ite_eq' Finset.univ iLast (fun i ↦ (chebyshevOddPZ l).depGen 0 i),
      ite_eq_left (Finset.mem_univ iLast)]
    simp only [chebyshevOddPZ_depGen, iLast]
    rw [Polynomial.Chebyshev.coeff_T_two_mul_add_one_two_mul_add_one (l := l) (k := l) le_rfl,
      Nat.sub_self, Polynomial.Chebyshev.chebyshevPowerCoeff_zero_eq (by omega)]
    simp
  let zLp : PiLp 1 (fun _ : Fin 1 ↦ ℝ) := (WithLp.equiv 1 (Fin 1 → ℝ)).symm z
  have hzLp : zLp ∈ (chebyshevOddPZ l).zonotopeApprox.toSetLp :=
    (Zonotope.mem_toSetLp_iff _ _).mpr hz_mem
  refine le_hausdorffDist_of_forall_le_dist (chebyshevOddPZ l).toSetLp_nonempty
    (chebyshevOddPZ l).isCompact_toSetLp.isBounded
    (chebyshevOddPZ l).zonotopeApprox.isCompact_toSetLp.isBounded hzLp ((2 : ℝ) ^ (2 * l) - 1)
    fun xLp hxLp ↦ ?_
  have hx : WithLp.equiv 1 (Fin 1 → ℝ) xLp ∈ (chebyshevOddPZ l).toSet :=
    ((chebyshevOddPZ l).mem_toSetLp_iff xLp).mp hxLp
  have hx0 : xLp 0 ≤ 1 := (chebyshevOddPZ_toSet_subset l hx).2
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * l) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  rw [piLp_one_fin_one_dist_eq]
  have hzLp0 : zLp 0 = (2 : ℝ) ^ (2 * l) := hz0
  rw [hzLp0, abs_of_nonneg (by linarith)]; linarith

/-- The $\ell_1$ Hausdorff distance between `chebyshevOddPZ l` and its zonotope overapproximation
tends to $+\infty$ as $l \to \infty$. -/
theorem tendsto_chebyshevOddPZ_hausdorffDist :
    Filter.Tendsto
      (fun l : ℕ ↦
        Metric.hausdorffDist (chebyshevOddPZ l).toSetLp
          (chebyshevOddPZ l).zonotopeApprox.toSetLp)
      Filter.atTop Filter.atTop := by
  have h2l : Filter.Tendsto (fun l : ℕ ↦ 2 * l) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun l hl ↦ by omega⟩
  have hpow : Filter.Tendsto (fun l : ℕ ↦ (2 : ℝ) ^ (2 * l)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp h2l
  have hsub : Filter.Tendsto (fun l : ℕ ↦ (2 : ℝ) ^ (2 * l) - 1) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) hpow
  exact Filter.tendsto_atTop_mono chebyshevOddPZ_hausdorffDist_ge hsub

/-- **Unbounded overapproximation error**: for every $C \in \mathbb{R}$, there exists $l \in
\mathbb{N}$ such that the $\ell_1$ Hausdorff distance between `chebyshevOddPZ l` and its zonotope
overapproximation strictly exceeds $C$. -/
theorem chebyshevOddPZ_hausdorffDist_unbounded :
    ∀ C : ℝ, ∃ l : ℕ,
      C < Metric.hausdorffDist (chebyshevOddPZ l).toSetLp
        (chebyshevOddPZ l).zonotopeApprox.toSetLp := by
  intro C
  obtain ⟨l, hl⟩ := Filter.tendsto_atTop_atTop.mp tendsto_chebyshevOddPZ_hausdorffDist (C + 1)
  have hl' := hl l le_rfl
  exact ⟨l, by linarith⟩

end Papers.arxiv_2305_09901
