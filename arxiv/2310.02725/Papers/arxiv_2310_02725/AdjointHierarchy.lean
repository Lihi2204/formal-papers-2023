module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02725.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Higher-Order Floquet, PRC, and IRC Adjoint Hierarchy

Higher-order Floquet eigenfunction, phase response curve (PRC), and isostable response curve
(IRC) adjoint hierarchy, normalization conditions, and multilinear Taylor power expansions for
Nicks, Allen, and Coombes, *Insights into oscillator network dynamics using a phase-isostable
framework* (`arXiv:2310.02725v1`):

1. **Adjoint hierarchy normalizations and balance coefficient matching**: the iIRC normalization
   equivalence relating $I^{(1)} \cdot F + I^{(0)} \cdot J g^{(1)} = \kappa$ to
   $I^{(0)} \cdot g^{(1)} = 1$ (for $\kappa \ne 0$), and exact finite-order polynomial
   coefficient-matching theorems for the PRC/IRC normalization conditions and adjoint hierarchy
   ODEs to arbitrary truncation order $K$.
2. **Ordered positive composition tuples and multilinear power expansions**: the composition set
   `compositionTuples l k` ($\mathcal{A}^{l,k}$) with its membership characterization, emptiness
   for $k < l$, and concrete benchmark $\mathcal{A}^{2,3} = \{(1, 2), (2, 1)\}$; the exact
   multilinear power expansion of $M(\Delta x, \dots, \Delta x)$ for
   $\Delta x = \sum_{m=1}^K \psi^m g^{(m)}$; and the concrete higher-order hierarchy vectors
   `alphaHierarchy` ($\alpha^{(k)}$) and `bHierarchyVec` ($b_i^{(j)}$) via `iteratedFDeriv ℝ`.

## Main declarations

- `Papers.«arxiv-2310.02725».ircNormalization_identity`,
  `Papers.«arxiv-2310.02725».ircNormalization_iff`,
  `Papers.«arxiv-2310.02725».normalization_poly_expansion`,
  `Papers.«arxiv-2310.02725».prcNormalization_coeff`,
  `Papers.«arxiv-2310.02725».ircNormalization_coeff`,
  `Papers.«arxiv-2310.02725».adjointHierarchy_balance_coeff`,
  `Papers.«arxiv-2310.02725».prcHierarchy_balance_coeff`,
  `Papers.«arxiv-2310.02725».ircHierarchy_balance_coeff`:
  iIRC normalization equivalence and finite-order coefficient matching for the PRC/IRC hierarchy.
- `Papers.«arxiv-2310.02725».compositionTuples`,
  `Papers.«arxiv-2310.02725».mem_compositionTuples_iff`,
  `Papers.«arxiv-2310.02725».compositionTuples_eq_empty_of_lt`,
  `Papers.«arxiv-2310.02725».compositionTuples_two_three`:
  ordered positive composition tuples $\mathcal{A}^{l,k}$ and combinatorial benchmarks.
- `Papers.«arxiv-2310.02725».multilinear_sum_Icc_eq`,
  `Papers.«arxiv-2310.02725».piFinset_Icc_filter_sum_eq_compositionTuples`,
  `Papers.«arxiv-2310.02725».multilinear_sum_Icc_split`:
  multilinear polynomial power expansion and fiber identification up to degree $K$.
- `Papers.«arxiv-2310.02725».alphaHierarchy`, `Papers.«arxiv-2310.02725».alphaHierarchy_zero`,
  `Papers.«arxiv-2310.02725».alphaHierarchy_one`, `Papers.«arxiv-2310.02725».bHierarchyVec`,
  `Papers.«arxiv-2310.02725».bHierarchyVec_zero`,
  `Papers.«arxiv-2310.02725».taylorSum_iteratedFDeriv_eq_alphaHierarchy`,
  `Papers.«arxiv-2310.02725».taylorSum_iteratedFDeriv_eq_bHierarchyVec`:
  concrete higher-order hierarchy vectors $\alpha^{(k)}$ and $b_i^{(j)}$ via `iteratedFDeriv ℝ`.

## Source correspondence

Corresponds to Appendix A (`\label{sec:AppendixA}`) and `\label{eqs:adjoints}` of
`PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{eq:kroneckerDeltax}` (lines 882–887): `compositionTuples`, `mem_compositionTuples_iff`,
  `compositionTuples_eq_empty_of_lt`, `compositionTuples_two_three`, `multilinear_sum_Icc_eq`,
  `piFinset_Icc_filter_sum_eq_compositionTuples`, `multilinear_sum_Icc_split`.
- `\label{eq:alpha}` (lines 888–889): `alphaHierarchy`, `alphaHierarchy_zero`,
  `alphaHierarchy_one`, `taylorSum_iteratedFDeriv_eq_alphaHierarchy`.
- `\label{eq:Zbalance}`, `\label{eq:Zk}`, `\label{eq:PRCODE}`, `\label{eq:Ibalance}`,
  `\label{eq:IRCODE}` (lines 162–166, 901–917): `adjointHierarchy_balance_coeff`,
  `prcHierarchy_balance_coeff`, `ircHierarchy_balance_coeff` (noting that `\label{eq:Zk}` writes
  `k\kappa Z^{(k)}` inside parentheses as a typographical slip for `k\kappa I_n` from
  `\label{eq:PRCODE}`).
- `\label{eq:bvectors}` (lines 907–908): `bHierarchyVec`, `bHierarchyVec_zero`,
  `taylorSum_iteratedFDeriv_eq_bHierarchyVec`.
- `\label{eq:Znorm}`, `\label{eq:normI}`, lines 921–941: `normalization_poly_expansion`,
  `prcNormalization_coeff`, `ircNormalization_coeff`, `ircNormalization_identity`,
  `ircNormalization_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725

open Dynamics Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Matrix

/-! ### Adjoint hierarchy normalization and balance coefficient matching -/

section AdjointHierarchy

/-- Normalization identity for the infinitesimal isostable response curve: if
$I^{(1)} \cdot F = g^{(1)} \cdot \dot{I}^{(0)}$ and
$\dot{I}^{(0)} = -(J^T - \kappa I_n) I^{(0)}$, then
$I^{(1)} \cdot F + I^{(0)} \cdot (J g^{(1)}) = \kappa (g^{(1)} \cdot I^{(0)})$. -/
theorem ircNormalization_identity {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (F g1 I0 I1 dI0 : Fin n → ℝ)
    (hhess : I1 ⬝ᵥ F = g1 ⬝ᵥ dI0)
    (hadj : dI0 = -((Jᵀ - κ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ I0)) :
    I1 ⬝ᵥ F + I0 ⬝ᵥ (J *ᵥ g1) = κ * (g1 ⬝ᵥ I0) := by
  have h1 : I0 ⬝ᵥ (J *ᵥ g1) = g1 ⬝ᵥ (Jᵀ *ᵥ I0) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have h2 : dI0 + Jᵀ *ᵥ I0 = κ • I0 := by
    rw [hadj, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hhess, h1, ← dotProduct_add, h2, dotProduct_smul, smul_eq_mul]

/-- Normalization equivalence for $\kappa \ne 0$: under the Hessian relation
$I^{(1)} \cdot F = g^{(1)} \cdot \dot{I}^{(0)}$ and the iIRC adjoint equation
$\dot{I}^{(0)} = -(J^T - \kappa I_n) I^{(0)}$, the linear-order normalization condition
$I^{(1)} \cdot F + I^{(0)} \cdot (J g^{(1)}) = \kappa$ holds if and only if
$I^{(0)} \cdot g^{(1)} = 1$. -/
theorem ircNormalization_iff {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) {κ : ℝ} (hκ : κ ≠ 0) (F g1 I0 I1 dI0 : Fin n → ℝ)
    (hhess : I1 ⬝ᵥ F = g1 ⬝ᵥ dI0)
    (hadj : dI0 = -((Jᵀ - κ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ I0)) :
    I1 ⬝ᵥ F + I0 ⬝ᵥ (J *ᵥ g1) = κ ↔ I0 ⬝ᵥ g1 = 1 := by
  rw [ircNormalization_identity J κ F g1 I0 I1 dI0 hhess hadj, dotProduct_comm g1 I0]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_one]⟩
  have hmul : κ * (I0 ⬝ᵥ g1 - 1) = 0 := by linarith
  linarith [(mul_eq_zero.mp hmul).resolve_left hκ]

private lemma icc_one_eq_map_range (K : ℕ) :
    Finset.Icc 1 K = (Finset.range K).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, hm⟩ ↦ by omega⟩

private lemma add_sum_Icc_one_eq_sum_range {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (K : ℕ) (a : G) (b : ℕ → G) (ψ : ℝ) :
    a + ∑ m ∈ Finset.Icc 1 K, ψ ^ m • b m =
      ∑ m ∈ Finset.range (K + 1), ψ ^ m • (if m = 0 then a else b m) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_smul, ↓reduceIte, add_comm a]
  congr 1
  rw [icc_one_eq_map_range, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Function.Embedding.coeFn_mk, Nat.succ_ne_zero, ↓reduceIte]

private lemma range_two_mul_add_one_eq_union (K : ℕ) :
    Finset.range (2 * K + 1) = Finset.range (K + 1) ∪ Finset.Icc (K + 1) (2 * K) := by
  ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega

private lemma disjoint_range_icc (K : ℕ) :
    Disjoint (Finset.range (K + 1)) (Finset.Icc (K + 1) (2 * K)) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega

private lemma cauchy_sum_range (K : ℕ) (f : ℕ → ℕ → ℝ) (ψ : ℝ) :
    ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1), ψ ^ l * (ψ ^ m * f l m) =
      ∑ k ∈ Finset.range (2 * K + 1),
        ψ ^ k * ∑ l ∈ Finset.range (k + 1),
          (if l ≤ K ∧ k - l ≤ K then f l (k - l) else 0) := by
  have hprod :
      ∑ l ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1), ψ ^ l * (ψ ^ m * f l m) =
      ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), ψ ^ (p.1 + p.2) * f p.1 p.2 := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
  have hmaps : ∀ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
      p.1 + p.2 ∈ Finset.range (2 * K + 1) := fun p hp ↦ by
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun l _ _ ↦ (l, k - l)) ?_
    (fun _ _ _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_ ?_
  · intro l hl hne
    have hcond : l ≤ K ∧ k - l ≤ K := by
      by_contra h; simp only [h, ↓reduceIte, mul_zero] at hne; exact hne rfl
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hl ⊢; omega
  · intro p hp hne
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_, Prod.ext rfl (by omega)⟩
    have hcond : p.1 ≤ K ∧ k - p.1 ≤ K := by omega
    have hsub : k - p.1 = p.2 := by omega
    simp only [hcond, and_self, ↓reduceIte]
    rwa [hsub, ← hp.2]
  · intro l hl hne
    have hcond : l ≤ K ∧ k - l ≤ K := by
      by_contra h; simp only [h, ↓reduceIte, mul_zero] at hne; exact hne rfl
    have hadd : l + (k - l) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    simp only [hcond, and_self, ↓reduceIte, hadd]

private lemma polynomial_cauchy_coeff {n : ℕ} (K : ℕ) (A B : ℕ → Fin n → ℝ) (ψ : ℝ) :
    (∑ l ∈ Finset.range (K + 1), ψ ^ l • A l) ⬝ᵥ (∑ m ∈ Finset.range (K + 1), ψ ^ m • B m) =
      ∑ k ∈ Finset.range (2 * K + 1),
        ψ ^ k * ∑ l ∈ Finset.range (k + 1),
          (if l ≤ K ∧ k - l ≤ K then A l ⬝ᵥ B (k - l) else 0) := by
  rw [sum_dotProduct]
  simp_rw [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  exact cauchy_sum_range K (fun l m ↦ A l ⬝ᵥ B m) ψ

/-- Finite-order normalization expansion for the PRC and IRC hierarchies: given finite truncations
$Z(\psi) = \sum_{l=0}^K \psi^l Z_l$ and
$F + \dot{\Delta x}(\psi) = F + \sum_{m=1}^K \psi^m (\dot{g}_m + m \kappa g_m)$
with $\dot{g}_m + m \kappa g_m = J g_m + \alpha_m$ ($\alpha_1 = 0$), the expansion of
$Z(\psi) \cdot (F + \dot{\Delta x}(\psi))$ in powers of $\psi$ has $\psi^0$-coefficient
$Z_0 \cdot F$, $\psi^k$-coefficient
$Z_k \cdot F + \sum_{l=0}^{k-1} Z_l \cdot (J g_{k-l}) + \sum_{l=0}^{k-2} Z_l \cdot \alpha_{k-l}$
for $1 \le k \le K$, and an explicit higher-degree remainder in degrees $K + 1$ through $2 K$. -/
theorem normalization_poly_expansion {n : ℕ} (K : ℕ)
    (J : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (F : Fin n → ℝ) (Z g dg α : ℕ → Fin n → ℝ)
    (hα1 : α 1 = 0)
    (hg : ∀ m, 1 ≤ m → m ≤ K → dg m + (m : ℝ) • (κ • g m) = J *ᵥ g m + α m) (ψ : ℝ) :
    (∑ l ∈ Finset.range (K + 1), ψ ^ l • Z l) ⬝ᵥ
        (F + ∑ m ∈ Finset.Icc 1 K, ψ ^ m • (dg m + (m : ℝ) • (κ • g m))) =
      Z 0 ⬝ᵥ F +
      ∑ k ∈ Finset.Icc 1 K, ψ ^ k *
        (Z k ⬝ᵥ F + ∑ l ∈ Finset.range k, Z l ⬝ᵥ (J *ᵥ g (k - l)) +
          ∑ l ∈ Finset.range (k - 1), Z l ⬝ᵥ α (k - l)) +
      ∑ k ∈ Finset.Icc (K + 1) (2 * K), ψ ^ k *
        ∑ l ∈ Finset.range (k + 1),
          (if l ≤ K ∧ k - l ≤ K then
            Z l ⬝ᵥ (if k - l = 0 then F else J *ᵥ g (k - l) + α (k - l))
          else 0) := by
  let B (m : ℕ) : Fin n → ℝ := if m = 0 then F else J *ᵥ g m + α m
  have hRHS : F + ∑ m ∈ Finset.Icc 1 K, ψ ^ m • (dg m + (m : ℝ) • (κ • g m)) =
      ∑ m ∈ Finset.range (K + 1), ψ ^ m • B m := by
    rw [Finset.sum_congr rfl fun m hm ↦ by
      rw [hg m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2]]
    exact add_sum_Icc_one_eq_sum_range K F (fun m ↦ J *ᵥ g m + α m) ψ
  rw [hRHS, polynomial_cauchy_coeff K Z B ψ, range_two_mul_add_one_eq_union,
    Finset.sum_union (disjoint_range_icc K)]
  congr 1
  rw [Finset.sum_range_succ', add_comm]
  have hzeroTerm : ψ ^ 0 * ∑ l ∈ Finset.range (0 + 1),
      (if l ≤ K ∧ 0 - l ≤ K then Z l ⬝ᵥ B (0 - l) else 0) = Z 0 ⬝ᵥ F := by
    simp only [pow_zero, one_mul, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.zero_le, Nat.sub_zero, and_self, ↓reduceIte, B]
  rw [hzeroTerm]
  congr 1
  rw [icc_one_eq_map_range, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjK : j + 1 ≤ K := Finset.mem_range.mp hj
  dsimp only [Function.Embedding.coeFn_mk]
  congr 1
  rw [Finset.sum_range_succ]
  have htop : (if j + 1 ≤ K ∧ j + 1 - (j + 1) ≤ K then Z (j + 1) ⬝ᵥ B (j + 1 - (j + 1)) else 0) =
      Z (j + 1) ⬝ᵥ F := by
    simp only [hjK, Nat.sub_self, Nat.zero_le, and_self, ↓reduceIte, B]
  rw [htop, add_comm, add_assoc]
  congr 1
  have hlower : ∑ l ∈ Finset.range (j + 1),
      (if l ≤ K ∧ j + 1 - l ≤ K then Z l ⬝ᵥ B (j + 1 - l) else 0) =
      ∑ l ∈ Finset.range (j + 1), (Z l ⬝ᵥ (J *ᵥ g (j + 1 - l)) + Z l ⬝ᵥ α (j + 1 - l)) :=
    Finset.sum_congr rfl fun l hl ↦ by
      have hlj : l < j + 1 := Finset.mem_range.mp hl
      have hcond : l ≤ K ∧ j + 1 - l ≤ K := by omega
      simp only [hcond, and_self, ↓reduceIte, B, show j + 1 - l ≠ 0 by omega, dotProduct_add]
  rw [hlower, Finset.sum_add_distrib]
  congr 1
  change ∑ x ∈ Finset.range (j + 1), Z x ⬝ᵥ α (j + 1 - x) =
    ∑ l ∈ Finset.range j, Z l ⬝ᵥ α (j + 1 - l)
  rw [Finset.sum_range_succ, show j + 1 - j = 1 by omega, hα1, dotProduct_zero, add_zero]

/-- Coefficient matching for the PRC normalization condition: if $Z_0 \cdot F = \omega$,
$\dot{g}_m + m \kappa g_m = J g_m + \alpha_m$ for $1 \le m \le K$ with $\alpha_1 = 0$, and
$Z_k \cdot F + \sum_{l=0}^{k-1} Z_l \cdot (J g_{k-l}) + \sum_{l=0}^{k-2} Z_l \cdot \alpha_{k-l}
= 0$ for every $1 \le k \le K$, then $Z(\psi) \cdot (F + \dot{\Delta x}(\psi)) = \omega$
up to an explicit remainder in degrees $K + 1$ through $2 K$. -/
theorem prcNormalization_coeff {n : ℕ} (K : ℕ)
    (J : Matrix (Fin n) (Fin n) ℝ) (κ ω : ℝ) (F : Fin n → ℝ) (Z g dg α : ℕ → Fin n → ℝ)
    (hα1 : α 1 = 0)
    (hg : ∀ m, 1 ≤ m → m ≤ K → dg m + (m : ℝ) • (κ • g m) = J *ᵥ g m + α m)
    (hZ0 : Z 0 ⬝ᵥ F = ω)
    (hZk : ∀ k, 1 ≤ k → k ≤ K →
      Z k ⬝ᵥ F + ∑ l ∈ Finset.range k, Z l ⬝ᵥ (J *ᵥ g (k - l)) +
        ∑ l ∈ Finset.range (k - 1), Z l ⬝ᵥ α (k - l) = 0) (ψ : ℝ) :
    (∑ l ∈ Finset.range (K + 1), ψ ^ l • Z l) ⬝ᵥ
        (F + ∑ m ∈ Finset.Icc 1 K, ψ ^ m • (dg m + (m : ℝ) • (κ • g m))) =
      ω + ∑ k ∈ Finset.Icc (K + 1) (2 * K), ψ ^ k *
        ∑ l ∈ Finset.range (k + 1),
          (if l ≤ K ∧ k - l ≤ K then
            Z l ⬝ᵥ (if k - l = 0 then F else J *ᵥ g (k - l) + α (k - l))
          else 0) := by
  rw [normalization_poly_expansion K J κ F Z g dg α hα1 hg ψ, hZ0]
  have hzero : ∑ k ∈ Finset.Icc 1 K, ψ ^ k *
      (Z k ⬝ᵥ F + ∑ l ∈ Finset.range k, Z l ⬝ᵥ (J *ᵥ g (k - l)) +
        ∑ l ∈ Finset.range (k - 1), Z l ⬝ᵥ α (k - l)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hZk k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2, mul_zero]
  rw [hzero, add_zero]

/-- Coefficient matching for the IRC normalization condition: for $K \ge 1$,
if $I_0 \cdot F = 0$, $\dot{g}_m + m \kappa g_m = J g_m + \alpha_m$ for $1 \le m \le K$ with
$\alpha_1 = 0$, and for every $1 \le k \le K$,
$I_k \cdot F + \sum_{l=0}^{k-1} I_l \cdot (J g_{k-l}) + \sum_{l=0}^{k-2} I_l \cdot \alpha_{k-l}
= \delta_{1k} \kappa$, then $I(\psi) \cdot (F + \dot{\Delta x}(\psi)) = \kappa \psi$
up to an explicit remainder in degrees $K + 1$ through $2 K$. -/
theorem ircNormalization_coeff {n : ℕ} {K : ℕ} (hK : 1 ≤ K)
    (J : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (F : Fin n → ℝ) (I g dg α : ℕ → Fin n → ℝ)
    (hα1 : α 1 = 0)
    (hg : ∀ m, 1 ≤ m → m ≤ K → dg m + (m : ℝ) • (κ • g m) = J *ᵥ g m + α m)
    (hI0 : I 0 ⬝ᵥ F = 0)
    (hIk : ∀ k, 1 ≤ k → k ≤ K →
      I k ⬝ᵥ F + ∑ l ∈ Finset.range k, I l ⬝ᵥ (J *ᵥ g (k - l)) +
        ∑ l ∈ Finset.range (k - 1), I l ⬝ᵥ α (k - l) = if k = 1 then κ else 0) (ψ : ℝ) :
    (∑ l ∈ Finset.range (K + 1), ψ ^ l • I l) ⬝ᵥ
        (F + ∑ m ∈ Finset.Icc 1 K, ψ ^ m • (dg m + (m : ℝ) • (κ • g m))) =
      κ * ψ + ∑ k ∈ Finset.Icc (K + 1) (2 * K), ψ ^ k *
        ∑ l ∈ Finset.range (k + 1),
          (if l ≤ K ∧ k - l ≤ K then
            I l ⬝ᵥ (if k - l = 0 then F else J *ᵥ g (k - l) + α (k - l))
          else 0) := by
  rw [normalization_poly_expansion K J κ F I g dg α hα1 hg ψ, hI0, zero_add]
  have hcongr : ∑ k ∈ Finset.Icc 1 K, ψ ^ k *
      (I k ⬝ᵥ F + ∑ l ∈ Finset.range k, I l ⬝ᵥ (J *ᵥ g (k - l)) +
        ∑ l ∈ Finset.range (k - 1), I l ⬝ᵥ α (k - l)) =
      ∑ k ∈ Finset.Icc 1 K, (if k = 1 then ψ ^ k * κ else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [hIk k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]; split_ifs <;> simp
  rw [hcongr, Finset.sum_ite_eq']
  simp only [Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, ↓reduceIte, pow_one, mul_comm]

/-- Finite-order matrix-vector product expansion for the adjoint hierarchy balance equations:
expanding $-(A + \sum_{m=1}^K \psi^m B_m) (\sum_{j=0}^K \psi^j V_j)$ yields $\psi^k$-coefficient
$-A V_k - \sum_{j=0}^{k-1} B_{k-j} V_j$ for every $0 \le k \le K$, plus an explicit remainder in
degrees $K + 1$ through $2 K$. -/
theorem adjointHierarchy_balance_coeff {n : ℕ} (K : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (V : ℕ → Fin n → ℝ) (ψ : ℝ) :
    -((A + ∑ m ∈ Finset.Icc 1 K, ψ ^ m • B m) *ᵥ ∑ j ∈ Finset.range (K + 1), ψ ^ j • V j) =
      ∑ k ∈ Finset.range (K + 1), ψ ^ k •
        (-(A *ᵥ V k) - ∑ j ∈ Finset.range k, B (k - j) *ᵥ V j) +
      ∑ k ∈ Finset.Icc (K + 1) (2 * K), ψ ^ k •
        (-(∑ j ∈ Finset.range (k + 1),
          (if j ≤ K ∧ k - j ≤ K then
            (if k - j = 0 then A else B (k - j)) *ᵥ V j
          else 0))) := by
  let M (m : ℕ) : Matrix (Fin n) (Fin n) ℝ := if m = 0 then A else B m
  rw [show A + ∑ m ∈ Finset.Icc 1 K, ψ ^ m • B m = ∑ m ∈ Finset.range (K + 1), ψ ^ m • M m from
    add_sum_Icc_one_eq_sum_range K A B ψ]
  ext i
  have hrow : (-((∑ m ∈ Finset.range (K + 1), ψ ^ m • M m) *ᵥ
      ∑ j ∈ Finset.range (K + 1), ψ ^ j • V j)) i =
      -(∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        ψ ^ (m + j) * ((M m *ᵥ V j) i)) := by
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    calc
      ∑ r : Fin n, (∑ m ∈ Finset.range (K + 1), ψ ^ m * M m i r) *
          ∑ j ∈ Finset.range (K + 1), ψ ^ j * V j r
          = ∑ r : Fin n, ∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
              ψ ^ (m + j) * (M m i r * V j r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
      _ = ∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            ψ ^ (m + j) * ∑ r : Fin n, M m i r * V j r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hprod : ∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
      ψ ^ (m + j) * ((M m *ᵥ V j) i) =
      ∑ k ∈ Finset.range (2 * K + 1), ψ ^ k * ∑ j ∈ Finset.range (k + 1),
        (if j ≤ K ∧ k - j ≤ K then (M (k - j) *ᵥ V j) i else 0) := by
    rw [Finset.sum_comm]
    have hrew : (∑ j ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
        ψ ^ (m + j) * ((M m *ᵥ V j) i)) =
        ∑ j ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (K + 1),
          ψ ^ j * (ψ ^ m * ((M m *ᵥ V j) i)) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
    rw [hrew]
    exact cauchy_sum_range K (fun j m ↦ (M m *ᵥ V j) i) ψ
  rw [hrow, hprod, range_two_mul_add_one_eq_union, Finset.sum_union (disjoint_range_icc K),
    neg_add, Pi.add_apply]
  congr 1
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_neg, Finset.sum_range_succ]
    have htop : (if k ≤ K ∧ k - k ≤ K then (M (k - k) *ᵥ V k) i else 0) = (A *ᵥ V k) i := by
      simp only [hkK, Nat.sub_self, Nat.zero_le, and_self, ↓reduceIte, M]
    have hlow : ∑ j ∈ Finset.range k, (if j ≤ K ∧ k - j ≤ K then (M (k - j) *ᵥ V j) i else 0) =
        ∑ j ∈ Finset.range k, (B (k - j) *ᵥ V j) i :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j < k := Finset.mem_range.mp hj
        have hcond : j ≤ K ∧ k - j ≤ K := by omega
        simp only [hcond, and_self, ↓reduceIte, M, show k - j ≠ 0 by omega]
    rw [htop, hlow]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_neg]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [M]; split_ifs <;> rfl

private lemma matrix_of_col_mulVec {n : ℕ} (c : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    Matrix.of (fun i r ↦ c r i) *ᵥ v = ∑ r : Fin n, v r • c r := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

private lemma add_neg_sum_cancel {ι G : Type*} [AddCommGroup G] (s : Finset ι)
    (a : G) (c : ι → ℝ) [Module ℝ G] (f : ι → G) :
    (a + ∑ k ∈ s, c k • -f k) + ∑ k ∈ s, c k • f k = a := by
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hz : ∑ k ∈ s, (c k • -f k + c k • f k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [smul_neg, neg_add_cancel]
  rw [hz, add_zero]

/-- Matching $\psi^k$ coefficients ($0 \le k \le K$) in the PRC balance equation yields
$\dot{Z}^{(k)} = -(J^T + k\kappa I_n) Z^{(k)} - \sum_{j=0}^{k-1} B^{(k-j)} Z^{(j)}$,
where column $r$ of $B^{(m)}$ is $b_r^{(m)}$ so
$B^{(m)} Z^{(j)} = \sum_r (e_r^T Z^{(j)}) b_r^{(m)}$. -/
theorem prcHierarchy_balance_coeff {n : ℕ} (K : ℕ)
    (J : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ)
    (b : ℕ → Fin n → Fin n → ℝ) (Z dZ : ℕ → Fin n → ℝ)
    (hODE : ∀ k ≤ K,
      dZ k = -((Jᵀ + (k : ℝ) • (κ • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ Z k) -
        ∑ j ∈ Finset.range k, ∑ r : Fin n, Z j r • b (k - j) r) (ψ : ℝ) :
    ∑ k ∈ Finset.range (K + 1), ψ ^ k • (dZ k + (k : ℝ) • (κ • Z k)) =
      -((Jᵀ + ∑ m ∈ Finset.Icc 1 K, ψ ^ m • Matrix.of (fun i r ↦ b m r i)) *ᵥ
        ∑ j ∈ Finset.range (K + 1), ψ ^ j • Z j) +
      ∑ k ∈ Finset.Icc (K + 1) (2 * K), ψ ^ k •
        ∑ j ∈ Finset.range (k + 1),
          (if j ≤ K ∧ k - j ≤ K then
            (if k - j = 0 then Jᵀ else Matrix.of (fun i r ↦ b (k - j) r i)) *ᵥ Z j
          else 0) := by
  let B (m : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i r ↦ b m r i)
  rw [adjointHierarchy_balance_coeff K Jᵀ B Z ψ, add_neg_sum_cancel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  rw [hODE k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp_rw [B, ← matrix_of_col_mulVec]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Matching $\psi^k$ coefficients ($0 \le k \le K$) in the IRC balance equation yields
$\dot{I}^{(k)} = -(J^T + (k-1)\kappa I_n) I^{(k)} - \sum_{j=0}^{k-1} B^{(k-j)} I^{(j)}$. -/
theorem ircHierarchy_balance_coeff {n : ℕ} (K : ℕ)
    (J : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ)
    (b : ℕ → Fin n → Fin n → ℝ) (I dI : ℕ → Fin n → ℝ)
    (hODE : ∀ k ≤ K,
      dI k = -((Jᵀ + ((k : ℝ) - 1) • (κ • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ I k) -
        ∑ j ∈ Finset.range k, ∑ r : Fin n, I j r • b (k - j) r) (ψ : ℝ) :
    ∑ k ∈ Finset.range (K + 1), ψ ^ k • (dI k + (k : ℝ) • (κ • I k)) =
      -(((Jᵀ - κ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
          ∑ m ∈ Finset.Icc 1 K, ψ ^ m • Matrix.of (fun i r ↦ b m r i)) *ᵥ
        ∑ j ∈ Finset.range (K + 1), ψ ^ j • I j) +
      ∑ k ∈ Finset.Icc (K + 1) (2 * K), ψ ^ k •
        ∑ j ∈ Finset.range (k + 1),
          (if j ≤ K ∧ k - j ≤ K then
            (if k - j = 0 then Jᵀ - κ • (1 : Matrix (Fin n) (Fin n) ℝ)
              else Matrix.of (fun i r ↦ b (k - j) r i)) *ᵥ I j
          else 0) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ - κ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let B (m : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i r ↦ b m r i)
  rw [adjointHierarchy_balance_coeff K A B I ψ, add_neg_sum_cancel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  rw [hODE k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simp only [A, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp_rw [B, ← matrix_of_col_mulVec]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

end AdjointHierarchy

/-! ### Composition tuples, multilinear expansions, and concrete hierarchy vectors -/

section CompositionTuples

/-- The finite set $\mathcal{A}^{l,k}$ of ordered $l$-tuples $(a_0, \dots, a_{l-1})$ of
positive integers ($1 \le a_p$) summing to $k$. -/
def compositionTuples (l k : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 k).filter (fun a ↦ ∑ p : Fin l, a p = k)

theorem compositionTuples_def (l k : ℕ) :
    compositionTuples l k =
      (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 k).filter (fun a ↦ ∑ p : Fin l, a p = k) :=
  rfl

/-- Membership characterization for `compositionTuples l k`: an $l$-tuple $a : \mathrm{Fin}\ l \to
\mathbb{N}$ lies in $\mathcal{A}^{l,k}$ if and only if every entry satisfies $1 \le a_p$ and the
total sum is $\sum_p a_p = k$. -/
@[simp]
theorem mem_compositionTuples_iff {l k : ℕ} {a : Fin l → ℕ} :
    a ∈ compositionTuples l k ↔ (∀ p, 1 ≤ a p) ∧ ∑ p : Fin l, a p = k := by
  simp only [compositionTuples_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨ha, hsum⟩ ↦ ⟨fun p ↦ (ha p).1, hsum⟩, fun ⟨ha, hsum⟩ ↦ ⟨fun p ↦ ⟨ha p, ?_⟩, hsum⟩⟩
  have hle : a p ≤ ∑ q : Fin l, a q :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  omega

/-- There are no ordered $l$-tuples of positive integers summing to $k < l$. -/
theorem compositionTuples_eq_empty_of_lt {l k : ℕ} (h : k < l) : compositionTuples l k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_compositionTuples_iff] at ha
  have hle : l ≤ ∑ p : Fin l, a p := by
    simpa using Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ ha.1 p
  omega

/-- Concrete benchmark for ordered positive compositions:
$\mathcal{A}^{2,3} = \{(1, 2), (2, 1)\}$. -/
theorem compositionTuples_two_three : compositionTuples 2 3 = {![1, 2], ![2, 1]} := by
  ext a
  simp only [mem_compositionTuples_iff, Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two,
    Fin.forall_fin_two]
  refine ⟨?_, by rintro (rfl | rfl) <;> decide⟩
  rintro ⟨⟨h0, h1⟩, hsum⟩
  rcases (by omega : (a 0 = 1 ∧ a 1 = 2) ∨ (a 0 = 2 ∧ a 1 = 1)) with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
  · exact Or.inl (by ext i; fin_cases i <;> simp [ha0, ha1])
  · exact Or.inr (by ext i; fin_cases i <;> simp [ha0, ha1])

end CompositionTuples

section MultilinearExpansion

/-- Exact multilinear polynomial power expansion: evaluating an $l$-multilinear map $M$ at the
diagonal argument $\Delta x(\psi) = \sum_{m=1}^K \psi^m g_m$ yields a polynomial in $\psi$ over
degrees $k \in \{l, \dots, l K\}$ whose $\psi^k$-coefficient sums $M(g_{a_0}, \dots, g_{a_{l-1}})$
over all tuples $a \in \{1, \dots, K\}^l$ with $\sum_p a_p = k$. -/
theorem multilinear_sum_Icc_eq {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (l K : ℕ)
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ↦ E) G) (g : ℕ → E) (ψ : ℝ) :
    M (fun _ ↦ ∑ m ∈ Finset.Icc 1 K, ψ ^ m • g m) =
      ∑ k ∈ Finset.Icc l (l * K),
        ψ ^ k • ∑ a ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K).filter
          (fun a ↦ ∑ p : Fin l, a p = k), M (fun p ↦ g (a p)) := by
  rw [M.map_sum_finset]
  have hterm : (∑ a ∈ Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K,
      M (fun p ↦ ψ ^ (a p) • g (a p))) =
      ∑ a ∈ Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K,
        ψ ^ (∑ p : Fin l, a p) • M (fun p ↦ g (a p)) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [M.map_smul_univ (fun p ↦ ψ ^ (a p)) (fun p ↦ g (a p))]
      simp only [RingHom.id_apply, Finset.prod_pow_eq_pow_sum]
  have hmaps : ∀ a ∈ Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K,
      (∑ p : Fin l, a p) ∈ Finset.Icc l (l * K) := fun a ha ↦ by
    rw [Fintype.mem_piFinset] at ha
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · simpa using Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ (Finset.mem_Icc.mp (ha p)).1
    · simpa using Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ (Finset.mem_Icc.mp (ha p)).2
  rw [hterm, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

/-- For every degree $k \le K$, the fiber of $\{1, \dots, K\}^l$ over $\sum_p a_p = k$ coincides
with `compositionTuples l k`, because $1 \le a_p$ and $\sum_p a_p = k \le K$ imply $a_p \le K$. -/
theorem piFinset_Icc_filter_sum_eq_compositionTuples {l k K : ℕ} (hk : k ≤ K) :
    (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K).filter
      (fun a ↦ ∑ p : Fin l, a p = k) = compositionTuples l k := by
  ext a
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, mem_compositionTuples_iff]
  refine ⟨fun ⟨ha, hsum⟩ ↦ ⟨fun p ↦ (ha p).1, hsum⟩, fun ⟨ha, hsum⟩ ↦ ⟨fun p ↦ ⟨ha p, ?_⟩, hsum⟩⟩
  have hle : a p ≤ ∑ q : Fin l, a q :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  omega

/-- Splitting the multilinear polynomial power expansion at degree $K$: for $1 \le l \le K$, the
terms of degree $k \in \{l, \dots, K\}$ are indexed by `compositionTuples l k`,
followed by the higher-degree remainder over $k \in \{K + 1, \dots, l K\}$. -/
theorem multilinear_sum_Icc_split {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] {l K : ℕ} (hl : 1 ≤ l) (hlK : l ≤ K)
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ↦ E) G) (g : ℕ → E) (ψ : ℝ) :
    M (fun _ ↦ ∑ m ∈ Finset.Icc 1 K, ψ ^ m • g m) =
      (∑ k ∈ Finset.Icc l K,
        ψ ^ k • ∑ a ∈ compositionTuples l k, M (fun p ↦ g (a p))) +
      ∑ k ∈ Finset.Icc (K + 1) (l * K),
        ψ ^ k • ∑ a ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K).filter
          (fun a ↦ ∑ p : Fin l, a p = k), M (fun p ↦ g (a p)) := by
  rw [multilinear_sum_Icc_eq]
  have hKle : K ≤ l * K := Nat.le_mul_of_pos_left K hl
  have hunion : Finset.Icc l (l * K) = Finset.Icc l K ∪ Finset.Icc (K + 1) (l * K) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc l K) (Finset.Icc (K + 1) (l * K)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [piFinset_Icc_filter_sum_eq_compositionTuples (Finset.mem_Icc.mp hk).2]

end MultilinearExpansion

section ConcreteHierarchy

/-- Concrete higher-order eigenfunction inhomogeneity vector
$\alpha^{(k)}(\theta) \in \mathbb{R}^n$ built from the $l$-th Fréchet derivatives of $F$ along
$x^\gamma(\theta)$ and ordered positive compositions $a \in \mathcal{A}^{l,k}$ for
$2 \le l \le k$. -/
noncomputable def alphaHierarchy {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xγ : ℝ → Fin n → ℝ) (g : ℕ → ℝ → Fin n → ℝ) (k : ℕ) (θ : ℝ) : Fin n → ℝ :=
  ∑ l ∈ Finset.Icc 2 k, ((Nat.factorial l : ℝ)⁻¹) •
    ∑ a ∈ compositionTuples l k, iteratedFDeriv ℝ l F (xγ θ) (fun p ↦ g (a p) θ)

/-- Concrete higher-order adjoint perturbation vector $b_i^{(j)}(\theta) \in \mathbb{R}^n$ built
from the $(l + 1)$-st Fréchet derivatives of the $i$-th component $F_i$ at $x^\gamma(\theta)$,
contracted in the first $l$ slots with $g^{(a_p)}(\theta)$ for $a \in \mathcal{A}^{l,j}$ and in
the last slot with the coordinate unit vector $e_r$. -/
noncomputable def bHierarchyVec {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xγ : ℝ → Fin n → ℝ) (g : ℕ → ℝ → Fin n → ℝ) (j : ℕ) (i : Fin n) (θ : ℝ) : Fin n → ℝ :=
  fun r ↦ ∑ l ∈ Finset.Icc 1 j, ((Nat.factorial l : ℝ)⁻¹) *
    ∑ a ∈ compositionTuples l j,
      iteratedFDeriv ℝ (l + 1) (fun x ↦ F x i) (xγ θ)
        (Fin.snoc (fun p ↦ g (a p) θ) (Pi.single r 1))

theorem alphaHierarchy_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xγ : ℝ → Fin n → ℝ) (g : ℕ → ℝ → Fin n → ℝ) (k : ℕ) (θ : ℝ) :
    alphaHierarchy F xγ g k θ =
      ∑ l ∈ Finset.Icc 2 k, ((Nat.factorial l : ℝ)⁻¹) •
        ∑ a ∈ compositionTuples l k, iteratedFDeriv ℝ l F (xγ θ) (fun p ↦ g (a p) θ) :=
  rfl

theorem bHierarchyVec_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xγ : ℝ → Fin n → ℝ) (g : ℕ → ℝ → Fin n → ℝ) (j : ℕ) (i : Fin n) (θ : ℝ) :
    bHierarchyVec F xγ g j i θ =
      fun r ↦ ∑ l ∈ Finset.Icc 1 j, ((Nat.factorial l : ℝ)⁻¹) *
        ∑ a ∈ compositionTuples l j,
          iteratedFDeriv ℝ (l + 1) (fun x ↦ F x i) (xγ θ)
            (Fin.snoc (fun p ↦ g (a p) θ) (Pi.single r 1)) :=
  rfl

@[simp]
theorem alphaHierarchy_zero {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xγ : ℝ → Fin n → ℝ) (g : ℕ → ℝ → Fin n → ℝ) (θ : ℝ) :
    alphaHierarchy F xγ g 0 θ = 0 := by simp [alphaHierarchy_def]

@[simp]
theorem alphaHierarchy_one {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xγ : ℝ → Fin n → ℝ) (g : ℕ → ℝ → Fin n → ℝ) (θ : ℝ) :
    alphaHierarchy F xγ g 1 θ = 0 := by simp [alphaHierarchy_def]

@[simp]
theorem bHierarchyVec_zero {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (xγ : ℝ → Fin n → ℝ) (g : ℕ → ℝ → Fin n → ℝ) (i : Fin n) (θ : ℝ) :
    bHierarchyVec F xγ g 0 i θ = 0 := by funext r; simp [bHierarchyVec_def]

private lemma sum_Icc_triangular_swap {G : Type*} [AddCommMonoid G] (a K : ℕ)
    (f : ℕ → ℕ → G) :
    ∑ l ∈ Finset.Icc a K, ∑ k ∈ Finset.Icc l K, f l k =
      ∑ k ∈ Finset.Icc a K, ∑ l ∈ Finset.Icc a k, f l k := by
  have h1 : ∑ l ∈ Finset.Icc a K, ∑ k ∈ Finset.Icc l K, f l k =
      ∑ p ∈ (Finset.Icc a K ×ˢ Finset.Icc a K).filter (fun p ↦ p.1 ≤ p.2), f p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hal : a ≤ l := (Finset.mem_Icc.mp hl).1
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  have h2 : ∑ k ∈ Finset.Icc a K, ∑ l ∈ Finset.Icc a k, f l k =
      ∑ p ∈ (Finset.Icc a K ×ˢ Finset.Icc a K).filter (fun p ↦ p.1 ≤ p.2), f p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext l; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  exact h1.trans h2.symm

/-- Taylor-sum coefficient matching for `alphaHierarchy`: expanding the higher-order Taylor sum
$\sum_{l=2}^K \frac{1}{l!} D^l F(x^\gamma(\theta))(\Delta x_K, \dots, \Delta x_K)$ with
$\Delta x_K = \sum_{m=1}^K \psi^m g^{(m)}(\theta)$ yields
$\sum_{k=2}^K \psi^k \alpha^{(k)}(\theta)$ up to an explicit remainder of degree $> K$. -/
theorem taylorSum_iteratedFDeriv_eq_alphaHierarchy {n : ℕ} (K : ℕ)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (xγ : ℝ → Fin n → ℝ)
    (g : ℕ → ℝ → Fin n → ℝ) (θ ψ : ℝ) :
    ∑ l ∈ Finset.Icc 2 K, ((Nat.factorial l : ℝ)⁻¹) •
        iteratedFDeriv ℝ l F (xγ θ) (fun _ ↦ ∑ m ∈ Finset.Icc 1 K, ψ ^ m • g m θ) =
      ∑ k ∈ Finset.Icc 2 K, ψ ^ k • alphaHierarchy F xγ g k θ +
      ∑ l ∈ Finset.Icc 2 K, ((Nat.factorial l : ℝ)⁻¹) •
        ∑ k ∈ Finset.Icc (K + 1) (l * K),
          ψ ^ k • ∑ a ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K).filter
            (fun a ↦ ∑ p : Fin l, a p = k),
              iteratedFDeriv ℝ l F (xγ θ) (fun p ↦ g (a p) θ) := by
  trans ∑ l ∈ Finset.Icc 2 K,
    (((Nat.factorial l : ℝ)⁻¹) • ∑ k ∈ Finset.Icc l K,
        ψ ^ k • ∑ a ∈ compositionTuples l k, iteratedFDeriv ℝ l F (xγ θ) (fun p ↦ g (a p) θ) +
      ((Nat.factorial l : ℝ)⁻¹) • ∑ k ∈ Finset.Icc (K + 1) (l * K),
        ψ ^ k • ∑ a ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K).filter
          (fun a ↦ ∑ p : Fin l, a p = k), iteratedFDeriv ℝ l F (xγ θ) (fun p ↦ g (a p) θ))
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl2, hlK⟩ := Finset.mem_Icc.mp hl
    rw [← smul_add]; congr 1
    exact multilinear_sum_Icc_split (by omega) hlK
      (iteratedFDeriv ℝ l F (xγ θ)).toMultilinearMap (fun m ↦ g m θ) ψ
  · rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.smul_sum, smul_comm ((Nat.factorial _ : ℝ)⁻¹) (ψ ^ _)]
    rw [sum_Icc_triangular_swap 2 K]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [alphaHierarchy_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.smul_sum, Finset.smul_sum]

/-- Taylor-sum coefficient matching for `bHierarchyVec`: expanding the $(l + 1)$-st derivative sum
$\sum_{l=1}^K \frac{1}{l!} D^{l+1} F_i(x^\gamma(\theta))(\Delta x_K, \dots, \Delta x_K, e_r)$
with $\Delta x_K = \sum_{m=1}^K \psi^m g^{(m)}(\theta)$ yields
$\sum_{j=1}^K \psi^j b_{i,r}^{(j)}(\theta)$ up to an explicit remainder of degree $> K$. -/
theorem taylorSum_iteratedFDeriv_eq_bHierarchyVec {n : ℕ} (K : ℕ)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (xγ : ℝ → Fin n → ℝ)
    (g : ℕ → ℝ → Fin n → ℝ) (i r : Fin n) (θ ψ : ℝ) :
    ∑ l ∈ Finset.Icc 1 K, ((Nat.factorial l : ℝ)⁻¹) *
        iteratedFDeriv ℝ (l + 1) (fun x ↦ F x i) (xγ θ)
          (Fin.snoc (fun _ ↦ ∑ m ∈ Finset.Icc 1 K, ψ ^ m • g m θ) (Pi.single r 1)) =
      ∑ j ∈ Finset.Icc 1 K, ψ ^ j * bHierarchyVec F xγ g j i θ r +
      ∑ l ∈ Finset.Icc 1 K, ((Nat.factorial l : ℝ)⁻¹) *
        ∑ j ∈ Finset.Icc (K + 1) (l * K),
          ψ ^ j * ∑ a ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K).filter
            (fun a ↦ ∑ p : Fin l, a p = j),
              iteratedFDeriv ℝ (l + 1) (fun x ↦ F x i) (xγ θ)
                (Fin.snoc (fun p ↦ g (a p) θ) (Pi.single r 1)) := by
  trans ∑ l ∈ Finset.Icc 1 K,
    (((Nat.factorial l : ℝ)⁻¹) * ∑ j ∈ Finset.Icc l K,
        ψ ^ j * ∑ a ∈ compositionTuples l j,
          iteratedFDeriv ℝ (l + 1) (fun x ↦ F x i) (xγ θ)
            (Fin.snoc (fun p ↦ g (a p) θ) (Pi.single r 1)) +
      ((Nat.factorial l : ℝ)⁻¹) * ∑ j ∈ Finset.Icc (K + 1) (l * K),
        ψ ^ j * ∑ a ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 K).filter
          (fun a ↦ ∑ p : Fin l, a p = j),
            iteratedFDeriv ℝ (l + 1) (fun x ↦ F x i) (xγ θ)
              (Fin.snoc (fun p ↦ g (a p) θ) (Pi.single r 1)))
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hlK⟩ := Finset.mem_Icc.mp hl
    let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ↦ Fin n → ℝ) ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single r 1)).toLinearMap.compMultilinearMap
        (iteratedFDeriv ℝ (l + 1) (fun x ↦ F x i) (xγ θ)).curryRight.toMultilinearMap
    have hM (u : Fin l → Fin n → ℝ) :
        M u = iteratedFDeriv ℝ (l + 1) (fun x ↦ F x i) (xγ θ)
          (Fin.snoc u (Pi.single r 1)) := rfl
    rw [← mul_add]; congr 1
    simpa only [hM, smul_eq_mul] using multilinear_sum_Icc_split hl1 hlK M (fun m ↦ g m θ) ψ
  · rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum, mul_left_comm ((Nat.factorial _ : ℝ)⁻¹) (ψ ^ _)]
    rw [sum_Icc_triangular_swap 1 K]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bHierarchyVec_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]

end ConcreteHierarchy

end Papers.arxiv_2310_02725
