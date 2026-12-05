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

public import Papers.arxiv_2310_15824.CayleyTreeSOS
public import Mathlib.MeasureTheory.Constructions.Projective

import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Compatibility Criterion and Splitting Gibbs Measures (Theorem 1)

Formalizes Theorem 1 (`\label{theor1}`) and the splitting Gibbs measure correspondence of
Section 1 of Muzaffar M. Rahmatullaev and Bunyod U. Abraev, *"A new set of Gibbs measures for
the SOS model on a Cayley tree"* (`arXiv:2310.15824v1`):

1. **Sphere marginalization identity (`sum_boltzmannWeight_glueBallSphere`)**: summing the
   Boltzmann-boundary weight on $V_{n+1}$ over $\omega_{n+1} \in \Omega_{W_{n+1}}$ yields
   $C_{n+1} \exp(-\beta H_n(\sigma_n) + \sum_{x \in W_n} (h_{m, x} + \sum_{y \in S(x)}
   F_{\sigma_n(x)}(h^*_y, m, \theta)))$ with $\theta = e^{J\beta} > 0$ and $C_{n+1} > 0$.
2. **Compatibility equivalence (`compatible_iff_satisfiesBoundaryEq`,
   `compatible_succ_iff_satisfiesBoundaryEq_ne_root`)**: proves Theorem 1 (`\label{theor1}`): the
   finite-volume distributions $\mu^{(n)}$ are compatible ($\sum_{\omega_n} \mu^{(n)}(\sigma_{n-1}
   \vee \omega_n) = \mu^{(n-1)}(\sigma_{n-1})$) if and only if $h^*_x = \sum_{y \in S(x)}
   F(h^*_y, m, \theta)$ holds at every vertex $x$ (and compatibility for $n \ge 2$ holds iff (2)
   holds for all $x \in V \setminus \{x^0\}$).
3. **Splitting Gibbs measures (`IsSplittingGibbsMeasure`, `existsUnique_splittingGibbsMeasure`,
   `splittingGibbsMeasure`, `splittingGibbsMeasure_injective`)**: via the Ionescu–Tulcea /
   Kolmogorov projective limit theorem (`ProbabilityTheory.Kernel.traj`), constructs the unique
   infinite-volume probability measure $\mu$ on $\Omega = \Phi^V$ whose finite-ball projections
   equal $\mu^{(n)}$, and proves that normalized solutions ($h_{m, x} = 0$) of (2) map
   injectively to splitting Gibbs measures.

## Main declarations

- `Papers.«arxiv-2310.15824».IsCompatibleDistributionFamily`,
  `Papers.«arxiv-2310.15824».IsCompatibleDistributionFamilyNeRoot`
- `Papers.«arxiv-2310.15824».SatisfiesBoundaryEq`,
  `Papers.«arxiv-2310.15824».SatisfiesBoundaryEqNeRoot`
- `Papers.«arxiv-2310.15824».compatible_iff_satisfiesBoundaryEq`
- `Papers.«arxiv-2310.15824».compatible_succ_iff_satisfiesBoundaryEq_ne_root`
- `Papers.«arxiv-2310.15824».IsSplittingGibbsMeasure`,
  `Papers.«arxiv-2310.15824».IsSplittingGibbsMeasureNeRoot`
- `Papers.«arxiv-2310.15824».existsUnique_splittingGibbsMeasure`,
  `Papers.«arxiv-2310.15824».existsUnique_splittingGibbsMeasureNeRoot`
- `Papers.«arxiv-2310.15824».splittingGibbsMeasure`,
  `Papers.«arxiv-2310.15824».splittingGibbsMeasureNeRoot`
- `Papers.«arxiv-2310.15824».splittingGibbsMeasure_injective`,
  `Papers.«arxiv-2310.15824».splittingGibbsMeasureNeRoot_injective`

## Source correspondence

Corresponds to `Abraev_B.U.tex` (`arXiv:2310.15824v1`), Section 1
(`\label{sec1}`), lines 120–146 (Theorem 1, `\label{theor1}`).
-/

@[expose] public section

open SimpleGraph Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2310_15824

section Compatibility

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (m : ℕ) (root : V)

/-- Compatibility of the finite-volume Gibbs distributions $\mu^{(n)}$ ($n \ge 0$): for every
$n \ge 0$ and $\sigma_n \in \Omega_{V_n}$, summing $\mu^{(n+1)}(\sigma_n \vee \omega_{n+1})$
over $\omega_{n+1} \in \Omega_{W_{n+1}}$ equals $\mu^{(n)}(\sigma_n)$. -/
def IsCompatibleDistributionFamily (J β : ℝ) (h : V → SpinState m → ℝ) : Prop := by
  classical
  exact ∀ (n : ℕ) (σ : BallConfig hG m root n),
    ∑ ω : SphereConfig hG m root (n + 1),
      finiteVolumeGibbsPMF hG m root J β h (n + 1) (glueBallSphere hG m root σ ω) =
        finiteVolumeGibbsPMF hG m root J β h n σ

theorem isCompatibleDistributionFamily_iff [DecidableEq V] (J β : ℝ)
    (h : V → SpinState m → ℝ) :
    IsCompatibleDistributionFamily hG m root J β h ↔
      ∀ (n : ℕ) (σ : BallConfig hG m root n),
        ∑ ω : SphereConfig hG m root (n + 1),
          finiteVolumeGibbsPMF hG m root J β h (n + 1) (glueBallSphere hG m root σ ω) =
            finiteVolumeGibbsPMF hG m root J β h n σ := by
  classical
  dsimp only [IsCompatibleDistributionFamily]
  congr!

/-- Compatibility of the finite-volume Gibbs distributions $\mu^{(n)}$ for $n \ge 1$
(`Abraev_B.U.tex` lines 120–125 and 131): for every $n \ge 1$ and $\sigma_n \in \Omega_{V_n}$,
summing $\mu^{(n+1)}(\sigma_n \vee \omega_{n+1})$ over $\omega_{n+1} \in \Omega_{W_{n+1}}$ equals
$\mu^{(n)}(\sigma_n)$. -/
def IsCompatibleDistributionFamilyNeRoot (J β : ℝ) (h : V → SpinState m → ℝ) : Prop := by
  classical
  exact ∀ (n : ℕ), 1 ≤ n → ∀ (σ : BallConfig hG m root n),
    ∑ ω : SphereConfig hG m root (n + 1),
      finiteVolumeGibbsPMF hG m root J β h (n + 1) (glueBallSphere hG m root σ ω) =
        finiteVolumeGibbsPMF hG m root J β h n σ

theorem isCompatibleDistributionFamilyNeRoot_iff [DecidableEq V] (J β : ℝ)
    (h : V → SpinState m → ℝ) :
    IsCompatibleDistributionFamilyNeRoot hG m root J β h ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ (σ : BallConfig hG m root n),
        ∑ ω : SphereConfig hG m root (n + 1),
          finiteVolumeGibbsPMF hG m root J β h (n + 1) (glueBallSphere hG m root σ ω) =
            finiteVolumeGibbsPMF hG m root J β h n σ := by
  classical
  dsimp only [IsCompatibleDistributionFamilyNeRoot]
  congr!

/-- Functional equation (2) at every vertex $x \in V$:
$$h^*_x = \sum_{y \in S(x)} F(h^*_y, m, \theta).$$ -/
def SatisfiesBoundaryEq (θ : ℝ) (h : V → SpinState m → ℝ) : Prop :=
  ∀ x : V,
    reducedField (h x) =
      ∑ y ∈ hG.childrenFinset root x, sosStepMap m θ (reducedField (h y))

/-- Functional equation (2) on $V \setminus \{x^0\}$ (`Abraev_B.U.tex` line 131):
for every $x \in V \setminus \{x^0\}$,
$$h^*_x = \sum_{y \in S(x)} F(h^*_y, m, \theta).$$ -/
def SatisfiesBoundaryEqNeRoot (θ : ℝ) (h : V → SpinState m → ℝ) : Prop :=
  ∀ x : V, x ≠ root →
    reducedField (h x) =
      ∑ y ∈ hG.childrenFinset root x, sosStepMap m θ (reducedField (h y))

theorem satisfiesBoundaryEqNeRoot_def (θ : ℝ) (h : V → SpinState m → ℝ) :
    SatisfiesBoundaryEqNeRoot hG m root θ h ↔
      ∀ x : V, x ≠ root →
        reducedField (h x) =
          ∑ y ∈ hG.childrenFinset root x, sosStepMap m θ (reducedField (h y)) := Iff.rfl

/-- Sphere normalization factor $C_{n+1} > 0$ arising when integrating out $\Omega_{W_{n+1}}$. -/
noncomputable def sphereNormFactor (θ : ℝ) (h : V → SpinState m → ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∏ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
    (Real.exp (h y.1 (Fin.last m)) *
      (∑ j : Fin m, θ ^ (m - j.1) * Real.exp (reducedField (h y.1) j) + 1))

theorem sphereNormFactor_pos {θ : ℝ} (hθ : 0 < θ) (h : V → SpinState m → ℝ) (n : ℕ) :
    0 < sphereNormFactor hG m root θ h n := by
  classical
  refine Finset.prod_pos fun y _ ↦ mul_pos (Real.exp_pos _) ?_
  refine add_pos_of_nonneg_of_pos ?_ zero_lt_one
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (le_of_lt hθ) _) (Real.exp_nonneg _)

/-- Exact marginalization of `boltzmannWeight` over $\omega_{n+1} \in \Omega_{W_{n+1}}$
(Equation (3)):
$$\sum_{\omega_{n+1}} w^{(n+1)}_h(\sigma_n \vee \omega_{n+1}) =
C_{n+1} \exp\!\left(-\beta H_n(\sigma_n) +
\sum_{x \in W_n} \sum_{y \in S(x)} F_{\sigma_n(x)}(h^*_y, m, \theta)\right).$$ -/
theorem sum_boltzmannWeight_glueBallSphere [DecidableEq V] (J β : ℝ) (h : V → SpinState m → ℝ)
    (n : ℕ) (σ : BallConfig hG m root n) :
    (∑ ω : SphereConfig hG m root (n + 1),
      boltzmannWeight hG m root J β h (glueBallSphere hG m root σ ω)) =
      sphereNormFactor hG m root (Real.exp (J * β)) h n *
        Real.exp (-β * sosHamiltonian hG m root J σ +
          ∑ x : {x : V // x ∈ hG.sphereFinset root n},
            ∑ y ∈ hG.childrenFinset root x.1,
              sosStepMapExt m (Real.exp (J * β)) (reducedField (h y))
                (σ ⟨x.1, sphereFinset_subset_ballFinset hG root n x.2⟩)) := by
  classical
  let θ : ℝ := Real.exp (J * β)
  have hθ : 0 < θ := Real.exp_pos _
  have hterm : ∀ ω : SphereConfig hG m root (n + 1),
      boltzmannWeight hG m root J β h (glueBallSphere hG m root σ ω) =
        Real.exp (-β * sosHamiltonian hG m root J σ) *
          ∏ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
            (θ ^ (((σ ⟨hG.treeParent root y.1,
              treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩).1 : ℤ) -
                ((ω y).1 : ℤ)).natAbs *
              Real.exp (h y.1 (ω y))) := by
    intro ω
    rw [boltzmannWeight_def, sosHamiltonian_glueBallSphere]
    have hexp_arg :
        -β * (sosHamiltonian hG m root J σ -
            J * ∑ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
              |((σ ⟨hG.treeParent root y.1,
                  treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩ : ℕ) : ℝ) -
                ((ω y : ℕ) : ℝ)|) +
          ∑ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
            h y.1 (glueBallSphere hG m root σ ω
              ⟨y.1, sphereFinset_succ_subset_ballFinset_succ hG root n y.2⟩) =
        (-β * sosHamiltonian hG m root J σ) +
          ∑ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
            (J * β * ((((σ ⟨hG.treeParent root y.1,
              treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩).1 : ℤ) -
                ((ω y).1 : ℤ)).natAbs : ℝ) + h y.1 (ω y)) := by
      rw [mul_sub, sub_eq_add_neg, neg_mul, neg_mul, neg_neg, ← mul_assoc β J, mul_comm β J,
        Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [glueBallSphere_of_mem_sphere hG m root σ ω y.2]
      congr 1
      have habs :
          |((σ ⟨hG.treeParent root y.1,
              treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩ : ℕ) : ℝ) -
            ((ω y : ℕ) : ℝ)| =
            ((((σ ⟨hG.treeParent root y.1,
              treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩).1 : ℤ) -
                ((ω y).1 : ℤ)).natAbs : ℝ) := by
        rw [← Int.cast_natCast (R := ℝ), ← Int.cast_natCast (R := ℝ), ← Int.cast_sub,
          ← Int.cast_abs]
        exact congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs _).symm
      rw [habs, mul_assoc]
    rw [hexp_arg, Real.exp_add, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    rw [Real.exp_add, mul_comm (J * β), Real.exp_nat_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum,
    ← Fintype.prod_sum (fun (y : {y : V // y ∈ hG.sphereFinset root (n + 1)}) (j : SpinState m) ↦
      θ ^ (((σ ⟨hG.treeParent root y.1,
        treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩).1 : ℤ) -
          (j.1 : ℤ)).natAbs * Real.exp (h y.1 j))]
  have hprod_eq :
      (∏ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
        ∑ j : SpinState m,
          θ ^ (((σ ⟨hG.treeParent root y.1,
            treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩).1 : ℤ) -
              (j.1 : ℤ)).natAbs * Real.exp (h y.1 j)) =
      sphereNormFactor hG m root θ h n *
        ∏ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
          Real.exp (sosStepMapExt m θ (reducedField (h y.1))
            (σ ⟨hG.treeParent root y.1,
              treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩)) := by
    rw [sphereNormFactor, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    exact (exp_sosStepMapExt_mul_denom hθ (h y.1) _).symm
  rw [hprod_eq]
  have hgroup :
      (∏ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
        Real.exp (sosStepMapExt m θ (reducedField (h y.1))
          (σ ⟨hG.treeParent root y.1,
            treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩))) =
      Real.exp (∑ x : {x : V // x ∈ hG.sphereFinset root n},
        ∑ y ∈ hG.childrenFinset root x.1,
          sosStepMapExt m θ (reducedField (h y))
            (σ ⟨x.1, sphereFinset_subset_ballFinset hG root n x.2⟩)) := by
    rw [← Real.exp_sum]
    congr 1
    let g : V → ℝ := fun y ↦
      if hy : y ∈ hG.sphereFinset root (n + 1) then
        sosStepMapExt m θ (reducedField (h y))
          (σ ⟨hG.treeParent root y,
            treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root hy⟩)
      else 0
    have h1 :
        (∑ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
          sosStepMapExt m θ (reducedField (h y.1))
            (σ ⟨hG.treeParent root y.1,
              treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩)) =
        ∑ y ∈ hG.sphereFinset root (n + 1), g y := by
      rw [Finset.sum_subtype _ (fun _ ↦ Iff.rfl) g]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [g, y.2, ↓reduceDIte]
    rw [h1, sphereFinset_succ_eq_biUnion_childrenFinset hG root n,
      Finset.sum_biUnion (pairwiseDisjoint_childrenFinset_sphereFinset hG root n)]
    rw [Finset.sum_subtype _ (fun _ ↦ Iff.rfl) (fun x ↦ ∑ y ∈ hG.childrenFinset root x, g y)]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy := (hG.mem_childrenFinset_iff).mp hy
    have hys : y ∈ hG.sphereFinset root (n + 1) := by
      rw [hG.mem_sphereFinset_iff, hxy.vertexLength_eq, (hG.mem_sphereFinset_iff).mp x.2]
    simp only [g, hys, ↓reduceDIte]
    congr 2
    exact Subtype.ext (hG.isAncestor_treeParent_of_isChild hxy)
  rw [hgroup, Real.exp_add]
  ring

/-- **Theorem 1 (`\label{theor1}`)** (all-vertex form): the finite-volume SOS distributions
$\mu^{(n)}$ ($n \ge 0$) determined by Equation (1) are compatible if and only if
$h^*_x = \sum_{y \in S(x)} F(h^*_y, m, \theta)$ holds for every vertex $x \in V$ with
$\theta = e^{J\beta}$. -/
theorem compatible_iff_satisfiesBoundaryEq (J β : ℝ)
    (h : V → SpinState m → ℝ) :
    IsCompatibleDistributionFamily hG m root J β h ↔
      SatisfiesBoundaryEq hG m root (Real.exp (J * β)) h := by
  classical
  rw [isCompatibleDistributionFamily_iff]
  let θ : ℝ := Real.exp (J * β)
  have hθ : 0 < θ := Real.exp_pos _
  constructor
  · intro hcomp x
    ext i
    let n : ℕ := G.vertexLength root x
    have hx_sph : x ∈ hG.sphereFinset root n := (hG.mem_sphereFinset_iff).mpr rfl
    have hx_ball : x ∈ hG.ballFinset root n := sphereFinset_subset_ballFinset hG root n hx_sph
    let σ₀ : BallConfig hG m root n := fun _ ↦ Fin.last m
    let σ₁ : BallConfig hG m root n := fun v ↦ if v.1 = x then Fin.castSucc i else Fin.last m
    have hcomp0 := congrArg ENNReal.toReal (hcomp n σ₀)
    have hcomp1 := congrArg ENNReal.toReal (hcomp n σ₁)
    have hZ0 : 0 < partitionFunction hG m root J β h n := partitionFunction_pos hG m root J β h n
    have hZ1 : 0 < partitionFunction hG m root J β h (n + 1) :=
      partitionFunction_pos hG m root J β h (n + 1)
    have hC : 0 < sphereNormFactor hG m root θ h n := sphereNormFactor_pos hG m root hθ h n
    simp_rw [finiteVolumeGibbsPMF_apply] at hcomp0 hcomp1
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at hcomp0 hcomp1
    simp_rw [ENNReal.toReal_ofReal (div_nonneg
        (le_of_lt (boltzmannWeight_pos hG m root J β h (glueBallSphere hG m root σ₀ _)))
        (le_of_lt hZ1)),
      ENNReal.toReal_ofReal (div_nonneg
        (le_of_lt (boltzmannWeight_pos hG m root J β h (glueBallSphere hG m root σ₁ _)))
        (le_of_lt hZ1)),
      ENNReal.toReal_ofReal (div_nonneg
        (le_of_lt (boltzmannWeight_pos hG m root J β h σ₀)) (le_of_lt hZ0)),
      ENNReal.toReal_ofReal (div_nonneg
        (le_of_lt (boltzmannWeight_pos hG m root J β h σ₁)) (le_of_lt hZ0)),
      ← Finset.sum_div, sum_boltzmannWeight_glueBallSphere] at hcomp0 hcomp1
    have h0_ne :
        boltzmannWeight hG m root J β h σ₀ / partitionFunction hG m root J β h n ≠ 0 :=
      div_ne_zero (ne_of_gt (boltzmannWeight_pos hG m root J β h σ₀)) (ne_of_gt hZ0)
    have hratio :
        (sphereNormFactor hG m root θ h n *
          Real.exp (-β * sosHamiltonian hG m root J σ₁ +
            ∑ u : {u : V // u ∈ hG.sphereFinset root n},
              ∑ y ∈ hG.childrenFinset root u.1,
                sosStepMapExt m θ (reducedField (h y))
                  (σ₁ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩))) /
        (sphereNormFactor hG m root θ h n *
          Real.exp (-β * sosHamiltonian hG m root J σ₀ +
            ∑ u : {u : V // u ∈ hG.sphereFinset root n},
              ∑ y ∈ hG.childrenFinset root u.1,
                sosStepMapExt m θ (reducedField (h y))
                  (σ₀ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩))) =
        boltzmannWeight hG m root J β h σ₁ / boltzmannWeight hG m root J β h σ₀ := by
      have hdiv :
          (sphereNormFactor hG m root θ h n *
            Real.exp (-β * sosHamiltonian hG m root J σ₁ +
              ∑ u : {u : V // u ∈ hG.sphereFinset root n},
                ∑ y ∈ hG.childrenFinset root u.1,
                  sosStepMapExt m θ (reducedField (h y))
                    (σ₁ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) /
            partitionFunction hG m root J β h (n + 1)) /
          (sphereNormFactor hG m root θ h n *
            Real.exp (-β * sosHamiltonian hG m root J σ₀ +
              ∑ u : {u : V // u ∈ hG.sphereFinset root n},
                ∑ y ∈ hG.childrenFinset root u.1,
                  sosStepMapExt m θ (reducedField (h y))
                    (σ₀ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) /
            partitionFunction hG m root J β h (n + 1)) =
          (boltzmannWeight hG m root J β h σ₁ / partitionFunction hG m root J β h n) /
          (boltzmannWeight hG m root J β h σ₀ / partitionFunction hG m root J β h n) :=
        congrArg₂ (· / ·) hcomp1 hcomp0
      rwa [div_div_div_cancel_right₀ (ne_of_gt hZ1),
        div_div_div_cancel_right₀ (ne_of_gt hZ0)] at hdiv
    rw [mul_div_mul_left _ _ (ne_of_gt hC)] at hratio
    rw [boltzmannWeight_def, boltzmannWeight_def, ← Real.exp_sub, ← Real.exp_sub] at hratio
    have hexp_eq := Real.exp_injective hratio
    let f1 : V → ℝ := fun u ↦
      ∑ y ∈ hG.childrenFinset root u,
        sosStepMapExt m θ (reducedField (h y)) (if u = x then Fin.castSucc i else Fin.last m)
    let f0 : V → ℝ := fun u ↦
      ∑ y ∈ hG.childrenFinset root u,
        sosStepMapExt m θ (reducedField (h y)) (Fin.last m)
    have hsum_lhs :
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          ∑ y ∈ hG.childrenFinset root u.1,
            sosStepMapExt m θ (reducedField (h y))
              (σ₁ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) -
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          ∑ y ∈ hG.childrenFinset root u.1,
            sosStepMapExt m θ (reducedField (h y))
              (σ₀ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) =
        ∑ y ∈ hG.childrenFinset root x, sosStepMap m θ (reducedField (h y)) i := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_subtype (hG.sphereFinset root n) (fun _ ↦ Iff.rfl) (fun u ↦ f1 u - f0 u)]
      rw [Finset.sum_eq_single x]
      · simp [f1, f0, sosStepMapExt_castSucc, sosStepMapExt_last]
      · intro u _ hux
        simp [f1, f0, hux]
      · intro hx_not
        exact (hx_not hx_sph).elim
    let g1 : V → ℝ := fun u ↦ h u (if u = x then Fin.castSucc i else Fin.last m)
    let g0 : V → ℝ := fun u ↦ h u (Fin.last m)
    have hsum_rhs :
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          h u.1 (σ₁ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) -
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          h u.1 (σ₀ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) =
        reducedField (h x) i := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_subtype (hG.sphereFinset root n) (fun _ ↦ Iff.rfl) (fun u ↦ g1 u - g0 u)]
      rw [Finset.sum_eq_single x]
      · simp [g1, g0, reducedField_def]
      · intro u _ hux
        simp [g1, g0, hux]
      · intro hx_not
        exact (hx_not hx_sph).elim
    have hexp_cancel :
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          ∑ y ∈ hG.childrenFinset root u.1,
            sosStepMapExt m θ (reducedField (h y))
              (σ₁ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) -
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          ∑ y ∈ hG.childrenFinset root u.1,
            sosStepMapExt m θ (reducedField (h y))
              (σ₀ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) =
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          h u.1 (σ₁ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) -
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          h u.1 (σ₀ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) := by
      dsimp only [θ] at hexp_eq ⊢
      linarith [hexp_eq]
    rw [hsum_lhs, hsum_rhs] at hexp_cancel
    rw [Finset.sum_apply]
    exact hexp_cancel.symm
  · intro hsat n σ
    let D : ℝ := Real.exp (∑ x : {x : V // x ∈ hG.sphereFinset root n}, h x.1 (Fin.last m))
    have hD : 0 < D := Real.exp_pos _
    have hweight : ∀ τ : BallConfig hG m root n,
        D * (∑ ω : SphereConfig hG m root (n + 1),
          boltzmannWeight hG m root J β h (glueBallSphere hG m root τ ω)) =
          sphereNormFactor hG m root θ h n * boltzmannWeight hG m root J β h τ := by
      intro τ
      rw [sum_boltzmannWeight_glueBallSphere hG m root J β h n τ]
      dsimp only [D]
      rw [← mul_left_comm, ← Real.exp_add]
      congr 1
      rw [boltzmannWeight_def]
      congr 1
      rw [add_left_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxeq := hsat x.1
      refine Fin.lastCases ?_ ?_ (τ ⟨x.1, sphereFinset_subset_ballFinset hG root n x.2⟩)
      · simp
      · intro i
        have hi := congrFun hxeq i
        rw [Finset.sum_apply] at hi
        simp only [sosStepMapExt_castSucc]
        rw [← hi, reducedField_def]
        ring
    have hZ_eq :
        D * partitionFunction hG m root J β h (n + 1) =
          sphereNormFactor hG m root θ h n * partitionFunction hG m root J β h n := by
      rw [partitionFunction_def, partitionFunction_def]
      rw [← Fintype.sum_equiv (ballConfigEquivProd hG m root n).symm
        (fun p ↦ boltzmannWeight hG m root J β h (glueBallSphere hG m root p.1 p.2))
        (fun τ ↦ boltzmannWeight hG m root J β h τ)
        (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [hweight, ← Finset.mul_sum]
    have hC : 0 < sphereNormFactor hG m root θ h n := sphereNormFactor_pos hG m root hθ h n
    have hZ1 : 0 < partitionFunction hG m root J β h (n + 1) :=
      partitionFunction_pos hG m root J β h (n + 1)
    simp_rw [finiteVolumeGibbsPMF_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ div_nonneg
      (le_of_lt (boltzmannWeight_pos hG m root J β h (glueBallSphere hG m root σ ω)))
      (le_of_lt hZ1))]
    congr 1
    rw [← Finset.sum_div, ← mul_div_mul_left _ _ (ne_of_gt hD), hweight σ, hZ_eq,
      mul_div_mul_left _ _ (ne_of_gt hC)]

/-- Root-adjusted boundary field extending a field $h$ on $V \setminus \{x^0\}$ to $x^0$ so that
Equation (2) holds at $x^0$ while all finite-volume distributions $\mu^{(n)}$ for $n \ge 1$ remain
unchanged. -/
noncomputable def rootAdjustedField (θ : ℝ) (h : V → SpinState m → ℝ) (x : V) :
    SpinState m → ℝ := by
  classical
  exact if x = root then
    Fin.lastCases 0 (∑ y ∈ hG.childrenFinset root root, sosStepMap m θ (reducedField (h y)))
  else h x

private theorem finiteVolumeGibbsPMF_rootAdjustedField (J β : ℝ) (h : V → SpinState m → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    finiteVolumeGibbsPMF hG m root J β (rootAdjustedField hG m root (Real.exp (J * β)) h) n =
      finiteVolumeGibbsPMF hG m root J β h n := by
  classical
  ext σ
  simp only [finiteVolumeGibbsPMF_apply]
  congr 1
  have hbw : ∀ τ : BallConfig hG m root n,
      boltzmannWeight hG m root J β (rootAdjustedField hG m root (Real.exp (J * β)) h) τ =
        boltzmannWeight hG m root J β h τ := by
    intro τ
    rw [boltzmannWeight_def, boltzmannWeight_def]
    congr 2
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu0 : u.1 ≠ root := by
      intro hu_eq
      have hlen := (hG.mem_sphereFinset_iff).mp u.2
      rw [hu_eq, G.vertexLength_self] at hlen
      omega
    simp [rootAdjustedField, hu0]
  rw [partitionFunction_def, partitionFunction_def]
  simp_rw [hbw]

private theorem finiteVolumeGibbsMeasure_rootAdjustedField (J β : ℝ) (h : V → SpinState m → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    finiteVolumeGibbsMeasure hG m root J β (rootAdjustedField hG m root (Real.exp (J * β)) h) n =
      finiteVolumeGibbsMeasure hG m root J β h n := by
  rw [finiteVolumeGibbsMeasure_def, finiteVolumeGibbsMeasure_def,
    finiteVolumeGibbsPMF_rootAdjustedField hG m root J β h hn]

private theorem reducedField_rootAdjustedField_root (θ : ℝ) (h : V → SpinState m → ℝ) :
    reducedField (rootAdjustedField hG m root θ h root) =
      ∑ y ∈ hG.childrenFinset root root,
        sosStepMap m θ (reducedField (rootAdjustedField hG m root θ h y)) := by
  classical
  have hred_ne : ∀ x : V, x ≠ root →
      reducedField (rootAdjustedField hG m root θ h x) = reducedField (h x) := by
    intro x hx
    simp [rootAdjustedField, hx]
  have h1 : reducedField (rootAdjustedField hG m root θ h root) =
      ∑ y ∈ hG.childrenFinset root root, sosStepMap m θ (reducedField (h y)) := by
    funext i
    simp [rootAdjustedField, reducedField_def, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [h1]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy0 : y ≠ root := ((hG.mem_childrenFinset_iff).mp hy).ne_root
  rw [hred_ne y hy0]

private theorem satisfiesBoundaryEq_rootAdjustedField_iff (θ : ℝ) (h : V → SpinState m → ℝ) :
    SatisfiesBoundaryEq hG m root θ (rootAdjustedField hG m root θ h) ↔
      SatisfiesBoundaryEqNeRoot hG m root θ h := by
  classical
  have hred_ne : ∀ x : V, x ≠ root →
      reducedField (rootAdjustedField hG m root θ h x) = reducedField (h x) := by
    intro x hx
    simp [rootAdjustedField, hx]
  constructor
  · intro hsat x hx
    have h1 := hsat x
    rw [hred_ne x hx] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy0 : y ≠ root := ((hG.mem_childrenFinset_iff).mp hy).ne_root
    rw [hred_ne y hy0]
  · intro hsat x
    by_cases hx : x = root
    · rw [hx]
      exact reducedField_rootAdjustedField_root hG m root θ h
    · rw [hred_ne x hx, hsat x hx]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy0 : y ≠ root := ((hG.mem_childrenFinset_iff).mp hy).ne_root
      rw [hred_ne y hy0]

/-- Non-root compatibility form of **Theorem 1 (`\label{theor1}`, `Abraev_B.U.tex` line 131)**:
compatibility of the finite-volume distributions $\mu^{(n)}$ ($n \ge 1$) holds if and only if
Equation (2) holds at every non-root vertex $x \in V \setminus \{x^0\}$. -/
theorem compatible_succ_iff_satisfiesBoundaryEq_ne_root (J β : ℝ)
    (h : V → SpinState m → ℝ) :
    IsCompatibleDistributionFamilyNeRoot hG m root J β h ↔
      SatisfiesBoundaryEqNeRoot hG m root (Real.exp (J * β)) h := by
  classical
  let θ : ℝ := Real.exp (J * β)
  let h' := rootAdjustedField hG m root θ h
  rw [isCompatibleDistributionFamilyNeRoot_iff,
    ← satisfiesBoundaryEq_rootAdjustedField_iff hG m root θ h,
    ← compatible_iff_satisfiesBoundaryEq, isCompatibleDistributionFamily_iff]
  constructor
  · intro hcomp n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro σ
      have hθ : 0 < θ := Real.exp_pos _
      have hweight0 : ∀ τ : BallConfig hG m root 0,
          (∑ ω : SphereConfig hG m root 1,
            boltzmannWeight hG m root J β h' (glueBallSphere hG m root τ ω)) =
            sphereNormFactor hG m root θ h' 0 * boltzmannWeight hG m root J β h' τ := by
        intro τ
        rw [sum_boltzmannWeight_glueBallSphere hG m root J β h' 0 τ]
        congr 1
        rw [boltzmannWeight_def]
        congr 2
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx0 : x.1 = root := by
          have hlen := (hG.mem_sphereFinset_iff).mp x.2
          rwa [hG.vertexLength_eq_zero_iff] at hlen
        have hxeq : reducedField (h' x.1) =
            ∑ y ∈ hG.childrenFinset root x.1, sosStepMap m θ (reducedField (h' y)) := by
          rw [hx0]
          exact reducedField_rootAdjustedField_root hG m root θ h
        refine Fin.lastCases ?_ ?_ (τ ⟨x.1, sphereFinset_subset_ballFinset hG root 0 x.2⟩)
        · simp [hx0, h', rootAdjustedField, Fin.lastCases_last]
        · intro i
          have hi := congrFun hxeq i
          rw [Finset.sum_apply] at hi
          simp only [sosStepMapExt_castSucc]
          rw [← hi, reducedField_def]
          simp [hx0, h', rootAdjustedField, Fin.lastCases_last]
      have hZ1_eq :
          partitionFunction hG m root J β h' 1 =
            sphereNormFactor hG m root θ h' 0 * partitionFunction hG m root J β h' 0 := by
        rw [partitionFunction_def, partitionFunction_def]
        rw [← Fintype.sum_equiv (ballConfigEquivProd hG m root 0).symm
          (fun p ↦ boltzmannWeight hG m root J β h' (glueBallSphere hG m root p.1 p.2))
          (fun τ ↦ boltzmannWeight hG m root J β h' τ)
          (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        simp_rw [hweight0, ← Finset.mul_sum]
      have hC : 0 < sphereNormFactor hG m root θ h' 0 := sphereNormFactor_pos hG m root hθ h' 0
      have hZ1 : 0 < partitionFunction hG m root J β h' 1 :=
        partitionFunction_pos hG m root J β h' 1
      simp_rw [finiteVolumeGibbsPMF_apply]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ div_nonneg
        (le_of_lt (boltzmannWeight_pos hG m root J β h' (glueBallSphere hG m root σ ω)))
        (le_of_lt hZ1))]
      congr 1
      rw [← Finset.sum_div, hweight0 σ, hZ1_eq, mul_div_mul_left _ _ (ne_of_gt hC)]
    · intro σ
      rw [finiteVolumeGibbsPMF_rootAdjustedField hG m root J β h (by omega : 1 ≤ n + 1),
        finiteVolumeGibbsPMF_rootAdjustedField hG m root J β h hn]
      exact hcomp n hn σ
  · intro hcomp n hn σ
    rw [← finiteVolumeGibbsPMF_rootAdjustedField hG m root J β h (by omega : 1 ≤ n + 1),
      ← finiteVolumeGibbsPMF_rootAdjustedField hG m root J β h hn]
    exact hcomp n σ

/-! ### Splitting Gibbs Measures via Projective Limit (Ionescu–Tulcea) -/

/-- Restriction of a full configuration $\sigma \in \Omega$ to the ball $V_n$. -/
def ballRestrict (n : ℕ) (σ : FullConfig V m) : BallConfig hG m root n :=
  fun x ↦ σ x.1

/-- A probability measure $\mu$ on $\Omega = \Phi^V$ is a *splitting Gibbs measure* (SGM)
associated to $(J, \beta, h)$ if its marginal on $\Omega_{V_n}$ equals $\mu^{(n)}$ for every
$n \in \mathbb{N}$. -/
def IsSplittingGibbsMeasure (J β : ℝ) (h : V → SpinState m → ℝ)
    (μ : Measure (FullConfig V m)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, μ.map (ballRestrict hG m root n) = finiteVolumeGibbsMeasure hG m root J β h n

theorem mem_ballFinset_of_mem_Iic_sphere {n : ℕ} {i : Finset.Iic n}
    {x : V} (hx : x ∈ hG.sphereFinset root i.1) :
    x ∈ hG.ballFinset root n := by
  have hi : i.1 ≤ n := Finset.mem_Iic.mp i.2
  have hlen : G.vertexLength root x = i.1 := (hG.mem_sphereFinset_iff).mp hx
  rw [hG.mem_ballFinset_iff]
  omega

private theorem sphere_congr {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f : ∀ k : ℕ, SphereConfig hG m root k)
    (v : V) (h₁ : v ∈ hG.sphereFinset root k₁) (h₂ : v ∈ hG.sphereFinset root k₂) :
    f k₁ ⟨v, h₁⟩ = f k₂ ⟨v, h₂⟩ := by
  subst hk; rfl

private theorem iic_sphere_congr {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f : Π i : Finset.Iic n, SphereConfig hG m root i)
    (h₁ : k₁ ∈ Finset.Iic n) (h₂ : k₂ ∈ Finset.Iic n)
    (v : V) (hv₁ : v ∈ hG.sphereFinset root k₁) (hv₂ : v ∈ hG.sphereFinset root k₂) :
    f ⟨k₁, h₁⟩ ⟨v, hv₁⟩ = f ⟨k₂, h₂⟩ ⟨v, hv₂⟩ := by
  subst hk; rfl

/-- Equivalence between `BallConfig hG m root n` and
`Π i : Finset.Iic n, SphereConfig hG m root i`. -/
noncomputable def ballConfigEquivIic (n : ℕ) :
    BallConfig hG m root n ≃ Π i : Finset.Iic n, SphereConfig hG m root i where
  toFun σ i x := σ ⟨x.1, mem_ballFinset_of_mem_Iic_sphere hG root x.2⟩
  invFun f x :=
    f ⟨G.vertexLength root x.1, Finset.mem_Iic.mpr ((hG.mem_ballFinset_iff).mp x.2)⟩
      ⟨x.1, (hG.mem_sphereFinset_iff).mpr rfl⟩
  left_inv σ := rfl
  right_inv f := by
    funext i x
    exact iic_sphere_congr hG m root ((hG.mem_sphereFinset_iff).mp x.2)
      f _ i.2 x.1 _ x.2

/-- Equivalence between `Π n : ℕ, SphereConfig hG m root n` and `FullConfig V m`. -/
noncomputable def natSphereEquivFullConfig :
    (Π n : ℕ, SphereConfig hG m root n) ≃ FullConfig V m where
  toFun f v := f (G.vertexLength root v) ⟨v, (hG.mem_sphereFinset_iff).mpr rfl⟩
  invFun σ n x := σ x.1
  left_inv f := by
    funext n x
    exact sphere_congr hG m root ((hG.mem_sphereFinset_iff).mp x.2)
      f x.1 ((hG.mem_sphereFinset_iff).mpr rfl) x.2
  right_inv σ := rfl

private theorem measurable_natSphereEquivFullConfig :
    Measurable (natSphereEquivFullConfig hG m root) :=
  measurable_pi_iff.mpr fun v ↦
    (measurable_pi_apply (⟨v, (hG.mem_sphereFinset_iff).mpr rfl⟩ :
      {x : V // x ∈ hG.sphereFinset root (G.vertexLength root v)})).comp
      (measurable_pi_apply (G.vertexLength root v))

private theorem measurable_natSphereEquivFullConfig_symm :
    Measurable (natSphereEquivFullConfig hG m root).symm := by
  dsimp only [natSphereEquivFullConfig, Equiv.coe_fn_symm_mk]
  exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.1

private theorem measurable_ballRestrict (n : ℕ) :
    Measurable (ballRestrict hG m root n) :=
  measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.1

/-- Transition PMF from $\Omega_{V_n}$ to $\Omega_{W_{n+1}}$ induced by a compatible family. -/
noncomputable def transitionSpherePMF (J β : ℝ) (h : V → SpinState m → ℝ)
    (hcomp : IsCompatibleDistributionFamily hG m root J β h)
    (n : ℕ) (σ : BallConfig hG m root n) : PMF (SphereConfig hG m root (n + 1)) := by
  classical
  rw [isCompatibleDistributionFamily_iff] at hcomp
  have hden_pos : 0 < (finiteVolumeGibbsPMF hG m root J β h n σ).toReal := by
    rw [finiteVolumeGibbsPMF_apply, ENNReal.toReal_ofReal (div_nonneg
      (le_of_lt (boltzmannWeight_pos hG m root J β h σ))
      (le_of_lt (partitionFunction_pos hG m root J β h n)))]
    exact div_pos (boltzmannWeight_pos hG m root J β h σ)
      (partitionFunction_pos hG m root J β h n)
  refine PMF.ofFintype (fun ω ↦
    finiteVolumeGibbsPMF hG m root J β h (n + 1) (glueBallSphere hG m root σ ω) /
      finiteVolumeGibbsPMF hG m root J β h n σ) ?_
  have hden_ne_zero : finiteVolumeGibbsPMF hG m root J β h n σ ≠ 0 := by
    intro h0; simp [h0] at hden_pos
  have hden_ne_top : finiteVolumeGibbsPMF hG m root J β h n σ ≠ ⊤ := by
    rw [finiteVolumeGibbsPMF_apply]; exact ENNReal.ofReal_ne_top
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hcomp n σ, ENNReal.mul_inv_cancel hden_ne_zero hden_ne_top]

/-- Transition Markov kernel from `Π i : Finset.Iic n, SphereConfig hG m root i` to
`SphereConfig hG m root (n + 1)`. -/
noncomputable def transitionSphereKernel (J β : ℝ) (h : V → SpinState m → ℝ)
    (hcomp : IsCompatibleDistributionFamily hG m root J β h) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, SphereConfig hG m root i) (SphereConfig hG m root (n + 1)) where
  toFun x :=
    (transitionSpherePMF hG m root J β h hcomp n
      ((ballConfigEquivIic hG m root n).symm x)).toMeasure
  measurable' := measurable_of_finite _

instance instIsMarkovKernelTransitionSphereKernel (J β : ℝ)
    (h : V → SpinState m → ℝ)
    (hcomp : IsCompatibleDistributionFamily hG m root J β h) (n : ℕ) :
    IsMarkovKernel (transitionSphereKernel hG m root J β h hcomp n) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

private theorem piSingleton_apply_eq (n : ℕ) (ω : SphereConfig hG m root (n + 1))
    (j : Finset.Ioc n (n + 1)) (x : {v : V // v ∈ hG.sphereFinset root j.1})
    (hx : x.1 ∈ hG.sphereFinset root (n + 1)) :
    MeasurableEquiv.piSingleton n ω j x = ω ⟨x.1, hx⟩ := by
  rcases j with ⟨k, hk⟩
  have hkeq : k = n + 1 := by
    have hmem := Finset.mem_Ioc.mp hk
    omega
  subst hkeq
  rfl

private theorem ballConfigEquivIic_glueBallSphere (n : ℕ)
    (σ : BallConfig hG m root n) (ω : SphereConfig hG m root (n + 1)) :
    ballConfigEquivIic hG m root (n + 1) (glueBallSphere hG m root σ ω) =
      IicProdIoc n (n + 1)
        (ballConfigEquivIic hG m root n σ, MeasurableEquiv.piSingleton n ω) := by
  funext i x
  rcases i with ⟨k, hk⟩
  have hle : k ≤ n + 1 := Finset.mem_Iic.mp hk
  have hx_len : G.vertexLength root x.1 = k := (hG.mem_sphereFinset_iff).mp x.2
  by_cases hkn : k ≤ n
  · have hxb : x.1 ∈ hG.ballFinset root n := by
      rw [hG.mem_ballFinset_iff]
      omega
    simp only [ballConfigEquivIic, Equiv.coe_fn_mk, glueBallSphere_of_mem_ball hG m root σ ω hxb,
      IicProdIoc]
    rw [dite_eq_left hkn]
  · have hkeq : k = n + 1 := by omega
    have hx_sph : x.1 ∈ hG.sphereFinset root (n + 1) :=
      (hG.mem_sphereFinset_iff).mpr (hx_len.trans hkeq)
    simp only [ballConfigEquivIic, Equiv.coe_fn_mk,
      glueBallSphere_of_mem_sphere hG m root σ ω hx_sph, IicProdIoc]
    rw [dite_eq_right hkn]
    exact (piSingleton_apply_eq hG m root n ω
      ⟨k, Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hkn, hle⟩⟩ x hx_sph).symm

private theorem ballRestrict_natSphereEquivFullConfig (n : ℕ)
    (f : Π k : ℕ, SphereConfig hG m root k) :
    ballRestrict hG m root n (natSphereEquivFullConfig hG m root f) =
      (ballConfigEquivIic hG m root n).symm ((Finset.Iic n).restrict f) := by
  funext x
  rfl

/-- **Existence and uniqueness of the Splitting Gibbs Measure**: for every boundary field $h$
satisfying Equation (2) (`SatisfiesBoundaryEq`), there exists a unique probability measure $\mu$
on $\Omega = \Phi^V$ whose finite-ball projections equal $\mu^{(n)}$ for all $n \in \mathbb{N}$. -/
theorem existsUnique_splittingGibbsMeasure (J β : ℝ) (h : V → SpinState m → ℝ)
    (hsat : SatisfiesBoundaryEq hG m root (Real.exp (J * β)) h) :
    ∃! μ : Measure (FullConfig V m), IsSplittingGibbsMeasure hG m root J β h μ := by
  classical
  have hcomp : IsCompatibleDistributionFamily hG m root J β h :=
    (compatible_iff_satisfiesBoundaryEq hG m root J β h).mpr hsat
  let κ := transitionSphereKernel hG m root J β h hcomp
  let μ₀ : Measure (Π i : Finset.Iic 0, SphereConfig hG m root i) :=
    (finiteVolumeGibbsMeasure hG m root J β h 0).map (ballConfigEquivIic hG m root 0)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := inferInstance
  let μ_nat : Measure (Π n : ℕ, SphereConfig hG m root n) := μ₀.bind (Kernel.traj κ 0)
  have hμ_nat_prob : IsProbabilityMeasure μ_nat := inferInstance
  have hpartial : ∀ n : ℕ,
      (μ₀.bind (Kernel.partialTraj κ 0 n)).map (ballConfigEquivIic hG m root n).symm =
        finiteVolumeGibbsMeasure hG m root J β h n := by
    intro n
    induction n with
    | zero =>
      have h0 : μ₀.bind (Kernel.partialTraj κ 0 0) = μ₀ := by
        rw [Kernel.partialTraj_self]
        ext s hs
        rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
        simp [Kernel.id_apply, lintegral_indicator_one hs]
      rw [h0, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
      simp
    | succ n ih =>
      rw [Kernel.partialTraj_succ_of_le (Nat.zero_le n)]
      let η₀ : Kernel (Π i : Finset.Iic n, SphereConfig hG m root i)
          ((Π i : Finset.Iic n, SphereConfig hG m root i) ×
            (Π i : Finset.Ioc n (n + 1), SphereConfig hG m root i)) :=
        Kernel.id ×ₖ ((κ n).map (MeasurableEquiv.piSingleton n))
      let η : Kernel (Π i : Finset.Iic n, SphereConfig hG m root i)
          (Π i : Finset.Iic (n + 1), SphereConfig hG m root i) :=
        η₀.map (IicProdIoc n (n + 1))
      have hstep : μ₀.bind ((η₀ ∘ₖ Kernel.partialTraj κ 0 n).map (IicProdIoc n (n + 1))) =
          (μ₀.bind (Kernel.partialTraj κ 0 n)).bind η := by
        ext s hs
        rw [Measure.bind_apply hs (Kernel.aemeasurable _),
          Measure.bind_apply hs (Kernel.aemeasurable _),
          Measure.lintegral_bind (Kernel.aemeasurable _) (Kernel.measurable_coe _ hs).aemeasurable]
        refine lintegral_congr fun x ↦ ?_
        rw [Kernel.map_apply _ (measurable_of_finite _),
          Measure.map_apply (measurable_of_finite _) hs,
          Kernel.comp_apply,
          Measure.bind_apply (measurableSet_preimage (measurable_of_finite _) hs)
            (Kernel.aemeasurable _)]
        refine lintegral_congr fun y ↦ ?_
        dsimp only [η]
        rw [Kernel.map_apply _ (measurable_of_finite _),
          Measure.map_apply (measurable_of_finite _) hs]
      change Measure.map (⇑(ballConfigEquivIic hG m root (n + 1)).symm)
        (⇑((η₀ ∘ₖ Kernel.partialTraj κ 0 n).map (IicProdIoc n (n + 1))) ∘ₘ μ₀) =
        finiteVolumeGibbsMeasure hG m root J β h (n + 1)
      rw [hstep]
      have hmap_ih :
          μ₀.bind (Kernel.partialTraj κ 0 n) =
            (finiteVolumeGibbsMeasure hG m root J β h n).map (ballConfigEquivIic hG m root n) := by
        rw [← ih, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
        simp
      rw [hmap_ih, Measure.bind_map (measurable_of_finite _).aemeasurable (Kernel.aemeasurable _)]
      refine Measure.ext_of_singleton fun τ ↦ ?_
      rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ),
        Measure.bind_apply
          (measurableSet_preimage (measurable_of_finite _) (measurableSet_singleton τ))
          (measurable_of_finite _).aemeasurable,
        lintegral_fintype]
      have hterm : ∀ σ : BallConfig hG m root n,
          (finiteVolumeGibbsMeasure hG m root J β h n) {σ} *
            (η (ballConfigEquivIic hG m root n σ))
              ((ballConfigEquivIic hG m root (n + 1)).symm ⁻¹' {τ}) =
          ∑ ω : SphereConfig hG m root (n + 1),
            if glueBallSphere hG m root σ ω = τ then
              finiteVolumeGibbsPMF hG m root J β h (n + 1) (glueBallSphere hG m root σ ω)
            else 0 := by
        intro σ
        rw [finiteVolumeGibbsMeasure_def,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        simp only [η, η₀, Kernel.map_apply _ (measurable_of_finite _),
          Measure.map_apply (measurable_of_finite _)
            (measurableSet_preimage (measurable_of_finite _) (measurableSet_singleton τ))]
        rw [Kernel.prod_apply, Kernel.id_apply,
          Measure.prod_apply (measurableSet_preimage (measurable_of_finite _)
            (measurableSet_preimage (measurable_of_finite _) (measurableSet_singleton τ))),
          lintegral_dirac]
        rw [Kernel.map_apply _ (measurable_of_finite _),
          Measure.map_apply (measurable_of_finite _)
            (measurableSet_preimage (measurable_of_finite _)
              (measurableSet_preimage (measurable_of_finite _)
                (measurableSet_preimage (measurable_of_finite _) (measurableSet_singleton τ))))]
        simp only [κ, transitionSphereKernel, Kernel.coe_mk, Equiv.symm_apply_apply,
          PMF.toMeasure_apply_fintype]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_preimage,
          Set.mem_singleton_iff, ← ballConfigEquivIic_glueBallSphere, Equiv.symm_apply_apply]
        by_cases hgl : glueBallSphere hG m root σ ω = τ
        · simp only [hgl, ↓reduceIte, transitionSpherePMF, PMF.ofFintype_apply]
          have hden_ne_zero : finiteVolumeGibbsPMF hG m root J β h n σ ≠ 0 := by
            rw [finiteVolumeGibbsPMF_apply]
            exact (ENNReal.ofReal_pos.mpr
              (div_pos (boltzmannWeight_pos hG m root J β h σ)
                (partitionFunction_pos hG m root J β h n))).ne'
          have hden_ne_top : finiteVolumeGibbsPMF hG m root J β h n σ ≠ ⊤ := by
            rw [finiteVolumeGibbsPMF_apply]; exact ENNReal.ofReal_ne_top
          exact ENNReal.mul_div_cancel' (fun h0 ↦ (hden_ne_zero h0).elim)
            (fun htop ↦ (hden_ne_top htop).elim)
        · rw [ite_eq_right (fun h ↦ (hgl h).elim), ite_eq_right (fun h ↦ (hgl h).elim), mul_zero]
      rw [Finset.sum_congr rfl fun σ _ ↦ (mul_comm _ _).trans (hterm σ)]
      rw [← Fintype.sum_prod_type',
        ← Fintype.sum_equiv (ballConfigEquivProd hG m root n)
          (fun τ' ↦ if τ' = τ then finiteVolumeGibbsPMF hG m root J β h (n + 1) τ' else 0)
          (fun p ↦ if glueBallSphere hG m root p.1 p.2 = τ then
            finiteVolumeGibbsPMF hG m root J β h (n + 1) (glueBallSphere hG m root p.1 p.2) else 0)
          (fun τ' ↦ congrArg
            (fun x ↦ if x = τ then finiteVolumeGibbsPMF hG m root J β h (n + 1) x else 0)
            ((ballConfigEquivProd hG m root n).left_inv τ').symm)]
      rw [Finset.sum_ite_eq' Finset.univ τ]
      simp [finiteVolumeGibbsMeasure_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  let μ : Measure (FullConfig V m) := μ_nat.map (natSphereEquivFullConfig hG m root)
  have hμ_sgm : IsSplittingGibbsMeasure hG m root J β h μ := by
    refine ⟨inferInstance, fun n ↦ ?_⟩
    rw [Measure.map_map (measurable_ballRestrict hG m root n)
      (measurable_natSphereEquivFullConfig hG m root)]
    have hcomp_fn :
        ballRestrict hG m root n ∘ natSphereEquivFullConfig hG m root =
          (ballConfigEquivIic hG m root n).symm ∘ (Finset.Iic n).restrict :=
      funext (ballRestrict_natSphereEquivFullConfig hG m root n)
    rw [hcomp_fn, ← Measure.map_map (measurable_of_finite _)
      (Finset.measurable_restrict (Finset.Iic n))]
    have hproj_n : μ_nat.map (Finset.Iic n).restrict = μ₀.bind (Kernel.partialTraj κ 0 n) := by
      ext s hs
      rw [Measure.map_apply (Finset.measurable_restrict (Finset.Iic n)) hs,
        Measure.bind_apply (Finset.measurable_restrict (Finset.Iic n) hs) (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _)]
      refine lintegral_congr fun x₀ ↦ ?_
      have h1 := congrArg (fun ν ↦ ν s) (Kernel.traj_map_frestrictLe_apply (κ := κ) 0 n x₀)
      rwa [Measure.map_apply (Preorder.measurable_frestrictLe n) hs] at h1
    rw [hproj_n, hpartial n]
  refine ⟨μ, hμ_sgm, fun ν hν ↦ ?_⟩
  have hν_prob : IsProbabilityMeasure ν := hν.1
  have hμ_prob : IsProbabilityMeasure μ := hμ_sgm.1
  have h_eq_nat :
      ν.map (natSphereEquivFullConfig hG m root).symm =
        μ.map (natSphereEquivFullConfig hG m root).symm := by
    refine IsProjectiveLimit.unique (P := fun J : Finset ℕ ↦
        (μ.map (natSphereEquivFullConfig hG m root).symm).map J.restrict) ?_ (fun _ ↦ rfl)
    intro J
    obtain ⟨n, hn⟩ := J.exists_nat_subset_range
    have hJI : J ⊆ Finset.Iic n := fun k hk ↦
      Finset.mem_Iic.mpr (Nat.le_of_lt (Finset.mem_range.mp (hn hk)))
    have hIic_eq :
        (ν.map (natSphereEquivFullConfig hG m root).symm).map (Finset.Iic n).restrict =
          (μ.map (natSphereEquivFullConfig hG m root).symm).map (Finset.Iic n).restrict := by
      have h1 :
          (ν.map (natSphereEquivFullConfig hG m root).symm).map (Finset.Iic n).restrict =
            (ν.map (ballRestrict hG m root n)).map (ballConfigEquivIic hG m root n) := by
        rw [Measure.map_map (Finset.measurable_restrict (Finset.Iic n))
              (measurable_natSphereEquivFullConfig_symm hG m root),
            Measure.map_map (measurable_of_finite _) (measurable_ballRestrict hG m root n)]
        rfl
      have h2 :
          (μ.map (natSphereEquivFullConfig hG m root).symm).map (Finset.Iic n).restrict =
            (μ.map (ballRestrict hG m root n)).map (ballConfigEquivIic hG m root n) := by
        rw [Measure.map_map (Finset.measurable_restrict (Finset.Iic n))
              (measurable_natSphereEquivFullConfig_symm hG m root),
            Measure.map_map (measurable_of_finite _) (measurable_ballRestrict hG m root n)]
        rfl
      rw [h1, h2, hν.2 n, hμ_sgm.2 n]
    have hrest : J.restrict (π := SphereConfig hG m root) =
        Finset.restrict₂ hJI ∘ (Finset.Iic n).restrict := rfl
    rw [hrest,
      ← Measure.map_map (Finset.measurable_restrict₂ hJI)
        (Finset.measurable_restrict (Finset.Iic n)),
      hIic_eq,
      Measure.map_map (Finset.measurable_restrict₂ hJI)
        (Finset.measurable_restrict (Finset.Iic n))]
    rfl
  calc
    ν = (ν.map (natSphereEquivFullConfig hG m root).symm).map
          (natSphereEquivFullConfig hG m root) := by
      rw [Measure.map_map (measurable_natSphereEquivFullConfig hG m root)
        (measurable_natSphereEquivFullConfig_symm hG m root)]
      simp
    _ = (μ.map (natSphereEquivFullConfig hG m root).symm).map
          (natSphereEquivFullConfig hG m root) := by
      rw [h_eq_nat]
    _ = μ := by
      rw [Measure.map_map (measurable_natSphereEquivFullConfig hG m root)
        (measurable_natSphereEquivFullConfig_symm hG m root)]
      simp

/-- The unique splitting Gibbs measure associated to a boundary field $h$ satisfying
Equation (2). -/
noncomputable def splittingGibbsMeasure (J β : ℝ) (h : V → SpinState m → ℝ) :
    Measure (FullConfig V m) := by
  classical
  exact if hsat : SatisfiesBoundaryEq hG m root (Real.exp (J * β)) h then
    Classical.choose (existsUnique_splittingGibbsMeasure hG m root J β h hsat)
  else 0

theorem isSplittingGibbsMeasure_splittingGibbsMeasure (J β : ℝ) (h : V → SpinState m → ℝ)
    (hsat : SatisfiesBoundaryEq hG m root (Real.exp (J * β)) h) :
    IsSplittingGibbsMeasure hG m root J β h (splittingGibbsMeasure hG m root J β h) := by
  classical
  simp only [splittingGibbsMeasure, hsat, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_splittingGibbsMeasure hG m root J β h hsat)).1

/-- **Injectivity of the Splitting Gibbs Measure correspondence**: if two boundary fields
$h^{(1)}, h^{(2)} : V \to \mathbb{R}^{m+1}$ both satisfy Equation (2), are normalized by
$h^{(r)}_x(m) = 0$ for all $x \in V$, and induce the same splitting Gibbs measure $\mu$, then
$h^{(1)} = h^{(2)}$. -/
theorem splittingGibbsMeasure_injective (J β : ℝ) {h₁ h₂ : V → SpinState m → ℝ}
    (hsat₁ : SatisfiesBoundaryEq hG m root (Real.exp (J * β)) h₁)
    (hsat₂ : SatisfiesBoundaryEq hG m root (Real.exp (J * β)) h₂)
    (hnorm₁ : ∀ x : V, h₁ x (Fin.last m) = 0)
    (hnorm₂ : ∀ x : V, h₂ x (Fin.last m) = 0)
    (hμ : splittingGibbsMeasure hG m root J β h₁ = splittingGibbsMeasure hG m root J β h₂) :
    h₁ = h₂ := by
  classical
  have hsgm₁ := isSplittingGibbsMeasure_splittingGibbsMeasure hG m root J β h₁ hsat₁
  have hsgm₂ := isSplittingGibbsMeasure_splittingGibbsMeasure hG m root J β h₂ hsat₂
  rw [hμ] at hsgm₁
  funext x s
  refine Fin.lastCases ?_ ?_ s
  · rw [hnorm₁, hnorm₂]
  · intro i
    let n : ℕ := G.vertexLength root x
    have hx_sph : x ∈ hG.sphereFinset root n := (hG.mem_sphereFinset_iff).mpr rfl
    have hx_ball : x ∈ hG.ballFinset root n := sphereFinset_subset_ballFinset hG root n hx_sph
    let σ₀ : BallConfig hG m root n := fun _ ↦ Fin.last m
    let σ₁ : BallConfig hG m root n := fun v ↦ if v.1 = x then Fin.castSucc i else Fin.last m
    have hm_eq : finiteVolumeGibbsMeasure hG m root J β h₁ n =
        finiteVolumeGibbsMeasure hG m root J β h₂ n :=
      (hsgm₁.2 n).symm.trans (hsgm₂.2 n)
    have hp₀ := congrArg (fun ν ↦ (ν {σ₀}).toReal) hm_eq
    have hp₁ := congrArg (fun ν ↦ (ν {σ₁}).toReal) hm_eq
    have hZ₁ : 0 < partitionFunction hG m root J β h₁ n := partitionFunction_pos hG m root J β h₁ n
    have hZ₂ : 0 < partitionFunction hG m root J β h₂ n := partitionFunction_pos hG m root J β h₂ n
    simp only [finiteVolumeGibbsMeasure_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      finiteVolumeGibbsPMF_apply] at hp₀ hp₁
    rw [ENNReal.toReal_ofReal (div_nonneg
          (le_of_lt (boltzmannWeight_pos hG m root J β h₁ σ₀)) (le_of_lt hZ₁)),
        ENNReal.toReal_ofReal (div_nonneg
          (le_of_lt (boltzmannWeight_pos hG m root J β h₂ σ₀)) (le_of_lt hZ₂))] at hp₀
    rw [ENNReal.toReal_ofReal (div_nonneg
          (le_of_lt (boltzmannWeight_pos hG m root J β h₁ σ₁)) (le_of_lt hZ₁)),
        ENNReal.toReal_ofReal (div_nonneg
          (le_of_lt (boltzmannWeight_pos hG m root J β h₂ σ₁)) (le_of_lt hZ₂))] at hp₁
    have hratio :
        boltzmannWeight hG m root J β h₁ σ₁ / boltzmannWeight hG m root J β h₁ σ₀ =
          boltzmannWeight hG m root J β h₂ σ₁ / boltzmannWeight hG m root J β h₂ σ₀ := by
      have hdiv := congrArg₂ (· / ·) hp₁ hp₀
      rwa [div_div_div_cancel_right₀ (ne_of_gt hZ₁),
        div_div_div_cancel_right₀ (ne_of_gt hZ₂)] at hdiv
    simp_rw [boltzmannWeight_def] at hratio
    rw [← Real.exp_sub, ← Real.exp_sub] at hratio
    have hexp := Real.exp_injective hratio
    let d1 : V → ℝ :=
      fun u ↦ h₁ u (if u = x then Fin.castSucc i else Fin.last m) - h₁ u (Fin.last m)
    let d2 : V → ℝ :=
      fun u ↦ h₂ u (if u = x then Fin.castSucc i else Fin.last m) - h₂ u (Fin.last m)
    have hs1 :
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          h₁ u.1 (σ₁ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) -
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          h₁ u.1 (σ₀ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) =
        h₁ x (Fin.castSucc i) := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_subtype (hG.sphereFinset root n) (fun _ ↦ Iff.rfl) d1]
      rw [Finset.sum_eq_single x]
      · simp [d1, hnorm₁]
      · intro u _ hux; simp [d1, hux]
      · intro hx_not; exact (hx_not hx_sph).elim
    have hs2 :
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          h₂ u.1 (σ₁ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) -
        (∑ u : {u : V // u ∈ hG.sphereFinset root n},
          h₂ u.1 (σ₀ ⟨u.1, sphereFinset_subset_ballFinset hG root n u.2⟩)) =
        h₂ x (Fin.castSucc i) := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.sum_subtype (hG.sphereFinset root n) (fun _ ↦ Iff.rfl) d2]
      rw [Finset.sum_eq_single x]
      · simp [d2, hnorm₂]
      · intro u _ hux; simp [d2, hux]
      · intro hx_not; exact (hx_not hx_sph).elim
    linarith [hs1, hs2, hexp]

/-! ### Non-Root Splitting Gibbs Measures ($x \in V \setminus \{x^0\}$, $n \ge 1$) -/

/-- A probability measure $\mu$ on $\Omega = \Phi^V$ is a *splitting Gibbs measure* for a boundary
field $h$ specified on $V \setminus \{x^0\}$ (`Abraev_B.U.tex` lines 112, 127) if its marginal on
$\Omega_{V_n}$ equals $\mu^{(n)}$ for every $n \ge 1$. -/
def IsSplittingGibbsMeasureNeRoot (J β : ℝ) (h : V → SpinState m → ℝ)
    (μ : Measure (FullConfig V m)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 1 ≤ n →
      μ.map (ballRestrict hG m root n) = finiteVolumeGibbsMeasure hG m root J β h n

/-- **Existence and uniqueness of the Splitting Gibbs Measure (`Abraev_B.U.tex` lines 127, 146)**:
for every boundary field $h$ satisfying Equation (2) on $V \setminus \{x^0\}$
(`SatisfiesBoundaryEqNeRoot`), there exists a unique probability measure $\mu$ on $\Omega = \Phi^V$
whose finite-ball projections equal $\mu^{(n)}$ for all $n \ge 1$. -/
theorem existsUnique_splittingGibbsMeasureNeRoot (J β : ℝ) (h : V → SpinState m → ℝ)
    (hsat : SatisfiesBoundaryEqNeRoot hG m root (Real.exp (J * β)) h) :
    ∃! μ : Measure (FullConfig V m), IsSplittingGibbsMeasureNeRoot hG m root J β h μ := by
  let h' := rootAdjustedField hG m root (Real.exp (J * β)) h
  have hsat' : SatisfiesBoundaryEq hG m root (Real.exp (J * β)) h' :=
    (satisfiesBoundaryEq_rootAdjustedField_iff hG m root (Real.exp (J * β)) h).mpr hsat
  obtain ⟨μ, hμ, hμ_uniq⟩ := existsUnique_splittingGibbsMeasure hG m root J β h' hsat'
  have hμ_ne : IsSplittingGibbsMeasureNeRoot hG m root J β h μ := by
    refine ⟨hμ.1, fun n hn ↦ ?_⟩
    rw [hμ.2 n, finiteVolumeGibbsMeasure_rootAdjustedField hG m root J β h hn]
  refine ⟨μ, hμ_ne, fun ν hν ↦ hμ_uniq ν ⟨hν.1, fun n ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hν_prob : IsProbabilityMeasure ν := hν.1
    have hμ_prob : IsProbabilityMeasure μ := hμ.1
    have hcomp_restrict :
        ballRestrict hG m root 0 = restrictBallSucc hG m root ∘ ballRestrict hG m root 1 := rfl
    calc
      ν.map (ballRestrict hG m root 0) =
          (ν.map (ballRestrict hG m root 1)).map (restrictBallSucc hG m root) := by
        rw [hcomp_restrict, Measure.map_map (measurable_of_finite _)
          (measurable_ballRestrict hG m root 1)]
      _ = (μ.map (ballRestrict hG m root 1)).map (restrictBallSucc hG m root) := by
        rw [hν.2 1 (le_rfl), hμ.2 1,
          finiteVolumeGibbsMeasure_rootAdjustedField hG m root J β h (le_rfl)]
      _ = μ.map (ballRestrict hG m root 0) := by
        rw [hcomp_restrict, Measure.map_map (measurable_of_finite _)
          (measurable_ballRestrict hG m root 1)]
      _ = finiteVolumeGibbsMeasure hG m root J β h' 0 := hμ.2 0
  · rw [hν.2 n hn, ← finiteVolumeGibbsMeasure_rootAdjustedField hG m root J β h hn]

/-- The unique splitting Gibbs measure associated to a boundary field $h$ satisfying Equation (2)
on $V \setminus \{x^0\}$. -/
noncomputable def splittingGibbsMeasureNeRoot (J β : ℝ) (h : V → SpinState m → ℝ) :
    Measure (FullConfig V m) := by
  classical
  exact if hsat : SatisfiesBoundaryEqNeRoot hG m root (Real.exp (J * β)) h then
    Classical.choose (existsUnique_splittingGibbsMeasureNeRoot hG m root J β h hsat)
  else 0

theorem isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot (J β : ℝ)
    (h : V → SpinState m → ℝ)
    (hsat : SatisfiesBoundaryEqNeRoot hG m root (Real.exp (J * β)) h) :
    IsSplittingGibbsMeasureNeRoot hG m root J β h
      (splittingGibbsMeasureNeRoot hG m root J β h) := by
  classical
  simp only [splittingGibbsMeasureNeRoot, hsat, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_splittingGibbsMeasureNeRoot hG m root J β h hsat)).1

theorem splittingGibbsMeasureNeRoot_eq_rootAdjusted (J β : ℝ) (h : V → SpinState m → ℝ)
    (hsat : SatisfiesBoundaryEqNeRoot hG m root (Real.exp (J * β)) h) :
    splittingGibbsMeasureNeRoot hG m root J β h =
      splittingGibbsMeasure hG m root J β
        (rootAdjustedField hG m root (Real.exp (J * β)) h) := by
  have hsat' : SatisfiesBoundaryEq hG m root (Real.exp (J * β))
      (rootAdjustedField hG m root (Real.exp (J * β)) h) :=
    (satisfiesBoundaryEq_rootAdjustedField_iff hG m root (Real.exp (J * β)) h).mpr hsat
  have hsgm' := isSplittingGibbsMeasure_splittingGibbsMeasure hG m root J β
    (rootAdjustedField hG m root (Real.exp (J * β)) h) hsat'
  have hsgm_ne : IsSplittingGibbsMeasureNeRoot hG m root J β h
      (splittingGibbsMeasure hG m root J β
        (rootAdjustedField hG m root (Real.exp (J * β)) h)) := by
    refine ⟨hsgm'.1, fun n hn ↦ ?_⟩
    rw [hsgm'.2 n, finiteVolumeGibbsMeasure_rootAdjustedField hG m root J β h hn]
  exact (existsUnique_splittingGibbsMeasureNeRoot hG m root J β h hsat).unique
    (isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hG m root J β h hsat) hsgm_ne

theorem splittingGibbsMeasureNeRoot_eq_splittingGibbsMeasure (J β : ℝ)
    (h : V → SpinState m → ℝ)
    (hsat : SatisfiesBoundaryEq hG m root (Real.exp (J * β)) h) :
    splittingGibbsMeasureNeRoot hG m root J β h =
      splittingGibbsMeasure hG m root J β h := by
  have hsat_ne : SatisfiesBoundaryEqNeRoot hG m root (Real.exp (J * β)) h := fun x _ ↦ hsat x
  have hsgm := isSplittingGibbsMeasure_splittingGibbsMeasure hG m root J β h hsat
  exact (existsUnique_splittingGibbsMeasureNeRoot hG m root J β h hsat_ne).unique
    (isSplittingGibbsMeasureNeRoot_splittingGibbsMeasureNeRoot hG m root J β h hsat_ne)
    ⟨hsgm.1, fun n _ ↦ hsgm.2 n⟩

/-- **Injectivity on $V \setminus \{x^0\}$**: if two boundary fields $h^{(1)}, h^{(2)}$ satisfy
Equation (2) on $V \setminus \{x^0\}$, are normalized by $h^{(r)}_x(m) = 0$ for all
$x \in V \setminus \{x^0\}$, and induce the same splitting Gibbs measure, then
$h^{(1)}_x = h^{(2)}_x$ for every $x \in V \setminus \{x^0\}$. -/
theorem splittingGibbsMeasureNeRoot_injective (J β : ℝ) {h₁ h₂ : V → SpinState m → ℝ}
    (hsat₁ : SatisfiesBoundaryEqNeRoot hG m root (Real.exp (J * β)) h₁)
    (hsat₂ : SatisfiesBoundaryEqNeRoot hG m root (Real.exp (J * β)) h₂)
    (hnorm₁ : ∀ x : V, x ≠ root → h₁ x (Fin.last m) = 0)
    (hnorm₂ : ∀ x : V, x ≠ root → h₂ x (Fin.last m) = 0)
    (hμ : splittingGibbsMeasureNeRoot hG m root J β h₁ =
      splittingGibbsMeasureNeRoot hG m root J β h₂)
    {x : V} (hx : x ≠ root) :
    h₁ x = h₂ x := by
  classical
  rw [splittingGibbsMeasureNeRoot_eq_rootAdjusted hG m root J β h₁ hsat₁,
    splittingGibbsMeasureNeRoot_eq_rootAdjusted hG m root J β h₂ hsat₂] at hμ
  have hsat₁' : SatisfiesBoundaryEq hG m root (Real.exp (J * β))
      (rootAdjustedField hG m root (Real.exp (J * β)) h₁) :=
    (satisfiesBoundaryEq_rootAdjustedField_iff hG m root (Real.exp (J * β)) h₁).mpr hsat₁
  have hsat₂' : SatisfiesBoundaryEq hG m root (Real.exp (J * β))
      (rootAdjustedField hG m root (Real.exp (J * β)) h₂) :=
    (satisfiesBoundaryEq_rootAdjustedField_iff hG m root (Real.exp (J * β)) h₂).mpr hsat₂
  have hnorm₁' : ∀ y : V, rootAdjustedField hG m root (Real.exp (J * β)) h₁ y (Fin.last m) = 0 := by
    intro y
    by_cases hy : y = root
    · simp [rootAdjustedField, hy, Fin.lastCases_last]
    · simp [rootAdjustedField, hy, hnorm₁ y hy]
  have hnorm₂' : ∀ y : V, rootAdjustedField hG m root (Real.exp (J * β)) h₂ y (Fin.last m) = 0 := by
    intro y
    by_cases hy : y = root
    · simp [rootAdjustedField, hy, Fin.lastCases_last]
    · simp [rootAdjustedField, hy, hnorm₂ y hy]
  have heq := splittingGibbsMeasure_injective hG m root J β hsat₁' hsat₂' hnorm₁' hnorm₂' hμ
  have hx_eq := congrFun heq x
  simpa [rootAdjustedField, hx] using hx_eq

end Compatibility

end Papers.arxiv_2310_15824
