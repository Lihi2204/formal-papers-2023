module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcheng Li, "Characterizing the ambiguity
   in topological entanglement entropy", arXiv:2311.17569 (v1),
   https://arxiv.org/abs/2311.17569. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions: Boundary Fusion Calculus, Gapped Boundaries, and the `D(ℤ₂)` Toric Code

This module defines the algebraic structures for gapped boundary conditions, boundary anyon fusion
rings, multi-anyon fusion channels, open-segment junction defects, and the concrete `D(ℤ₂)`
toric code model built on `CategoryTheory.ModularFusionRing.kitaevQuantumDouble 2`.

## Main declarations

- `BoundaryFusionRing`, `BoundaryFusionRing.totalWeight`,
  `BoundaryFusionRing.ofPointedGroup`.
- `GappedBoundaryCond`, `GappedBoundaryCond.lagrangianSubset`,
  `GappedBoundaryCond.totalWeight_eq_sqrt_globalDim`.
- `BoundaryFusionRing.multiFusion`, `BoundaryFusionRing.FusionChannel`,
  `BoundaryFusionRing.configWeight`, `BoundaryFusionRing.channelProb`.
- `OpenSegmentJunction`, `OpenSegmentJunction.Channel`, `OpenSegmentJunction.configWeight`.
- `toricCodeBulk`, `tcOne`, `tcE`, `tcM`, `tcEps`, `tcBoundaryRing`,
  `tcSmoothGBC`, `tcRoughGBC`, `tcSameJunction`, `tcMixedJunction`.

## Source correspondence

Corresponds to `draft006.tex` (`arXiv:2311.17569v1`):
- Section 2 (`\label{sec:review}`, Eqs. (2.1)–(2.8)): `BoundaryFusionRing`, `GappedBoundaryCond`,
  `OpenSegmentJunction`, `toricCodeBulk`, `tcSmoothGBC`, `tcRoughGBC`.
- Appendix A (`\label{appd:anyon}`, Eqs. (A.1)–(A.3)): `BoundaryFusionRing.qdim_mul`,
  `BoundaryFusionRing.multiFusion`.
- Appendix C: `BoundaryFusionRing.FusionChannel`,
  `BoundaryFusionRing.configWeight`, `BoundaryFusionRing.channelProb`.

## Formalization Notes

In `draft006.tex` Eq. (2.2), bulk-to-boundary fusion compatibility is written
`\sum_\gamma N^\gamma_{\alpha\beta} = \sum_{a,b} N^c_{ab} W_{\alpha,a} W_{\beta,b}`, omitting the
factor `W_{\gamma,c}` on the left-hand side. `GappedBoundaryCond.W_fusion` encodes the corrected
fusion-ring homomorphism identity `\sum_\gamma N^\gamma_{\alpha\beta} W_{\gamma,c} =
\sum_{a,b} N^c_{ab} W_{\alpha,a} W_{\beta,b}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17569

open CategoryTheory

/-! ### Boundary Anyon Fusion Rings -/

/-- A finite fusion ring of boundary anyons `J` equipped with positive real quantum dimensions
satisfying Frobenius reciprocity `fusion a b c = fusion (dual b) c a` and the quantum-dimension
character law `qdim a * qdim b = ∑ c, fusion a b c * qdim c`. -/
structure BoundaryFusionRing (J : Type*) [Fintype J] [DecidableEq J] where
  /-- The trivial (vacuum) boundary anyon `1`. -/
  unit : J
  /-- Conjugate boundary anyon `a ↦ ā`. -/
  dual : J → J
  /-- Boundary fusion multiplicities `N_{a,b}^c`. -/
  fusion : J → J → J → ℕ
  /-- Quantum dimensions `d_a > 0`. -/
  qdim : J → ℝ
  /-- The vacuum boundary anyon is self-conjugate. -/
  dual_unit : dual unit = unit
  /-- Conjugation is an involution. -/
  dual_dual (a : J) : dual (dual a) = a
  /-- Left unit fusion law `1 × a = a`. -/
  fusion_unit_left (a b : J) : fusion unit a b = if a = b then 1 else 0
  /-- Right unit fusion law `a × 1 = a`. -/
  fusion_unit_right (a b : J) : fusion a unit b = if a = b then 1 else 0
  /-- Associativity of boundary fusion rules. -/
  fusion_assoc (a b c d : J) :
    ∑ m : J, fusion a b m * fusion m c d = ∑ m : J, fusion a m d * fusion b c m
  /-- Frobenius duality `N_{a,b}^c = N_{\bar{b}, c}^a`. -/
  fusion_frobenius (a b c : J) : fusion a b c = fusion (dual b) c a
  /-- Strict positivity of quantum dimensions. -/
  qdim_pos (a : J) : 0 < qdim a
  /-- The vacuum has quantum dimension `1`. -/
  qdim_unit : qdim unit = 1
  /-- Conjugate boundary anyons have equal quantum dimension. -/
  qdim_dual (a : J) : qdim (dual a) = qdim a
  /-- Quantum dimensions respect the boundary fusion rules. -/
  qdim_mul (a b : J) : qdim a * qdim b = ∑ c : J, (fusion a b c : ℝ) * qdim c

namespace BoundaryFusionRing

section Basic

variable {J : Type*} [Fintype J] [DecidableEq J] (B : BoundaryFusionRing J)

/-- Total boundary quantum weight `D = ∑_{a ∈ D} d_a^2` (Appendix C). -/
def totalWeight : ℝ := ∑ a : J, B.qdim a ^ 2

lemma totalWeight_def : B.totalWeight = ∑ a : J, B.qdim a ^ 2 := by simp [totalWeight]

/-- Every boundary anyon has nonzero quantum dimension. -/
theorem qdim_ne_zero (a : J) : B.qdim a ≠ 0 := (B.qdim_pos a).ne'

/-- The total boundary quantum weight `D = ∑_a d_a^2` is strictly positive. -/
theorem totalWeight_pos : 0 < B.totalWeight :=
  Finset.sum_pos (fun a _ ↦ sq_pos_of_pos (B.qdim_pos a)) ⟨B.unit, Finset.mem_univ _⟩

/-- The total boundary quantum weight `D` is nonzero. -/
theorem totalWeight_ne_zero : B.totalWeight ≠ 0 := B.totalWeight_pos.ne'

/-- Right-sided Frobenius duality `N_{c, x}^a = N_{\bar{x}, a}^c`. -/
theorem fusion_frobenius_right (c x a : J) :
    B.fusion c x a = B.fusion (B.dual x) a c :=
  B.fusion_frobenius c x a

/-- Left-sided Frobenius duality `N_{x, c}^a = N_{a, \bar{x}}^c`. -/
theorem fusion_frobenius_left (x c a : J) :
    B.fusion x c a = B.fusion a (B.dual x) c := by
  have h := B.fusion_frobenius a (B.dual x) c
  rw [B.dual_dual] at h
  exact h.symm

/-- Summing `N_{\bar{x}, a}^c d_c` over `c` yields `d_x d_a`. -/
theorem sum_fusion_dual_mul_qdim (x a : J) :
    ∑ c : J, (B.fusion (B.dual x) a c : ℝ) * B.qdim c = B.qdim x * B.qdim a := by
  rw [← B.qdim_mul (B.dual x) a, B.qdim_dual]

/-- Pointed Abelian boundary fusion ring on an additive group `G`, where every anyon is
invertible (`a × b = a + b`) with quantum dimension `1`. -/
def ofPointedGroup (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    BoundaryFusionRing G where
  unit := 0
  dual a := -a
  fusion a b c := if a + b = c then 1 else 0
  qdim _ := 1
  dual_unit := neg_zero
  dual_dual := neg_neg
  fusion_unit_left a b := by simp
  fusion_unit_right a b := by simp
  fusion_assoc a b c d := by
    rw [Finset.sum_eq_single (a + b), Finset.sum_eq_single (b + c)]
    · by_cases h : a + b + c = d
      · have h' : a + (b + c) = d := by rwa [← add_assoc]
        simp [h, h']
      · have h' : ¬(a + (b + c) = d) := fun h2 ↦ h (by rwa [add_assoc])
        simp [h, h']
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  fusion_frobenius a b c := by
    by_cases h : a + b = c
    · have h' : -b + c = a := by rw [← h]; abel
      simp [h, h']
    · have h' : ¬(-b + c = a) := fun h2 ↦ h (by rw [← h2]; abel)
      simp [h, h']
  qdim_pos _ := zero_lt_one
  qdim_unit := rfl
  qdim_dual _ := rfl
  qdim_mul a b := by
    rw [Finset.sum_eq_single (a + b)]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ _)).elim

@[simp] lemma ofPointedGroup_unit (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (ofPointedGroup G).unit = 0 := by simp [ofPointedGroup]

@[simp] lemma ofPointedGroup_dual (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) : (ofPointedGroup G).dual a = -a := by simp [ofPointedGroup]

@[simp] lemma ofPointedGroup_fusion (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c : G) : (ofPointedGroup G).fusion a b c = if a + b = c then 1 else 0 := by
  simp [ofPointedGroup]

@[simp] lemma ofPointedGroup_qdim (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) : (ofPointedGroup G).qdim a = 1 := by simp [ofPointedGroup]

@[simp] theorem ofPointedGroup_totalWeight (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] : (ofPointedGroup G).totalWeight = (Fintype.card G : ℝ) := by
  simp [totalWeight_def]

end Basic

end BoundaryFusionRing

/-! ### Gapped Boundary Conditions and Restriction Matrix `W` -/

/-- A gapped boundary condition relating a bulk modular fusion ring `M` on `I` to a boundary
fusion ring `B` on `J` via a bulk-to-boundary restriction matrix `W : I → J → ℕ` (Section 2,
Eqs. (2.1)–(2.4)). -/
structure GappedBoundaryCond {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : ModularFusionRing I) (B : BoundaryFusionRing J) where
  /-- Bulk-to-boundary decomposition multiplicities `W_{α, a}`. -/
  W : I → J → ℕ
  /-- The bulk vacuum restricts solely to the boundary vacuum. -/
  W_unit (a : J) : W M.unit a = if a = B.unit then 1 else 0
  /-- Restriction commutes with duality. -/
  W_dual (α : I) (a : J) : W (M.dual α) (B.dual a) = W α a
  /-- Bulk-to-boundary restriction commutes with fusion (corrected Eq. (2.2)). -/
  W_fusion (α β : I) (c : J) :
    ∑ γ : I, M.fusion α β γ * W γ c =
      ∑ a : J, ∑ b : J, B.fusion a b c * W α a * W β b
  /-- Bulk quantum dimensions decompose as `d_α = ∑_a W_{α, a} d_a` (Eq. (2.4)). -/
  qdim_eq (α : I) : M.qdim α = ∑ a : J, (W α a : ℝ) * B.qdim a
  /-- Total quantum dimension correspondence `D_{bdry}^2 = D_{bulk}^2` (Eq. (2.3)). -/
  totalWeight_sq : B.totalWeight ^ 2 = M.globalDim

namespace GappedBoundaryCond

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M : ModularFusionRing I} {B : BoundaryFusionRing J}

/-- The Lagrangian subset `L ⊆ I` of bulk anyons condensing to the boundary vacuum
(`W_{α, 1} ≠ 0`). -/
def lagrangianSubset (G : GappedBoundaryCond M B) : Finset I :=
  Finset.univ.filter fun α ↦ G.W α B.unit ≠ 0

lemma mem_lagrangianSubset_iff (G : GappedBoundaryCond M B) (α : I) :
    α ∈ G.lagrangianSubset ↔ G.W α B.unit ≠ 0 := by
  simp [lagrangianSubset]

/-- The total boundary weight `D = ∑_a d_a^2` equals `√(∑_α d_α^2)` (Eq. (2.3)). -/
theorem totalWeight_eq_sqrt_globalDim (G : GappedBoundaryCond M B) :
    B.totalWeight = Real.sqrt M.globalDim := by
  rw [← G.totalWeight_sq, Real.sqrt_sq B.totalWeight_pos.le]

end GappedBoundaryCond

/-! ### Multi-Anyon Fusion Channels and Classical Configuration Weights -/

namespace BoundaryFusionRing

section Channels

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Inductive multiplicity `N^a_{x_1, ..., x_n}` of an `n`-tuple of boundary anyons
`x : Fin n → J` fusing to `a : J`. -/
def multiFusion (B : BoundaryFusionRing J) : ∀ {n : ℕ}, (Fin n → J) → J → ℕ
  | 0, _, a => if a = B.unit then 1 else 0
  | n + 1, x, a =>
      ∑ c : J, B.multiFusion (Fin.init x) c * B.fusion c (x (Fin.last n)) a

@[simp] lemma multiFusion_zero (B : BoundaryFusionRing J) (x : Fin 0 → J) (a : J) :
    B.multiFusion x a = if a = B.unit then 1 else 0 := by simp [multiFusion]

@[simp] lemma multiFusion_succ (B : BoundaryFusionRing J) {n : ℕ} (x : Fin (n + 1) → J) (a : J) :
    B.multiFusion x a =
      ∑ c : J, B.multiFusion (Fin.init x) c * B.fusion c (x (Fin.last n)) a := by
  simp [multiFusion]

theorem multiFusion_one (B : BoundaryFusionRing J) (x : Fin 1 → J) (a : J) :
    B.multiFusion x a = if x 0 = a then 1 else 0 := by
  rw [multiFusion_succ, Finset.sum_eq_single B.unit]
  · simp [B.fusion_unit_left]
  · intro c _ hc; simp [hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Left-peeling decomposition of `multiFusion`: fusing `(x_0, ..., x_n)` to `a` factors through
the fusion of `(x_1, ..., x_n)` to `c` followed by `x_0 × c → a`. -/
theorem multiFusion_cons (B : BoundaryFusionRing J) {n : ℕ} (x : Fin (n + 1) → J) (a : J) :
    B.multiFusion x a = ∑ c : J, B.fusion (x 0) c a * B.multiFusion (Fin.tail x) c := by
  induction n generalizing a with
  | zero =>
    rw [multiFusion_one, Finset.sum_eq_single B.unit]
    · simp [B.fusion_unit_right]
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ m ih =>
    rw [multiFusion_succ]
    have hinit : ∀ c : J,
        B.multiFusion (Fin.init x) c =
          ∑ d : J, B.fusion (x 0) d c * B.multiFusion (Fin.tail (Fin.init x)) d := fun c ↦ by
      have h0 : Fin.init x 0 = x 0 := rfl
      simpa [h0] using ih (Fin.init x) c
    simp_rw [hinit]
    calc ∑ c : J, (∑ d : J, B.fusion (x 0) d c * B.multiFusion (Fin.tail (Fin.init x)) d) *
            B.fusion c (x (Fin.last (m + 1))) a
        = ∑ d : J, B.multiFusion (Fin.tail (Fin.init x)) d *
            ∑ c : J, B.fusion (x 0) d c * B.fusion c (x (Fin.last (m + 1))) a := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ d : J, B.multiFusion (Fin.tail (Fin.init x)) d *
            ∑ c : J, B.fusion (x 0) c a * B.fusion d (x (Fin.last (m + 1))) c := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [B.fusion_assoc (x 0) d (x (Fin.last (m + 1))) a]
      _ = ∑ c : J, B.fusion (x 0) c a * B.multiFusion (Fin.tail x) c := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have htail :
              B.multiFusion (Fin.tail x) c =
                ∑ d : J, B.multiFusion (Fin.tail (Fin.init x)) d *
                  B.fusion d (x (Fin.last (m + 1))) c := by
            rw [multiFusion_succ]
            have h1 : Fin.init (Fin.tail x) = Fin.tail (Fin.init x) := by
              ext i; simp [Fin.init, Fin.tail]
            have h2 : Fin.tail x (Fin.last m) = x (Fin.last (m + 1)) := rfl
            rw [h1, h2]
          rw [htail, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring

variable (B : BoundaryFusionRing J)

/-- The set of orthogonal fusion-channel basis states of `n` boundary anyons fusing to `a`. -/
abbrev FusionChannel (n : ℕ) (a : J) : Type _ :=
  Σ x : Fin n → J, Fin (B.multiFusion x a)

/-- Product of quantum dimensions `d_{x_1} ⋯ d_{x_n}` of a boundary anyon configuration `x`. -/
def configWeight {n : ℕ} (x : Fin n → J) : ℝ := ∏ i : Fin n, B.qdim (x i)

lemma configWeight_def {n : ℕ} (x : Fin n → J) :
    B.configWeight x = ∏ i : Fin n, B.qdim (x i) := by simp [configWeight]

theorem configWeight_pos {n : ℕ} (x : Fin n → J) : 0 < B.configWeight x :=
  Finset.prod_pos fun i _ ↦ B.qdim_pos (x i)

@[simp] theorem configWeight_zero (x : Fin 0 → J) : B.configWeight x = 1 := by
  simp [configWeight_def]

@[simp] theorem configWeight_one (x : Fin 1 → J) : B.configWeight x = B.qdim (x 0) := by
  simp [configWeight_def]

theorem configWeight_succ {n : ℕ} (x : Fin (n + 1) → J) :
    B.configWeight x = B.configWeight (Fin.init x) * B.qdim (x (Fin.last n)) := by
  simp only [configWeight_def, Fin.prod_univ_castSucc, Fin.init, Fin.last]

/-- Classical eigenvalue / probability weight `d_{x_1}⋯d_{x_n} / (d_a D^{n-1})` of a fusion
channel in sector `a` (Eq. (3.9) and Appendix C). -/
def channelProb (n : ℕ) (a : J) (ch : B.FusionChannel n a) : ℝ :=
  B.configWeight ch.1 / (B.qdim a * B.totalWeight ^ (n - 1))

lemma channelProb_def (n : ℕ) (a : J) (ch : B.FusionChannel n a) :
    B.channelProb n a ch = B.configWeight ch.1 / (B.qdim a * B.totalWeight ^ (n - 1)) := by
  simp [channelProb]

theorem channelProb_pos (n : ℕ) (a : J) (ch : B.FusionChannel n a) :
    0 < B.channelProb n a ch :=
  div_pos (B.configWeight_pos ch.1)
    (mul_pos (B.qdim_pos a) (pow_pos B.totalWeight_pos _))

end Channels

end BoundaryFusionRing

/-! ### Open-Segment Junction Defect Calculus (Section 4) -/

/-- Open entanglement-boundary defect calculus for an interval with boundary anyons `J`, left
and right junction anyon sets `K_L` and `K_R`, and total sector defects `K` (Section 2 Eq. (2.5)
and Section 4 Eqs. (4.1)–(4.10)). -/
structure OpenSegmentJunction (J K_L K_R K : Type*)
    [Fintype J] [DecidableEq J] [Fintype K_L] [DecidableEq K_L]
    [Fintype K_R] [DecidableEq K_R] [Fintype K] [DecidableEq K]
    (B : BoundaryFusionRing J) where
  /-- Quantum dimensions of left junction defects. -/
  qdimL : K_L → ℝ
  /-- Quantum dimensions of right junction defects. -/
  qdimR : K_R → ℝ
  /-- Quantum dimensions of total sector defects. -/
  qdimSector : K → ℝ
  /-- Open-segment fusion multiplicity `N^a_{z_1, c, z_2}` of left junction `z_1`, bulk-of-EB
  total channel `c`, and right junction `z_2` into sector defect `a`. -/
  junctionFusion : K_L → J → K_R → K → ℕ
  /-- Positivity of left junction quantum dimensions. -/
  qdimL_pos (z : K_L) : 0 < qdimL z
  /-- Positivity of right junction quantum dimensions. -/
  qdimR_pos (z : K_R) : 0 < qdimR z
  /-- Positivity of sector defect quantum dimensions. -/
  qdimSector_pos (a : K) : 0 < qdimSector a
  /-- Junction-pair quantum dimension sum rule `∑_{z_1, z_2} N^a_{z_1, c, z_2} d_{z_1} d_{z_2} =
  d_a d_c D`. -/
  sum_junction_qdim (c : J) (a : K) :
    ∑ z₁ : K_L, ∑ z₂ : K_R,
      (junctionFusion z₁ c z₂ a : ℝ) * qdimL z₁ * qdimR z₂ =
        qdimSector a * B.qdim c * B.totalWeight

namespace OpenSegmentJunction

section Basic

variable {J K_L K_R K : Type*}
  [Fintype J] [DecidableEq J] [Fintype K_L] [DecidableEq K_L]
  [Fintype K_R] [DecidableEq K_R] [Fintype K] [DecidableEq K]
  {B : BoundaryFusionRing J}

/-- Total fusion multiplicity of an open-segment defect configuration `(z_1, x_1, ..., x_n, z_2)`
fusing to sector defect `a : K`. -/
def totalMultiplicity (S : OpenSegmentJunction J K_L K_R K B) {n : ℕ}
    (z₁ : K_L) (x : Fin n → J) (z₂ : K_R) (a : K) : ℕ :=
  ∑ c : J, B.multiFusion x c * S.junctionFusion z₁ c z₂ a

lemma totalMultiplicity_def (S : OpenSegmentJunction J K_L K_R K B) {n : ℕ}
    (z₁ : K_L) (x : Fin n → J) (z₂ : K_R) (a : K) :
    S.totalMultiplicity z₁ x z₂ a = ∑ c : J, B.multiFusion x c * S.junctionFusion z₁ c z₂ a := by
  simp [totalMultiplicity]

/-- Orthogonal defect channel index type for an open entanglement boundary with `n` interior
points and total defect `a : K`. -/
abbrev Channel (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) : Type _ :=
  Σ p : K_L × (Fin n → J) × K_R, Fin (S.totalMultiplicity p.1 p.2.1 p.2.2 a)

/-- Product of quantum dimensions `d_{z_1} d_{x_1} ⋯ d_{x_n} d_{z_2}` of an open-segment defect
configuration (Eq. (4.3)). -/
def configWeight (S : OpenSegmentJunction J K_L K_R K B) {n : ℕ}
    (z₁ : K_L) (x : Fin n → J) (z₂ : K_R) : ℝ :=
  S.qdimL z₁ * B.configWeight x * S.qdimR z₂

lemma configWeight_def (S : OpenSegmentJunction J K_L K_R K B) {n : ℕ}
    (z₁ : K_L) (x : Fin n → J) (z₂ : K_R) :
    S.configWeight z₁ x z₂ = S.qdimL z₁ * B.configWeight x * S.qdimR z₂ := by
  simp [configWeight]

theorem configWeight_pos (S : OpenSegmentJunction J K_L K_R K B) {n : ℕ}
    (z₁ : K_L) (x : Fin n → J) (z₂ : K_R) :
    0 < S.configWeight z₁ x z₂ :=
  mul_pos (mul_pos (S.qdimL_pos z₁) (B.configWeight_pos x)) (S.qdimR_pos z₂)

end Basic

end OpenSegmentJunction

/-! ### The `D(ℤ₂)` Toric Code Bulk, Gapped Boundaries, and Junctions (Section 2) -/

/-- Bulk modular fusion ring of the `D(ℤ₂)` toric code (`kitaevQuantumDouble 2` on
`ZMod 2 × ZMod 2`). -/
def toricCodeBulk : ModularFusionRing (ZMod 2 × ZMod 2) :=
  ModularFusionRing.kitaevQuantumDouble 2

/-- Vacuum anyon `1 = (0, 0)` in `D(ℤ₂)`. -/
def tcOne : ZMod 2 × ZMod 2 := (0, 0)
/-- Electric charge anyon `e = (1, 0)` in `D(ℤ₂)`. -/
def tcE : ZMod 2 × ZMod 2 := (1, 0)
/-- Magnetic flux anyon `m = (0, 1)` in `D(ℤ₂)`. -/
def tcM : ZMod 2 × ZMod 2 := (0, 1)
/-- Fermionic dyon `ε = e × m = (1, 1)` in `D(ℤ₂)`. -/
def tcEps : ZMod 2 × ZMod 2 := (1, 1)

@[simp] theorem tcOne_fst : tcOne.1 = 0 := by simp [tcOne]
@[simp] theorem tcOne_snd : tcOne.2 = 0 := by simp [tcOne]

@[simp] theorem toricCodeBulk_globalDim : toricCodeBulk.globalDim = 4 := by
  rw [toricCodeBulk, ModularFusionRing.kitaevQuantumDouble_globalDim 2]
  norm_num

@[simp] theorem toricCodeBulk_unit : toricCodeBulk.unit = tcOne := by decide

@[simp] theorem toricCodeBulk_fusion (α β γ : ZMod 2 × ZMod 2) :
    toricCodeBulk.fusion α β γ = if α + β = γ then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> fin_cases γ <;> decide

@[simp] theorem toricCodeBulk_qdim (α : ZMod 2 × ZMod 2) : toricCodeBulk.qdim α = 1 := by
  have hsq : toricCodeBulk.qdim α * toricCodeBulk.qdim α = 1 := by
    rw [toricCodeBulk.qdim_mul α α, Finset.sum_eq_single tcOne]
    · have ha : α + α = tcOne := by fin_cases α <;> decide
      simp [toricCodeBulk_fusion, ha, ← toricCodeBulk_unit, toricCodeBulk.qdim_unit]
    · intro m _ hm
      have ha : α + α ≠ m := by fin_cases α <;> fin_cases m <;> revert hm <;> decide
      simp [toricCodeBulk_fusion, ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpos := toricCodeBulk.qdim_pos α
  nlinarith

private lemma toricCodeBulk_dual_eq_neg (α : ZMod 2 × ZMod 2) : toricCodeBulk.dual α = -α := by
  have h1 := toricCodeBulk.fusion_dual α (-α)
  have h2 : toricCodeBulk.fusion α (-α) toricCodeBulk.unit = 1 := by
    rw [toricCodeBulk_unit, toricCodeBulk_fusion]
    have ha : α + -α = tcOne := by fin_cases α <;> decide
    simp [ha]
  rw [h2] at h1
  split_ifs at h1 with h
  exact h.symm

/-- Toric code fusion rule `e × m = ε` (Eq. (2.7)). -/
theorem tc_fusion_e_m : toricCodeBulk.fusion tcE tcM tcEps = 1 := by decide

/-- Toric code fusion rule `m × ε = e` (Eq. (2.7)). -/
theorem tc_fusion_m_eps : toricCodeBulk.fusion tcM tcEps tcE = 1 := by decide

/-- Toric code fusion rule `e × ε = m` (Eq. (2.7)). -/
theorem tc_fusion_e_eps : toricCodeBulk.fusion tcE tcEps tcM = 1 := by decide

/-- Boundary anyon fusion ring on the `m`-condensed (`A = {1, m}`) or `e`-condensed
(`B = {1, e}`) gapped boundary of `D(ℤ₂)`, isomorphic to `ZMod 2`. -/
def tcBoundaryRing : BoundaryFusionRing (ZMod 2) :=
  BoundaryFusionRing.ofPointedGroup (ZMod 2)

@[simp] theorem tcBoundaryRing_unit : tcBoundaryRing.unit = 0 := by simp [tcBoundaryRing]

@[simp] theorem tcBoundaryRing_fusion (a b c : ZMod 2) :
    tcBoundaryRing.fusion a b c = if a + b = c then 1 else 0 := by
  simp [tcBoundaryRing]

@[simp] theorem tcBoundaryRing_qdim_eq (a : ZMod 2) : tcBoundaryRing.qdim a = 1 := by
  simp [tcBoundaryRing]

@[simp] theorem tcBoundaryRing_totalWeight : tcBoundaryRing.totalWeight = 2 := by
  simp [tcBoundaryRing]

/-- Bulk-to-boundary restriction matrix for the `m`-condensed gapped boundary `A = {1, m}`:
`{1, m}` condense to `0 : ZMod 2` (`1^A`), while `{e, ε}` become `1 : ZMod 2` (`e^A`). -/
def tcSmoothW (α : ZMod 2 × ZMod 2) (a : ZMod 2) : ℕ :=
  if α.1 = a then 1 else 0

/-- Bulk-to-boundary restriction matrix for the `e`-condensed gapped boundary `B = {1, e}`:
`{1, e}` condense to `0 : ZMod 2` (`1^B`), while `{m, ε}` become `1 : ZMod 2` (`m^B`). -/
def tcRoughW (α : ZMod 2 × ZMod 2) (a : ZMod 2) : ℕ :=
  if α.2 = a then 1 else 0

/-- Gapped boundary condition `A = {1, m}` (`m`-condensed boundary) of `D(ℤ₂)`. -/
def tcSmoothGBC : GappedBoundaryCond toricCodeBulk tcBoundaryRing where
  W := tcSmoothW
  W_unit a := by
    simp only [toricCodeBulk_unit, tcOne, tcSmoothW, tcBoundaryRing_unit]
    by_cases h : a = 0 <;> simp [eq_comm, h]
  W_dual α a := by
    simp [toricCodeBulk_dual_eq_neg, tcSmoothW, tcBoundaryRing]
  W_fusion α β c := by
    fin_cases α <;> fin_cases β <;> fin_cases c <;> decide
  qdim_eq α := by
    fin_cases α <;> simp [tcSmoothW] <;> norm_cast
  totalWeight_sq := by norm_num

@[simp] theorem tcSmoothGBC_W (α : ZMod 2 × ZMod 2) (a : ZMod 2) :
    tcSmoothGBC.W α a = if α.1 = a then 1 else 0 := by
  simp [tcSmoothGBC, tcSmoothW]

/-- Gapped boundary condition `B = {1, e}` (`e`-condensed boundary) of `D(ℤ₂)`. -/
def tcRoughGBC : GappedBoundaryCond toricCodeBulk tcBoundaryRing where
  W := tcRoughW
  W_unit a := by
    simp only [toricCodeBulk_unit, tcOne, tcRoughW, tcBoundaryRing_unit]
    by_cases h : a = 0 <;> simp [eq_comm, h]
  W_dual α a := by
    simp [toricCodeBulk_dual_eq_neg, tcRoughW, tcBoundaryRing]
  W_fusion α β c := by
    fin_cases α <;> fin_cases β <;> fin_cases c <;> decide
  qdim_eq α := by
    fin_cases α <;> simp [tcRoughW] <;> norm_cast
  totalWeight_sq := by norm_num

@[simp] theorem tcRoughGBC_W (α : ZMod 2 × ZMod 2) (a : ZMod 2) :
    tcRoughGBC.W α a = if α.2 = a then 1 else 0 := by
  simp [tcRoughGBC, tcRoughW]

/-- The condensed Lagrangian subset of `tcSmoothGBC` is `{1, m}`, while that of `tcRoughGBC` is
`{1, e}`, and their intersection has cardinality `1` (`∑_α W^A_{α, 1} W^B_{α, 1} = 1`, matching
the unique twist defect `σ^{A|B}` in Section 2). -/
theorem tcSmooth_rough_junction_count :
    (∑ α : ZMod 2 × ZMod 2, tcSmoothGBC.W α tcBoundaryRing.unit *
      tcRoughGBC.W α tcBoundaryRing.unit) = 1 := by
  simp only [tcBoundaryRing_unit, tcSmoothGBC_W, tcRoughGBC_W]
  decide

/-- Open-segment junction calculus when the physical boundary and entanglement boundary share the
same gapped boundary condition (`A = B` in `D(ℤ₂)`): junctions carry `ZMod 2` defects of quantum
dimension `1` with `z_1 + c + z_2 = a`. -/
def tcSameJunction : OpenSegmentJunction (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2)
    tcBoundaryRing where
  qdimL _ := 1
  qdimR _ := 1
  qdimSector _ := 1
  junctionFusion z₁ c z₂ a := if z₁ + c + z₂ = a then 1 else 0
  qdimL_pos _ := zero_lt_one
  qdimR_pos _ := zero_lt_one
  qdimSector_pos _ := zero_lt_one
  sum_junction_qdim c a := by
    rw [tcBoundaryRing_totalWeight]
    fin_cases c <;> fin_cases a <;>
      simp [tcBoundaryRing, BoundaryFusionRing.ofPointedGroup] <;> norm_cast

@[simp] theorem tcSameJunction_qdimL (z : ZMod 2) : tcSameJunction.qdimL z = 1 := by
  simp [tcSameJunction]

@[simp] theorem tcSameJunction_qdimR (z : ZMod 2) : tcSameJunction.qdimR z = 1 := by
  simp [tcSameJunction]

@[simp] theorem tcSameJunction_qdimSector (a : ZMod 2) : tcSameJunction.qdimSector a = 1 := by
  simp [tcSameJunction]

@[simp] theorem tcSameJunction_junctionFusion (z₁ c z₂ a : ZMod 2) :
    tcSameJunction.junctionFusion z₁ c z₂ a = if z₁ + c + z₂ = a then 1 else 0 := by
  simp [tcSameJunction]

/-- Open-segment junction calculus when the physical boundary and entanglement boundary have
opposite gapped boundary conditions (`A ≠ B` in `D(ℤ₂)`): each junction hosts the unique twist
defect `σ` of quantum dimension `√2`, with `σ × c × σ = 1 + e` (`N^a_{σ,c,σ} = 1`, Eq. (2.8)). -/
def tcMixedJunction : OpenSegmentJunction (ZMod 2) Unit Unit (ZMod 2)
    tcBoundaryRing where
  qdimL _ := Real.sqrt 2
  qdimR _ := Real.sqrt 2
  qdimSector _ := 1
  junctionFusion _ _ _ _ := 1
  qdimL_pos _ := Real.sqrt_pos.mpr (by norm_num)
  qdimR_pos _ := Real.sqrt_pos.mpr (by norm_num)
  qdimSector_pos _ := zero_lt_one
  sum_junction_qdim c a := by
    simp only [Fintype.sum_unique, Nat.cast_one, one_mul, tcBoundaryRing,
      BoundaryFusionRing.ofPointedGroup_qdim, BoundaryFusionRing.ofPointedGroup_totalWeight,
      ZMod.card, Nat.cast_ofNat]
    rw [Real.mul_self_sqrt (by norm_num)]

@[simp] theorem tcMixedJunction_qdimL (z : Unit) : tcMixedJunction.qdimL z = Real.sqrt 2 := by
  simp [tcMixedJunction]

@[simp] theorem tcMixedJunction_qdimR (z : Unit) : tcMixedJunction.qdimR z = Real.sqrt 2 := by
  simp [tcMixedJunction]

@[simp] theorem tcMixedJunction_qdimSector (a : ZMod 2) : tcMixedJunction.qdimSector a = 1 := by
  simp [tcMixedJunction]

@[simp] theorem tcMixedJunction_junctionFusion (z₁ : Unit) (c : ZMod 2) (z₂ : Unit) (a : ZMod 2) :
    tcMixedJunction.junctionFusion z₁ c z₂ a = 1 := by
  simp [tcMixedJunction]

end Papers.arxiv_2311_17569

end

end
