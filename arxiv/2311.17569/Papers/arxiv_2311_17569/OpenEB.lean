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

public import PaperLib.InformationTheory.QuantumEntropy.BlockDiagonal
public import Papers.arxiv_2311_17569.Defs

/-!
# Open Entanglement Boundaries: Disk and Cylinder Entanglement Entropy

This module formalizes Section 4 of `arXiv:2311.17569v1`, treating open entanglement boundaries
(EBs) that terminate on gapped physical boundaries at two junction defects:

1. **General Open-Segment Partition Function & Reduced Density Matrix (Section 4.1–4.2)**:
   For an open entanglement boundary with boundary fusion ring `B` and junction defect calculus `S`
   in total sector defect `a : K` with `n ≥ 1` interior sites, the sum of configuration weights
   equals `Ψ_a = d_a D^{n+1}`. We define the diagonal reduced density matrix
   `openSegmentDensityMatrix S n a`, prove `Matrix.IsDensityMatrix`, and establish both its exact
   von Neumann entropy decomposition and its closed-form evaluation for pointed/Abelian boundary
   fusion rings.
2. **Ground State on a Disk in `D(ℤ₂)` (Section 4.1, Eqs. (4.4)–(4.6) & Table)**:
   We evaluate the reduced density matrix, von Neumann entropy, and topological entanglement
   entropy `S_TEE = S_EE - (n + 1) ln 2` across all four pairs `(A, B) ∈ {{1, m}, {1, e}}^2` of
   physical and entanglement gapped boundary conditions, obtaining `S_TEE = 0` when `A = B` and
   `S_TEE = -ln 2` when `A ≠ B`.
3. **Ground States on a Cylinder (Section 4.2, Eqs. (4.8)–(4.10))**:
   For a cylinder with two open entanglement boundaries `(S₁, n₁)` and `(S₂, n₂)` in confined
   sector `a : K`, we construct `cylinderSectorDensityMatrix`, prove normalization
   `Ψ_a = d_a^2 (D^B)^{n₁ + 1} (D^{B'})^{n₂ + 1}` and entropy additivity, specialize to `D(ℤ₂)`
   (`S_TEE = 0` for `A = A' = B = B'` and `S_TEE = -2 ln 2` for `A = A' ≠ B = B'`), and derive the
   von Neumann entropy of generic cylinder ground-state superpositions `∑ a, ψ_a |ψ_a⟩`.

## Main declarations

- `openSegmentPartition`, `openSegmentChannelProb`, `openSegmentDensityMatrix`,
  `sum_openSegment_weight`, `openSegmentDensityMatrix_isDensityMatrix`,
  `openSegmentDensityMatrix_vonNeumannEntropy`,
  `openSegmentDensityMatrix_vonNeumannEntropy_of_pointed`.
- `toricCodeOpenAreaLaw`, `toricCodeDiskTEE`,
  `tcBoundaryRing_qdim`, `diskSameGBC_vonNeumannEntropy`, `diskSameGBC_tee`,
  `diskMixedGBC_vonNeumannEntropy`, `diskMixedGBC_tee`, `toricCodeDiskTEE_table`.
- `cylinderSectorPartition`, `cylinderSectorChannelProb`, `cylinderSectorDensityMatrix`,
  `sum_cylinderSector_weight`, `cylinderSectorDensityMatrix_isDensityMatrix`,
  `cylinderSectorDensityMatrix_vonNeumannEntropy`,
  `cylinderSameGBC_tee`, `cylinderMixedGBC_tee`,
  `cylinderSuperpositionDensityMatrix`, `cylinderSuperpositionDensityMatrix_isDensityMatrix`,
  `cylinderSuperpositionDensityMatrix_vonNeumannEntropy`.

## Source correspondence

Corresponds to `draft006.tex` (`arXiv:2311.17569v1`):
- Section 4.1 (`\label{subSec:disk}`, Eqs. (4.1)–(4.6) and table): `openSegmentDensityMatrix`,
  `diskSameGBC_vonNeumannEntropy`, `diskMixedGBC_vonNeumannEntropy`, `toricCodeDiskTEE_table`.
- Section 4.2 (`Case: ground states on a cylinder`, Eqs. (4.8)–(4.10)):
  `cylinderSectorDensityMatrix`, `cylinderSectorDensityMatrix_vonNeumannEntropy`,
  `cylinderSameGBC_tee`, `cylinderMixedGBC_tee`,
  `cylinderSuperpositionDensityMatrix_vonNeumannEntropy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17569

/-! ### Private Combinatorial and Shannon-Entropy Helpers -/

section Helpers

private lemma negMulLog_mul_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x * y) = x * Real.negMulLog y + Real.negMulLog x * y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp
    · simp only [Real.negMulLog_def, Real.log_mul hx_pos.ne' hy_pos.ne']
      ring

private lemma sum_negMulLog_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {q : κ → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    ∑ i : ι, ∑ j : κ, Real.negMulLog (p i * q j) =
      (∑ i : ι, Real.negMulLog (p i)) + ∑ j : κ, Real.negMulLog (q j) := by
  simp_rw [negMulLog_mul_of_nonneg (hp0 _) (hq0 _), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hp1, hq1, one_mul, mul_one, add_comm]

private lemma sum_negMulLog_indexed_mul {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {p : ι → ℝ} {q : ∀ i, κ i → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i j, 0 ≤ q i j) (hq1 : ∀ i, ∑ j, q i j = 1) :
    ∑ i : ι, ∑ j : κ i, Real.negMulLog (p i * q i j) =
      (∑ i : ι, p i * ∑ j : κ i, Real.negMulLog (q i j)) + ∑ i : ι, Real.negMulLog (p i) := by
  have hrow :
      ∀ i : ι,
        ∑ j : κ i, Real.negMulLog (p i * q i j) =
          p i * (∑ j : κ i, Real.negMulLog (q i j)) + Real.negMulLog (p i) := fun i ↦ by
    simp_rw [negMulLog_mul_of_nonneg (hp0 i) (hq0 i _), Finset.sum_add_distrib,
      ← Finset.mul_sum, hq1 i, mul_one]
  simp_rw [hrow, Finset.sum_add_distrib]

private lemma sum_fin_snoc {α : Type*} [Fintype α] {β : Type*} [AddCommMonoid β]
    (m : ℕ) (f : (Fin (m + 1) → α) → β) :
    ∑ x : Fin (m + 1) → α, f x =
      ∑ y : Fin m → α, ∑ z : α, f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ α) y z) := by
  calc ∑ x : Fin (m + 1) → α, f x
      = ∑ p : α × (Fin m → α), f ((Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α)) p) :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α)) _ _ fun _ ↦ rfl).symm
    _ = ∑ z : α, ∑ y : Fin m → α, f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ α) y z) :=
        Fintype.sum_prod_type _
    _ = ∑ y : Fin m → α, ∑ z : α, f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ α) y z) :=
        Finset.sum_comm

private lemma sum_multiFusion_mul_configWeight {J : Type*} [Fintype J] [DecidableEq J]
    (B : BoundaryFusionRing J) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ c : J,
      ∑ x : Fin n → J, (B.multiFusion x c : ℝ) * B.configWeight x =
        B.qdim c * B.totalWeight ^ (n - 1)
  | 0, hn, _ => by omega
  | 1, _, c => by
    have heq :
        ∑ x : Fin 1 → J, (B.multiFusion x c : ℝ) * B.configWeight x =
          ∑ y : J, (B.multiFusion (fun _ : Fin 1 ↦ y) c : ℝ) *
            B.configWeight (fun _ : Fin 1 ↦ y) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) J) _ _ fun x ↦ by
        have hx : (fun _ : Fin 1 ↦ x default) = x := by
          ext i; exact congrArg x (Subsingleton.elim _ _)
        simp only [Equiv.funUnique_apply, hx]
    rw [heq, Finset.sum_eq_single c]
    · simp only [BoundaryFusionRing.multiFusion_one, BoundaryFusionRing.configWeight_one,
        ↓reduceIte, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    · intro y _ hy
      simp only [BoundaryFusionRing.multiFusion_one, hy, ↓reduceIte, Nat.cast_zero, zero_mul]
    · intro h
      exact (h (Finset.mem_univ c)).elim
  | m + 2, _, c => by
    have ih := sum_multiFusion_mul_configWeight B (by omega : 1 ≤ m + 1)
    rw [sum_fin_snoc (m + 1)]
    have hterm :
        ∀ (y : Fin (m + 1) → J) (z : J),
          (B.multiFusion (Fin.snoc (α := fun _ : Fin (m + 2) ↦ J) y z) c : ℝ) *
              B.configWeight (Fin.snoc (α := fun _ : Fin (m + 2) ↦ J) y z) =
            ∑ d : J, ((B.multiFusion y d : ℝ) * B.configWeight y) *
              ((B.fusion d z c : ℝ) * B.qdim z) := by
      intro y z
      rw [BoundaryFusionRing.multiFusion_succ, BoundaryFusionRing.configWeight_succ]
      simp only [Fin.init_snoc, Fin.snoc_last, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    simp_rw [hterm]
    calc ∑ y : Fin (m + 1) → J, ∑ z : J, ∑ d : J,
            ((B.multiFusion y d : ℝ) * B.configWeight y) *
              ((B.fusion d z c : ℝ) * B.qdim z)
        = ∑ z : J, (∑ d : J,
            (∑ y : Fin (m + 1) → J, (B.multiFusion y d : ℝ) * B.configWeight y) *
              (B.fusion d z c : ℝ)) * B.qdim z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp_rw [Finset.sum_mul, mul_assoc]
      _ = ∑ z : J, (∑ d : J, (B.fusion (B.dual z) c d : ℝ) * B.qdim d) *
            (B.qdim z * B.totalWeight ^ m) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hd :
              ∑ d : J,
                  (∑ y : Fin (m + 1) → J, (B.multiFusion y d : ℝ) * B.configWeight y) *
                    (B.fusion d z c : ℝ) =
                (∑ d : J, (B.fusion (B.dual z) c d : ℝ) * B.qdim d) * B.totalWeight ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [ih d, B.fusion_frobenius_right d z c]
            simp only [add_tsub_cancel_right]
            ring
          rw [hd]
          ring
      _ = ∑ z : J, (B.qdim z * B.qdim c) * (B.qdim z * B.totalWeight ^ m) := by
          simp_rw [B.sum_fusion_dual_mul_qdim]
      _ = B.qdim c * (∑ z : J, B.qdim z ^ 2) * B.totalWeight ^ m := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ = B.qdim c * B.totalWeight ^ (m + 1) := by
          rw [← B.totalWeight_def, pow_succ]
          ring

private lemma sum_multiFusion_mul_qdim {J : Type*} [Fintype J] [DecidableEq J]
    (B : BoundaryFusionRing J) :
    ∀ {n : ℕ} (x : Fin n → J),
      ∑ c : J, (B.multiFusion x c : ℝ) * B.qdim c = B.configWeight x
  | 0, _ => by
    rw [Finset.sum_eq_single B.unit]
    · simp [B.qdim_unit]
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | m + 1, x => by
    simp only [BoundaryFusionRing.multiFusion_succ, BoundaryFusionRing.configWeight_succ,
      Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner :
        ∀ c : J,
          ∑ d : J, (B.multiFusion (Fin.init x) c : ℝ) *
              (B.fusion c (x (Fin.last m)) d : ℝ) * B.qdim d =
            ((B.multiFusion (Fin.init x) c : ℝ) * B.qdim c) * B.qdim (x (Fin.last m)) := by
      intro c
      have hmul := B.qdim_mul c (x (Fin.last m))
      calc ∑ d : J, (B.multiFusion (Fin.init x) c : ℝ) *
              (B.fusion c (x (Fin.last m)) d : ℝ) * B.qdim d
          = (B.multiFusion (Fin.init x) c : ℝ) *
              ∑ d : J, (B.fusion c (x (Fin.last m)) d : ℝ) * B.qdim d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ by ring
        _ = (B.multiFusion (Fin.init x) c : ℝ) * (B.qdim c * B.qdim (x (Fin.last m))) := by
            rw [← hmul]
        _ = ((B.multiFusion (Fin.init x) c : ℝ) * B.qdim c) * B.qdim (x (Fin.last m)) := by
            ring
    simp_rw [hinner, ← Finset.sum_mul, sum_multiFusion_mul_qdim B (Fin.init x)]

private lemma sum_configWeight_sq {J : Type*} [Fintype J] [DecidableEq J]
    (B : BoundaryFusionRing J) :
    ∀ n : ℕ, ∑ x : Fin n → J, B.configWeight x ^ 2 = B.totalWeight ^ n
  | 0 => by simp
  | m + 1 => by
    rw [sum_fin_snoc m]
    have hterm :
        ∀ (y : Fin m → J) (z : J),
          B.configWeight (Fin.snoc (α := fun _ : Fin (m + 1) ↦ J) y z) ^ 2 =
            B.configWeight y ^ 2 * B.qdim z ^ 2 := by
      intro y z
      rw [BoundaryFusionRing.configWeight_succ, Fin.init_snoc, Fin.snoc_last, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, ← B.totalWeight_def, ← Finset.sum_mul,
      sum_configWeight_sq B m, pow_succ]

private lemma sum_configWeight_sq_mul_log {J : Type*} [Fintype J] [DecidableEq J]
    (B : BoundaryFusionRing J) :
    ∀ n : ℕ,
      ∑ x : Fin n → J,
          (B.configWeight x ^ 2 / B.totalWeight ^ n) *
            ∑ i : Fin n, Real.log (B.qdim (x i) / B.totalWeight) =
        (n : ℝ) * ∑ y : J, (B.qdim y ^ 2 / B.totalWeight) * Real.log (B.qdim y / B.totalWeight)
  | 0 => by simp
  | m + 1 => by
    rw [sum_fin_snoc m]
    have hterm :
        ∀ (x' : Fin m → J) (y : J),
          (B.configWeight (Fin.snoc (α := fun _ : Fin (m + 1) ↦ J) x' y) ^ 2 /
              B.totalWeight ^ (m + 1)) *
              ∑ i : Fin (m + 1),
                Real.log (B.qdim (Fin.snoc (α := fun _ : Fin (m + 1) ↦ J) x' y i) /
                  B.totalWeight) =
            ((B.configWeight x' ^ 2 / B.totalWeight ^ m) *
                ∑ i : Fin m, Real.log (B.qdim (x' i) / B.totalWeight)) *
              (B.qdim y ^ 2 / B.totalWeight) +
              (B.configWeight x' ^ 2 / B.totalWeight ^ m) *
                ((B.qdim y ^ 2 / B.totalWeight) * Real.log (B.qdim y / B.totalWeight)) := by
      intro x' y
      have hw :
          B.configWeight (Fin.snoc (α := fun _ : Fin (m + 1) ↦ J) x' y) =
            B.configWeight x' * B.qdim y := by
        rw [BoundaryFusionRing.configWeight_succ, Fin.init_snoc, Fin.snoc_last]
      have hsum_log :
          ∑ i : Fin (m + 1),
              Real.log (B.qdim (Fin.snoc (α := fun _ : Fin (m + 1) ↦ J) x' y i) /
                B.totalWeight) =
            (∑ i : Fin m, Real.log (B.qdim (x' i) / B.totalWeight)) +
              Real.log (B.qdim y / B.totalWeight) := by
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw, hsum_log, pow_succ]
      have hD : B.totalWeight ≠ 0 := B.totalWeight_ne_zero
      have hDm : B.totalWeight ^ m ≠ 0 := pow_ne_zero m hD
      field_simp [hD, hDm]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      ← B.totalWeight_def, div_self B.totalWeight_ne_zero, mul_one, ← Finset.sum_mul,
      ← Finset.sum_div, sum_configWeight_sq B m,
      div_self (pow_ne_zero m B.totalWeight_ne_zero), one_mul,
      sum_configWeight_sq_mul_log B m, Nat.cast_add, Nat.cast_one]
    ring

end Helpers

/-! ### General Open-Segment Partition Function and Entropy Formula (Section 4.1–4.2) -/

section GeneralOpenEB

variable {J K_L K_R K : Type*}
  [Fintype J] [DecidableEq J] [Fintype K_L] [DecidableEq K_L]
  [Fintype K_R] [DecidableEq K_R] [Fintype K] [DecidableEq K]
  {B : BoundaryFusionRing J}

/-- Normalization factor (partition sum) `Ψ_a = d_a D^{n + 1}` for an open entanglement boundary
with `n` interior points in total sector defect `a : K` (Eqs. (4.2), (4.4), (4.5)). -/
def openSegmentPartition (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) : ℝ :=
  S.qdimSector a * B.totalWeight ^ (n + 1)

lemma openSegmentPartition_def (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) :
    openSegmentPartition S n a = S.qdimSector a * B.totalWeight ^ (n + 1) := by
  simp [openSegmentPartition]

theorem openSegmentPartition_pos (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) :
    0 < openSegmentPartition S n a :=
  mul_pos (S.qdimSector_pos a) (pow_pos B.totalWeight_pos _)

theorem openSegmentPartition_ne_zero (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) :
    openSegmentPartition S n a ≠ 0 :=
  (openSegmentPartition_pos S n a).ne'

private def openSegmentConfigProb (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K)
    (z₁ : K_L) (x : Fin n → J) (z₂ : K_R) : ℝ :=
  S.configWeight z₁ x z₂ / openSegmentPartition S n a

/-- Classical probability / eigenvalue weight
`p(z_1, x_1, ..., x_n, z_2) = (d_{z_1} d_{x_1} ⋯ d_{x_n} d_{z_2}) / (d_a D^{n+1})`
of an open-segment defect channel `ch : S.Channel n a` (Eq. (4.3)). -/
def openSegmentChannelProb (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K)
    (ch : S.Channel n a) : ℝ :=
  S.configWeight ch.1.1 ch.1.2.1 ch.1.2.2 / openSegmentPartition S n a

lemma openSegmentChannelProb_def (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K)
    (ch : S.Channel n a) :
    openSegmentChannelProb S n a ch =
      S.configWeight ch.1.1 ch.1.2.1 ch.1.2.2 / openSegmentPartition S n a := by
  simp [openSegmentChannelProb]

theorem openSegmentChannelProb_pos (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K)
    (ch : S.Channel n a) : 0 < openSegmentChannelProb S n a ch :=
  div_pos (S.configWeight_pos _ _ _) (openSegmentPartition_pos S n a)

/-- Total configuration weight sum `∑_{ch} d_{z_1} d_{x_1} ⋯ d_{x_n} d_{z_2} = d_a D^{n + 1}`
for an open entanglement boundary with `1 ≤ n` interior points. -/
theorem sum_openSegment_weight (S : OpenSegmentJunction J K_L K_R K B) {n : ℕ} (hn : 1 ≤ n)
    (a : K) :
    ∑ ch : S.Channel n a, S.configWeight ch.1.1 ch.1.2.1 ch.1.2.2 =
      openSegmentPartition S n a := by
  rw [Fintype.sum_sigma]
  have hcard :
      ∀ p : K_L × (Fin n → J) × K_R,
        (∑ _i : Fin (S.totalMultiplicity p.1 p.2.1 p.2.2 a),
            S.configWeight p.1 p.2.1 p.2.2) =
          (S.totalMultiplicity p.1 p.2.1 p.2.2 a : ℝ) * S.configWeight p.1 p.2.1 p.2.2 := by
    intro p
    simp
  simp_rw [hcard]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, OpenSegmentJunction.totalMultiplicity_def,
    OpenSegmentJunction.configWeight_def, openSegmentPartition_def, Nat.cast_sum, Nat.cast_mul]
  calc ∑ z₁ : K_L, ∑ x : Fin n → J, ∑ z₂ : K_R,
          (∑ c : J, (B.multiFusion x c : ℝ) * (S.junctionFusion z₁ c z₂ a : ℝ)) *
            (S.qdimL z₁ * B.configWeight x * S.qdimR z₂)
      = ∑ x : Fin n → J, ∑ z₁ : K_L, ∑ c : J,
          ((B.multiFusion x c : ℝ) * B.configWeight x) *
            ∑ z₂ : K_R,
              (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ _ ↦ by ring
    _ = ∑ x : Fin n → J, ∑ c : J,
          ((B.multiFusion x c : ℝ) * B.configWeight x) *
          (∑ z₁ : K_L, ∑ z₂ : K_R,
            (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
    _ = ∑ c : J,
          (∑ x : Fin n → J, (B.multiFusion x c : ℝ) * B.configWeight x) *
          (∑ z₁ : K_L, ∑ z₂ : K_R,
            (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.sum_mul]
    _ = ∑ c : J, (B.qdim c * B.totalWeight ^ (n - 1)) *
          (S.qdimSector a * B.qdim c * B.totalWeight) := by
        simp_rw [sum_multiFusion_mul_configWeight B hn, S.sum_junction_qdim]
    _ = S.qdimSector a * (∑ c : J, B.qdim c ^ 2) * (B.totalWeight ^ (n - 1) * B.totalWeight) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = S.qdimSector a * B.totalWeight ^ (n + 1) := by
        rw [← B.totalWeight_def]
        have hpow : B.totalWeight * (B.totalWeight ^ (n - 1) * B.totalWeight) =
            B.totalWeight ^ (n + 1) := by
          have hn' : n + 1 = (n - 1) + 2 := by omega
          rw [hn', pow_add]
          ring
        calc S.qdimSector a * B.totalWeight * (B.totalWeight ^ (n - 1) * B.totalWeight)
            = S.qdimSector a * (B.totalWeight * (B.totalWeight ^ (n - 1) * B.totalWeight)) := by
              ring
          _ = S.qdimSector a * B.totalWeight ^ (n + 1) := by rw [hpow]

/-- Channel probabilities on an open segment sum to `1` whenever `1 ≤ n`. -/
theorem sum_openSegmentChannelProb (S : OpenSegmentJunction J K_L K_R K B) {n : ℕ} (hn : 1 ≤ n)
    (a : K) : ∑ ch : S.Channel n a, openSegmentChannelProb S n a ch = 1 := by
  simp only [openSegmentChannelProb_def, ← Finset.sum_div, sum_openSegment_weight S hn a]
  exact div_self (openSegmentPartition_ne_zero S n a)

/-- Reduced density matrix `ρ^{A|B}_a` of an open entanglement boundary with `n` interior points in
sector `a : K` (Eqs. (4.3), (4.5), (4.9)). -/
def openSegmentDensityMatrix (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) :
    Matrix (S.Channel n a) (S.Channel n a) ℂ :=
  Matrix.diagonal fun ch ↦ (openSegmentChannelProb S n a ch : ℂ)

lemma openSegmentDensityMatrix_def (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) :
    openSegmentDensityMatrix S n a =
      Matrix.diagonal fun ch ↦ (openSegmentChannelProb S n a ch : ℂ) := by
  simp [openSegmentDensityMatrix]

/-- `openSegmentDensityMatrix S n a` is a valid quantum density matrix for every `1 ≤ n`. -/
theorem openSegmentDensityMatrix_isDensityMatrix (S : OpenSegmentJunction J K_L K_R K B)
    {n : ℕ} (hn : 1 ≤ n) (a : K) :
    (openSegmentDensityMatrix S n a).IsDensityMatrix := by
  rw [openSegmentDensityMatrix_def]
  exact (Matrix.isDensityMatrix_diagonal_iff (𝕜 := ℂ)
    (d := openSegmentChannelProb S n a)).mpr
    ⟨fun ch ↦ (openSegmentChannelProb_pos S n a ch).le, sum_openSegmentChannelProb S hn a⟩

/-- General Shannon / von Neumann entropy formula for `openSegmentDensityMatrix S n a`. -/
theorem openSegmentDensityMatrix_vonNeumannEntropy_eq_sum
    (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) :
    (openSegmentDensityMatrix S n a).vonNeumannEntropy =
      ∑ ch : S.Channel n a, Real.negMulLog (openSegmentChannelProb S n a ch) := by
  rw [openSegmentDensityMatrix_def]
  exact Matrix.vonNeumannEntropy_diagonal (𝕜 := ℂ) (openSegmentChannelProb S n a)

/-- Explicit bulk-plus-junction decomposition of the von Neumann entropy of an open entanglement
boundary for `1 ≤ n`:
`S(ρ^{A|B}_a) = -n ∑_{x ∈ J} (d_x^2 / D) ln(d_x / D) + ∑_{z_1, z_2, c} N^a_{z_1, c, z_2}
(d_c d_{z_1} d_{z_2} / (d_a D^2)) (-ln(d_{z_1} d_{z_2} / (d_a D)))`. -/
theorem openSegmentDensityMatrix_vonNeumannEntropy
    (S : OpenSegmentJunction J K_L K_R K B) {n : ℕ} (hn : 1 ≤ n) (a : K) :
    (openSegmentDensityMatrix S n a).vonNeumannEntropy =
      -(n : ℝ) * (∑ y : J, (B.qdim y ^ 2 / B.totalWeight) * Real.log (B.qdim y / B.totalWeight)) +
        ∑ z₁ : K_L, ∑ z₂ : K_R, ∑ c : J,
          (S.junctionFusion z₁ c z₂ a : ℝ) *
            ((B.qdim c * S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight ^ 2)) *
            (-Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight))) := by
  rw [openSegmentDensityMatrix_vonNeumannEntropy_eq_sum, Fintype.sum_sigma]
  have hcard :
      ∀ p : K_L × (Fin n → J) × K_R,
        (∑ ch : Fin (S.totalMultiplicity p.1 p.2.1 p.2.2 a),
            Real.negMulLog (openSegmentChannelProb S n a ⟨p, ch⟩)) =
          (S.totalMultiplicity p.1 p.2.1 p.2.2 a : ℝ) *
            Real.negMulLog (openSegmentConfigProb S n a p.1 p.2.1 p.2.2) := by
    intro p
    simp [openSegmentChannelProb_def, openSegmentConfigProb]
  simp_rw [hcard]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hlog :
      ∀ (z₁ : K_L) (x : Fin n → J) (z₂ : K_R),
        Real.negMulLog (openSegmentConfigProb S n a z₁ x z₂) =
          openSegmentConfigProb S n a z₁ x z₂ *
              (-Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight))) +
            openSegmentConfigProb S n a z₁ x z₂ *
              (-∑ i : Fin n, Real.log (B.qdim (x i) / B.totalWeight)) := by
    intro z₁ x z₂
    have hfac :
        openSegmentConfigProb S n a z₁ x z₂ =
          ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight)) *
            ∏ i : Fin n, (B.qdim (x i) / B.totalWeight) := by
      simp only [openSegmentConfigProb, openSegmentPartition_def,
        OpenSegmentJunction.configWeight_def, BoundaryFusionRing.configWeight_def,
        Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']
      have ha : S.qdimSector a ≠ 0 := (S.qdimSector_pos a).ne'
      have hD : B.totalWeight ≠ 0 := B.totalWeight_ne_zero
      have hDn : B.totalWeight ^ n ≠ 0 := pow_ne_zero n hD
      field_simp [ha, hD, hDn]
    have h1 : 0 < (S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight) :=
      div_pos (mul_pos (S.qdimL_pos z₁) (S.qdimR_pos z₂))
        (mul_pos (S.qdimSector_pos a) B.totalWeight_pos)
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), B.qdim (x i) / B.totalWeight ≠ 0 :=
      fun i _ ↦ (div_pos (B.qdim_pos (x i)) B.totalWeight_pos).ne'
    have h2pos : 0 < ∏ i : Fin n, (B.qdim (x i) / B.totalWeight) :=
      Finset.prod_pos fun i _ ↦ div_pos (B.qdim_pos (x i)) B.totalWeight_pos
    have hlog_eq :
        Real.log (openSegmentConfigProb S n a z₁ x z₂) =
          Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight)) +
            ∑ i : Fin n, Real.log (B.qdim (x i) / B.totalWeight) := by
      rw [hfac, Real.log_mul h1.ne' h2pos.ne', Real.log_prod h2]
    rw [Real.negMulLog, hlog_eq]
    ring
  simp_rw [hlog, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · have hbulk_inner :
        ∀ x : Fin n → J,
          (∑ z₁ : K_L, ∑ z₂ : K_R,
              (S.totalMultiplicity z₁ x z₂ a : ℝ) * openSegmentConfigProb S n a z₁ x z₂) =
            B.configWeight x ^ 2 / B.totalWeight ^ n := by
      intro x
      simp only [openSegmentConfigProb, openSegmentPartition_def, mul_div_assoc',
        ← Finset.sum_div]
      have hnum :
          (∑ z₁ : K_L, ∑ z₂ : K_R,
              (S.totalMultiplicity z₁ x z₂ a : ℝ) * S.configWeight z₁ x z₂) =
            S.qdimSector a * B.totalWeight * B.configWeight x ^ 2 := by
        simp only [OpenSegmentJunction.totalMultiplicity_def,
          OpenSegmentJunction.configWeight_def, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
        calc ∑ z₁ : K_L, ∑ z₂ : K_R, ∑ c : J,
                (B.multiFusion x c : ℝ) * (S.junctionFusion z₁ c z₂ a : ℝ) *
                  (S.qdimL z₁ * B.configWeight x * S.qdimR z₂)
            = ∑ z₁ : K_L, ∑ c : J,
                ((B.multiFusion x c : ℝ) * B.configWeight x) *
                  ∑ z₂ : K_R,
                    (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂ := by
              refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z₂ _ ↦ by ring
          _ = ∑ c : J, ((B.multiFusion x c : ℝ) * B.configWeight x) *
                ∑ z₁ : K_L, ∑ z₂ : K_R,
                  (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
          _ = ∑ c : J, ((B.multiFusion x c : ℝ) * B.configWeight x) *
                (S.qdimSector a * B.qdim c * B.totalWeight) := by
              simp_rw [S.sum_junction_qdim]
          _ = S.qdimSector a * B.totalWeight * B.configWeight x *
                ∑ c : J, (B.multiFusion x c : ℝ) * B.qdim c := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ by ring
          _ = S.qdimSector a * B.totalWeight * B.configWeight x ^ 2 := by
              rw [sum_multiFusion_mul_qdim B x]
              ring
      rw [hnum, pow_succ]
      have ha : S.qdimSector a ≠ 0 := (S.qdimSector_pos a).ne'
      have hD : B.totalWeight ≠ 0 := B.totalWeight_ne_zero
      have hDn : B.totalWeight ^ n ≠ 0 := pow_ne_zero n hD
      field_simp [ha, hD, hDn]
      ring
    calc ∑ z₁ : K_L, ∑ x : Fin n → J, ∑ z₂ : K_R,
            (S.totalMultiplicity z₁ x z₂ a : ℝ) *
              (openSegmentConfigProb S n a z₁ x z₂ *
                (-∑ i : Fin n, Real.log (B.qdim (x i) / B.totalWeight)))
        = -∑ x : Fin n → J,
            (∑ z₁ : K_L, ∑ z₂ : K_R,
              (S.totalMultiplicity z₁ x z₂ a : ℝ) * openSegmentConfigProb S n a z₁ x z₂) *
            ∑ i : Fin n, Real.log (B.qdim (x i) / B.totalWeight) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [← mul_assoc, ← Finset.sum_mul]
          ring
      _ = -∑ x : Fin n → J,
            (B.configWeight x ^ 2 / B.totalWeight ^ n) *
              ∑ i : Fin n, Real.log (B.qdim (x i) / B.totalWeight) := by
          simp_rw [hbulk_inner]
      _ = -(n : ℝ) *
            ∑ y : J, (B.qdim y ^ 2 / B.totalWeight) * Real.log (B.qdim y / B.totalWeight) := by
          rw [sum_configWeight_sq_mul_log B n, neg_mul]
  · simp only [OpenSegmentJunction.totalMultiplicity_def, openSegmentConfigProb,
      OpenSegmentJunction.configWeight_def, openSegmentPartition_def, Nat.cast_sum, Nat.cast_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hx :
        ∑ x : Fin n → J,
            (B.multiFusion x c : ℝ) * (S.junctionFusion z₁ c z₂ a : ℝ) *
              ((S.qdimL z₁ * B.configWeight x * S.qdimR z₂) /
                  (S.qdimSector a * B.totalWeight ^ (n + 1)) *
                (-Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight)))) =
          (S.junctionFusion z₁ c z₂ a : ℝ) *
            (((∑ x : Fin n → J, (B.multiFusion x c : ℝ) * B.configWeight x) *
                S.qdimL z₁ * S.qdimR z₂) /
              (S.qdimSector a * B.totalWeight ^ (n + 1))) *
            (-Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight))) := by
      have hitem :
          ∀ x : Fin n → J,
            (B.multiFusion x c : ℝ) * (S.junctionFusion z₁ c z₂ a : ℝ) *
                ((S.qdimL z₁ * B.configWeight x * S.qdimR z₂) /
                    (S.qdimSector a * B.totalWeight ^ (n + 1)) *
                  (-Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight)))) =
              ((B.multiFusion x c : ℝ) * B.configWeight x) *
                ((S.junctionFusion z₁ c z₂ a : ℝ) *
                  ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight ^ (n + 1))) *
                  (-Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight)))) :=
        fun _ ↦ by ring
      simp_rw [hitem, ← Finset.sum_mul]
      ring
    rw [hx, sum_multiFusion_mul_configWeight B hn c]
    congr 1
    have hpow : n + 1 = (n - 1) + 2 := by omega
    rw [hpow, pow_add]
    have ha : S.qdimSector a ≠ 0 := (S.qdimSector_pos a).ne'
    have hD2 : B.totalWeight ^ 2 ≠ 0 := pow_ne_zero 2 B.totalWeight_ne_zero
    have hDn1 : B.totalWeight ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) B.totalWeight_ne_zero
    field_simp [ha, hD2, hDn1]

/-- Closed-form von Neumann entropy of an open entanglement boundary when the boundary fusion ring
is pointed/Abelian (`∀ y : J, B.qdim y = 1`), valid for all `1 ≤ n`. -/
theorem openSegmentDensityMatrix_vonNeumannEntropy_of_pointed
    (S : OpenSegmentJunction J K_L K_R K B) (hq : ∀ y : J, B.qdim y = 1)
    {n : ℕ} (hn : 1 ≤ n) (a : K) :
    (openSegmentDensityMatrix S n a).vonNeumannEntropy =
      ((n - 1 : ℕ) : ℝ) * Real.log (Fintype.card J) +
        ∑ z₁ : K_L, ∑ z₂ : K_R, ∑ c : J,
          (S.junctionFusion z₁ c z₂ a : ℝ) *
            Real.negMulLog
              ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * (Fintype.card J : ℝ) ^ 2)) := by
  have hD : B.totalWeight = (Fintype.card J : ℝ) := by
    simp [B.totalWeight_def, hq]
  have hcard_pos : (0 : ℝ) < (Fintype.card J : ℝ) := by
    rw [← hD]; exact B.totalWeight_pos
  have hcard_ne : (Fintype.card J : ℝ) ≠ 0 := hcard_pos.ne'
  rw [openSegmentDensityMatrix_vonNeumannEntropy S hn a]
  have hsum_y :
      (∑ y : J, (B.qdim y ^ 2 / B.totalWeight) * Real.log (B.qdim y / B.totalWeight)) =
        -Real.log (Fintype.card J) := by
    simp_rw [hq, one_pow, hD, one_div, Real.log_inv]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
  rw [hsum_y]
  simp_rw [hq]
  have hjunc :
      ∑ z₁ : K_L, ∑ z₂ : K_R, ∑ c : J,
          (S.junctionFusion z₁ c z₂ a : ℝ) *
            ((1 * S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight ^ 2)) *
            (-Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * B.totalWeight))) =
        -Real.log (Fintype.card J) +
          ∑ z₁ : K_L, ∑ z₂ : K_R, ∑ c : J,
            (S.junctionFusion z₁ c z₂ a : ℝ) *
              Real.negMulLog
                ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * (Fintype.card J : ℝ) ^ 2)) := by
    simp_rw [hD]
    have hterm :
        ∀ (z₁ : K_L) (z₂ : K_R) (c : J),
          (S.junctionFusion z₁ c z₂ a : ℝ) *
              ((1 * S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * (Fintype.card J : ℝ) ^ 2)) *
              (-Real.log ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * (Fintype.card J : ℝ)))) =
            -((S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂) /
                (S.qdimSector a * (Fintype.card J : ℝ) ^ 2) * Real.log (Fintype.card J) +
              (S.junctionFusion z₁ c z₂ a : ℝ) *
                Real.negMulLog
                  ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * (Fintype.card J : ℝ) ^ 2)) := by
      intro z₁ z₂ c
      have h1 :
          (S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * (Fintype.card J : ℝ)) =
            (Fintype.card J : ℝ) *
              ((S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * (Fintype.card J : ℝ) ^ 2)) := by
        have ha : S.qdimSector a ≠ 0 := (S.qdimSector_pos a).ne'
        field_simp [ha, hcard_ne]
      have hpos :
          0 < (S.qdimL z₁ * S.qdimR z₂) / (S.qdimSector a * (Fintype.card J : ℝ) ^ 2) :=
        div_pos (mul_pos (S.qdimL_pos z₁) (S.qdimR_pos z₂))
          (mul_pos (S.qdimSector_pos a) (pow_pos hcard_pos 2))
      rw [h1, Real.log_mul hcard_ne hpos.ne', Real.negMulLog_def]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    have hsum_junc := S.sum_junction_qdim
    simp_rw [hq, mul_one, hD] at hsum_junc
    calc ∑ z₁ : K_L, ∑ z₂ : K_R, ∑ c : J,
            -((S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂) /
              (S.qdimSector a * (Fintype.card J : ℝ) ^ 2) * Real.log (Fintype.card J)
        = -(∑ c : J, ∑ z₁ : K_L, ∑ z₂ : K_R,
              (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂) /
            (S.qdimSector a * (Fintype.card J : ℝ) ^ 2) * Real.log (Fintype.card J) := by
          simp_rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
          congr 3
          calc ∑ z₁ : K_L, ∑ z₂ : K_R, ∑ c : J,
                  (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂
              = ∑ z₁ : K_L, ∑ c : J, ∑ z₂ : K_R,
                  (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂ := by
                refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_comm
            _ = ∑ c : J, ∑ z₁ : K_L, ∑ z₂ : K_R,
                  (S.junctionFusion z₁ c z₂ a : ℝ) * S.qdimL z₁ * S.qdimR z₂ := Finset.sum_comm
      _ = -(∑ _c : J, S.qdimSector a * (Fintype.card J : ℝ)) /
            (S.qdimSector a * (Fintype.card J : ℝ) ^ 2) * Real.log (Fintype.card J) := by
          simp_rw [hsum_junc]
      _ = -Real.log (Fintype.card J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have ha : S.qdimSector a ≠ 0 := (S.qdimSector_pos a).ne'
          field_simp [ha, hcard_ne]
  rw [hjunc, Nat.cast_sub hn, Nat.cast_one]
  ring

end GeneralOpenEB

/-! ### Ground State on a Disk in `D(ℤ₂)` (Section 4.1, Eqs. (4.4)–(4.6) and Table) -/

section DiskToricCode

/-- Area-law entanglement entropy `(n + 1) ln 2` of an open entanglement boundary with `n`
interior points and `2` junctions (`L = (n + 1) δ`) in `D(ℤ₂)` (Section 4.1). -/
def toricCodeOpenAreaLaw (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * Real.log 2

lemma toricCodeOpenAreaLaw_def (n : ℕ) :
    toricCodeOpenAreaLaw n = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
  simp [toricCodeOpenAreaLaw]

/-- Topological entanglement entropy `S_TEE = S_EE - (n + 1) ln 2` on a `D(ℤ₂)` disk. -/
def toricCodeDiskTEE {K_L K_R : Type*} [Fintype K_L] [DecidableEq K_L]
    [Fintype K_R] [DecidableEq K_R]
    (S : OpenSegmentJunction (ZMod 2) K_L K_R (ZMod 2) tcBoundaryRing) (n : ℕ) : ℝ :=
  (openSegmentDensityMatrix S n 0).vonNeumannEntropy - toricCodeOpenAreaLaw n

lemma toricCodeDiskTEE_def {K_L K_R : Type*} [Fintype K_L] [DecidableEq K_L]
    [Fintype K_R] [DecidableEq K_R]
    (S : OpenSegmentJunction (ZMod 2) K_L K_R (ZMod 2) tcBoundaryRing) (n : ℕ) :
    toricCodeDiskTEE S n =
      (openSegmentDensityMatrix S n 0).vonNeumannEntropy - toricCodeOpenAreaLaw n := by
  simp [toricCodeDiskTEE]

/-- Every boundary anyon on a `D(ℤ₂)` gapped boundary has quantum dimension `1`. -/
theorem tcBoundaryRing_qdim (x : ZMod 2) : tcBoundaryRing.qdim x = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have htot := tcBoundaryRing_totalWeight
  rw [BoundaryFusionRing.totalWeight_def, huniv, Finset.sum_pair h01] at htot
  have hu_mem : tcBoundaryRing.unit = 0 ∨ tcBoundaryRing.unit = 1 := by
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact this tcBoundaryRing.unit
  have h0_pos := tcBoundaryRing.qdim_pos 0
  have h1_pos := tcBoundaryRing.qdim_pos 1
  have hu := tcBoundaryRing.qdim_unit
  have h0 : tcBoundaryRing.qdim 0 = 1 := by
    rcases hu_mem with h | h
    · rwa [← h]
    · rw [h] at hu; nlinarith
  have h1 : tcBoundaryRing.qdim 1 = 1 := by nlinarith
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl <;> assumption

private lemma tcBoundaryRing_configWeight {n : ℕ} (x : Fin n → ZMod 2) :
    tcBoundaryRing.configWeight x = 1 := by
  simp [BoundaryFusionRing.configWeight_def]

private lemma sum_tcBoundaryRing_multiFusion {n : ℕ} (x : Fin n → ZMod 2) :
    ∑ c : ZMod 2, tcBoundaryRing.multiFusion x c = 1 := by
  have h := sum_multiFusion_mul_qdim tcBoundaryRing x
  simp only [tcBoundaryRing_qdim, mul_one, tcBoundaryRing_configWeight, ← Nat.cast_sum] at h
  exact Nat.cast_injective (R := ℝ) (by simpa using h)

/-- Channel count `|Channel(S, n, a)| = 2^{n + 1}` for any same-GBC (`A = B`) `D(ℤ₂)` open-segment
junction calculus with `N^a_{z_1, c, z_2} = δ_{z_1 + c + z_2, a}`. -/
theorem tcSameJunction_card_channel
    (S : OpenSegmentJunction (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) tcBoundaryRing)
    (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = if z₁ + c + z₂ = a then 1 else 0)
    (n : ℕ) (a : ZMod 2) :
    Fintype.card (S.Channel n a) = 2 ^ (n + 1) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, OpenSegmentJunction.totalMultiplicity_def, hfus]
  have hz₂ :
      ∀ (z₁ : ZMod 2) (x : Fin n → ZMod 2),
        ∑ z₂ : ZMod 2, ∑ c : ZMod 2,
            tcBoundaryRing.multiFusion x c * (if z₁ + c + z₂ = a then 1 else 0) = 1 := by
    intro z₁ x
    rw [Finset.sum_comm]
    have hc :
        ∀ c : ZMod 2,
          ∑ z₂ : ZMod 2,
              tcBoundaryRing.multiFusion x c * (if z₁ + c + z₂ = a then 1 else 0) =
            tcBoundaryRing.multiFusion x c := by
      intro c
      rw [Finset.sum_eq_single (a - (z₁ + c))]
      · simp
      · intro z₂ _ hz₂
        have hne : z₁ + c + z₂ ≠ a := fun h ↦ hz₂ (by linear_combination h)
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    simp_rw [hc, sum_tcBoundaryRing_multiFusion]
  simp_rw [hz₂, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, smul_eq_mul, mul_one, pow_succ']

/-- Channel count `|Channel(S, n, a)| = 2^n` for any mixed-GBC (`A ≠ B`) `D(ℤ₂)` open-segment
junction calculus with twist defects `N^a_{σ, c, σ} = 1` (Eq. (4.5)). -/
theorem tcMixedJunction_card_channel
    (S : OpenSegmentJunction (ZMod 2) Unit Unit (ZMod 2) tcBoundaryRing)
    (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = 1)
    (n : ℕ) (a : ZMod 2) :
    Fintype.card (S.Channel n a) = 2 ^ n := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin, OpenSegmentJunction.totalMultiplicity_def, hfus, mul_one,
    sum_tcBoundaryRing_multiFusion]
  simp [ZMod.card]

/-- Von Neumann entropy of a same-GBC (`A = B`) open segment in `D(ℤ₂)` equals `(n + 1) ln 2`
(Eq. (4.4)). -/
theorem tcSameJunction_vonNeumannEntropy
    (S : OpenSegmentJunction (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = 1) (hqR : ∀ z, S.qdimR z = 1) (hqS : ∀ a, S.qdimSector a = 1)
    (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = if z₁ + c + z₂ = a then 1 else 0)
    (n : ℕ) (a : ZMod 2) :
    (openSegmentDensityMatrix S n a).vonNeumannEntropy =
      ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
  rw [openSegmentDensityMatrix_vonNeumannEntropy_eq_sum]
  have hprob :
      ∀ ch : S.Channel n a,
        openSegmentChannelProb S n a ch = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    intro ch
    simp [openSegmentChannelProb_def, OpenSegmentJunction.configWeight_def,
      openSegmentPartition_def, hqL, hqR, hqS, tcBoundaryRing_configWeight]
  simp_rw [hprob, Finset.sum_const, Finset.card_univ, tcSameJunction_card_channel S hfus,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Real.negMulLog_def, Real.log_inv, Real.log_pow]
  have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow]

/-- Von Neumann entropy of a mixed-GBC (`A ≠ B`) open segment in `D(ℤ₂)` equals `n ln 2`
(Eq. (4.6)). -/
theorem tcMixedJunction_vonNeumannEntropy
    (S : OpenSegmentJunction (ZMod 2) Unit Unit (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = Real.sqrt 2) (hqR : ∀ z, S.qdimR z = Real.sqrt 2)
    (hqS : ∀ a, S.qdimSector a = 1) (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = 1)
    (n : ℕ) (a : ZMod 2) :
    (openSegmentDensityMatrix S n a).vonNeumannEntropy =
      (n : ℝ) * Real.log 2 := by
  rw [openSegmentDensityMatrix_vonNeumannEntropy_eq_sum]
  have hprob :
      ∀ ch : S.Channel n a,
        openSegmentChannelProb S n a ch = ((2 : ℝ) ^ n)⁻¹ := by
    intro ch
    simp only [openSegmentChannelProb_def, OpenSegmentJunction.configWeight_def,
      openSegmentPartition_def, hqL, hqR, hqS, tcBoundaryRing_configWeight,
      tcBoundaryRing_totalWeight, mul_one, one_mul, pow_succ']
    rw [Real.mul_self_sqrt (by norm_num)]
    have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpow]
  simp_rw [hprob, Finset.sum_const, Finset.card_univ, tcMixedJunction_card_channel S hfus,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Real.negMulLog_def, Real.log_inv, Real.log_pow]
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow]

/-- Disk entanglement entropy for same physical and entanglement GBCs (`A = B = {1, m}` or
`A = B = {1, e}`, Eq. (4.4)): `S_EE = (n + 1) ln 2`. -/
theorem diskSameGBC_vonNeumannEntropy
    (S : OpenSegmentJunction (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = 1) (hqR : ∀ z, S.qdimR z = 1) (hqS : ∀ a, S.qdimSector a = 1)
    (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = if z₁ + c + z₂ = a then 1 else 0)
    (n : ℕ) :
    (openSegmentDensityMatrix S n 0).vonNeumannEntropy =
      ((n + 1 : ℕ) : ℝ) * Real.log 2 :=
  tcSameJunction_vonNeumannEntropy S hqL hqR hqS hfus n 0

/-- Disk topological entanglement entropy vanishes when `A = B` (`S_TEE = 0`, Eq. (4.4)). -/
theorem diskSameGBC_tee
    (S : OpenSegmentJunction (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = 1) (hqR : ∀ z, S.qdimR z = 1) (hqS : ∀ a, S.qdimSector a = 1)
    (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = if z₁ + c + z₂ = a then 1 else 0)
    (n : ℕ) :
    toricCodeDiskTEE S n = 0 := by
  simp [toricCodeDiskTEE_def, diskSameGBC_vonNeumannEntropy S hqL hqR hqS hfus,
    toricCodeOpenAreaLaw_def]

/-- Disk entanglement entropy for distinct physical and entanglement GBCs (`A = {1, m}, B = {1, e}`
or `A = {1, e}, B = {1, m}`, Eq. (4.6)): `S_EE = n ln 2`. -/
theorem diskMixedGBC_vonNeumannEntropy
    (S : OpenSegmentJunction (ZMod 2) Unit Unit (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = Real.sqrt 2) (hqR : ∀ z, S.qdimR z = Real.sqrt 2)
    (hqS : ∀ a, S.qdimSector a = 1) (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = 1)
    (n : ℕ) :
    (openSegmentDensityMatrix S n 0).vonNeumannEntropy =
      (n : ℝ) * Real.log 2 :=
  tcMixedJunction_vonNeumannEntropy S hqL hqR hqS hfus n 0

/-- Disk topological entanglement entropy equals `-ln 2` when `A ≠ B` (`S_TEE = -ln 2`,
Eq. (4.6)). -/
theorem diskMixedGBC_tee
    (S : OpenSegmentJunction (ZMod 2) Unit Unit (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = Real.sqrt 2) (hqR : ∀ z, S.qdimR z = Real.sqrt 2)
    (hqS : ∀ a, S.qdimSector a = 1) (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = 1)
    (n : ℕ) :
    toricCodeDiskTEE S n = -Real.log 2 := by
  simp only [toricCodeDiskTEE_def, diskMixedGBC_vonNeumannEntropy S hqL hqR hqS hfus,
    toricCodeOpenAreaLaw_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Complete `2 × 2` table of `D(ℤ₂)` disk topological entanglement entropy across all four pairs
`(A, B) ∈ {{1, e}, {1, m}}^2` (Section 4.1 table, Eqs. (4.4)–(4.6)):
- `(A = {1, e}, B = {1, e})`: `S_TEE = 0`
- `(A = {1, m}, B = {1, e})`: `S_TEE = -ln 2`
- `(A = {1, e}, B = {1, m})`: `S_TEE = -ln 2`
- `(A = {1, m}, B = {1, m})`: `S_TEE = 0`. -/
theorem toricCodeDiskTEE_table
    (S_same : OpenSegmentJunction (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) tcBoundaryRing)
    (hqL_s : ∀ z, S_same.qdimL z = 1) (hqR_s : ∀ z, S_same.qdimR z = 1)
    (hqS_s : ∀ a, S_same.qdimSector a = 1)
    (hfus_s : ∀ z₁ c z₂ a, S_same.junctionFusion z₁ c z₂ a = if z₁ + c + z₂ = a then 1 else 0)
    (S_mix : OpenSegmentJunction (ZMod 2) Unit Unit (ZMod 2) tcBoundaryRing)
    (hqL_m : ∀ z, S_mix.qdimL z = Real.sqrt 2) (hqR_m : ∀ z, S_mix.qdimR z = Real.sqrt 2)
    (hqS_m : ∀ a, S_mix.qdimSector a = 1)
    (hfus_m : ∀ z₁ c z₂ a, S_mix.junctionFusion z₁ c z₂ a = 1)
    (n : ℕ) :
    toricCodeDiskTEE S_same n = 0 ∧ toricCodeDiskTEE S_mix n = -Real.log 2 :=
  ⟨diskSameGBC_tee S_same hqL_s hqR_s hqS_s hfus_s n,
    diskMixedGBC_tee S_mix hqL_m hqR_m hqS_m hfus_m n⟩

end DiskToricCode

/-! ### Ground States on a Cylinder (Section 4.2, Eqs. (4.8)–(4.10)) -/

section CylinderOpenEB

/-- Decidable equality on open-segment defect channels. -/
local instance instDecidableEqChannel
    {J K_L K_R K : Type*} [Fintype J] [DecidableEq J] [Fintype K_L] [DecidableEq K_L]
    [Fintype K_R] [DecidableEq K_R] [Fintype K] [DecidableEq K]
    {B : BoundaryFusionRing J}
    (S : OpenSegmentJunction J K_L K_R K B) (n : ℕ) (a : K) :
    DecidableEq (S.Channel n a) :=
  inferInstanceAs (DecidableEq
    (Σ p : K_L × (Fin n → J) × K_R, Fin (S.totalMultiplicity p.1 p.2.1 p.2.2 a)))

variable {J₁ K_AL K_AR J₂ K_A'L K_A'R K : Type*}
  [Fintype J₁] [DecidableEq J₁] [Fintype K_AL] [DecidableEq K_AL]
  [Fintype K_AR] [DecidableEq K_AR]
  [Fintype J₂] [DecidableEq J₂] [Fintype K_A'L] [DecidableEq K_A'L]
  [Fintype K_A'R] [DecidableEq K_A'R]
  [Fintype K] [DecidableEq K]
  {B₁ : BoundaryFusionRing J₁} {B₂ : BoundaryFusionRing J₂}

/-- Partition function normalization `Ψ_a = (d_a (D^B)^{n₁ + 1}) (d_a (D^{B'})^{n₂ + 1})` for a
cylinder ground state in confined sector `a : K` with two open EBs `(S₁, n₁)` and `(S₂, n₂)`
(Eq. (4.10)). -/
def cylinderSectorPartition (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (a : K) : ℝ :=
  openSegmentPartition S₁ n₁ a * openSegmentPartition S₂ n₂ a

lemma cylinderSectorPartition_def (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (a : K) :
    cylinderSectorPartition S₁ S₂ n₁ n₂ a =
      openSegmentPartition S₁ n₁ a * openSegmentPartition S₂ n₂ a := by
  simp [cylinderSectorPartition]

/-- When both open EBs share the same confined sector quantum dimension `S₁.qdimSector a =
S₂.qdimSector a`, the partition factor is `Ψ_a = d_a^2 (D^B)^{n₁ + 1} (D^{B'})^{n₂ + 1}`. -/
theorem cylinderSectorPartition_eq_sq_of_qdimSector_eq
    (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂)
    (hq : ∀ a : K, S₁.qdimSector a = S₂.qdimSector a) (n₁ n₂ : ℕ) (a : K) :
    cylinderSectorPartition S₁ S₂ n₁ n₂ a =
      S₁.qdimSector a ^ 2 * B₁.totalWeight ^ (n₁ + 1) * B₂.totalWeight ^ (n₂ + 1) := by
  simp only [cylinderSectorPartition_def, openSegmentPartition_def, hq a]
  ring

theorem cylinderSectorPartition_pos (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (a : K) :
    0 < cylinderSectorPartition S₁ S₂ n₁ n₂ a :=
  mul_pos (openSegmentPartition_pos S₁ n₁ a) (openSegmentPartition_pos S₂ n₂ a)

/-- Product channel probability on a cylinder in confined sector `a : K`. -/
def cylinderSectorChannelProb (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (a : K)
    (ch : S₁.Channel n₁ a × S₂.Channel n₂ a) : ℝ :=
  openSegmentChannelProb S₁ n₁ a ch.1 * openSegmentChannelProb S₂ n₂ a ch.2

lemma cylinderSectorChannelProb_def (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (a : K)
    (ch : S₁.Channel n₁ a × S₂.Channel n₂ a) :
    cylinderSectorChannelProb S₁ S₂ n₁ n₂ a ch =
      openSegmentChannelProb S₁ n₁ a ch.1 * openSegmentChannelProb S₂ n₂ a ch.2 := by
  simp [cylinderSectorChannelProb]

theorem cylinderSectorChannelProb_pos (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (a : K)
    (ch : S₁.Channel n₁ a × S₂.Channel n₂ a) :
    0 < cylinderSectorChannelProb S₁ S₂ n₁ n₂ a ch :=
  mul_pos (openSegmentChannelProb_pos S₁ n₁ a ch.1) (openSegmentChannelProb_pos S₂ n₂ a ch.2)

/-- Total weight sum over both open EBs on a cylinder equals `cylinderSectorPartition`. -/
theorem sum_cylinderSector_weight (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (a : K) :
    ∑ ch : S₁.Channel n₁ a × S₂.Channel n₂ a,
        S₁.configWeight ch.1.1.1 ch.1.1.2.1 ch.1.1.2.2 *
          S₂.configWeight ch.2.1.1 ch.2.1.2.1 ch.2.1.2.2 =
      cylinderSectorPartition S₁ S₂ n₁ n₂ a := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_openSegment_weight S₁ hn₁ a,
    sum_openSegment_weight S₂ hn₂ a, cylinderSectorPartition_def]

theorem sum_cylinderSectorChannelProb (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (a : K) :
    ∑ ch : S₁.Channel n₁ a × S₂.Channel n₂ a,
      cylinderSectorChannelProb S₁ S₂ n₁ n₂ a ch = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [cylinderSectorChannelProb_def, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_openSegmentChannelProb S₁ hn₁ a, sum_openSegmentChannelProb S₂ hn₂ a, mul_one]

/-- Reduced density matrix `ρ_{a^{A|A'}}` for a cylinder ground state in confined sector `a : K`
with two open entanglement boundaries `(S₁, n₁)` and `(S₂, n₂)` (Eq. (4.9)). -/
def cylinderSectorDensityMatrix (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (a : K) :
    Matrix (S₁.Channel n₁ a × S₂.Channel n₂ a) (S₁.Channel n₁ a × S₂.Channel n₂ a) ℂ :=
  Matrix.diagonal fun ch ↦ (cylinderSectorChannelProb S₁ S₂ n₁ n₂ a ch : ℂ)

lemma cylinderSectorDensityMatrix_def (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (a : K) :
    cylinderSectorDensityMatrix S₁ S₂ n₁ n₂ a =
      Matrix.diagonal fun ch ↦ (cylinderSectorChannelProb S₁ S₂ n₁ n₂ a ch : ℂ) := by
  simp [cylinderSectorDensityMatrix]

/-- `cylinderSectorDensityMatrix S₁ S₂ n₁ n₂ a` is a density matrix whenever `1 ≤ n₁` and
`1 ≤ n₂`. -/
theorem cylinderSectorDensityMatrix_isDensityMatrix
    (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (a : K) :
    (cylinderSectorDensityMatrix S₁ S₂ n₁ n₂ a).IsDensityMatrix := by
  rw [cylinderSectorDensityMatrix_def]
  exact (Matrix.isDensityMatrix_diagonal_iff (𝕜 := ℂ)
    (d := cylinderSectorChannelProb S₁ S₂ n₁ n₂ a)).mpr
    ⟨fun ch ↦ (cylinderSectorChannelProb_pos S₁ S₂ n₁ n₂ a ch).le,
      sum_cylinderSectorChannelProb S₁ S₂ hn₁ hn₂ a⟩

/-- Von Neumann entropy additivity across the two open entanglement boundaries of a cylinder in
confined sector `a : K` (Eq. (4.10)). -/
theorem cylinderSectorDensityMatrix_vonNeumannEntropy
    (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (a : K) :
    (cylinderSectorDensityMatrix S₁ S₂ n₁ n₂ a).vonNeumannEntropy =
      (openSegmentDensityMatrix S₁ n₁ a).vonNeumannEntropy +
        (openSegmentDensityMatrix S₂ n₂ a).vonNeumannEntropy := by
  have hdiag :
      (cylinderSectorDensityMatrix S₁ S₂ n₁ n₂ a).vonNeumannEntropy =
        ∑ ch : S₁.Channel n₁ a × S₂.Channel n₂ a,
          Real.negMulLog (cylinderSectorChannelProb S₁ S₂ n₁ n₂ a ch) := by
    rw [cylinderSectorDensityMatrix_def]
    exact Matrix.vonNeumannEntropy_diagonal (𝕜 := ℂ) (cylinderSectorChannelProb S₁ S₂ n₁ n₂ a)
  rw [hdiag, Fintype.sum_prod_type]
  simp_rw [cylinderSectorChannelProb_def]
  rw [sum_negMulLog_mul
    (fun ch₁ ↦ (openSegmentChannelProb_pos S₁ n₁ a ch₁).le)
    (fun ch₂ ↦ (openSegmentChannelProb_pos S₂ n₂ a ch₂).le)
    (sum_openSegmentChannelProb S₁ hn₁ a)
    (sum_openSegmentChannelProb S₂ hn₂ a),
    openSegmentDensityMatrix_vonNeumannEntropy_eq_sum,
    openSegmentDensityMatrix_vonNeumannEntropy_eq_sum]

/-- `D(ℤ₂)` cylinder entanglement entropy when `A = A' = B = B'` (both cuts share GBC with the
physical boundaries) in any confined sector `a : ZMod 2` (`1 ≤ n₁, 1 ≤ n₂`):
`S_EE = (n₁ + n₂ + 2) ln 2`, so `S_TEE = 0`. -/
theorem cylinderSameGBC_vonNeumannEntropy
    (S : OpenSegmentJunction (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = 1) (hqR : ∀ z, S.qdimR z = 1) (hqS : ∀ a, S.qdimSector a = 1)
    (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = if z₁ + c + z₂ = a then 1 else 0)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (a : ZMod 2) :
    (cylinderSectorDensityMatrix S S n₁ n₂ a).vonNeumannEntropy =
      ((n₁ + n₂ + 2 : ℕ) : ℝ) * Real.log 2 := by
  rw [cylinderSectorDensityMatrix_vonNeumannEntropy S S hn₁ hn₂ a,
    tcSameJunction_vonNeumannEntropy S hqL hqR hqS hfus n₁ a,
    tcSameJunction_vonNeumannEntropy S hqL hqR hqS hfus n₂ a]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  ring

/-- `D(ℤ₂)` cylinder topological entanglement entropy vanishes when `A = A' = B = B'`. -/
theorem cylinderSameGBC_tee
    (S : OpenSegmentJunction (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = 1) (hqR : ∀ z, S.qdimR z = 1) (hqS : ∀ a, S.qdimSector a = 1)
    (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = if z₁ + c + z₂ = a then 1 else 0)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (a : ZMod 2) :
    (cylinderSectorDensityMatrix S S n₁ n₂ a).vonNeumannEntropy -
      (toricCodeOpenAreaLaw n₁ + toricCodeOpenAreaLaw n₂) = 0 := by
  rw [cylinderSameGBC_vonNeumannEntropy S hqL hqR hqS hfus hn₁ hn₂ a, toricCodeOpenAreaLaw_def,
    toricCodeOpenAreaLaw_def]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- `D(ℤ₂)` cylinder entanglement entropy when `A = A' ≠ B = B'` (both cuts have GBC opposite to
the physical boundaries) in any confined sector `a : ZMod 2` (`1 ≤ n₁, 1 ≤ n₂`):
`S_EE = (n₁ + n₂) ln 2`, so `S_TEE = -2 ln 2`. -/
theorem cylinderMixedGBC_vonNeumannEntropy
    (S : OpenSegmentJunction (ZMod 2) Unit Unit (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = Real.sqrt 2) (hqR : ∀ z, S.qdimR z = Real.sqrt 2)
    (hqS : ∀ a, S.qdimSector a = 1) (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = 1)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (a : ZMod 2) :
    (cylinderSectorDensityMatrix S S n₁ n₂ a).vonNeumannEntropy =
      ((n₁ + n₂ : ℕ) : ℝ) * Real.log 2 := by
  rw [cylinderSectorDensityMatrix_vonNeumannEntropy S S hn₁ hn₂ a,
    tcMixedJunction_vonNeumannEntropy S hqL hqR hqS hfus n₁ a,
    tcMixedJunction_vonNeumannEntropy S hqL hqR hqS hfus n₂ a]
  simp only [Nat.cast_add]
  ring

/-- `D(ℤ₂)` cylinder topological entanglement entropy equals `-2 ln 2` when `A = A' ≠ B = B'`. -/
theorem cylinderMixedGBC_tee
    (S : OpenSegmentJunction (ZMod 2) Unit Unit (ZMod 2) tcBoundaryRing)
    (hqL : ∀ z, S.qdimL z = Real.sqrt 2) (hqR : ∀ z, S.qdimR z = Real.sqrt 2)
    (hqS : ∀ a, S.qdimSector a = 1) (hfus : ∀ z₁ c z₂ a, S.junctionFusion z₁ c z₂ a = 1)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (a : ZMod 2) :
    (cylinderSectorDensityMatrix S S n₁ n₂ a).vonNeumannEntropy -
      (toricCodeOpenAreaLaw n₁ + toricCodeOpenAreaLaw n₂) = -2 * Real.log 2 := by
  rw [cylinderMixedGBC_vonNeumannEntropy S hqL hqR hqS hfus hn₁ hn₂ a, toricCodeOpenAreaLaw_def,
    toricCodeOpenAreaLaw_def]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- Concrete `D(ℤ₂)` cylinder topological entanglement entropy on `tcSameJunction` (`S_TEE = 0`). -/
theorem tcSameCylinder_tee {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (a : ZMod 2) :
    (cylinderSectorDensityMatrix tcSameJunction tcSameJunction n₁ n₂ a).vonNeumannEntropy -
      (toricCodeOpenAreaLaw n₁ + toricCodeOpenAreaLaw n₂) = 0 :=
  cylinderSameGBC_tee tcSameJunction
    tcSameJunction_qdimL tcSameJunction_qdimR tcSameJunction_qdimSector
    tcSameJunction_junctionFusion hn₁ hn₂ a

/-- Concrete `D(ℤ₂)` cylinder topological entanglement entropy on `tcMixedJunction`
(`S_TEE = -2 ln 2`). -/
theorem tcMixedCylinder_tee {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (a : ZMod 2) :
    (cylinderSectorDensityMatrix tcMixedJunction tcMixedJunction n₁ n₂ a).vonNeumannEntropy -
      (toricCodeOpenAreaLaw n₁ + toricCodeOpenAreaLaw n₂) = -2 * Real.log 2 :=
  cylinderMixedGBC_tee tcMixedJunction
    tcMixedJunction_qdimL tcMixedJunction_qdimR tcMixedJunction_qdimSector
    tcMixedJunction_junctionFusion hn₁ hn₂ a

private def cylinderSuperpositionProb (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (ψ : K → ℂ)
    (p : Σ a : K, S₁.Channel n₁ a × S₂.Channel n₂ a) : ℝ :=
  ‖ψ p.1‖ ^ 2 * cylinderSectorChannelProb S₁ S₂ n₁ n₂ p.1 p.2

/-- Reduced density matrix `ρ = ⊕_{a ∈ K} |ψ_a|^2 ρ_a` of a generic cylinder ground-state
superposition `|ψ⟩ = ∑_{a ∈ K} ψ_a |ψ_a⟩` across orthogonal confined sectors (Section 4.2). -/
def cylinderSuperpositionDensityMatrix (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (ψ : K → ℂ) :
    Matrix (Σ a : K, S₁.Channel n₁ a × S₂.Channel n₂ a)
      (Σ a : K, S₁.Channel n₁ a × S₂.Channel n₂ a) ℂ :=
  Matrix.diagonal fun p ↦ (cylinderSuperpositionProb S₁ S₂ n₁ n₂ ψ p : ℂ)

lemma cylinderSuperpositionDensityMatrix_def (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂) (n₁ n₂ : ℕ) (ψ : K → ℂ) :
    cylinderSuperpositionDensityMatrix S₁ S₂ n₁ n₂ ψ =
      Matrix.diagonal fun p ↦
        ((‖ψ p.1‖ ^ 2 * cylinderSectorChannelProb S₁ S₂ n₁ n₂ p.1 p.2 : ℝ) : ℂ) := by
  simp [cylinderSuperpositionDensityMatrix, cylinderSuperpositionProb]

/-- `cylinderSuperpositionDensityMatrix` is a density matrix whenever `1 ≤ n₁`, `1 ≤ n₂`, and
`∑ a, ‖ψ a‖ ^ 2 = 1`. -/
theorem cylinderSuperpositionDensityMatrix_isDensityMatrix
    (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {ψ : K → ℂ} (hψ : ∑ a : K, ‖ψ a‖ ^ 2 = 1) :
    (cylinderSuperpositionDensityMatrix S₁ S₂ n₁ n₂ ψ).IsDensityMatrix := by
  have hsum :
      ∑ p : (Σ a : K, S₁.Channel n₁ a × S₂.Channel n₂ a),
        cylinderSuperpositionProb S₁ S₂ n₁ n₂ ψ p = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [cylinderSuperpositionProb, ← Finset.mul_sum,
      sum_cylinderSectorChannelProb S₁ S₂ hn₁ hn₂, mul_one, hψ]
  exact (Matrix.isDensityMatrix_diagonal_iff (𝕜 := ℂ)
    (d := cylinderSuperpositionProb S₁ S₂ n₁ n₂ ψ)).mpr
    ⟨fun p ↦ mul_nonneg (sq_nonneg _)
      (cylinderSectorChannelProb_pos S₁ S₂ n₁ n₂ p.1 p.2).le, hsum⟩

/-- Von Neumann entropy of a generic cylinder ground-state superposition `|ψ⟩ = ∑_a ψ_a |ψ_a⟩`:
`S(ρ) = ∑_a |ψ_a|^2 S(ρ_a) + ∑_a Real.negMulLog (|ψ_a|^2)` (Section 4.2). -/
theorem cylinderSuperpositionDensityMatrix_vonNeumannEntropy
    (S₁ : OpenSegmentJunction J₁ K_AL K_AR K B₁)
    (S₂ : OpenSegmentJunction J₂ K_A'L K_A'R K B₂)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (ψ : K → ℂ) :
    (cylinderSuperpositionDensityMatrix S₁ S₂ n₁ n₂ ψ).vonNeumannEntropy =
      (∑ a : K, ‖ψ a‖ ^ 2 * (cylinderSectorDensityMatrix S₁ S₂ n₁ n₂ a).vonNeumannEntropy) +
        ∑ a : K, Real.negMulLog (‖ψ a‖ ^ 2) := by
  have hdiag :
      (cylinderSuperpositionDensityMatrix S₁ S₂ n₁ n₂ ψ).vonNeumannEntropy =
        ∑ p : (Σ a : K, S₁.Channel n₁ a × S₂.Channel n₂ a),
          Real.negMulLog (cylinderSuperpositionProb S₁ S₂ n₁ n₂ ψ p) :=
    Matrix.vonNeumannEntropy_diagonal (𝕜 := ℂ) (cylinderSuperpositionProb S₁ S₂ n₁ n₂ ψ)
  rw [hdiag, Fintype.sum_sigma]
  simp_rw [cylinderSuperpositionProb]
  rw [sum_negMulLog_indexed_mul
    (fun _ ↦ sq_nonneg _)
    (fun a ch ↦ (cylinderSectorChannelProb_pos S₁ S₂ n₁ n₂ a ch).le)
    (sum_cylinderSectorChannelProb S₁ S₂ hn₁ hn₂)]
  have hent :
      ∀ a : K,
        (cylinderSectorDensityMatrix S₁ S₂ n₁ n₂ a).vonNeumannEntropy =
          ∑ ch : S₁.Channel n₁ a × S₂.Channel n₂ a,
            Real.negMulLog (cylinderSectorChannelProb S₁ S₂ n₁ n₂ a ch) := fun a ↦ by
    rw [cylinderSectorDensityMatrix_def]
    exact Matrix.vonNeumannEntropy_diagonal (𝕜 := ℂ) (cylinderSectorChannelProb S₁ S₂ n₁ n₂ a)
  simp_rw [hent]

end CylinderOpenEB

end Papers.arxiv_2311_17569

end

end
