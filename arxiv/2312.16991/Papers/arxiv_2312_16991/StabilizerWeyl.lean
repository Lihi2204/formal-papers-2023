module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.Defs
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Prime-Dimension Qudit Stabilizer Codes and Weyl Phase Space

Formalizes prime-dimension `n`-qudit Heisenberg–Weyl phase space `PhaseSpace d n`, the symplectic
inner product `symplecticForm`, isotropic subspaces `IsIsotropic`, symplectic complements
`symplecticPerp`, Heisenberg–Weyl displacement operators `weylOp` for all prime dimensions `d ≥ 2`,
coherent stabilizer group representations `stabilizerOp`, rank-`d^k` stabilizer code projectors
`stabilizerProj`, `StabilizerQECSystem` under stochastic Weyl noise, and generalized Knill–Laflamme
matrix elements and error-operator vanishing criteria. Replica traces and Carlson analytic
continuation are formalized downstream in `StabilizerReplica`. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.PhaseSpace`, `symplecticForm`, `symplecticBilin`, `IsIsotropic`,
  `symplecticPerp`, `LogicalSpace`, `SyndromeSpace`: prime-qudit symplectic phase space and
  dimension/cardinality duality (SI Eqs. S20, S24, S25, S27).
- `Papers.arxiv_2312_16991.singleWeylOp`, `weylOp`, `weylCocycle`: `n`-qudit Heisenberg–Weyl
  unitary operators, torsion `weylOp v ^ d = 1`, symplectic commutation, projective cocycle, and
  trace orthogonality (SI Eqs. S20–S23).
- `Papers.arxiv_2312_16991.stabilizerOp`, `stabPhase`, `stabilizerProj`, `stabilizerEncodeIso`,
  `StabilizerQECSystem`: coherent stabilizer group representation, rank-`d^k` code projector,
  orthonormal encoding isometry, `QECSystem` instantiation under stochastic Weyl noise, and
  generalized Knill–Laflamme matrix element formulas (Main Text Eq. 7, SI Eqs. S25–S32).

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eq. (7)
and Supplemental Information Secs. SII.A–SII.B (Eqs. S20–S32).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Symplectic Phase Space, Isotropic Subspaces, and Duality -/

/-- Classical phase space `(Fin n → ZMod d) × (Fin n → ZMod d)` of `n` qudits of local dimension
`d`, pairing momentum coordinates `v.1 = v_p` and position coordinates `v.2 = v_q` (SI Eq. S20). -/
abbrev PhaseSpace (d n : ℕ) : Type :=
  (Fin n → ZMod d) × (Fin n → ZMod d)

/-- Cardinality of `PhaseSpace d n` equals `d ^ (2 * n)` for nonzero `d`. -/
theorem card_phaseSpace (d n : ℕ) [NeZero d] :
    Fintype.card (PhaseSpace d n) = d ^ (2 * n) := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card d, Fintype.card_fin, ← pow_add, two_mul]

/-- Vector-space dimension of `PhaseSpace d n` over `ZMod d` equals `2 * n` for prime `d`. -/
theorem finrank_phaseSpace (d n : ℕ) [Fact d.Prime] :
    Module.finrank (ZMod d) (PhaseSpace d n) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]

/-- Symplectic inner product `[v, u] = ∑ i, (v_p i * u_q i - v_q i * u_p i)` on `PhaseSpace d n`
(SI Eq. S24). -/
def symplecticForm {d n : ℕ} (v u : PhaseSpace d n) : ZMod d :=
  ∑ i : Fin n, (v.1 i * u.2 i - v.2 i * u.1 i)

/-- Definitional expansion of `symplecticForm`. -/
theorem symplecticForm_def {d n : ℕ} (v u : PhaseSpace d n) :
    symplecticForm v u = ∑ i : Fin n, (v.1 i * u.2 i - v.2 i * u.1 i) := by rfl

/-- Alternating property `[v, v] = 0` of `symplecticForm`. -/
@[simp, grind =]
theorem symplecticForm_self {d n : ℕ} (v : PhaseSpace d n) :
    symplecticForm v v = 0 := by
  rw [symplecticForm_def]
  exact Finset.sum_eq_zero fun i _ ↦ by ring

/-- Skew-symmetry `[u, v] = -[v, u]` of `symplecticForm`. -/
theorem symplecticForm_comm {d n : ℕ} (v u : PhaseSpace d n) :
    symplecticForm u v = -symplecticForm v u := by
  rw [symplecticForm_def, symplecticForm_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem symplecticForm_zero_left {d n : ℕ} (u : PhaseSpace d n) :
    symplecticForm 0 u = 0 := by
  simp [symplecticForm_def]

@[simp]
theorem symplecticForm_zero_right {d n : ℕ} (v : PhaseSpace d n) :
    symplecticForm v 0 = 0 := by
  simp [symplecticForm_def]

/-- Left additivity `[v₁ + v₂, u] = [v₁, u] + [v₂, u]`. -/
theorem symplecticForm_add_left {d n : ℕ} (v₁ v₂ u : PhaseSpace d n) :
    symplecticForm (v₁ + v₂) u = symplecticForm v₁ u + symplecticForm v₂ u := by
  rw [symplecticForm_def, symplecticForm_def, symplecticForm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

/-- Right additivity `[v, u₁ + u₂] = [v, u₁] + [v, u₂]`. -/
theorem symplecticForm_add_right {d n : ℕ} (v u₁ u₂ : PhaseSpace d n) :
    symplecticForm v (u₁ + u₂) = symplecticForm v u₁ + symplecticForm v u₂ := by
  rw [symplecticForm_def, symplecticForm_def, symplecticForm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

/-- Left negation `[-v, u] = -[v, u]`. -/
@[simp]
theorem symplecticForm_neg_left {d n : ℕ} (v u : PhaseSpace d n) :
    symplecticForm (-v) u = -symplecticForm v u := by
  rw [symplecticForm_def, symplecticForm_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]; ring

/-- Right negation `[v, -u] = -[v, u]`. -/
@[simp]
theorem symplecticForm_neg_right {d n : ℕ} (v u : PhaseSpace d n) :
    symplecticForm v (-u) = -symplecticForm v u := by
  rw [symplecticForm_def, symplecticForm_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]; ring

/-- Left subtraction `[v₁ - v₂, u] = [v₁, u] - [v₂, u]`. -/
theorem symplecticForm_sub_left {d n : ℕ} (v₁ v₂ u : PhaseSpace d n) :
    symplecticForm (v₁ - v₂) u = symplecticForm v₁ u - symplecticForm v₂ u := by
  rw [sub_eq_add_neg, symplecticForm_add_left, symplecticForm_neg_left, sub_eq_add_neg]

/-- Right subtraction `[v, u₁ - u₂] = [v, u₁] - [v, u₂]`. -/
theorem symplecticForm_sub_right {d n : ℕ} (v u₁ u₂ : PhaseSpace d n) :
    symplecticForm v (u₁ - u₂) = symplecticForm v u₁ - symplecticForm v u₂ := by
  rw [sub_eq_add_neg, symplecticForm_add_right, symplecticForm_neg_right, sub_eq_add_neg]

/-- Left `ZMod d`-linearity `[c • v, u] = c * [v, u]`. -/
theorem symplecticForm_smul_left {d n : ℕ} (c : ZMod d) (v u : PhaseSpace d n) :
    symplecticForm (c • v) u = c * symplecticForm v u := by
  rw [symplecticForm_def, symplecticForm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

/-- Right `ZMod d`-linearity `[v, c • u] = c * [v, u]`. -/
theorem symplecticForm_smul_right {d n : ℕ} (c : ZMod d) (v u : PhaseSpace d n) :
    symplecticForm v (c • u) = c * symplecticForm v u := by
  rw [symplecticForm_def, symplecticForm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

/-- The symplectic inner product packaged as a `ZMod d`-bilinear form on `PhaseSpace d n`. -/
def symplecticBilin (d n : ℕ) : LinearMap.BilinForm (ZMod d) (PhaseSpace d n) :=
  LinearMap.mk₂ (ZMod d) symplecticForm
    symplecticForm_add_left symplecticForm_smul_left
    symplecticForm_add_right symplecticForm_smul_right

/-- Definitional evaluation of `symplecticBilin`. -/
@[simp, grind =]
theorem symplecticBilin_apply {d n : ℕ} (v u : PhaseSpace d n) :
    symplecticBilin d n v u = symplecticForm v u := by rfl

/-- Nondegeneracy of `symplecticForm`: `(∀ u, [v, u] = 0) ↔ v = 0`. -/
theorem forall_symplecticForm_eq_zero_iff {d n : ℕ} (v : PhaseSpace d n) :
    (∀ u : PhaseSpace d n, symplecticForm v u = 0) ↔ v = 0 := by
  refine ⟨fun h ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), fun hv u ↦ ?_⟩
  · have hi := h (0, Pi.single i 1)
    rw [symplecticForm_def, Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi'; exact (hi' (Finset.mem_univ _)).elim
  · have hi := h (Pi.single i (-1), 0)
    rw [symplecticForm_def, Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi'; exact (hi' (Finset.mem_univ _)).elim
  · rw [hv, symplecticForm_zero_left]

/-- A `ZMod d`-submodule `M` of `PhaseSpace d n` is isotropic if `[m₁, m₂] = 0` for all
`m₁, m₂ ∈ M` (SI Eq. S25). -/
def IsIsotropic {d n : ℕ} (M : Submodule (ZMod d) (PhaseSpace d n)) : Prop :=
  ∀ m₁ ∈ M, ∀ m₂ ∈ M, symplecticForm m₁ m₂ = 0

/-- Definitional expansion of `IsIsotropic`. -/
theorem isIsotropic_def {d n : ℕ} (M : Submodule (ZMod d) (PhaseSpace d n)) :
    IsIsotropic M = ∀ m₁ ∈ M, ∀ m₂ ∈ M, symplecticForm m₁ m₂ = 0 := by rfl

/-- Logical equivalence unfolding `IsIsotropic`. -/
@[simp, grind =]
theorem isIsotropic_iff {d n : ℕ} {M : Submodule (ZMod d) (PhaseSpace d n)} :
    IsIsotropic M ↔ ∀ m₁ ∈ M, ∀ m₂ ∈ M, symplecticForm m₁ m₂ = 0 := by rfl

/-- Symplectic complement `M⊥ = {v ∈ V | ∀ m ∈ M, [m, v] = 0}` of a submodule `M` (SI Eq. S27). -/
def symplecticPerp {d n : ℕ}
    (M : Submodule (ZMod d) (PhaseSpace d n)) : Submodule (ZMod d) (PhaseSpace d n) where
  carrier := {v | ∀ m ∈ M, symplecticForm m v = 0}
  zero_mem' m _ := symplecticForm_zero_right m
  add_mem' {u₁ u₂} hu₁ hu₂ m hm := by rw [symplecticForm_add_right, hu₁ m hm, hu₂ m hm, add_zero]
  smul_mem' c {u} hu m hm := by rw [symplecticForm_smul_right, hu m hm, mul_zero]

/-- Membership characterization for `symplecticPerp`. -/
@[simp, grind =]
theorem mem_symplecticPerp {d n : ℕ} {M : Submodule (ZMod d) (PhaseSpace d n)}
    {v : PhaseSpace d n} :
    v ∈ symplecticPerp M ↔ ∀ m ∈ M, symplecticForm m v = 0 := by rfl

/-- Skew-symmetric membership characterization `v ∈ M⊥ ↔ ∀ m ∈ M, [v, m] = 0`. -/
theorem mem_symplecticPerp_iff_right {d n : ℕ} {M : Submodule (ZMod d) (PhaseSpace d n)}
    {v : PhaseSpace d n} :
    v ∈ symplecticPerp M ↔ ∀ m ∈ M, symplecticForm v m = 0 :=
  ⟨fun hv m hm ↦ by rw [symplecticForm_comm, hv m hm, neg_zero],
   fun hv m hm ↦ by rw [symplecticForm_comm, hv m hm, neg_zero]⟩

/-- A submodule `M` is isotropic iff `M ≤ symplecticPerp M`. -/
theorem isIsotropic_iff_le_symplecticPerp {d n : ℕ}
    (M : Submodule (ZMod d) (PhaseSpace d n)) :
    IsIsotropic M ↔ M ≤ symplecticPerp M :=
  ⟨fun h _ hv m hm ↦ h m hm _ hv, fun h m₁ hm₁ _ hm₂ ↦ h hm₂ m₁ hm₁⟩

/-- Inclusion `M ≤ symplecticPerp (symplecticPerp M)` holds unconditionally. -/
theorem le_symplecticPerp_symplecticPerp {d n : ℕ}
    (M : Submodule (ZMod d) (PhaseSpace d n)) :
    M ≤ symplecticPerp (symplecticPerp M) := fun m hm v hv ↦ by
  rw [symplecticForm_comm, hv m hm, neg_zero]

/-- Dimension duality `finrank M + finrank M⊥ = 2 * n` over `ZMod d` for prime `d`. -/
theorem finrank_add_finrank_symplecticPerp {d n : ℕ} [Fact d.Prime]
    (M : Submodule (ZMod d) (PhaseSpace d n)) :
    Module.finrank (ZMod d) M + Module.finrank (ZMod d) (symplecticPerp M) = 2 * n := by
  let ψ : PhaseSpace d n →ₗ[ZMod d] Module.Dual (ZMod d) (PhaseSpace d n) :=
    (symplecticBilin d n).flip
  have hψ_ker : LinearMap.ker ψ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    exact (forall_symplecticForm_eq_zero_iff v).mp fun u ↦ by
      have hu := LinearMap.congr_fun hv u
      have hflip : ψ v u = symplecticForm u v := rfl
      rw [hflip, LinearMap.zero_apply, symplecticForm_comm, neg_eq_zero] at hu
      exact hu
  have hψ_surj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψ_ker, finrank_bot, add_zero] at hrn
    rw [hrn, Subspace.dual_finrank_eq]
  let res : Module.Dual (ZMod d) (PhaseSpace d n) →ₗ[ZMod d] Module.Dual (ZMod d) M :=
    LinearMap.lcomp (ZMod d) (ZMod d) M.subtype
  have hres_surj : Function.Surjective res := fun f ↦ by
    obtain ⟨g, hg⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
    refine ⟨f ∘ₗ g, LinearMap.ext fun m ↦ ?_⟩
    simpa [res] using congrArg f (LinearMap.congr_fun hg m)
  let φ : PhaseSpace d n →ₗ[ZMod d] Module.Dual (ZMod d) M := res ∘ₗ ψ
  have hφ_surj : Function.Surjective φ := hres_surj.comp hψ_surj
  have hker : LinearMap.ker φ = symplecticPerp M := by
    ext v
    rw [LinearMap.mem_ker, mem_symplecticPerp, LinearMap.ext_iff]
    exact ⟨fun hv m hm ↦ hv ⟨m, hm⟩, fun hv ⟨m, hm⟩ ↦ hv m hm⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq, hker,
    finrank_phaseSpace] at hrn
  exact hrn

/-- Symplectic biduality `(M⊥)⊥ = M` over `ZMod d` for prime `d`. -/
@[simp]
theorem symplecticPerp_symplecticPerp {d n : ℕ} [Fact d.Prime]
    (M : Submodule (ZMod d) (PhaseSpace d n)) :
    symplecticPerp (symplecticPerp M) = M := by
  refine (Submodule.eq_of_le_of_finrank_eq (le_symplecticPerp_symplecticPerp M) ?_).symm
  have h1 := finrank_add_finrank_symplecticPerp M
  have h2 := finrank_add_finrank_symplecticPerp (symplecticPerp M)
  omega

/-- Every isotropic subspace `M` of `PhaseSpace d n` has `finrank M ≤ n` for prime `d`. -/
theorem IsIsotropic.finrank_le {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    Module.finrank (ZMod d) M ≤ n := by
  have hle := Submodule.finrank_mono ((isIsotropic_iff_le_symplecticPerp M).mp hM)
  have hsum := finrank_add_finrank_symplecticPerp M
  omega

/-- Cardinality of a `ZMod d`-submodule `M` equals `d ^ finrank M` for prime `d`. -/
theorem card_submodule_phaseSpace {d n : ℕ} [Fact d.Prime]
    (M : Submodule (ZMod d) (PhaseSpace d n)) [Fintype M] :
    Fintype.card M = d ^ Module.finrank (ZMod d) M := by
  rw [Module.card_eq_pow_finrank (K := ZMod d), ZMod.card d]

/-- Cardinality of `symplecticPerp M` equals `d ^ (n + (n - finrank M))` for isotropic `M`. -/
theorem IsIsotropic.card_symplecticPerp {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M)
    [Fintype (symplecticPerp M)] :
    Fintype.card (symplecticPerp M) = d ^ (n + (n - Module.finrank (ZMod d) M)) := by
  have hsum := finrank_add_finrank_symplecticPerp M
  have hle := hM.finrank_le
  rw [card_submodule_phaseSpace (symplecticPerp M)]
  congr 1
  omega

/-- Quotient space `L = M⊥ / M` of logical Weyl equivalence classes (SI Sec. SII.A). -/
abbrev LogicalSpace {d n : ℕ} (M : Submodule (ZMod d) (PhaseSpace d n)) : Type :=
  symplecticPerp M ⧸ M.comap (symplecticPerp M).subtype

/-- Quotient space `S = V / M⊥` of error syndromes (SI Sec. SII.C). -/
abbrev SyndromeSpace {d n : ℕ} (M : Submodule (ZMod d) (PhaseSpace d n)) : Type :=
  PhaseSpace d n ⧸ symplecticPerp M

/-- Cardinality of `LogicalSpace M` equals `(d ^ (n - finrank M)) ^ 2` for isotropic `M`. -/
theorem IsIsotropic.card_logicalSpace {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M)
    [Fintype (LogicalSpace M)] :
    Fintype.card (LogicalSpace M) = (d ^ (n - Module.finrank (ZMod d) M)) ^ 2 := by
  classical
  have hle : M ≤ symplecticPerp M := (isIsotropic_iff_le_symplecticPerp M).mp hM
  let inc : M ≃ₗ[ZMod d] M.comap (symplecticPerp M).subtype :=
    { toFun := fun m ↦ ⟨⟨m.1, hle m.2⟩, m.2⟩
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcard_comap : Fintype.card (M.comap (symplecticPerp M).subtype) =
      d ^ Module.finrank (ZMod d) M := by
    rw [← Fintype.card_congr inc.toEquiv, card_submodule_phaseSpace]
  have hquot := Submodule.card_eq_card_quotient_mul_card (M.comap (symplecticPerp M).subtype)
  simp only [Nat.card_eq_fintype_card] at hquot
  rw [hM.card_symplecticPerp, hcard_comap] at hquot
  have hd_pos : 0 < d ^ Module.finrank (ZMod d) M :=
    Nat.pow_pos (Fact.out : d.Prime).pos
  have hpow : d ^ (n + (n - Module.finrank (ZMod d) M)) =
      d ^ Module.finrank (ZMod d) M * (d ^ (n - Module.finrank (ZMod d) M)) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have := hM.finrank_le
    omega
  rw [hpow] at hquot
  convert Nat.eq_of_mul_eq_mul_left hd_pos hquot.symm

/-- Cardinality of `SyndromeSpace M` equals `d ^ finrank M` for prime `d`. -/
theorem card_syndromeSpace {d n : ℕ} [Fact d.Prime]
    (M : Submodule (ZMod d) (PhaseSpace d n)) [Fintype (SyndromeSpace M)] :
    Fintype.card (SyndromeSpace M) = d ^ Module.finrank (ZMod d) M := by
  classical
  have hquot := Submodule.card_eq_card_quotient_mul_card (symplecticPerp M)
  simp only [Nat.card_eq_fintype_card] at hquot
  rw [card_phaseSpace, card_submodule_phaseSpace] at hquot
  have hsum := finrank_add_finrank_symplecticPerp M
  have hpow : d ^ (2 * n) =
      d ^ Module.finrank (ZMod d) (symplecticPerp M) * d ^ Module.finrank (ZMod d) M := by
    rw [← pow_add, add_comm, hsum]
  rw [hpow] at hquot
  convert Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (Fact.out : d.Prime).pos) hquot.symm

/-! ### Section 2: Heisenberg–Weyl Operators for All Primes `d ≥ 2` -/

private def singleWeylPhase {d : ℕ} (vp vq : ZMod d) : ℂ :=
  if d = 2 then Complex.I ^ (-(vp.val * vq.val : ℤ))
  else WeylHeisenberg.rootOfUnity (-((2 : ZMod d)⁻¹ * vp * vq))

private lemma singleWeylPhase_zero {d : ℕ} :
    singleWeylPhase (0 : ZMod d) 0 = 1 := by
  simp [singleWeylPhase]

private lemma norm_rootOfUnity {N : ℕ} (a : ZMod N) :
    ‖WeylHeisenberg.rootOfUnity a‖ = 1 := by
  rw [WeylHeisenberg.rootOfUnity_def]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma norm_singleWeylPhase {d : ℕ} (vp vq : ZMod d) :
    ‖singleWeylPhase vp vq‖ = 1 := by
  simp only [singleWeylPhase]
  split_ifs with hd
  · rw [norm_zpow, Complex.norm_I, one_zpow]
  · exact norm_rootOfUnity _

private lemma star_mul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma mul_star_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]
  exact star_mul_of_norm_eq_one hz

private def rawWeyl {d : ℕ} [NeZero d] (vp vq : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.quditPhase d ^ vp.val * Matrix.quditShift d ^ vq.val

private lemma rawWeyl_eq_weylHeisenberg {d : ℕ} [NeZero d] (vp vq : ZMod d) :
    rawWeyl vp vq = WeylHeisenberg.rootOfUnity (vq * vp) • Matrix.weylHeisenberg vq vp := by
  have hp : Matrix.quditPhase d ^ vp.val = Matrix.weylHeisenberg (0 : ZMod d) vp := by
    rw [Matrix.weylHeisenberg_def, ZMod.val_zero, pow_zero, Matrix.one_mul]
  have hq : Matrix.quditShift d ^ vq.val = Matrix.weylHeisenberg vq (0 : ZMod d) := by
    rw [Matrix.weylHeisenberg_def, ZMod.val_zero, pow_zero, Matrix.mul_one]
  rw [rawWeyl, hp, hq, Matrix.weylHeisenberg_mul, zero_add, add_zero]

private lemma rawWeyl_zero_zero {d : ℕ} [NeZero d] :
    rawWeyl (0 : ZMod d) 0 = 1 := by
  simp [rawWeyl_eq_weylHeisenberg]

private lemma rawWeyl_mul {d : ℕ} [NeZero d] (a₁ b₁ a₂ b₂ : ZMod d) :
    rawWeyl a₁ b₁ * rawWeyl a₂ b₂ =
      WeylHeisenberg.rootOfUnity (-(b₁ * a₂)) • rawWeyl (a₁ + a₂) (b₁ + b₂) := by
  rw [rawWeyl_eq_weylHeisenberg a₁ b₁, rawWeyl_eq_weylHeisenberg a₂ b₂,
    rawWeyl_eq_weylHeisenberg (a₁ + a₂) (b₁ + b₂), smul_mul_assoc, mul_smul_comm,
    Matrix.weylHeisenberg_mul, smul_smul, smul_smul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add,
    ← WeylHeisenberg.rootOfUnity_add]
  congr 2
  ring

private lemma rawWeyl_conjTranspose {d : ℕ} [NeZero d] (a b : ZMod d) :
    (rawWeyl a b)ᴴ = WeylHeisenberg.rootOfUnity (-(b * a)) • rawWeyl (-a) (-b) := by
  rw [rawWeyl_eq_weylHeisenberg a b, rawWeyl_eq_weylHeisenberg (-a) (-b),
    Matrix.conjTranspose_smul, Matrix.weylHeisenberg_conjTranspose,
    WeylHeisenberg.rootOfUnity_star, smul_smul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
  congr 2
  ring

private lemma trace_rawWeyl {d : ℕ} [NeZero d] (a b : ZMod d) :
    (rawWeyl a b).trace = if a = 0 ∧ b = 0 then (d : ℂ) else 0 := by
  rw [rawWeyl_eq_weylHeisenberg, Matrix.trace_smul, Matrix.trace_weylHeisenberg, smul_eq_mul]
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(b = 0 ∧ a = 0) := fun ⟨hb, ha⟩ ↦ h ⟨ha, hb⟩
    simp [h, h']

/-- Single-qudit Heisenberg–Weyl operator `T(v_p, v_q)` on `ZMod d`, equal to
`I^{-(v_p v_q)} Z^{v_p} X^{v_q}` for `d = 2` (Hermitian Pauli matrices `{I, Z, X, Y}`) and
`ω^{-(1/2) v_p v_q} Z^{v_p} X^{v_q}` for `d ≠ 2` (SI Eq. S20). -/
def singleWeylOp {d : ℕ} [NeZero d] (vp vq : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  if d = 2 then
    (Complex.I ^ (-(vp.val * vq.val : ℤ))) •
      (Matrix.quditPhase d ^ vp.val * Matrix.quditShift d ^ vq.val)
  else
    WeylHeisenberg.rootOfUnity (-((2 : ZMod d)⁻¹ * vp * vq)) •
      (Matrix.quditPhase d ^ vp.val * Matrix.quditShift d ^ vq.val)

/-- Definitional expansion of `singleWeylOp`. -/
theorem singleWeylOp_def {d : ℕ} [NeZero d] (vp vq : ZMod d) :
    singleWeylOp vp vq =
      if d = 2 then
        (Complex.I ^ (-(vp.val * vq.val : ℤ))) •
          (Matrix.quditPhase d ^ vp.val * Matrix.quditShift d ^ vq.val)
      else
        WeylHeisenberg.rootOfUnity (-((2 : ZMod d)⁻¹ * vp * vq)) •
          (Matrix.quditPhase d ^ vp.val * Matrix.quditShift d ^ vq.val) := by
  rfl

private lemma singleWeylOp_eq_phase_smul {d : ℕ} [NeZero d] (vp vq : ZMod d) :
    singleWeylOp vp vq = singleWeylPhase vp vq • rawWeyl vp vq := by
  rw [singleWeylOp_def, singleWeylPhase, rawWeyl]
  split_ifs <;> rfl

/-- At `(0, 0)`, `singleWeylOp` is the identity matrix. -/
@[simp, grind =]
theorem singleWeylOp_zero_zero {d : ℕ} [NeZero d] :
    singleWeylOp (0 : ZMod d) 0 = 1 := by
  rw [singleWeylOp_eq_phase_smul, singleWeylPhase_zero, rawWeyl_zero_zero, one_smul]

private lemma two_ne_zero_zmod {d : ℕ} [Fact d.Prime] (hd : d ≠ 2) : (2 : ZMod d) ≠ 0 := by
  intro h2
  have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h2
  have hp : d.Prime := Fact.out
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
  · exact hp.ne_one rfl
  · exact hd rfl

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma star_singleWeylPhase_mul {d : ℕ} [Fact d.Prime] (a b : ZMod d) :
    star (singleWeylPhase a b) * WeylHeisenberg.rootOfUnity (-(b * a)) =
      singleWeylPhase (-a) (-b) := by
  by_cases hd : d = 2
  · subst hd
    rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
    · simp [singleWeylPhase]
    · simp [singleWeylPhase]
    · simp [singleWeylPhase]
    · have h1 : -((1 : ZMod 2) * 1) = (1 : ZMod 2) := rfl
      have hneg : -(1 : ZMod 2) = 1 := rfl
      have hval : (1 : ZMod 2).val = 1 := rfl
      simp only [singleWeylPhase, ↓reduceIte, h1, hneg, hval]
      have hroot : WeylHeisenberg.rootOfUnity (1 : ZMod 2) = -1 := by
        rw [WeylHeisenberg.rootOfUnity_def, hval]
        have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
            (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [hexp, Complex.exp_pi_mul_I]
      rw [hroot]
      norm_num [RCLike.star_def, Complex.inv_I]
  · have h2 : (2 : ZMod d) ≠ 0 := two_ne_zero_zmod hd
    simp only [singleWeylPhase, hd, ↓reduceIte, WeylHeisenberg.rootOfUnity_star,
      ← WeylHeisenberg.rootOfUnity_add]
    congr 1
    have h2inv : (2 : ZMod d) * (2 : ZMod d)⁻¹ = 1 := mul_inv_cancel₀ h2
    calc
      - -((2 : ZMod d)⁻¹ * a * b) + -(b * a)
          = (2 : ZMod d)⁻¹ * a * b - ((2 : ZMod d) * (2 : ZMod d)⁻¹) * (a * b) := by
            rw [h2inv]; ring
      _ = -((2 : ZMod d)⁻¹ * (-a) * (-b)) := by ring

/-- Conjugate transpose `(singleWeylOp vp vq)ᴴ = singleWeylOp (-vp) (-vq)` for all primes `d`. -/
@[simp]
theorem singleWeylOp_conjTranspose {d : ℕ} [Fact d.Prime] (vp vq : ZMod d) :
    (singleWeylOp vp vq)ᴴ = singleWeylOp (-vp) (-vq) := by
  rw [singleWeylOp_eq_phase_smul, singleWeylOp_eq_phase_smul, Matrix.conjTranspose_smul,
    rawWeyl_conjTranspose, smul_smul, star_singleWeylPhase_mul]

private def singleWeylCocycle {d : ℕ} (a₁ b₁ a₂ b₂ : ZMod d) : ℂ :=
  singleWeylPhase a₁ b₁ * singleWeylPhase a₂ b₂ *
    star (singleWeylPhase (a₁ + a₂) (b₁ + b₂)) * WeylHeisenberg.rootOfUnity (-(b₁ * a₂))

private lemma norm_singleWeylCocycle {d : ℕ} (a₁ b₁ a₂ b₂ : ZMod d) :
    ‖singleWeylCocycle a₁ b₁ a₂ b₂‖ = 1 := by
  simp only [singleWeylCocycle, norm_mul, norm_star, norm_singleWeylPhase, norm_rootOfUnity,
    mul_one]

private lemma singleWeylCocycle_of_ne_two {d : ℕ} [Fact d.Prime] (hd : d ≠ 2)
    (a₁ b₁ a₂ b₂ : ZMod d) :
    singleWeylCocycle a₁ b₁ a₂ b₂ =
      WeylHeisenberg.rootOfUnity ((2 : ZMod d)⁻¹ * (a₁ * b₂ - b₁ * a₂)) := by
  have h2 : (2 : ZMod d) ≠ 0 := two_ne_zero_zmod hd
  have h2inv : (2 : ZMod d) * (2 : ZMod d)⁻¹ = 1 := mul_inv_cancel₀ h2
  simp only [singleWeylCocycle, singleWeylPhase, hd, ↓reduceIte,
    WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add]
  congr 1
  calc
    -((2 : ZMod d)⁻¹ * a₁ * b₁) + -((2 : ZMod d)⁻¹ * a₂ * b₂) +
        - -((2 : ZMod d)⁻¹ * (a₁ + a₂) * (b₁ + b₂)) + -(b₁ * a₂)
        = (2 : ZMod d)⁻¹ * (a₁ * b₂ + b₁ * a₂) -
            ((2 : ZMod d) * (2 : ZMod d)⁻¹) * (b₁ * a₂) := by
          rw [h2inv]; ring
    _ = (2 : ZMod d)⁻¹ * (a₁ * b₂ - b₁ * a₂) := by ring

private lemma singleWeylOp_mul {d : ℕ} [NeZero d] (a₁ b₁ a₂ b₂ : ZMod d) :
    singleWeylOp a₁ b₁ * singleWeylOp a₂ b₂ =
      singleWeylCocycle a₁ b₁ a₂ b₂ • singleWeylOp (a₁ + a₂) (b₁ + b₂) := by
  rw [singleWeylOp_eq_phase_smul a₁ b₁, singleWeylOp_eq_phase_smul a₂ b₂,
    singleWeylOp_eq_phase_smul (a₁ + a₂) (b₁ + b₂), smul_mul_assoc, mul_smul_comm,
    rawWeyl_mul, smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [singleWeylCocycle]
  calc
    singleWeylPhase a₁ b₁ * singleWeylPhase a₂ b₂ * WeylHeisenberg.rootOfUnity (-(b₁ * a₂))
        = singleWeylPhase a₁ b₁ * singleWeylPhase a₂ b₂ *
            (star (singleWeylPhase (a₁ + a₂) (b₁ + b₂)) *
              singleWeylPhase (a₁ + a₂) (b₁ + b₂)) *
            WeylHeisenberg.rootOfUnity (-(b₁ * a₂)) := by
          rw [star_mul_of_norm_eq_one (norm_singleWeylPhase _ _)]; ring
    _ = singleWeylPhase a₁ b₁ * singleWeylPhase a₂ b₂ *
          star (singleWeylPhase (a₁ + a₂) (b₁ + b₂)) *
          WeylHeisenberg.rootOfUnity (-(b₁ * a₂)) *
          singleWeylPhase (a₁ + a₂) (b₁ + b₂) := by ring

private lemma singleWeylOp_mul_comm {d : ℕ} [NeZero d] (a₁ b₁ a₂ b₂ : ZMod d) :
    singleWeylOp a₁ b₁ * singleWeylOp a₂ b₂ =
      WeylHeisenberg.rootOfUnity (a₁ * b₂ - b₁ * a₂) •
        (singleWeylOp a₂ b₂ * singleWeylOp a₁ b₁) := by
  rw [singleWeylOp_eq_phase_smul a₁ b₁, singleWeylOp_eq_phase_smul a₂ b₂]
  simp only [smul_mul_assoc, mul_smul_comm, rawWeyl_mul, smul_smul, add_comm a₂ a₁,
    add_comm b₂ b₁]
  congr 1
  have hroot : WeylHeisenberg.rootOfUnity (-(b₁ * a₂)) =
      WeylHeisenberg.rootOfUnity (a₁ * b₂ - b₁ * a₂ + -(b₂ * a₁)) := by
    congr 1; ring
  rw [hroot, WeylHeisenberg.rootOfUnity_add]
  ring

private lemma singleWeylOp_conjTranspose_mul_self {d : ℕ} [NeZero d] (vp vq : ZMod d) :
    (singleWeylOp vp vq)ᴴ * singleWeylOp vp vq = 1 := by
  rw [singleWeylOp_eq_phase_smul, rawWeyl_eq_weylHeisenberg, smul_smul,
    Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
    Matrix.weylHeisenberg_conjTranspose_mul_self, smul_smul]
  have hnorm : ‖singleWeylPhase vp vq * WeylHeisenberg.rootOfUnity (vq * vp)‖ = 1 := by
    rw [norm_mul, norm_singleWeylPhase, norm_rootOfUnity, mul_one]
  rw [star_mul_of_norm_eq_one hnorm, one_smul]

private lemma singleWeylOp_mul_conjTranspose_self {d : ℕ} [NeZero d] (vp vq : ZMod d) :
    singleWeylOp vp vq * (singleWeylOp vp vq)ᴴ = 1 := by
  rw [singleWeylOp_eq_phase_smul, rawWeyl_eq_weylHeisenberg, smul_smul,
    Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
    Matrix.weylHeisenberg_mul_conjTranspose_self, smul_smul]
  have hnorm : ‖singleWeylPhase vp vq * WeylHeisenberg.rootOfUnity (vq * vp)‖ = 1 := by
    rw [norm_mul, norm_singleWeylPhase, norm_rootOfUnity, mul_one]
  rw [mul_star_of_norm_eq_one hnorm, one_smul]

private lemma singleWeylOp_pow_of_ne_two {d : ℕ} [Fact d.Prime] (hd : d ≠ 2)
    (vp vq : ZMod d) (k : ℕ) :
    singleWeylOp vp vq ^ k = singleWeylOp ((k : ZMod d) * vp) ((k : ZMod d) * vq) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, singleWeylOp_mul, singleWeylCocycle_of_ne_two hd]
    have h0 : (2 : ZMod d)⁻¹ * (((k : ZMod d) * vp) * vq - ((k : ZMod d) * vq) * vp) = 0 := by
      ring
    rw [h0, WeylHeisenberg.rootOfUnity_zero, one_smul]
    congr 1 <;> (push_cast; ring)

/-- Every single-qudit Weyl operator satisfies `singleWeylOp vp vq ^ d = 1` for prime `d`. -/
@[simp]
theorem singleWeylOp_pow_self {d : ℕ} [Fact d.Prime] (vp vq : ZMod d) :
    singleWeylOp vp vq ^ d = 1 := by
  by_cases hd : d = 2
  · subst hd
    have hneg : ∀ x : ZMod 2, -x = x := fun x ↦ by
      rcases zmod_two_cases x with rfl | rfl <;> rfl
    have hconj : (singleWeylOp vp vq)ᴴ = singleWeylOp vp vq := by
      rw [singleWeylOp_conjTranspose, hneg, hneg]
    calc
      singleWeylOp vp vq ^ 2 = (singleWeylOp vp vq)ᴴ * singleWeylOp vp vq := by
        rw [sq, hconj]
      _ = 1 := singleWeylOp_conjTranspose_mul_self vp vq
  · rw [singleWeylOp_pow_of_ne_two hd, CharP.cast_eq_zero, zero_mul, zero_mul,
      singleWeylOp_zero_zero]

private lemma trace_singleWeylOp {d : ℕ} [NeZero d] (vp vq : ZMod d) :
    (singleWeylOp vp vq).trace = if vp = 0 ∧ vq = 0 then (d : ℂ) else 0 := by
  rw [singleWeylOp_eq_phase_smul, Matrix.trace_smul, trace_rawWeyl, smul_eq_mul]
  by_cases h : vp = 0 ∧ vq = 0
  · rcases h with ⟨rfl, rfl⟩; simp [singleWeylPhase_zero]
  · simp [h]

/-- `n`-qudit Heisenberg–Weyl displacement operator `T(v) = ⨂ i, singleWeylOp (v_p i) (v_q i)`
on `Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ` (SI Eqs. S20–S22). -/
def weylOp {d n : ℕ} [NeZero d] (v : PhaseSpace d n) :
    Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  Matrix.piKronecker fun i : Fin n ↦ singleWeylOp (v.1 i) (v.2 i)

/-- Definitional expansion of `weylOp`. -/
theorem weylOp_def {d n : ℕ} [NeZero d] (v : PhaseSpace d n) :
    weylOp v = Matrix.piKronecker fun i : Fin n ↦ singleWeylOp (v.1 i) (v.2 i) := by rfl

/-- Projective 2-cocycle `weylCocycle v u` in
`weylOp v * weylOp u = weylCocycle v u • weylOp (v + u)` (SI Eq. S23). -/
def weylCocycle {d n : ℕ} (v u : PhaseSpace d n) : ℂ :=
  ∏ i : Fin n, singleWeylCocycle (v.1 i) (v.2 i) (u.1 i) (u.2 i)

/-- Unit-modulus property `‖weylCocycle v u‖ = 1`. -/
@[simp]
theorem norm_weylCocycle {d n : ℕ} (v u : PhaseSpace d n) :
    ‖weylCocycle v u‖ = 1 := by
  rw [weylCocycle, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ norm_singleWeylCocycle _ _ _ _

/-- `weylCocycle v u` is always nonzero. -/
theorem weylCocycle_ne_zero {d n : ℕ} (v u : PhaseSpace d n) :
    weylCocycle v u ≠ 0 := by
  intro h
  have := norm_weylCocycle v u
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- For odd primes (`d ≠ 2`), `weylCocycle v u = ω^{(1/2)[v, u]}` verbatim (SI Eq. S23). -/
theorem weylCocycle_of_ne_two {d n : ℕ} [Fact d.Prime] (hd : d ≠ 2) (v u : PhaseSpace d n) :
    weylCocycle v u = WeylHeisenberg.rootOfUnity ((2 : ZMod d)⁻¹ * symplecticForm v u) := by
  rw [weylCocycle]
  simp_rw [singleWeylCocycle_of_ne_two hd]
  rw [WeylHeisenberg.rootOfUnity_prod, ← Finset.mul_sum, ← symplecticForm_def]

private lemma piKronecker_smul {ι : Type*} [Fintype ι] {α : ι → Type*}
    (c : ι → ℂ) (M : ∀ i, Matrix (α i) (α i) ℂ) :
    Matrix.piKronecker (fun i ↦ c i • M i) = (∏ i, c i) • Matrix.piKronecker M := by
  ext σ τ
  simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]

private lemma piKronecker_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : ∀ i, Matrix (α i) (α i) ℂ) (k : ℕ) :
    Matrix.piKronecker M ^ k = Matrix.piKronecker (fun i ↦ M i ^ k) := by
  induction k with
  | zero => simp [Matrix.piKronecker_one]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.piKronecker_mul]
    rfl

/-- At `0`, `weylOp 0 = 1`. -/
@[simp, grind =]
theorem weylOp_zero {d n : ℕ} [NeZero d] :
    weylOp (0 : PhaseSpace d n) = 1 := by
  rw [weylOp_def]
  simp [Matrix.piKronecker_one]

/-- Conjugate transpose `(weylOp v)ᴴ = weylOp (-v)` for all primes `d`. -/
@[simp]
theorem weylOp_conjTranspose {d n : ℕ} [Fact d.Prime] (v : PhaseSpace d n) :
    (weylOp v)ᴴ = weylOp (-v) := by
  rw [weylOp_def, weylOp_def, Matrix.piKronecker_conjTranspose]
  congr 1
  funext i
  exact singleWeylOp_conjTranspose (v.1 i) (v.2 i)

/-- Left unitarity `(weylOp v)ᴴ * weylOp v = 1`. -/
@[simp]
theorem weylOp_conjTranspose_mul_self {d n : ℕ} [NeZero d] (v : PhaseSpace d n) :
    (weylOp v)ᴴ * weylOp v = 1 := by
  rw [weylOp_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  simp [singleWeylOp_conjTranspose_mul_self, Matrix.piKronecker_one]

/-- Right unitarity `weylOp v * (weylOp v)ᴴ = 1`. -/
@[simp]
theorem weylOp_mul_conjTranspose_self {d n : ℕ} [NeZero d] (v : PhaseSpace d n) :
    weylOp v * (weylOp v)ᴴ = 1 := by
  rw [weylOp_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  simp [singleWeylOp_mul_conjTranspose_self, Matrix.piKronecker_one]

/-- Every `n`-qudit Heisenberg–Weyl operator is unitary. -/
theorem weylOp_mem_unitaryGroup {d n : ℕ} [NeZero d] (v : PhaseSpace d n) :
    weylOp v ∈ Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (weylOp_mul_conjTranspose_self v)

/-- Torsion law `weylOp v ^ d = 1` for all primes `d`. -/
@[simp]
theorem weylOp_pow_self {d n : ℕ} [Fact d.Prime] (v : PhaseSpace d n) :
    weylOp v ^ d = 1 := by
  rw [weylOp_def, piKronecker_pow]
  simp [Matrix.piKronecker_one]

/-- Projective multiplication law `weylOp v * weylOp u = weylCocycle v u • weylOp (v + u)`
(SI Eq. S23). -/
theorem weylOp_mul {d n : ℕ} [NeZero d] (v u : PhaseSpace d n) :
    weylOp v * weylOp u = weylCocycle v u • weylOp (v + u) := by
  rw [weylOp_def, weylOp_def, Matrix.piKronecker_mul]
  simp_rw [singleWeylOp_mul]
  rw [piKronecker_smul, ← weylCocycle]
  rfl

/-- Exact symplectic commutation relation
`weylOp v * weylOp u = rootOfUnity (symplecticForm v u) • (weylOp u * weylOp v)` (SI Eq. S23). -/
theorem weylOp_mul_comm {d n : ℕ} [NeZero d] (v u : PhaseSpace d n) :
    weylOp v * weylOp u =
      WeylHeisenberg.rootOfUnity (symplecticForm v u) • (weylOp u * weylOp v) := by
  rw [weylOp_def, weylOp_def, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  have hfun : (fun i : Fin n ↦ singleWeylOp (v.1 i) (v.2 i) * singleWeylOp (u.1 i) (u.2 i)) =
      fun i : Fin n ↦ WeylHeisenberg.rootOfUnity (v.1 i * u.2 i - v.2 i * u.1 i) •
        (singleWeylOp (u.1 i) (u.2 i) * singleWeylOp (v.1 i) (v.2 i)) :=
    funext fun i ↦ singleWeylOp_mul_comm (v.1 i) (v.2 i) (u.1 i) (u.2 i)
  rw [hfun, piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, ← symplecticForm_def]

/-- For odd primes (`d ≠ 2`), powers of `weylOp v` have zero projective phase:
`weylOp v ^ k = weylOp ((k : ZMod d) • v)`. -/
theorem weylOp_pow_of_ne_two {d n : ℕ} [Fact d.Prime] (hd : d ≠ 2)
    (v : PhaseSpace d n) (k : ℕ) :
    weylOp v ^ k = weylOp ((k : ZMod d) • v) := by
  rw [weylOp_def, weylOp_def, piKronecker_pow]
  congr 1
  funext i
  exact singleWeylOp_pow_of_ne_two hd (v.1 i) (v.2 i) k

/-- Trace orthogonality `(weylOp v).trace = if v = 0 then (d ^ n : ℂ) else 0`. -/
theorem trace_weylOp {d n : ℕ} [NeZero d] (v : PhaseSpace d n) :
    (weylOp v).trace = if v = 0 then (d ^ n : ℂ) else 0 := by
  rw [weylOp_def, Matrix.trace_piKronecker]
  by_cases hv : v = 0
  · subst hv
    simp [Matrix.trace_one]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i : Fin n, ¬(v.1 i = 0 ∧ v.2 i = 0) := by
      by_contra h
      push Not at h
      exact hv (Prod.ext (funext fun i ↦ (h i).1) (funext fun i ↦ (h i).2))
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [trace_singleWeylOp, hi])

/-! ### Section 3: Coherent Stabilizer Group, Code Projector, and `StabilizerQECSystem` -/

private lemma commute_weylOp_of_mem {d n : ℕ} [NeZero d]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M)
    {v u : PhaseSpace d n} (hv : v ∈ M) (hu : u ∈ M) : Commute (weylOp v) (weylOp u) := by
  rw [Commute, SemiconjBy, weylOp_mul_comm, hM v hv u hu, WeylHeisenberg.rootOfUnity_zero, one_smul]

/-- Pairwise commutativity of generator powers along `Module.finBasis (ZMod d) M`. -/
theorem stabilizerGen_comm {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M)
    (a : Fin (Module.finrank (ZMod d) M) → ℕ) :
    ((Finset.univ : Finset (Fin (Module.finrank (ZMod d) M))) : Set _).Pairwise
      (Function.onFun Commute fun j ↦ weylOp (Module.finBasis (ZMod d) M j).1 ^ a j) :=
  fun i _ j _ _ ↦ ((commute_weylOp_of_mem hM (Module.finBasis (ZMod d) M i).2
    (Module.finBasis (ZMod d) M j).2).pow_left (a i)).pow_right (a j)

/-- Coherent abelian stabilizer representation `S_M : M → Matrix (Fin n → ZMod d) _ ℂ` built as the
commuting generator product along `Module.finBasis (ZMod d) M` (SI Eqs. S25–S26). -/
def stabilizerOp {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) (m : M) : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  let B := Module.finBasis (ZMod d) M
  Finset.univ.noncommProd (fun j ↦ weylOp (B j).1 ^ (B.repr m j).val)
    (stabilizerGen_comm hM fun j ↦ (B.repr m j).val)

/-- Definitional expansion of `stabilizerOp`. -/
theorem stabilizerOp_def {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) (m : M) :
    stabilizerOp hM m =
      Finset.univ.noncommProd
        (fun j ↦ weylOp (Module.finBasis (ZMod d) M j).1 ^
          ((Module.finBasis (ZMod d) M).repr m j).val)
        (stabilizerGen_comm hM fun j ↦ ((Module.finBasis (ZMod d) M).repr m j).val) := by rfl

/-- At `0`, `stabilizerOp hM 0 = 1`. -/
@[simp, grind =]
theorem stabilizerOp_zero {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) : stabilizerOp hM 0 = 1 := by
  rw [stabilizerOp_def, Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ ↦ by simp), one_pow]

private lemma weylOp_pow_val_add {d n : ℕ} [Fact d.Prime] (v : PhaseSpace d n) (x y : ZMod d) :
    weylOp v ^ (x + y).val = weylOp v ^ x.val * weylOp v ^ y.val := by
  have hmod : x.val + y.val = (x + y).val + d * ((x.val + y.val) / d) := by
    rw [ZMod.val_add, Nat.mod_add_div]
  rw [← pow_add, hmod, pow_add, pow_mul, weylOp_pow_self, one_pow, mul_one]

/-- Exact group homomorphism law
`stabilizerOp hM (m₁ + m₂) = stabilizerOp hM m₁ * stabilizerOp hM m₂`. -/
theorem stabilizerOp_add {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) (m₁ m₂ : M) :
    stabilizerOp hM (m₁ + m₂) = stabilizerOp hM m₁ * stabilizerOp hM m₂ := by
  let B := Module.finBasis (ZMod d) M
  let f := fun j : Fin (Module.finrank (ZMod d) M) ↦ weylOp (B j).1 ^ (B.repr m₁ j).val
  let g := fun j : Fin (Module.finrank (ZMod d) M) ↦ weylOp (B j).1 ^ (B.repr m₂ j).val
  have hcongr : stabilizerOp hM (m₁ + m₂) =
      Finset.univ.noncommProd (f * g)
        (Finset.noncommProd_mul_distrib_aux
          (stabilizerGen_comm hM fun j ↦ (B.repr m₁ j).val)
          (stabilizerGen_comm hM fun j ↦ (B.repr m₂ j).val)
          (fun i _ j _ _ ↦ ((commute_weylOp_of_mem hM (B i).2 (B j).2).pow_left _).pow_right _)) :=
    (stabilizerOp_def hM (m₁ + m₂)).trans <| Finset.noncommProd_congr rfl (fun j _ ↦ by
      simp only [B, map_add, Finsupp.coe_add, Pi.add_apply, Pi.mul_apply, f, g,
        weylOp_pow_val_add]) _
  exact hcongr.trans <| Finset.noncommProd_mul_distrib f g
    (stabilizerGen_comm hM fun j ↦ (B.repr m₁ j).val)
    (stabilizerGen_comm hM fun j ↦ (B.repr m₂ j).val)
    (fun i _ j _ _ ↦ ((commute_weylOp_of_mem hM (B i).2 (B j).2).pow_left _).pow_right _)

/-- Every coherent stabilizer operator is unitary. -/
theorem stabilizerOp_mem_unitaryGroup {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) (m : M) :
    stabilizerOp hM m ∈ Matrix.unitaryGroup (Fin n → ZMod d) ℂ := by
  rw [stabilizerOp_def]
  exact Finset.noncommProd_induction _ _ _ (· ∈ Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (fun _ _ ha hb ↦ Submonoid.mul_mem _ ha hb) (Submonoid.one_mem _)
    (fun _ _ ↦ Submonoid.pow_mem _ (weylOp_mem_unitaryGroup _) _)

/-- Conjugate transpose `(stabilizerOp hM m)ᴴ = stabilizerOp hM (-m)`. -/
@[simp]
theorem stabilizerOp_conjTranspose {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) (m : M) :
    (stabilizerOp hM m)ᴴ = stabilizerOp hM (-m) := by
  have hmul : stabilizerOp hM (-m) * stabilizerOp hM m = 1 := by
    rw [← stabilizerOp_add, neg_add_cancel, stabilizerOp_zero]
  have hunit : stabilizerOp hM m * (stabilizerOp hM m)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (stabilizerOp_mem_unitaryGroup hM m)
  calc (stabilizerOp hM m)ᴴ
      = (stabilizerOp hM (-m) * stabilizerOp hM m) * (stabilizerOp hM m)ᴴ := by
        rw [hmul, Matrix.one_mul]
    _ = stabilizerOp hM (-m) := by rw [Matrix.mul_assoc, hunit, Matrix.mul_one]

private lemma exists_weylOp_pow_phase {d n : ℕ} [Fact d.Prime] (v : PhaseSpace d n) (k : ℕ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (d ≠ 2 → c = 1) ∧ weylOp v ^ k = c • weylOp ((k : ZMod d) • v) := by
  induction k with
  | zero => exact ⟨1, norm_one, fun _ ↦ rfl, by simp⟩
  | succ k ih =>
    rcases ih with ⟨c, hc, hc2, hk⟩
    refine ⟨c * weylCocycle ((k : ZMod d) • v) v,
      by rw [norm_mul, hc, norm_weylCocycle, mul_one], fun hd ↦ ?_, ?_⟩
    · rw [hc2 hd, one_mul, weylCocycle_of_ne_two hd, symplecticForm_smul_left,
        symplecticForm_self, mul_zero, mul_zero, WeylHeisenberg.rootOfUnity_zero]
    · rw [pow_succ, hk, smul_mul_assoc, weylOp_mul, smul_smul]
      congr 2; push_cast; rw [add_smul, one_smul]

private lemma exists_stabilizerOp_phase {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) (m : M) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (d ≠ 2 → c = 1) ∧ stabilizerOp hM m = c • weylOp m.1 := by
  let B := Module.finBasis (ZMod d) M
  suffices h : ∀ (s : Finset (Fin (Module.finrank (ZMod d) M))) (comm),
      ∃ c : ℂ, ‖c‖ = 1 ∧ (d ≠ 2 → c = 1) ∧
        s.noncommProd (fun j ↦ weylOp (B j).1 ^ (B.repr m j).val) comm =
          c • weylOp (∑ j ∈ s, (B.repr m j) • (B j).1) by
    obtain ⟨c, hc, hc2, hprod⟩ := h Finset.univ (stabilizerGen_comm hM _)
    have hsum : ∑ j : Fin (Module.finrank (ZMod d) M), (B.repr m j) • (B j).1 = m.1 := by
      have hm := congrArg Subtype.val (B.sum_repr m)
      rw [Submodule.coe_sum] at hm
      simpa only [Submodule.coe_smul] using hm
    exact ⟨c, hc, hc2, by rwa [hsum] at hprod⟩
  intro s
  induction s using Finset.cons_induction_on with
  | empty => intro _; exact ⟨1, norm_one, fun _ ↦ rfl, by simp⟩
  | cons a s ha ih =>
    intro comm
    obtain ⟨c₁, hc₁, hc₁2, hk₁⟩ := exists_weylOp_pow_phase (B a).1 (B.repr m a).val
    obtain ⟨c₂, hc₂, hc₂2, hk₂⟩ := ih (comm.mono fun _ ↦ Finset.mem_cons.2 ∘ .inr)
    rw [ZMod.natCast_zmod_val] at hk₁
    let v₁ := (B.repr m a) • (B a).1
    let v₂ := ∑ j ∈ s, (B.repr m j) • (B j).1
    refine ⟨c₁ * c₂ * weylCocycle v₁ v₂,
      by rw [norm_mul, norm_mul, hc₁, hc₂, norm_weylCocycle, mul_one, mul_one], fun hd ↦ ?_, ?_⟩
    · rw [hc₁2 hd, hc₂2 hd, one_mul, one_mul, weylCocycle_of_ne_two hd,
        hM v₁ (M.smul_mem _ (B a).2) v₂ (Submodule.sum_mem M fun j _ ↦ M.smul_mem _ (B j).2),
        mul_zero, WeylHeisenberg.rootOfUnity_zero]
    · rw [Finset.noncommProd_cons, hk₁, hk₂, smul_mul_assoc, mul_smul_comm, weylOp_mul,
        smul_smul, smul_smul, Finset.sum_cons]

/-- Unit-modulus scalar phase `stabPhase hM m` relating `stabilizerOp hM m` to `weylOp m.1`. -/
def stabPhase {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) (m : M) : ℂ :=
  ((weylOp m.1)ᴴ * stabilizerOp hM m) 0 0

private lemma stabPhase_eq_of_smul {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) (m : M) {c : ℂ}
    (hc : stabilizerOp hM m = c • weylOp m.1) : stabPhase hM m = c := by
  rw [stabPhase, hc, mul_smul_comm, weylOp_conjTranspose_mul_self]
  simp

/-- Decomposition `stabilizerOp hM m = stabPhase hM m • weylOp m.1`. -/
theorem stabilizerOp_eq_stabPhase_smul {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) (m : M) :
    stabilizerOp hM m = stabPhase hM m • weylOp m.1 := by
  obtain ⟨c, _, _, hc⟩ := exists_stabilizerOp_phase hM m
  rw [stabPhase_eq_of_smul hM m hc, hc]

/-- Unit-modulus property `‖stabPhase hM m‖ = 1`. -/
@[simp]
theorem norm_stabPhase {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) (m : M) : ‖stabPhase hM m‖ = 1 := by
  obtain ⟨c, hnorm, _, hc⟩ := exists_stabilizerOp_phase hM m
  rwa [stabPhase_eq_of_smul hM m hc]

/-- For odd primes (`d ≠ 2`), `stabPhase hM m = 1`, so `stabilizerOp hM m = weylOp m.1`. -/
theorem stabPhase_of_ne_two {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) (hd : d ≠ 2) (m : M) : stabPhase hM m = 1 := by
  obtain ⟨c, _, hc2, hc⟩ := exists_stabilizerOp_phase hM m
  rw [stabPhase_eq_of_smul hM m hc, hc2 hd]

/-- Stabilizer code projector `P = |M|⁻¹ • ∑ m : M, stabilizerOp hM m` (SI Eq. S26). -/
def stabilizerProj {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  let _ : DecidablePred (· ∈ M) := Classical.decPred _
  (Fintype.card M : ℂ)⁻¹ • ∑ m : M, stabilizerOp hM m

/-- Definitional expansion of `stabilizerProj`. -/
theorem stabilizerProj_def {d n : ℕ} [Fact d.Prime] {M : Submodule (ZMod d) (PhaseSpace d n)}
    (hM : IsIsotropic M) [Fintype M] :
    stabilizerProj hM = (Fintype.card M : ℂ)⁻¹ • ∑ m : M, stabilizerOp hM m := by
  rw [stabilizerProj]
  convert rfl

/-- Left stabilizer absorption `stabilizerOp hM m * stabilizerProj hM = stabilizerProj hM`
(SI Eq. S26). -/
@[simp]
theorem stabilizerOp_mul_stabilizerProj {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) (m : M) :
    stabilizerOp hM m * stabilizerProj hM = stabilizerProj hM := by
  classical
  rw [stabilizerProj_def, Matrix.mul_smul, Finset.mul_sum]
  simp_rw [← stabilizerOp_add]
  exact congrArg ((Fintype.card M : ℂ)⁻¹ • ·)
    (Fintype.sum_equiv (Equiv.addLeft m) _ _ fun _ ↦ rfl)

/-- Right stabilizer absorption `stabilizerProj hM * stabilizerOp hM m = stabilizerProj hM`. -/
@[simp]
theorem stabilizerProj_mul_stabilizerOp {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) (m : M) :
    stabilizerProj hM * stabilizerOp hM m = stabilizerProj hM := by
  classical
  rw [stabilizerProj_def, Matrix.smul_mul, Finset.sum_mul]
  simp_rw [← stabilizerOp_add]
  exact congrArg ((Fintype.card M : ℂ)⁻¹ • ·)
    (Fintype.sum_equiv (Equiv.addRight m) _ _ fun _ ↦ rfl)

/-- `stabilizerProj hM` is Hermitian. -/
@[simp]
theorem isHermitian_stabilizerProj {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    (stabilizerProj hM).IsHermitian := by
  classical
  rw [Matrix.IsHermitian, stabilizerProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [stabilizerOp_conjTranspose, RCLike.star_def, map_inv₀, map_natCast]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg M) _ _ fun _ ↦ rfl

/-- Idempotence `stabilizerProj hM * stabilizerProj hM = stabilizerProj hM`. -/
@[simp]
theorem stabilizerProj_mul_self {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    stabilizerProj hM * stabilizerProj hM = stabilizerProj hM := by
  classical
  have hcard : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  conv_lhs => lhs; rw [stabilizerProj_def]
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp only [stabilizerOp_mul_stabilizerProj, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- `stabilizerProj hM` is positive semidefinite. -/
theorem posSemidef_stabilizerProj {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    (stabilizerProj hM).PosSemidef := by
  have h : (stabilizerProj hM)ᴴ * stabilizerProj hM = stabilizerProj hM := by
    rw [(isHermitian_stabilizerProj hM).eq, stabilizerProj_mul_self]
  rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Trace of `stabilizerProj hM` equals `d ^ (n - finrank M)` (SI Sec. SII.A). -/
@[simp]
theorem trace_stabilizerProj {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    (stabilizerProj hM).trace = (d ^ (n - Module.finrank (ZMod d) M) : ℂ) := by
  classical
  rw [stabilizerProj_def, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single (0 : M)]
  · rw [stabilizerOp_zero, Matrix.trace_one, Fintype.card_fun, ZMod.card d, Fintype.card_fin,
      card_submodule_phaseSpace, smul_eq_mul, Nat.cast_pow, Nat.cast_pow]
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero
    have hpow : (d : ℂ) ^ n =
        (d : ℂ) ^ Module.finrank (ZMod d) M * (d : ℂ) ^ (n - Module.finrank (ZMod d) M) := by
      rw [← pow_add, Nat.add_sub_of_le hM.finrank_le]
    rw [hpow, inv_mul_cancel_left₀ (pow_ne_zero _ hd)]
  · intro m _ hm
    have hm0 : m.1 ≠ 0 := fun h0 ↦ hm (Subtype.ext h0)
    simp [stabilizerOp_eq_stabPhase_smul, trace_weylOp, hm0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- SI Eq. (S31) symplectic character orthogonality:
`|M|⁻¹ * ∑ m : M, ω^{[m, v]} = if v ∈ M⊥ then 1 else 0`. -/
theorem character_sum_symplecticForm {d n : ℕ} [Fact d.Prime]
    (M : Submodule (ZMod d) (PhaseSpace d n)) (v : PhaseSpace d n)
    [Fintype M] [Decidable (v ∈ symplecticPerp M)] :
    (Fintype.card M : ℂ)⁻¹ * ∑ m : M, WeylHeisenberg.rootOfUnity (symplecticForm m.1 v) =
      if v ∈ symplecticPerp M then 1 else 0 := by
  have hcard : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hv : v ∈ symplecticPerp M
  · simp only [hv, ↓reduceIte]
    have h1 : ∀ m : M, WeylHeisenberg.rootOfUnity (symplecticForm m.1 v) = 1 := fun m ↦ by
      rw [hv m.1 m.2, WeylHeisenberg.rootOfUnity_zero]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hcard]
  · simp only [hv, ↓reduceIte]
    rw [mem_symplecticPerp] at hv
    push Not at hv
    obtain ⟨m₀, hm₀, hne⟩ := hv
    have hshift : WeylHeisenberg.rootOfUnity (symplecticForm m₀ v) *
        ∑ m : M, WeylHeisenberg.rootOfUnity (symplecticForm m.1 v) =
        ∑ m : M, WeylHeisenberg.rootOfUnity (symplecticForm m.1 v) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
        (Fintype.sum_equiv (Equiv.addLeft ⟨m₀, hm₀⟩)
          (fun m : M ↦ WeylHeisenberg.rootOfUnity (symplecticForm (⟨m₀, hm₀⟩ + m : M).1 v))
          (fun m : M ↦ WeylHeisenberg.rootOfUnity (symplecticForm m.1 v)) fun _ ↦ rfl)
      rw [← WeylHeisenberg.rootOfUnity_add, ← symplecticForm_add_left]; rfl
    have hsub : (WeylHeisenberg.rootOfUnity (symplecticForm m₀ v) - 1) *
        ∑ m : M, WeylHeisenberg.rootOfUnity (symplecticForm m.1 v) = 0 := by
      linear_combination hshift
    have hroot_ne : WeylHeisenberg.rootOfUnity (symplecticForm m₀ v) - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hne)
    rw [(mul_eq_zero.mp hsub).resolve_left hroot_ne, mul_zero]

/-- Sandwich projection identity `P * T(w) * P = if w ∈ M⊥ then T(w) * P else 0` (SI Eq. S30). -/
theorem stabilizerProj_mul_weylOp_mul_stabilizerProj {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) (w : PhaseSpace d n)
    [Decidable (w ∈ symplecticPerp M)] :
    stabilizerProj hM * weylOp w * stabilizerProj hM =
      if w ∈ symplecticPerp M then weylOp w * stabilizerProj hM else 0 := by
  classical
  have hcomm : ∀ m : M, stabilizerOp hM m * weylOp w =
      WeylHeisenberg.rootOfUnity (symplecticForm m.1 w) • (weylOp w * stabilizerOp hM m) :=
    fun m ↦ by
      rw [stabilizerOp_eq_stabPhase_smul, smul_mul_assoc, weylOp_mul_comm,
        mul_smul_comm, smul_smul, mul_comm (stabPhase hM m), ← smul_smul]
  calc stabilizerProj hM * weylOp w * stabilizerProj hM
      = (Fintype.card M : ℂ)⁻¹ •
          ∑ m : M, (stabilizerOp hM m * weylOp w) * stabilizerProj hM := by
        conv_lhs => lhs; lhs; rw [stabilizerProj_def]
        rw [Matrix.smul_mul, Finset.sum_mul, Matrix.smul_mul, Finset.sum_mul]
    _ = ((Fintype.card M : ℂ)⁻¹ *
          ∑ m : M, WeylHeisenberg.rootOfUnity (symplecticForm m.1 w)) •
          (weylOp w * stabilizerProj hM) := by
        simp_rw [hcomm, smul_mul_assoc, Matrix.mul_assoc, stabilizerOp_mul_stabilizerProj,
          ← Finset.sum_smul, smul_smul]
    _ = if w ∈ symplecticPerp M then weylOp w * stabilizerProj hM else 0 := by
        rw [character_sum_symplecticForm]
        by_cases hw : w ∈ symplecticPerp M <;> simp [hw]

/-- Logical Weyl operators `w ∈ M⊥` commute with `stabilizerProj hM`. -/
theorem weylOp_mul_stabilizerProj_of_mem_perp {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M)
    {w : PhaseSpace d n} (hw : w ∈ symplecticPerp M) :
    weylOp w * stabilizerProj hM = stabilizerProj hM * weylOp w := by
  classical
  rw [stabilizerProj_def, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg ((Fintype.card M : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [stabilizerOp_eq_stabPhase_smul, mul_smul_comm, smul_mul_assoc, weylOp_mul_comm w m.1,
    symplecticForm_comm, hw m.1 m.2, neg_zero, WeylHeisenberg.rootOfUnity_zero, one_smul]

/-- For `w ∈ M`, `weylOp w * stabilizerProj hM = star (stabPhase hM ⟨w, hw⟩) • stabilizerProj hM`.
-/
theorem weylOp_mul_stabilizerProj_of_mem {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M)
    {w : PhaseSpace d n} (hw : w ∈ M) :
    weylOp w * stabilizerProj hM = star (stabPhase hM ⟨w, hw⟩) • stabilizerProj hM := by
  have h1 : weylOp w = star (stabPhase hM ⟨w, hw⟩) • stabilizerOp hM ⟨w, hw⟩ := by
    rw [stabilizerOp_eq_stabPhase_smul, smul_smul,
      star_mul_of_norm_eq_one (norm_stabPhase hM ⟨w, hw⟩), one_smul]
  rw [h1, smul_mul_assoc, stabilizerOp_mul_stabilizerProj]

/-- For `w ∉ M`, `(weylOp w * stabilizerProj hM).trace = 0`. -/
theorem trace_weylOp_mul_stabilizerProj_of_not_mem {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M)
    {w : PhaseSpace d n} (hw : w ∉ M) :
    (weylOp w * stabilizerProj hM).trace = 0 := by
  classical
  rw [stabilizerProj_def, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  suffices h0 : ∑ m : M, (weylOp w * stabilizerOp hM m).trace = 0 by rw [h0, smul_zero]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [stabilizerOp_eq_stabPhase_smul, mul_smul_comm, weylOp_mul, smul_smul,
    Matrix.trace_smul, trace_weylOp]
  have hne : w + m.1 ≠ 0 := fun heq ↦ hw (eq_neg_of_add_eq_zero_left heq ▸ M.neg_mem m.2)
  simp [hne]

private lemma supportState_stabilizerProj {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    Matrix.supportState (posSemidef_stabilizerProj hM) = 1 := by
  let hP := posSemidef_stabilizerProj hM
  let W := Matrix.supportIsometry hP
  have hWP : W * Wᴴ * stabilizerProj hM = stabilizerProj hM := by
    have h := Matrix.one_sub_supportIsometry_mul_conjTranspose_mul hP
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hsq : Matrix.supportState hP * Matrix.supportState hP = Matrix.supportState hP := by
    calc Matrix.supportState hP * Matrix.supportState hP
        = Wᴴ * stabilizerProj hM * (W * Wᴴ * stabilizerProj hM) * W := by
          simp only [Matrix.supportState_def, W, Matrix.mul_assoc]
      _ = Wᴴ * (stabilizerProj hM * stabilizerProj hM) * W := by
          rw [hWP]; simp only [Matrix.mul_assoc]
      _ = Matrix.supportState hP := by rw [stabilizerProj_mul_self, Matrix.supportState_def]
  rw [Matrix.supportState_eq_diagonal] at hsq ⊢
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag := congr_fun₂ hsq i i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hdiag
    have hre : hP.1.eigenvalues i.1 * hP.1.eigenvalues i.1 = hP.1.eigenvalues i.1 :=
      Complex.ofReal_injective (by push_cast; exact hdiag)
    simp [mul_left_cancel₀ i.2.ne' (by linarith : hP.1.eigenvalues i.1 * _ = _ * 1)]
  · simp [hij]

private lemma card_supportIdx_stabilizerProj {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    Fintype.card (Matrix.SupportIdx (posSemidef_stabilizerProj hM)) =
      d ^ (n - Module.finrank (ZMod d) M) := by
  have htr := Matrix.trace_supportState (posSemidef_stabilizerProj hM)
  rw [supportState_stabilizerProj hM, Matrix.trace_one, trace_stabilizerProj] at htr
  exact_mod_cast htr

/-- Canonical orthonormal encoding isometry
`V : Matrix (Fin n → ZMod d) (Fin (d ^ (n - finrank M))) ℂ` of an isotropic subspace `M`. -/
def stabilizerEncodeIso {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    Matrix (Fin n → ZMod d) (Fin (d ^ (n - Module.finrank (ZMod d) M))) ℂ :=
  (Matrix.supportIsometry (posSemidef_stabilizerProj hM)).submatrix id
    (Fintype.equivFinOfCardEq (card_supportIdx_stabilizerProj hM)).symm

/-- `stabilizerEncodeIso hM` is an isometry: `Vᴴ * V = 1`. -/
@[simp]
theorem conjTranspose_mul_stabilizerEncodeIso {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    (stabilizerEncodeIso hM)ᴴ * stabilizerEncodeIso hM = 1 := by
  let e := (Fintype.equivFinOfCardEq (card_supportIdx_stabilizerProj hM)).symm
  let W := Matrix.supportIsometry (posSemidef_stabilizerProj hM)
  ext i j
  have hij := congr_fun₂ (Matrix.conjTranspose_mul_supportIsometry (posSemidef_stabilizerProj hM))
    (e i) (e j)
  simpa [stabilizerEncodeIso, W, e, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
    using hij

/-- `stabilizerEncodeIso hM` projects onto `stabilizerProj hM`: `V * Vᴴ = stabilizerProj hM`. -/
@[simp]
theorem stabilizerEncodeIso_mul_conjTranspose {d n : ℕ} [Fact d.Prime]
    {M : Submodule (ZMod d) (PhaseSpace d n)} (hM : IsIsotropic M) :
    stabilizerEncodeIso hM * (stabilizerEncodeIso hM)ᴴ = stabilizerProj hM := by
  let hP := posSemidef_stabilizerProj hM
  let e := (Fintype.equivFinOfCardEq (card_supportIdx_stabilizerProj hM)).symm
  let W := Matrix.supportIsometry hP
  have h1 := Matrix.supportIsometry_conj_supportState hP
  rw [supportState_stabilizerProj hM, Matrix.mul_one] at h1
  ext x y
  have hxy := congr_fun₂ h1 x y
  rw [Matrix.mul_apply] at hxy ⊢
  rw [← hxy]
  exact e.sum_comp fun k ↦ W x k * (Wᴴ) k y

/-- A prime-dimension `n`-qudit stabilizer QEC system packaging an isotropic subspace `M` together
with a stochastic Weyl noise distribution `prob` on `PhaseSpace d n` (Main Text Eq. 7,
SI Eqs. S25–S29). -/
structure StabilizerQECSystem (d n : ℕ) [Fact d.Prime] where
  /-- Stabilizer isotropic subspace `M ⊆ PhaseSpace d n`. -/
  M : Submodule (ZMod d) (PhaseSpace d n)
  /-- Isotropy `[m₁, m₂] = 0` on `M`. -/
  isotropic : IsIsotropic M
  /-- Stochastic Weyl error probability distribution `Pr : PhaseSpace d n → ℝ`. -/
  prob : PhaseSpace d n → ℝ
  /-- Nonnegativity `0 ≤ Pr(η)`. -/
  prob_nonneg : ∀ η, 0 ≤ prob η
  /-- Normalization `∑ η, Pr(η) = 1`. -/
  sum_prob : ∑ η, prob η = 1

namespace StabilizerQECSystem

variable {d n : ℕ} [Fact d.Prime] (S : StabilizerQECSystem d n)

/-- Number of logical qudits `k = n - finrank M` (Main Text p. 3, SI Sec. SII.A). -/
abbrev logicalQudits : ℕ :=
  n - Module.finrank (ZMod d) S.M

/-- Definitional expansion of `StabilizerQECSystem.logicalQudits`. -/
theorem logicalQudits_def : S.logicalQudits = n - Module.finrank (ZMod d) S.M := by rfl

/-- Every error probability satisfies `prob η ≤ 1`. -/
theorem prob_le_one (η : PhaseSpace d n) : S.prob η ≤ 1 := by
  rw [← S.sum_prob]
  exact Finset.single_le_sum (fun u _ ↦ S.prob_nonneg u) (Finset.mem_univ η)

/-- Trace-preservation identity `∑ u, (√Pr(u) T(u))ᴴ * (√Pr(u) T(u)) = 1`. -/
theorem sum_kraus_conjTranspose_mul :
    ∑ u : PhaseSpace d n,
      ((((Real.sqrt (S.prob u) : ℝ) : ℂ) • weylOp u)ᴴ *
        (((Real.sqrt (S.prob u) : ℝ) : ℂ) • weylOp u)) = 1 := by
  have hterm : ∀ u : PhaseSpace d n,
      (((Real.sqrt (S.prob u) : ℝ) : ℂ) • weylOp u)ᴴ *
        (((Real.sqrt (S.prob u) : ℝ) : ℂ) • weylOp u) =
      (S.prob u : ℂ) • (1 : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) := fun u ↦ by
    rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, weylOp_conjTranspose_mul_self,
      smul_smul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (S.prob_nonneg u)]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, S.sum_prob, Complex.ofReal_one,
    one_smul]

/-- Underlying `QECSystem` of `S` with physical space `Fin n → ZMod d`, logical space
`Fin (d ^ S.logicalQudits)`, error index `PhaseSpace d n`, and Kraus operators
`E_u = √(Pr(u)) • weylOp u` (SI Eq. S29). -/
abbrev toQECSystem : QECSystem where
  Q := Fin n → ZMod d
  CodeIdx := Fin (d ^ S.logicalQudits)
  ErrIdx := PhaseSpace d n
  nonemptyCode := ⟨⟨0, Nat.pow_pos (Fact.out : d.Prime).pos⟩⟩
  encodeIso := stabilizerEncodeIso S.isotropic
  isometry := conjTranspose_mul_stabilizerEncodeIso S.isotropic
  kraus u := ((Real.sqrt (S.prob u) : ℝ) : ℂ) • weylOp u
  trace_preserving := S.sum_kraus_conjTranspose_mul

/-- The code dimension `K` of `S.toQECSystem` equals `d ^ S.logicalQudits`. -/
@[simp]
theorem toQECSystem_codeDim : S.toQECSystem.codeDim = d ^ S.logicalQudits := by
  rw [QECSystem.codeDim_def]
  exact Fintype.card_fin (d ^ S.logicalQudits)

/-- The code projector `P` of `S.toQECSystem` equals `stabilizerProj S.isotropic`. -/
@[simp]
theorem toQECSystem_codeProj : S.toQECSystem.codeProj = stabilizerProj S.isotropic := by
  rw [QECSystem.codeProj_def]
  exact stabilizerEncodeIso_mul_conjTranspose S.isotropic

/-- Kraus operator evaluation `S.toQECSystem.kraus u = √(Pr(u)) • weylOp u`. -/
theorem toQECSystem_kraus (u : PhaseSpace d n) :
    S.toQECSystem.kraus u = ((Real.sqrt (S.prob u) : ℝ) : ℂ) • weylOp u := by rfl

/-- Applying `S.toQECSystem.noiseChannel` yields the stochastic Weyl channel
`∑ u, Pr(u) • T(u) ρ T(u)ᴴ` (Main Text Eq. 7, SI Eq. S29). -/
theorem toQECSystem_noiseChannel_apply (ρ : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) :
    S.toQECSystem.noiseChannel.apply ρ =
      ∑ u : PhaseSpace d n, (S.prob u : ℂ) • (weylOp u * ρ * (weylOp u)ᴴ) := by
  rw [QECSystem.noiseChannel_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [toQECSystem_kraus, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (S.prob_nonneg u)]

/-- SI Eq. (S30) projected Kraus product formula:
`P E_uᴴ E_v P = if v - u ∈ M⊥ then √(Pr(u) Pr(v)) * weylCocycle (-u) v • (T(v - u) * P) else 0`. -/
theorem codeProj_mul_kraus_conjTranspose_mul_kraus (u v : PhaseSpace d n)
    [Decidable (v - u ∈ symplecticPerp S.M)] :
    S.toQECSystem.codeProj * (S.toQECSystem.kraus u)ᴴ *
        S.toQECSystem.kraus v * S.toQECSystem.codeProj =
      if v - u ∈ symplecticPerp S.M then
        (((Real.sqrt (S.prob u * S.prob v) : ℝ) : ℂ) * weylCocycle (-u) v) •
          (weylOp (v - u) * stabilizerProj S.isotropic)
      else 0 := by
  classical
  have hk : (S.toQECSystem.kraus u)ᴴ * S.toQECSystem.kraus v =
      (((Real.sqrt (S.prob u * S.prob v) : ℝ) : ℂ) * weylCocycle (-u) v) • weylOp (v - u) := by
    rw [toQECSystem_kraus, toQECSystem_kraus, Matrix.conjTranspose_smul, smul_mul_assoc,
      mul_smul_comm, weylOp_conjTranspose, weylOp_mul, smul_smul, smul_smul,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (S.prob_nonneg u), show -u + v = v - u by abel]
  have hassoc : S.toQECSystem.codeProj * (S.toQECSystem.kraus u)ᴴ *
      S.toQECSystem.kraus v * S.toQECSystem.codeProj =
      stabilizerProj S.isotropic * ((S.toQECSystem.kraus u)ᴴ * S.toQECSystem.kraus v) *
        stabilizerProj S.isotropic := by
    rw [toQECSystem_codeProj]; simp only [Matrix.mul_assoc]
  rw [hassoc, hk, Matrix.mul_smul, Matrix.smul_mul,
    stabilizerProj_mul_weylOp_mul_stabilizerProj]
  by_cases hp : v - u ∈ symplecticPerp S.M <;> simp [hp]

/-- When `v - u ∉ M⊥`, `P E_uᴴ E_v P = 0` (SI Eq. S30). -/
theorem codeProj_mul_kraus_eq_zero_of_sub_not_mem_perp {u v : PhaseSpace d n}
    (h : v - u ∉ symplecticPerp S.M) :
    S.toQECSystem.codeProj * (S.toQECSystem.kraus u)ᴴ *
      S.toQECSystem.kraus v * S.toQECSystem.codeProj = 0 := by
  classical
  rw [S.codeProj_mul_kraus_conjTranspose_mul_kraus, ite_eq_right_iff.mpr fun hm ↦ (h hm).elim]

/-- Generalized Knill–Laflamme scalar `λ_{uv}` vanishes whenever `v - u ∉ M` (SI Eq. S32). -/
theorem aqecLambdaScalar_eq_zero_of_sub_not_mem {u v : PhaseSpace d n} (h : v - u ∉ S.M) :
    S.toQECSystem.aqecLambdaScalar u v = 0 := by
  classical
  rw [QECSystem.aqecLambdaScalar_def, S.codeProj_mul_kraus_conjTranspose_mul_kraus]
  split_ifs with hp
  · rw [Matrix.trace_smul, trace_weylOp_mul_stabilizerProj_of_not_mem S.isotropic h, smul_zero,
      mul_zero]
  · rw [Matrix.trace_zero, mul_zero]

/-- Exact formula for `λ_{uv}` when `v - u ∈ M` (SI Eq. S32). -/
theorem aqecLambdaScalar_of_sub_mem {u v : PhaseSpace d n} (h : v - u ∈ S.M) :
    S.toQECSystem.aqecLambdaScalar u v =
      ((Real.sqrt (S.prob u * S.prob v) : ℝ) : ℂ) * weylCocycle (-u) v *
        star (stabPhase S.isotropic ⟨v - u, h⟩) := by
  classical
  have hp : v - u ∈ symplecticPerp S.M :=
    (isIsotropic_iff_le_symplecticPerp S.M).mp S.isotropic h
  rw [QECSystem.aqecLambdaScalar_def, S.codeProj_mul_kraus_conjTranspose_mul_kraus,
    ite_eq_left_iff.mpr fun hnp ↦ (hnp hp).elim,
    weylOp_mul_stabilizerProj_of_mem S.isotropic h, smul_smul, Matrix.trace_smul,
    ← S.toQECSystem_codeProj, S.toQECSystem.trace_codeProj, smul_eq_mul,
    mul_comm (S.toQECSystem.codeDim : ℂ)⁻¹,
    mul_inv_cancel_right₀ S.toQECSystem.codeDim_complex_ne_zero]

/-- Norm of `λ_{uv}` equals `√(Pr(u) Pr(v))` when `v - u ∈ M` and `0` otherwise (SI Eq. S32). -/
theorem norm_aqecLambdaScalar (u v : PhaseSpace d n) [Decidable (v - u ∈ S.M)] :
    ‖S.toQECSystem.aqecLambdaScalar u v‖ =
      if v - u ∈ S.M then Real.sqrt (S.prob u * S.prob v) else 0 := by
  by_cases h : v - u ∈ S.M
  · simp [h, S.aqecLambdaScalar_of_sub_mem h, Real.sqrt_nonneg]
  · simp [h, S.aqecLambdaScalar_eq_zero_of_sub_not_mem h]

/-- For odd primes (`d ≠ 2`), `λ_{uv}` equals SI Eq. (S32) verbatim:
`√(Pr(u) Pr(v)) * ω^{-(1/2)[u, v]} * δ_M(v - u)`. -/
theorem aqecLambdaScalar_of_ne_two (hd : d ≠ 2) (u v : PhaseSpace d n)
    [Decidable (v - u ∈ S.M)] :
    S.toQECSystem.aqecLambdaScalar u v =
      if v - u ∈ S.M then
        ((Real.sqrt (S.prob u * S.prob v) : ℝ) : ℂ) *
          WeylHeisenberg.rootOfUnity (-((2 : ZMod d)⁻¹ * symplecticForm u v))
      else 0 := by
  by_cases h : v - u ∈ S.M
  · simp only [h, ↓reduceIte, S.aqecLambdaScalar_of_sub_mem h,
      stabPhase_of_ne_two S.isotropic hd, star_one, mul_one, weylCocycle_of_ne_two hd,
      symplecticForm_neg_left, mul_neg]
  · simp [h, S.aqecLambdaScalar_eq_zero_of_sub_not_mem h]

/-- Projected logical error `P B_{uv} P` vanishes when `v - u ∈ M` (SI Eq. S32). -/
theorem codeProj_mul_aqecErrorOp_eq_zero_of_sub_mem {u v : PhaseSpace d n} (h : v - u ∈ S.M) :
    S.toQECSystem.codeProj * S.toQECSystem.aqecErrorOp u v * S.toQECSystem.codeProj = 0 := by
  classical
  have hp : v - u ∈ symplecticPerp S.M :=
    (isIsotropic_iff_le_symplecticPerp S.M).mp S.isotropic h
  have hkl := S.toQECSystem.aqec_kl_decomp u v
  rw [S.codeProj_mul_kraus_conjTranspose_mul_kraus, ite_eq_left_iff.mpr fun hnp ↦ (hnp hp).elim,
    weylOp_mul_stabilizerProj_of_mem S.isotropic h, smul_smul,
    S.aqecLambdaScalar_of_sub_mem h, ← S.toQECSystem_codeProj] at hkl
  exact add_left_cancel (hkl.symm.trans (add_zero _).symm)

/-- Projected logical error `P B_{uv} P` vanishes when `v - u ∉ M⊥` (SI Eq. S32). -/
theorem codeProj_mul_aqecErrorOp_eq_zero_of_sub_not_mem_perp {u v : PhaseSpace d n}
    (h : v - u ∉ symplecticPerp S.M) :
    S.toQECSystem.codeProj * S.toQECSystem.aqecErrorOp u v * S.toQECSystem.codeProj = 0 := by
  have hnotM : v - u ∉ S.M := fun hm ↦
    h ((isIsotropic_iff_le_symplecticPerp S.M).mp S.isotropic hm)
  have hkl := S.toQECSystem.aqec_kl_decomp u v
  rw [S.codeProj_mul_kraus_eq_zero_of_sub_not_mem_perp h,
    S.aqecLambdaScalar_eq_zero_of_sub_not_mem hnotM, zero_smul, zero_add] at hkl
  exact hkl.symm

end StabilizerQECSystem

end Papers.arxiv_2312_16991
