module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando León-Saavedra, M. del Carmen
   Listán-García, María Pilar Romero de la Rosa, "Classical theorems through convergence
   methods", arXiv:2307.02237, https://arxiv.org/abs/2307.02237. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Topology.Instances.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_02237.SummabilityBasic

/-!
# Section 3: Korovkin-Type Approximation Theorems via Linear Summability Methods

Formalization of Section 3 (`\label{seccion3}`, lines 257–419) of `arXiv:2307.02237v1`:
Definitions 3.1 & 3.2, Theorem 3.3 (literal $\varepsilon = 0$ counterexample and repaired Korovkin
equivalences), Remark 3.4 (Bernstein/quadratic-projection counterexample), and Theorems 3.5, 3.7,
3.9 with Corollaries 3.6, 3.8, 3.10 (`idealMethod`, `almostMethod`, nonnegative `matrixMethod`).

## Source correspondence

* Section 3, Definitions 3.1 & 3.2 (`\label{des1}`, `main.tex:261-285`):
  `PreservesInequalities`, `PreservesEpsInequalities`, `PreservesOrderInequalities`,
  `PreservesAbsOrderInequalities`, `PreservesOrderSandwich`.
* Section 3, Theorem 3.3 (`main.tex:287-289`): `exists_preservesInequalities_not_korovkin_Icc`,
  `exists_pos_abs_apply_sub_le_korovkin`, `korovkin_Icc_of_preservesAbsOrderInequalities`,
  `korovkin_Icc_of_preservesEpsInequalities`, `korovkin_Icc_of_preservesOrderSandwich`.
* Section 3, Remark 3.4 (`main.tex:292-309`): `quadraticProjMap`, `quadraticProjMethod`,
  `bernsteinPosLinearMap_id_and_sq`, `bernstein_quadraticProjMethod_not_korovkin`.
* Section 3, Theorem 3.5 & Corollary 3.6 (`\label{ideal}`, `main.tex:311-338`):
  `preservesEpsInequalities_idealMethod`, `preservesInequalities_idealMethod`,
  `preservesEpsInequalities_idealMethod_Icc_and_addCircleTwoPi`,
  `preservesAbsOrderInequalities_idealMethod`, `korovkin_Icc_ideal`, `korovkin_Icc_statistical`.
* Section 3, Theorem 3.7 & Corollary 3.8 (`main.tex:340-373`):
  `preservesOrderSandwich_almostMethod`, `preservesOrderInequalities_almostMethod`,
  `korovkin_Icc_almost`.
* Section 3, Theorem 3.9 & Corollary 3.10 (`main.tex:382-419`):
  `preservesOrderSandwich_matrixMethod`, `preservesOrderInequalities_matrixMethod`,
  `korovkin_Icc_matrix_nonneg`.

## Formalization Notes

* Definitions 3.1–3.2 & Theorem 3.3: literal $\varepsilon = 0$ inequality preservation does not
  imply Korovkin's equivalence on $C([0, 1], \mathbb{R})$ (counterexample:
  `exists_preservesInequalities_not_korovkin_Icc`); Definition 3.2 writes `<` for `≤`. See
  `README.md#formalization-notes`.
-/

@[expose] public section
open Filter PaperLib Set Topology
open scoped ENNReal

namespace Papers.arxiv_2307_02237

local notation "τ₀" => ContinuousMap.restrict unitInterval (ContinuousMap.id ℝ)

/-- Pointwise nonnegative scalar monotonicity on `C(α, ℝ)`. -/
scoped instance instPosSMulMonoContinuousMap {α : Type*} [TopologicalSpace α] :
    PosSMulMono ℝ C(α, ℝ) :=
  PosSMulMono.of_smul_nonneg fun _ hc _ hf x ↦ mul_nonneg hc (hf x)
/-- Solid supremum norm on `C(α, ℝ)` over a compact space `α`. -/
scoped instance instHasSolidNormContinuousMap {α : Type*} [TopologicalSpace α] [CompactSpace α] :
    HasSolidNorm C(α, ℝ) where
  solid f g h := (ContinuousMap.norm_le f (norm_nonneg g)).mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using (show |f x| ≤ |g x| from h x).trans (g.norm_coe_le_norm x)
/-- Positivity fact `0 < 2 * π` equipping `AddCircle (2 * Real.pi)` with `CompactSpace`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Definitions 3.1 and 3.2: Inequality and Order-Inequality Preservation -/

section InequalityDefs
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
/-- Homogeneous norm-inequality preservation (`ε = 0` form): bounding `‖w n - w₀‖` by
`C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖)` propagates `R`-convergence. -/
def PreservesInequalities (R : (ℕ → X) →ₗ.[ℝ] X) : Prop :=
  ∀ (w x y z : ℕ → X) (w₀ x₀ y₀ z₀ : X) (C : ℝ), 0 < C →
    (∀ n : ℕ, ‖w n - w₀‖ ≤ C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖)) →
    RConvergesTo R x x₀ → RConvergesTo R y y₀ → RConvergesTo R z z₀ → RConvergesTo R w w₀
/-- Shisha–Mond norm-inequality preservation with arbitrary additive slack `ε > 0`. -/
def PreservesEpsInequalities (R : (ℕ → X) →ₗ.[ℝ] X) : Prop :=
  ∀ (w x y z : ℕ → X) (w₀ x₀ y₀ z₀ : X),
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖w n - w₀‖ ≤ ε + C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖)) →
    RConvergesTo R x x₀ → RConvergesTo R y y₀ → RConvergesTo R z z₀ → RConvergesTo R w w₀
/-- `PreservesEpsInequalities R` implies `PreservesInequalities R`. -/
theorem PreservesEpsInequalities.preservesInequalities {R : (ℕ → X) →ₗ.[ℝ] X}
    (hR : PreservesEpsInequalities R) : PreservesInequalities R :=
  fun w x y z w₀ x₀ y₀ z₀ C hC hbd hx hy hz ↦
    hR w x y z w₀ x₀ y₀ z₀ (fun _ hε ↦ ⟨C, hC, fun n ↦ by linarith [hbd n]⟩) hx hy hz
/-- Homogeneous lattice order-inequality preservation (`ε = 0` form). -/
def PreservesOrderInequalities (R : (ℕ → E) →ₗ.[ℝ] E) : Prop :=
  ∀ (w x y z : ℕ → E) (w₀ x₀ y₀ z₀ : E) (C : ℝ), 0 < C →
    (∀ n : ℕ, -C • ((x n - x₀) + (y n - y₀) + (z n - z₀)) ≤ w n - w₀) →
    (∀ n : ℕ, w n - w₀ ≤ C • ((x n - x₀) + (y n - y₀) + (z n - z₀))) →
    RConvergesTo R x x₀ → RConvergesTo R y y₀ → RConvergesTo R z z₀ → RConvergesTo R w w₀
/-- Lattice modulus inequality preservation with nonnegative order-unit slack `ε • u` (`u ≥ 0`). -/
def PreservesAbsOrderInequalities (R : (ℕ → E) →ₗ.[ℝ] E) : Prop :=
  ∀ (w x y z : ℕ → E) (w₀ x₀ y₀ z₀ u : E), 0 ≤ u →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |w n - w₀| ≤ ε • u + C • (|x n - x₀| + |y n - y₀| + |z n - z₀|)) →
    RConvergesTo R x x₀ → RConvergesTo R y y₀ → RConvergesTo R z z₀ → RConvergesTo R w w₀
/-- Special case `ε = 0` (`u = 0`) of `PreservesAbsOrderInequalities`. -/
theorem PreservesAbsOrderInequalities.of_zero_eps {R : (ℕ → E) →ₗ.[ℝ] E}
    (hR : PreservesAbsOrderInequalities R) {w x y z : ℕ → E} {w₀ x₀ y₀ z₀ : E} {C : ℝ} (hC : 0 < C)
    (hbd : ∀ n : ℕ, |w n - w₀| ≤ C • (|x n - x₀| + |y n - y₀| + |z n - z₀|))
    (hx : RConvergesTo R x x₀) (hy : RConvergesTo R y y₀) (hz : RConvergesTo R z z₀) :
    RConvergesTo R w w₀ :=
  hR w x y z w₀ x₀ y₀ z₀ 0 le_rfl
    (fun _ _ ↦ ⟨C, hC, fun n ↦ by simpa only [smul_zero, zero_add] using hbd n⟩) hx hy hz
/-- `PreservesEpsInequalities` implies `PreservesAbsOrderInequalities` under `HasSolidNorm`. -/
theorem PreservesEpsInequalities.preservesAbsOrderInequalities [IsOrderedAddMonoid E]
    [HasSolidNorm E] {R : (ℕ → E) →ₗ.[ℝ] E} (hR : PreservesEpsInequalities R) :
    PreservesAbsOrderInequalities R := by
  refine fun w x y z w₀ x₀ y₀ z₀ u _ hbd hx hy hz ↦ hR w x y z w₀ x₀ y₀ z₀ (fun ε hε ↦ ?_) hx hy hz
  let ε' : ℝ := ε / (‖u‖ + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨C, hC, hCbd⟩ := hbd ε' hε'
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hnorm : ‖w n - w₀‖ ≤ ‖ε' • u + C • (|x n - x₀| + |y n - y₀| + |z n - z₀|)‖ := by
    rw [← norm_abs_eq_norm (w n - w₀)]; exact norm_le_norm_of_nonneg_of_le (abs_nonneg _) (hCbd n)
  have hεu : ‖ε' • u‖ ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg hε'.le]; dsimp only [ε']
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
  refine (hnorm.trans (norm_add_le _ _)).trans (add_le_add hεu ?_)
  rw [norm_smul, Real.norm_of_nonneg hC.le, ← norm_abs_eq_norm (x n - x₀),
    ← norm_abs_eq_norm (y n - y₀), ← norm_abs_eq_norm (z n - z₀)]
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hC.le
/-- Signed-oscillation-compatible Banach-lattice order-sandwich preservation: `R` commutes with
`E →L[ℝ] E` and transfers `R`-convergence across `|w n - w₀| ≤ ε • u + C₁ • (x n - x₀) +
C₂ • (y n - y₀) + C₃ • (z n - z₀)` (`u ≥ 0`) without `| · |` on `x n - x₀, y n - y₀, z n - z₀`. -/
def PreservesOrderSandwich (R : (ℕ → E) →ₗ.[ℝ] E) : Prop :=
  (∀ (T : E →L[ℝ] E) (x : ℕ → E) (x₀ : E),
    RConvergesTo R x x₀ → RConvergesTo R (fun n ↦ T (x n)) (T x₀)) ∧
  ∀ (w x y z : ℕ → E) (w₀ x₀ y₀ z₀ u : E), 0 ≤ u →
    (∀ ε : ℝ, 0 < ε → ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ n : ℕ,
      |w n - w₀| ≤ ε • u + C₁ • (x n - x₀) + C₂ • (y n - y₀) + C₃ • (z n - z₀)) →
    RConvergesTo R x x₀ → RConvergesTo R y y₀ → RConvergesTo R z z₀ → RConvergesTo R w w₀
/-- `PreservesOrderSandwich R` implies literal `PreservesOrderInequalities R`. -/
theorem PreservesOrderSandwich.preservesOrderInequalities [IsOrderedAddMonoid E]
    {R : (ℕ → E) →ₗ.[ℝ] E} (hR : PreservesOrderSandwich R) : PreservesOrderInequalities R := by
  intro w x y z w₀ x₀ y₀ z₀ C hC hlo hhi hx hy hz
  refine hR.2 w x y z w₀ x₀ y₀ z₀ 0 le_rfl (fun _ _ ↦ ⟨C, hC, C, hC, C, hC, fun n ↦ ?_⟩) hx hy hz
  have hneg := hlo n; rw [neg_smul] at hneg
  simpa only [smul_zero, zero_add, smul_add, add_assoc] using abs_le'.mpr ⟨hhi n, neg_le.mp hneg⟩
private theorem preservesOrderSandwich_of_sandwich {R : (ℕ → E) →ₗ.[ℝ] E}
    (hconst : ∀ c : E, RConvergesTo R (fun _ ↦ c) c)
    (hclm : ∀ (T : E →L[ℝ] E) (x : ℕ → E) (x₀ : E),
      RConvergesTo R x x₀ → RConvergesTo R (fun n ↦ T (x n)) (T x₀))
    (hsand : ∀ (w : ℕ → E) (w₀ : E), (∀ η : ℝ, 0 < η → ∃ (d : ℕ → E) (Ld : E),
      (∀ n : ℕ, |w n - w₀| ≤ d n) ∧ RConvergesTo R d Ld ∧ ‖Ld‖ < η) → RConvergesTo R w w₀) :
    PreservesOrderSandwich R := by
  refine ⟨hclm, fun w x y z w₀ x₀ y₀ z₀ u _ hbd hx hy hz ↦ hsand w w₀ fun η hη ↦ ?_⟩
  let ε : ℝ := η / (‖u‖ + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨C₁, _, C₂, _, C₃, _, hC⟩ := hbd ε hε
  refine ⟨(fun _ ↦ ε • u) + C₁ • (x - fun _ ↦ x₀) + C₂ • (y - fun _ ↦ y₀) + C₃ • (z - fun _ ↦ z₀),
    ε • u, hC, ?_, ?_⟩
  · simpa only [sub_self, smul_zero, add_zero] using
      ((((hconst (ε • u)).add ((hx.sub (hconst x₀)).smul C₁)).add
        ((hy.sub (hconst y₀)).smul C₂)).add ((hz.sub (hconst z₀)).smul C₃))
  · rw [norm_smul, Real.norm_of_nonneg hε.le]; dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith [norm_nonneg u]
end InequalityDefs

/-- Builds `(ℕ → E) →ₗ.[ℝ] E` from a linear, single-valued limit relation `P`. -/
noncomputable def mkSummabilityMethod {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : (ℕ → E) → E → Prop) (hzero : P 0 0)
    (hadd : ∀ {x y Lx Ly}, P x Lx → P y Ly → P (x + y) (Lx + Ly))
    (hsmul : ∀ (c : ℝ) {x L}, P x L → P (c • x) (c • L))
    (huniq : ∀ {x L₁ L₂}, P x L₁ → P x L₂ → L₁ = L₂) : (ℕ → E) →ₗ.[ℝ] E where
  domain := { carrier := {x : ℕ → E | ∃ L : E, P x L}, zero_mem' := ⟨0, hzero⟩,
              add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, hadd hx hy⟩,
              smul_mem' := fun c _ ⟨_, hx⟩ ↦ ⟨_, hsmul c hx⟩ }
  toFun :=
    { toFun := fun x ↦ Classical.choose x.2
      map_add' := fun x y ↦ by
        have hxy := hadd (Classical.choose_spec x.2) (Classical.choose_spec y.2)
        exact huniq (Classical.choose_spec (show ∃ L, P (x.1 + y.1) L from ⟨_, hxy⟩)) hxy
      map_smul' := fun c x ↦ by
        have hcx := hsmul c (Classical.choose_spec x.2)
        simpa only [RingHom.id_apply] using
          huniq (Classical.choose_spec (show ∃ L, P (c • x.1) L from ⟨_, hcx⟩)) hcx }

/-! ### Theorem 3.3 Counterexample: Literal `ε = 0` Preservation Fails Korovkin -/

section FastCounterexample
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convergence at norm rate `O(1 / (n + 1))` in a real normed space `E`. -/
def IsFastConvergentTo (x : ℕ → E) (L : E) : Prop :=
  ∃ M : ℝ, ∀ n : ℕ, ‖x n - L‖ ≤ M / ((n : ℝ) + 1)
omit [NormedSpace ℝ E] in
theorem IsFastConvergentTo.tendsto {x : ℕ → E} {L : E} (hx : IsFastConvergentTo x L) :
    Tendsto x atTop (𝓝 L) := by
  obtain ⟨M, hM⟩ := hx; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinv : Tendsto (fun n : ℕ ↦ max 0 M * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (max 0 M)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hM n).trans ?_) hinv
  rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (le_max_right 0 M) (by positivity)
/-- Linear summability method `fastMethod F` for `O(1 / (n + 1))` norm convergence. -/
noncomputable def fastMethod (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℕ → F) →ₗ.[ℝ] F :=
  mkSummabilityMethod IsFastConvergentTo ⟨0, fun _ ↦ by simp⟩
    (fun ⟨Mx, hMx⟩ ⟨My, hMy⟩ ↦ ⟨Mx + My, fun n ↦ by
      rw [Pi.add_apply, add_sub_add_comm, add_div]
      exact (norm_add_le _ _).trans (add_le_add (hMx n) (hMy n))⟩)
    (fun c _ _ ⟨M, hM⟩ ↦ ⟨|c| * M, fun n ↦ by
      rw [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg c)⟩)
    (fun h₁ h₂ ↦ tendsto_nhds_unique h₁.tendsto h₂.tendsto)
@[simp, grind =]
theorem rConvergesTo_fastMethod_iff (x : ℕ → E) (L : E) :
    RConvergesTo (fastMethod E) x L ↔ IsFastConvergentTo x L := by
  refine ⟨fun ⟨hx, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmem : ∃ L', IsFastConvergentTo x L' := hx; exact heq ▸ Classical.choose_spec hmem
  · have hmem : ∃ L', IsFastConvergentTo x L' := ⟨L, h⟩
    exact ⟨hmem, tendsto_nhds_unique (Classical.choose_spec hmem).tendsto h.tendsto⟩
theorem isTailInvariant_fastMethod : IsTailInvariant (fastMethod E) := fun x hx n₀ ↦ by
  have hmem : ∃ L, IsFastConvergentTo x L := hx
  obtain ⟨M, hM⟩ := Classical.choose_spec hmem
  have hshift : RConvergesTo (fastMethod E) (fun n ↦ x (n + n₀)) (Classical.choose hmem) := by
    rw [rConvergesTo_fastMethod_iff]; refine ⟨max 0 M, fun n ↦ (hM (n + n₀)).trans ?_⟩
    exact (div_le_div_of_nonneg_right (le_max_right 0 M) (by positivity)).trans
      (div_le_div_of_nonneg_left (le_max_left 0 M) (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (Nat.le_add_right n n₀)))
  exact ⟨hshift.mem_domain, hshift.apply_eq⟩
/-- `fastMethod E` satisfies homogeneous norm-inequality preservation (`PreservesInequalities`). -/
theorem preservesInequalities_fastMethod : PreservesInequalities (fastMethod E) := by
  intro w x y z w₀ x₀ y₀ z₀ C hC hbd hx hy hz
  rw [rConvergesTo_fastMethod_iff] at hx hy hz ⊢
  obtain ⟨Mx, hMx⟩ := hx; obtain ⟨My, hMy⟩ := hy; obtain ⟨Mz, hMz⟩ := hz
  refine ⟨C * (Mx + My + Mz), fun n ↦ (hbd n).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hMx n) (hMy n)) (hMz n))
    hC.le).trans_eq (by ring)
/-- `fastMethod E` also satisfies homogeneous lattice order-inequality preservation
(`PreservesOrderInequalities`). -/
theorem preservesOrderInequalities_fastMethod [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] :
    PreservesOrderInequalities (fastMethod E) := by
  refine fun w x y z w₀ x₀ y₀ z₀ C hC hlo hhi hx hy hz ↦
    preservesInequalities_fastMethod w x y z w₀ x₀ y₀ z₀ C hC (fun n ↦ ?_) hx hy hz
  have hneg := hlo n; rw [neg_smul] at hneg
  have hnorm : ‖w n - w₀‖ ≤ ‖C • ((x n - x₀) + (y n - y₀) + (z n - z₀))‖ := by
    rw [← norm_abs_eq_norm (w n - w₀)]
    exact norm_le_norm_of_nonneg_of_le (abs_nonneg _) (abs_le'.mpr ⟨hhi n, neg_le.mp hneg⟩)
  refine hnorm.trans ?_; rw [norm_smul, Real.norm_of_nonneg hC.le]
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hC.le
end FastCounterexample

section SymmDiffOperator
private lemma symmStep_bounds (n : ℕ) (x : unitInterval) :
    0 ≤ (x : ℝ) * (1 - (x : ℝ)) / Real.sqrt ((n : ℝ) + 1) ∧
    (x : ℝ) * (1 - (x : ℝ)) / Real.sqrt ((n : ℝ) + 1) ≤ (x : ℝ) * (1 - (x : ℝ)) :=
  have hx : 0 ≤ (x : ℝ) * (1 - (x : ℝ)) := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
  ⟨div_nonneg hx (by positivity),
    div_le_self hx (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
/-- Left evaluation node `x - x(1 - x) / √(n + 1)` on `[0, 1]`. -/
noncomputable def symmLeftMap (n : ℕ) : C(unitInterval, unitInterval) where
  toFun x := ⟨(x : ℝ) - (x : ℝ) * (1 - (x : ℝ)) / Real.sqrt ((n : ℝ) + 1), by
    obtain ⟨h0, hle⟩ := symmStep_bounds n x
    exact ⟨by nlinarith [sq_nonneg (x : ℝ)], by linarith [x.2.2]⟩⟩
  continuous_toFun := by fun_prop
/-- Right evaluation node `x + x(1 - x) / √(n + 1)` on `[0, 1]`. -/
noncomputable def symmRightMap (n : ℕ) : C(unitInterval, unitInterval) where
  toFun x := ⟨(x : ℝ) + (x : ℝ) * (1 - (x : ℝ)) / Real.sqrt ((n : ℝ) + 1), by
    obtain ⟨h0, hle⟩ := symmStep_bounds n x
    exact ⟨by linarith [x.2.1], by nlinarith [sq_nonneg (1 - (x : ℝ))]⟩⟩
  continuous_toFun := by fun_prop
@[simp] theorem coe_symmLeftMap (n : ℕ) (x : unitInterval) :
    (symmLeftMap n x : ℝ) = (x : ℝ) - (x : ℝ) * (1 - (x : ℝ)) / Real.sqrt ((n : ℝ) + 1) := rfl
@[simp] theorem coe_symmRightMap (n : ℕ) (x : unitInterval) :
    (symmRightMap n x : ℝ) = (x : ℝ) + (x : ℝ) * (1 - (x : ℝ)) / Real.sqrt ((n : ℝ) + 1) := rfl
/-- Two-point symmetric positive linear operator `L_n f(x) = (f(x - δ_n(x)) + f(x + δ_n(x))) / 2`
on `C([0, 1], ℝ)` with `δ_n(x) = x(1 - x) / √(n + 1)`. -/
noncomputable def symmDiffPosLinearMap (n : ℕ) : C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ (2⁻¹ : ℝ) • (f.comp (symmLeftMap n) + f.comp (symmRightMap n))
      map_add' := fun f g ↦ by ext x; simp [smul_eq_mul]; ring
      map_smul' := fun c f ↦ by ext x; simp [smul_eq_mul]; ring }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦
      mul_nonneg (by positivity) (add_nonneg (hf (symmLeftMap n x)) (hf (symmRightMap n x)))
@[simp, grind =]
theorem symmDiffPosLinearMap_apply (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    symmDiffPosLinearMap n f x = (f (symmLeftMap n x) + f (symmRightMap n x)) / 2 := by
  change ((2⁻¹ : ℝ) • (f.comp (symmLeftMap n) + f.comp (symmRightMap n))) x = _
  simp [smul_eq_mul, div_eq_inv_mul]; ring
@[simp] theorem symmDiffPosLinearMap_one (n : ℕ) : symmDiffPosLinearMap n 1 = 1 := by ext x; simp
@[simp] theorem symmDiffPosLinearMap_id (n : ℕ) : symmDiffPosLinearMap n τ₀ = τ₀ := by
  ext x; simp only [symmDiffPosLinearMap_apply, ContinuousMap.restrict_apply,
    ContinuousMap.id_apply, coe_symmLeftMap, coe_symmRightMap]; ring
theorem norm_symmDiffPosLinearMap_sq_sub_le (n : ℕ) :
    ‖symmDiffPosLinearMap n (τ₀ ^ 2) - τ₀ ^ 2‖ ≤ 1 / ((n : ℝ) + 1) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hval : (symmDiffPosLinearMap n (τ₀ ^ 2) - τ₀ ^ 2) x =
      ((x : ℝ) * (1 - (x : ℝ))) ^ 2 / ((n : ℝ) + 1) := by
    simp only [ContinuousMap.sub_apply, symmDiffPosLinearMap_apply, ContinuousMap.pow_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply, coe_symmLeftMap, coe_symmRightMap]
    exact (show _ = ((x : ℝ) * (1 - (x : ℝ)) / Real.sqrt ((n : ℝ) + 1)) ^ 2 by ring).trans
      (by rw [div_pow, Real.sq_sqrt hn0])
  rw [hval, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hn0)]
  have hu0 : 0 ≤ (x : ℝ) * (1 - (x : ℝ)) := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
  have hu1 : (x : ℝ) * (1 - (x : ℝ)) ≤ 1 := by nlinarith [x.2.1, x.2.2]
  exact div_le_div_of_nonneg_right (by nlinarith) hn0
/-- `fastMethod C(unitInterval, ℝ)` is tail-invariant and satisfies both `PreservesInequalities`
and `PreservesOrderInequalities`, and `symmDiffPosLinearMap` `fastMethod`-converges on `1, τ, τ^2`,
yet fails to `fastMethod`-converge on `f(x) = |x - 1/2|` at `x = 1/2`. -/
theorem exists_preservesInequalities_not_korovkin_Icc :
    ∃ (R : (ℕ → C(unitInterval, ℝ)) →ₗ.[ℝ] C(unitInterval, ℝ))
      (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)),
      IsTailInvariant R ∧ PreservesInequalities R ∧ PreservesOrderInequalities R ∧
      RConvergesTo R (fun n ↦ L n 1) 1 ∧ RConvergesTo R (fun n ↦ L n τ₀) τ₀ ∧
      RConvergesTo R (fun n ↦ L n (τ₀ ^ 2)) (τ₀ ^ 2) ∧
      ∃ f : C(unitInterval, ℝ), ¬ RConvergesTo R (fun n ↦ L n f) f := by
  let f : C(unitInterval, ℝ) := |τ₀ - .const unitInterval (1 / 2 : ℝ)|
  refine ⟨fastMethod C(unitInterval, ℝ), symmDiffPosLinearMap, isTailInvariant_fastMethod,
    preservesInequalities_fastMethod, preservesOrderInequalities_fastMethod,
    (rConvergesTo_fastMethod_iff _ _).mpr ⟨0, fun _ ↦ by simp⟩,
    (rConvergesTo_fastMethod_iff _ _).mpr ⟨0, fun _ ↦ by simp⟩,
    (rConvergesTo_fastMethod_iff _ _).mpr ⟨1, norm_symmDiffPosLinearMap_sq_sub_le⟩, f, ?_⟩
  rw [rConvergesTo_fastMethod_iff]; rintro ⟨M, hM⟩
  let x₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((max 0 (4 * M)) ^ 2)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have heval : (symmDiffPosLinearMap n f - f) x₀ = 1 / (4 * Real.sqrt ((n : ℝ) + 1)) := by
    have hδ : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 - 1 / 2) / Real.sqrt ((n : ℝ) + 1) := by positivity
    have hl : (symmLeftMap n x₀ : ℝ) - 1 / 2 =
        -((1 / 2 : ℝ) * (1 - 1 / 2) / Real.sqrt ((n : ℝ) + 1)) := by simp [x₀]
    have hr : (symmRightMap n x₀ : ℝ) - 1 / 2 =
        (1 / 2 : ℝ) * (1 - 1 / 2) / Real.sqrt ((n : ℝ) + 1) := by simp [x₀]
    simp only [f, x₀, ContinuousMap.sub_apply, symmDiffPosLinearMap_apply, ContinuousMap.abs_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply, ContinuousMap.const_apply, sub_self,
      abs_zero, sub_zero, hl, hr, abs_neg, abs_of_nonneg hδ]
    field_simp; ring
  have hpt : 1 / (4 * Real.sqrt ((n : ℝ) + 1)) ≤ M / ((n : ℝ) + 1) := by
    have hle := ((symmDiffPosLinearMap n f - f).norm_coe_le_norm x₀).trans (hM n)
    rwa [heval, Real.norm_of_nonneg (by positivity)] at hle
  have hmul : (n : ℝ) + 1 ≤ 4 * M * Real.sqrt ((n : ℝ) + 1) := by
    linarith [(div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt ((n : ℝ) + 1))
      hn1_pos).mp hpt]
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ max 0 (4 * M) :=
    (le_of_mul_le_mul_right (by rwa [Real.mul_self_sqrt hn1_pos.le]) hsqrt_pos).trans
      (le_max_right 0 (4 * M))
  linarith [(Real.sq_sqrt hn1_pos.le).symm.trans_le (pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2)]
end SymmDiffOperator

/-! ### Repaired Theorem 3.3: Korovkin's Equivalence via Shisha–Mond Bounds -/

section RepairedKorovkin
private lemma exists_pos_modulusOfContinuity_lt (f : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.modulusOfContinuity f δ < ε := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (Metric.tendsto_modulusOfContinuity_of_compactSpace f) ε hε
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, ?_⟩
  have hd := hδ₀ (show δ₀ / 2 ∈ Set.Ioi (0 : ℝ) from half_pos hδ₀_pos) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀_pos)]; exact half_lt_self hδ₀_pos)
  simpa only [Real.dist_eq, sub_zero,
    abs_of_nonneg (Metric.modulusOfContinuity_nonneg f (δ₀ / 2))] using hd
/-- Pointwise Shisha–Mond bound on `C([0, 1], ℝ)` dominating `|L f x - f x|` uniformly in `L, x`. -/
theorem exists_pos_abs_apply_sub_le_korovkin (f : C(unitInterval, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) (x : unitInterval),
      |L f x - f x| ≤ ε +
        C * (|L 1 x - 1| + |L τ₀ x - τ₀ x| + |L (τ₀ ^ 2) x - (τ₀ ^ 2) x|) := by
  obtain ⟨δ, hδ_pos, hω_lt⟩ := exists_pos_modulusOfContinuity_lt f hε
  let ω : ℝ := Metric.modulusOfContinuity f δ
  have hω_nn : 0 ≤ ω := Metric.modulusOfContinuity_nonneg f δ
  refine ⟨‖f‖ + ω + 2 * ω / δ ^ 2 + 1, by positivity, fun L x ↦ ?_⟩
  have hsm := L.abs_apply_sub_le_shishaMond_sq f x hδ_pos
  have hfx : |f x| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
  set d₀ : ℝ := |L 1 x - 1|; set d₁ : ℝ := |L τ₀ x - τ₀ x|
  set d₂ : ℝ := |L (τ₀ ^ 2) x - (τ₀ ^ 2) x|; set S : ℝ := d₀ + d₁ + d₂
  have hd₀ : 0 ≤ d₀ := abs_nonneg _; have hd₁ : 0 ≤ d₁ := abs_nonneg _
  have hd₂ : 0 ≤ d₂ := abs_nonneg _; have h1S : d₀ ≤ S := by linarith
  have hμ2 : L.centralMoment 2 x ≤ 2 * S := by
    have hτ2x : (τ₀ ^ 2) x = (x : ℝ) ^ 2 := by simp
    have hτx : τ₀ x = (x : ℝ) := rfl
    rw [L.centralMoment_two x, show L (τ₀ ^ 2) x - 2 * (x : ℝ) * L τ₀ x + (x : ℝ) ^ 2 * L 1 x =
      (L (τ₀ ^ 2) x - (τ₀ ^ 2) x) - 2 * (x : ℝ) * (L τ₀ x - τ₀ x) + (x : ℝ) ^ 2 * (L 1 x - 1) by
        rw [hτ2x, hτx]; ring]
    have hx_abs : |(x : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [x.2.1], x.2.2⟩
    have hx2 : (x : ℝ) ^ 2 ≤ 1 := by nlinarith [x.2.1, x.2.2]
    have h2 : -(2 * (x : ℝ) * (L τ₀ x - τ₀ x)) ≤ 2 * d₁ := (neg_le_abs _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx_abs zero_le_two) hd₁).trans_eq (by ring))
    have h3 : (x : ℝ) ^ 2 * (L 1 x - 1) ≤ d₀ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hx2 hd₀).trans_eq (one_mul _))
    linarith [le_abs_self (L (τ₀ ^ 2) x - (τ₀ ^ 2) x)]
  have hstep1 : |f x| * d₀ + (L 1 x + L.centralMoment 2 x / δ ^ 2) * ω ≤
      ‖f‖ * S + (1 + S + (2 * S) / δ ^ 2) * ω :=
    add_le_add (mul_le_mul hfx h1S hd₀ (norm_nonneg f)) (mul_le_mul_of_nonneg_right
      (add_le_add (by linarith [le_abs_self (L 1 x - 1)])
        (div_le_div_of_nonneg_right hμ2 (sq_nonneg δ))) hω_nn)
  have hS0 : 0 ≤ S := by positivity
  refine (hsm.trans hstep1).trans (by nlinarith [show ‖f‖ * S + (1 + S + (2 * S) / δ ^ 2) * ω =
    ω + (‖f‖ + ω + 2 * ω / δ ^ 2) * S by ring])
/-- Korovkin's equivalence on `C([0, 1], ℝ)` for any summability method satisfying
`PreservesAbsOrderInequalities`. -/
theorem korovkin_Icc_of_preservesAbsOrderInequalities
    {R : (ℕ → C(unitInterval, ℝ)) →ₗ.[ℝ] C(unitInterval, ℝ)} (hR : PreservesAbsOrderInequalities R)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ), RConvergesTo R (fun n ↦ L n f) f) ↔
      RConvergesTo R (fun n ↦ L n 1) 1 ∧ RConvergesTo R (fun n ↦ L n τ₀) τ₀ ∧
      RConvergesTo R (fun n ↦ L n (τ₀ ^ 2)) (τ₀ ^ 2) := by
  refine ⟨fun h ↦ ⟨h 1, h τ₀, h (τ₀ ^ 2)⟩, fun ⟨h1, hτ, hτ2⟩ f ↦ ?_⟩
  refine hR (fun n ↦ L n f) (fun n ↦ L n 1) (fun n ↦ L n τ₀) (fun n ↦ L n (τ₀ ^ 2)) f 1 τ₀ (τ₀ ^ 2)
    1 (ContinuousMap.le_def.mpr fun _ ↦ zero_le_one) (fun ε hε ↦ ?_) h1 hτ hτ2
  obtain ⟨C, hC, hpt⟩ := exists_pos_abs_apply_sub_le_korovkin f hε
  refine ⟨C, hC, fun n ↦ ContinuousMap.le_def.mpr fun x ↦ ?_⟩
  simpa only [ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] using hpt (L n) x
/-- Korovkin's equivalence on `C([0, 1], ℝ)` for any summability method satisfying
`PreservesEpsInequalities`. -/
theorem korovkin_Icc_of_preservesEpsInequalities
    {R : (ℕ → C(unitInterval, ℝ)) →ₗ.[ℝ] C(unitInterval, ℝ)} (hR : PreservesEpsInequalities R)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ), RConvergesTo R (fun n ↦ L n f) f) ↔
      RConvergesTo R (fun n ↦ L n 1) 1 ∧ RConvergesTo R (fun n ↦ L n τ₀) τ₀ ∧
      RConvergesTo R (fun n ↦ L n (τ₀ ^ 2)) (τ₀ ^ 2) :=
  korovkin_Icc_of_preservesAbsOrderInequalities hR.preservesAbsOrderInequalities L
/-- Korovkin's equivalence on `C([0, 1], ℝ)` for any summability method satisfying
`PreservesOrderSandwich`. -/
theorem korovkin_Icc_of_preservesOrderSandwich
    {R : (ℕ → C(unitInterval, ℝ)) →ₗ.[ℝ] C(unitInterval, ℝ)} (hR : PreservesOrderSandwich R)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ), RConvergesTo R (fun n ↦ L n f) f) ↔
      RConvergesTo R (fun n ↦ L n 1) 1 ∧ RConvergesTo R (fun n ↦ L n τ₀) τ₀ ∧
      RConvergesTo R (fun n ↦ L n (τ₀ ^ 2)) (τ₀ ^ 2) := by
  refine ⟨fun h ↦ ⟨h 1, h τ₀, h (τ₀ ^ 2)⟩, fun ⟨h1, hτ, hτ2⟩ f ↦ ?_⟩
  let mulCLM : C(unitInterval, ℝ) → C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
    fun g ↦ ContinuousLinearMap.mulLeftRight ℝ C(unitInterval, ℝ) g 1
  have hmul : ∀ g h : C(unitInterval, ℝ), mulCLM g h = g * h := fun g h ↦ by simp [mulCLM]
  have hfL1 : RConvergesTo R (fun n ↦ f * L n 1) f := by
    simpa only [hmul, mul_one] using hR.1 (mulCLM f) (fun n ↦ L n 1) 1 h1
  have hx_conv : RConvergesTo R (fun n ↦ L n (τ₀ ^ 2) - ((2 : ℝ) • τ₀) * L n τ₀) (-τ₀ ^ 2) := by
    have hsub := hτ2.sub (by
      simpa only [hmul] using hR.1 (mulCLM ((2 : ℝ) • τ₀)) (fun n ↦ L n τ₀) τ₀ hτ)
    rwa [show τ₀ ^ 2 - ((2 : ℝ) • τ₀) * τ₀ = -τ₀ ^ 2 by ext t; simp [smul_eq_mul]; ring] at hsub
  have hy_conv : RConvergesTo R (fun n ↦ (τ₀ ^ 2) * L n 1) (τ₀ ^ 2) := by
    simpa only [hmul, mul_one] using hR.1 (mulCLM (τ₀ ^ 2)) (fun n ↦ L n 1) 1 h1
  have hv_conv : RConvergesTo R (fun n ↦ L n f - f * L n 1) 0 := by
    refine hR.2 (fun n ↦ L n f - f * L n 1) (fun n ↦ L n (τ₀ ^ 2) - ((2 : ℝ) • τ₀) * L n τ₀)
      (fun n ↦ (τ₀ ^ 2) * L n 1) (fun n ↦ L n 1) 0 (-τ₀ ^ 2) (τ₀ ^ 2) 1 1
      (ContinuousMap.le_def.mpr fun _ ↦ zero_le_one) (fun ε hε ↦ ?_) hx_conv hy_conv h1
    obtain ⟨δ, hδ_pos, hω_lt⟩ := exists_pos_modulusOfContinuity_lt f hε
    let ω : ℝ := Metric.modulusOfContinuity f δ
    let B : ℝ := ε / δ ^ 2
    have hB_pos : 0 < B := div_pos hε (sq_pos_of_pos hδ_pos)
    refine ⟨B, hB_pos, B, hB_pos, ε, hε, fun n ↦ ContinuousMap.le_def.mpr fun x ↦ ?_⟩
    let g : C(unitInterval, ℝ) := f - f x • 1
    have hmod_eq : Metric.modulusOfContinuity g δ = ω := by
      simp only [ω, Metric.modulusOfContinuity_apply, Metric.modulusOfContinuityOn_def]
      congr 1; ext r; simp only [mem_image, Prod.exists]
      exact ⟨fun ⟨a, b, hab, hr⟩ ↦ ⟨a, b, hab, by simpa [g] using hr⟩,
        fun ⟨a, b, hab, hr⟩ ↦ ⟨a, b, hab, by simpa [g] using hr⟩⟩
    have hsm := (L n).abs_apply_sub_le_shishaMond_sq g x hδ_pos
    rw [show g x = 0 by simp [g], abs_zero, zero_mul, zero_add, sub_zero,
      show L n g x = L n f x - f x * L n 1 x by simp [g, map_sub, map_smul, smul_eq_mul],
      hmod_eq] at hsm
    have hL1_nn : 0 ≤ L n 1 x := (L n).map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ zero_le_one) x
    have hμ2_nn : 0 ≤ (L n).centralMoment 2 x := (L n).centralMoment_two_nonneg x
    have hstep : (L n 1 x + (L n).centralMoment 2 x / δ ^ 2) * ω ≤
        ε * L n 1 x + B * (L n).centralMoment 2 x :=
      (mul_le_mul_of_nonneg_left hω_lt.le (by positivity)).trans_eq (by dsimp [B]; ring)
    rw [sub_zero]; simp only [ContinuousMap.abs_apply, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, ContinuousMap.neg_apply, ContinuousMap.pow_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply, smul_eq_mul]
    exact (hsm.trans hstep).trans_eq (by rw [(L n).centralMoment_two x]; ring)
  have hsum := hv_conv.add hfL1
  rwa [show ((fun n ↦ L n f - f * L n 1) + fun n ↦ f * L n 1) = fun n ↦ L n f by ext n x; simp,
    zero_add] at hsum
end RepairedKorovkin

/-! ### Remark 3.4: Necessity of Inequality Preservation via Bernstein Operators -/

section Remark34
/-- Underlying map of Lagrange quadratic interpolation at `0, 1/2, 1` on `C([0, 1], ℝ)`. -/
noncomputable def quadraticProjFun (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun x := f ⟨0, by norm_num⟩ * (1 - (x : ℝ)) * (1 - 2 * (x : ℝ)) +
    4 * f ⟨1 / 2, by norm_num⟩ * (x : ℝ) * (1 - (x : ℝ)) +
    f ⟨1, by norm_num⟩ * (x : ℝ) * (2 * (x : ℝ) - 1)
  continuous_toFun := by fun_prop
/-- Lagrange quadratic projection `T : C([0, 1], ℝ) →ₗ[ℝ] C([0, 1], ℝ)` onto `span {1, τ, τ^2}`. -/
noncomputable def quadraticProjMap : C(unitInterval, ℝ) →ₗ[ℝ] C(unitInterval, ℝ) where
  toFun := quadraticProjFun
  map_add' f g := by ext x; simp [quadraticProjFun]; ring
  map_smul' c f := by ext x; simp [quadraticProjFun, smul_eq_mul]; ring
theorem continuous_quadraticProjMap : Continuous quadraticProjMap := by
  have heq : ⇑quadraticProjMap = fun f : C(unitInterval, ℝ) ↦
      f ⟨0, by norm_num⟩ • ((2 : ℝ) • τ₀ ^ 2 - (3 : ℝ) • τ₀ + 1) +
      f ⟨1 / 2, by norm_num⟩ • ((-4 : ℝ) • τ₀ ^ 2 + (4 : ℝ) • τ₀) +
      f ⟨1, by norm_num⟩ • ((2 : ℝ) • τ₀ ^ 2 - τ₀) := by
    ext f x; simp [quadraticProjMap, quadraticProjFun, smul_eq_mul]; ring
  rw [heq]; fun_prop
@[simp] theorem quadraticProjMap_apply (f : C(unitInterval, ℝ)) (x : unitInterval) :
    quadraticProjMap f x = f ⟨0, by norm_num⟩ * (1 - (x : ℝ)) * (1 - 2 * (x : ℝ)) +
      4 * f ⟨1 / 2, by norm_num⟩ * (x : ℝ) * (1 - (x : ℝ)) +
      f ⟨1, by norm_num⟩ * (x : ℝ) * (2 * (x : ℝ) - 1) := rfl
@[simp] theorem quadraticProjMap_one : quadraticProjMap 1 = 1 := by ext x; simp; ring
@[simp] theorem quadraticProjMap_id : quadraticProjMap τ₀ = τ₀ := by ext x; simp; ring
@[simp] theorem quadraticProjMap_sq : quadraticProjMap (τ₀ ^ 2) = τ₀ ^ 2 := by ext x; simp; ring
/-- `quadraticProjMap` has range `Submodule.span ℝ {1, τ, τ^2}` and fixes its range pointwise. -/
theorem range_quadraticProjMap :
    LinearMap.range quadraticProjMap = Submodule.span ℝ {1, τ₀, τ₀ ^ 2} := by
  let S := Submodule.span ℝ ({1, τ₀, τ₀ ^ 2} : Set C(unitInterval, ℝ))
  have h1 : (1 : C(unitInterval, ℝ)) ∈ S := Submodule.subset_span (by simp)
  have hτ : τ₀ ∈ S := Submodule.subset_span (by simp)
  have hτ2 : τ₀ ^ 2 ∈ S := Submodule.subset_span (by simp)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨f, rfl⟩
    rw [show quadraticProjMap f = f ⟨0, by norm_num⟩ • ((2 : ℝ) • τ₀ ^ 2 - (3 : ℝ) • τ₀ + 1) +
      f ⟨1 / 2, by norm_num⟩ • ((-4 : ℝ) • τ₀ ^ 2 + (4 : ℝ) • τ₀) +
      f ⟨1, by norm_num⟩ • ((2 : ℝ) • τ₀ ^ 2 - τ₀) by ext x; simp [smul_eq_mul]; ring]
    exact S.add_mem (S.add_mem
      (S.smul_mem _ (S.add_mem (S.sub_mem (S.smul_mem _ hτ2) (S.smul_mem _ hτ)) h1))
      (S.smul_mem _ (S.add_mem (S.smul_mem _ hτ2) (S.smul_mem _ hτ))))
      (S.smul_mem _ (S.sub_mem (S.smul_mem _ hτ2) hτ))
  · rintro g (rfl | rfl | rfl)
    · exact ⟨1, quadraticProjMap_one⟩
    · exact ⟨τ₀, quadraticProjMap_id⟩
    · exact ⟨τ₀ ^ 2, quadraticProjMap_sq⟩
/-- `quadraticProjMap` maps `τ^3` to `(3/2) τ^2 - (1/2) τ ≠ τ^3`. -/
theorem quadraticProjMap_cube_eq :
    quadraticProjMap (τ₀ ^ 3) = (3 / 2 : ℝ) • τ₀ ^ 2 - (1 / 2 : ℝ) • τ₀ := by
  ext x; simp [smul_eq_mul]; ring
theorem quadraticProjMap_cube_ne : quadraticProjMap (τ₀ ^ 3) ≠ τ₀ ^ 3 := fun h ↦ by
  have hval := DFunLike.congr_fun h ⟨1 / 4, by norm_num⟩
  simp only [quadraticProjMap_apply, ContinuousMap.pow_apply, ContinuousMap.restrict_apply,
    ContinuousMap.id_apply] at hval; norm_num at hval
/-- Linear summability method defined by `quadraticProjMap (f_n) → f` uniformly on `[0, 1]`. -/
noncomputable def quadraticProjMethod :
    (ℕ → C(unitInterval, ℝ)) →ₗ.[ℝ] C(unitInterval, ℝ) :=
  mkSummabilityMethod (fun x L ↦ Tendsto (fun n ↦ quadraticProjMap (x n)) atTop (𝓝 L)) (by simp)
    (fun hx hy ↦ by simpa only [Pi.add_apply, map_add] using hx.add hy)
    (fun c _ _ hx ↦ by simpa only [Pi.smul_apply, map_smul] using hx.const_smul c)
    (fun h₁ h₂ ↦ tendsto_nhds_unique h₁ h₂)
@[simp, grind =]
theorem rConvergesTo_quadraticProjMethod_iff (x : ℕ → C(unitInterval, ℝ))
    (L : C(unitInterval, ℝ)) :
    RConvergesTo quadraticProjMethod x L ↔
      Tendsto (fun n ↦ quadraticProjMap (x n)) atTop (𝓝 L) := by
  refine ⟨fun ⟨hx, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmem : ∃ L', Tendsto (fun n ↦ quadraticProjMap (x n)) atTop (𝓝 L') := hx
    exact heq ▸ Classical.choose_spec hmem
  · have hmem : ∃ L', Tendsto (fun n ↦ quadraticProjMap (x n)) atTop (𝓝 L') := ⟨L, h⟩
    exact ⟨hmem, tendsto_nhds_unique (Classical.choose_spec hmem) h⟩
/-- Explicit Bernstein monomial identities and quadratic approximation rate on `[0, 1]`. -/
theorem bernsteinPosLinearMap_id_and_sq {n : ℕ} (hn : n ≠ 0) :
    bernsteinPosLinearMap n τ₀ = τ₀ ∧
    (∀ x : unitInterval,
      bernsteinPosLinearMap n (τ₀ ^ 2) x = (x : ℝ) ^ 2 + (x : ℝ) * (1 - (x : ℝ)) / n) ∧
    ‖bernsteinPosLinearMap n (τ₀ ^ 2) - τ₀ ^ 2‖ ≤ 1 / (n : ℝ) := by
  have hτx : ∀ x : unitInterval, τ₀ x = (x : ℝ) := fun _ ↦ rfl
  have hid : bernsteinPosLinearMap n τ₀ = τ₀ := by
    ext x; have hm1 := bernsteinPosLinearMap_centralMoment_one hn x
    rw [PositiveLinearMap.centralMoment_one, bernsteinPosLinearMap_one,
      ContinuousMap.one_apply, mul_one] at hm1
    rw [hτx x]; set a : ℝ := bernsteinPosLinearMap n _ x; linarith
  have hsq : ∀ x : unitInterval,
      bernsteinPosLinearMap n (τ₀ ^ 2) x = (x : ℝ) ^ 2 + (x : ℝ) * (1 - (x : ℝ)) / n := fun x ↦ by
    have hm2 := bernsteinPosLinearMap_centralMoment_two hn x
    rw [PositiveLinearMap.centralMoment_two, hid, hτx x, bernsteinPosLinearMap_one,
      ContinuousMap.one_apply, mul_one,
      show 2 * (x : ℝ) * (x : ℝ) = 2 * (x : ℝ) ^ 2 by ring] at hm2
    set b : ℝ := bernsteinPosLinearMap n _ x; linarith
  refine ⟨hid, hsq, (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [show (bernsteinPosLinearMap n (τ₀ ^ 2) - τ₀ ^ 2) x = (x : ℝ) * (1 - (x : ℝ)) / n by
      rw [ContinuousMap.sub_apply, hsq x, ContinuousMap.pow_apply, hτx x, add_sub_cancel_left],
    Real.norm_of_nonneg (div_nonneg (mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)) hn_pos.le)]
  exact div_le_div_of_nonneg_right (by nlinarith [x.2.1, x.2.2]) hn_pos.le
/-- `bernsteinPosLinearMap n` sends `1, τ, τ^2` to `1, τ, τ^2` under `quadraticProjMethod`, yet
fails to converge to `τ^3` on `τ^3`. -/
theorem bernstein_quadraticProjMethod_not_korovkin :
    RConvergesTo quadraticProjMethod (fun n ↦ bernsteinPosLinearMap n 1) 1 ∧
    RConvergesTo quadraticProjMethod (fun n ↦ bernsteinPosLinearMap n τ₀) τ₀ ∧
    RConvergesTo quadraticProjMethod (fun n ↦ bernsteinPosLinearMap n (τ₀ ^ 2)) (τ₀ ^ 2) ∧
    ¬ RConvergesTo quadraticProjMethod (fun n ↦ bernsteinPosLinearMap n (τ₀ ^ 3)) (τ₀ ^ 3) ∧
    ¬ PreservesEpsInequalities quadraticProjMethod ∧
    ¬ PreservesAbsOrderInequalities quadraticProjMethod := by
  have hB : ∀ f : C(unitInterval, ℝ),
      RConvergesTo quadraticProjMethod (fun n ↦ bernsteinPosLinearMap n f) (quadraticProjMap f) :=
    fun f ↦ (rConvergesTo_quadraticProjMethod_iff _ _).mpr
      ((continuous_quadraticProjMap.tendsto f).comp (tendsto_bernsteinPosLinearMap f))
  have h1 := hB 1; rw [quadraticProjMap_one] at h1
  have hτ := hB τ₀; rw [quadraticProjMap_id] at hτ
  have hτ2 := hB (τ₀ ^ 2); rw [quadraticProjMap_sq] at hτ2
  have hnot3 : ¬ RConvergesTo quadraticProjMethod (fun n ↦ bernsteinPosLinearMap n (τ₀ ^ 3))
      (τ₀ ^ 3) := fun hc ↦ quadraticProjMap_cube_ne ((hB _).unique hc)
  exact ⟨h1, hτ, hτ2, hnot3,
    fun heps ↦ hnot3 ((korovkin_Icc_of_preservesEpsInequalities heps bernsteinPosLinearMap).mpr
      ⟨h1, hτ, hτ2⟩ _),
    fun habs ↦ hnot3 ((korovkin_Icc_of_preservesAbsOrderInequalities habs bernsteinPosLinearMap).mpr
      ⟨h1, hτ, hτ2⟩ _)⟩
end Remark34

/-! ### Theorems 3.5, 3.7, 3.9 & Corollaries 3.6, 3.8, 3.10: Concrete Summability Methods -/

section IdealSummability
/-- For any proper ideal `I : Order.Ideal (Set ℕ)` and real normed space `E`,
`idealMethod I hI E` satisfies `PreservesEpsInequalities`. -/
theorem preservesEpsInequalities_idealMethod {I : Order.Ideal (Set ℕ)} (hI : I.IsProper)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PreservesEpsInequalities (idealMethod I hI E) := by
  intro w x y z w₀ x₀ y₀ z₀ hbd hx hy hz
  rw [rConvergesTo_idealMethod_iff, Order.Ideal.tendsto_toFilter_iff_dist] at hx hy hz ⊢
  intro η hη; obtain ⟨C, hC, hCbd⟩ := hbd (η / 2) (half_pos hη)
  have hδ : 0 < η / (6 * C) := div_pos hη (by positivity)
  refine I.lower (fun n hn ↦ ?_) (I.sup_mem (I.sup_mem (hx _ hδ) (hy _ hδ)) (hz _ hδ))
  simp only [Set.mem_union, Set.mem_ofPred_eq, dist_eq_norm] at hn ⊢
  by_contra hnot; push Not at hnot; obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
  linarith [hCbd n, (mul_lt_mul_of_pos_left (add_lt_add (add_lt_add h1 h2) h3) hC).trans_eq
    (by field_simp; ring : C * (η / (6 * C) + η / (6 * C) + η / (6 * C)) = η / 2)]
/-- For any proper ideal `I : Order.Ideal (Set ℕ)` and real normed space `E`,
`idealMethod I hI E` satisfies `PreservesInequalities`. -/
theorem preservesInequalities_idealMethod {I : Order.Ideal (Set ℕ)} (hI : I.IsProper)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PreservesInequalities (idealMethod I hI E) :=
  (preservesEpsInequalities_idealMethod hI).preservesInequalities
/-- For any proper ideal `I`, `idealMethod` satisfies `PreservesEpsInequalities` on both
`C([0, 1], ℝ)` and `C(AddCircle (2 * π), ℝ)`. -/
theorem preservesEpsInequalities_idealMethod_Icc_and_addCircleTwoPi
    (I : Order.Ideal (Set ℕ)) [I.IsProper] :
    PreservesEpsInequalities (idealMethod I inferInstance C(unitInterval, ℝ)) ∧
    PreservesEpsInequalities (idealMethod I inferInstance C(AddCircle (2 * Real.pi), ℝ)) ∧
    Nonempty (C(AddCircle (2 * Real.pi), ℝ) ≃ {f : C(unitInterval, ℝ) // f 0 = f 1}) :=
  ⟨preservesEpsInequalities_idealMethod inferInstance,
    preservesEpsInequalities_idealMethod inferInstance,
    ⟨AddCircle.continuousMapEquivLoop (2 * Real.pi) ℝ⟩⟩
/-- `idealMethod I hI E` satisfies `PreservesAbsOrderInequalities` on any solid normed lattice. -/
theorem preservesAbsOrderInequalities_idealMethod {I : Order.Ideal (Set ℕ)} (hI : I.IsProper)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] : PreservesAbsOrderInequalities (idealMethod I hI E) :=
  (preservesEpsInequalities_idealMethod hI).preservesAbsOrderInequalities
/-- Korovkin's equivalence on `C([0, 1], ℝ)` for ideal convergence with respect to any proper
ideal `I : Order.Ideal (Set ℕ)`. -/
theorem korovkin_Icc_ideal (I : Order.Ideal (Set ℕ)) [I.IsProper]
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ),
        RConvergesTo (idealMethod I inferInstance C(unitInterval, ℝ)) (fun n ↦ L n f) f) ↔
      RConvergesTo (idealMethod I inferInstance C(unitInterval, ℝ)) (fun n ↦ L n 1) 1 ∧
      RConvergesTo (idealMethod I inferInstance C(unitInterval, ℝ)) (fun n ↦ L n τ₀) τ₀ ∧
      RConvergesTo (idealMethod I inferInstance C(unitInterval, ℝ))
        (fun n ↦ L n (τ₀ ^ 2)) (τ₀ ^ 2) :=
  korovkin_Icc_of_preservesEpsInequalities (preservesEpsInequalities_idealMethod inferInstance) L
/-- Korovkin's equivalence on `C([0, 1], ℝ)` for statistical convergence
(`Order.Ideal.statisticalIdeal`). -/
theorem korovkin_Icc_statistical (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ),
        RConvergesTo (statisticalMethod C(unitInterval, ℝ)) (fun n ↦ L n f) f) ↔
      RConvergesTo (statisticalMethod C(unitInterval, ℝ)) (fun n ↦ L n 1) 1 ∧
      RConvergesTo (statisticalMethod C(unitInterval, ℝ)) (fun n ↦ L n τ₀) τ₀ ∧
      RConvergesTo (statisticalMethod C(unitInterval, ℝ)) (fun n ↦ L n (τ₀ ^ 2)) (τ₀ ^ 2) :=
  korovkin_Icc_ideal Order.Ideal.statisticalIdeal L
end IdealSummability

section AlmostAndMatrixSummability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- On any real normed lattice with solid norm, `almostMethod E` satisfies
`PreservesOrderSandwich`. -/
theorem preservesOrderSandwich_almostMethod : PreservesOrderSandwich (almostMethod E) :=
  preservesOrderSandwich_of_sandwich
    (fun c ↦ (rConvergesTo_almostMethod_iff _ c).mpr (SequenceSpace.isAlmostConvergentTo_const c))
    (fun T _ _ hx ↦ (rConvergesTo_almostMethod_iff _ _).mpr
      (((rConvergesTo_almostMethod_iff _ _).mp hx).map T))
    (fun _ _ h ↦ (rConvergesTo_almostMethod_iff _ _).mpr
      (SequenceSpace.IsAlmostConvergentTo.of_abs_sub_le_almost fun η hη ↦ by
        obtain ⟨d, Ld, hd, hconv, hnorm⟩ := h η hη
        exact ⟨d, Ld, hd, (rConvergesTo_almostMethod_iff _ _).mp hconv, hnorm⟩))
/-- On any real normed lattice with solid norm, `almostMethod E` satisfies
`PreservesOrderInequalities`. -/
theorem preservesOrderInequalities_almostMethod : PreservesOrderInequalities (almostMethod E) :=
  fun _ _ _ _ _ _ _ _ _ _ hlo hhi hx hy hz ↦ (rConvergesTo_almostMethod_iff _ _).mpr
    (SequenceSpace.IsAlmostConvergentTo.of_order_inequality hlo hhi
      ((rConvergesTo_almostMethod_iff _ _).mp hx) ((rConvergesTo_almostMethod_iff _ _).mp hy)
      ((rConvergesTo_almostMethod_iff _ _).mp hz))
/-- Korovkin's equivalence on `C([0, 1], ℝ)` for uniform almost convergence (`almostMethod`). -/
theorem korovkin_Icc_almost (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ),
        RConvergesTo (almostMethod C(unitInterval, ℝ)) (fun n ↦ L n f) f) ↔
      RConvergesTo (almostMethod C(unitInterval, ℝ)) (fun n ↦ L n 1) 1 ∧
      RConvergesTo (almostMethod C(unitInterval, ℝ)) (fun n ↦ L n τ₀) τ₀ ∧
      RConvergesTo (almostMethod C(unitInterval, ℝ)) (fun n ↦ L n (τ₀ ^ 2)) (τ₀ ^ 2) :=
  korovkin_Icc_of_preservesOrderSandwich preservesOrderSandwich_almostMethod L
omit [NormedSpace ℝ E] [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma abs_finset_sum_le (s : Finset ℕ) (f : ℕ → E) : |∑ j ∈ s, f j| ≤ ∑ j ∈ s, |f j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
omit [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma isMatrixConvergentTo_const {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A) (c : E) :
    IsMatrixConvergentTo A (fun _ ↦ c) c := by
  obtain ⟨_, ⟨_, hM⟩, hrow_one⟩ := (isRegularRealMatrix_iff A).mp hA
  refine ⟨fun i ↦ (∑' j, A i j) • c, fun i ↦ ?_,
    by simpa only [one_smul] using hrow_one.smul_const c⟩
  simpa only [Finset.sum_smul] using (hM i).1.of_abs.hasSum.tendsto_sum_nat.smul_const c
private theorem isMatrixConvergentTo_of_abs_sub_le [CompleteSpace E] {A : ℕ → ℕ → ℝ}
    (hA : IsRegularRealMatrix A) (hnonneg : ∀ i j : ℕ, 0 ≤ A i j) {w : ℕ → E} {w₀ : E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ → E) (Ld : E),
      (∀ j : ℕ, |w j - w₀| ≤ d j) ∧ IsMatrixConvergentTo A d Ld ∧ ‖Ld‖ < ε) :
    IsMatrixConvergentTo A w w₀ := by
  obtain ⟨_, ⟨_, hM⟩, hrow_one⟩ := (isRegularRealMatrix_iff A).mp hA
  have hsum_abs_le : ∀ (s : Finset ℕ) (i : ℕ) (d : ℕ → E), (∀ j, |w j - w₀| ≤ d j) →
      ‖∑ j ∈ s, A i j • (w j - w₀)‖ ≤ ‖∑ j ∈ s, A i j • d j‖ := fun s i d hd ↦ by
    have habs : |∑ j ∈ s, A i j • (w j - w₀)| ≤ ∑ j ∈ s, A i j • d j :=
      (abs_finset_sum_le s _).trans (Finset.sum_le_sum fun j _ ↦ abs_le'.mpr
        ⟨smul_le_smul_of_nonneg_left ((le_abs_self _).trans (hd j)) (hnonneg i j), by
          rw [← smul_neg]
          exact smul_le_smul_of_nonneg_left ((neg_le_abs _).trans (hd j)) (hnonneg i j)⟩)
    rw [← norm_abs_eq_norm (∑ j ∈ s, A i j • (w j - w₀))]
    exact norm_le_norm_of_nonneg_of_le (abs_nonneg _) habs
  have hrow_conv : ∀ i : ℕ,
      ∃ τi : E, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, A i j • (w j - w₀)) atTop (𝓝 τi) := by
    obtain ⟨d₁, _, hd₁, ⟨σ₁, hσ₁, _⟩, _⟩ := h 1 zero_lt_one
    intro i; refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp (hσ₁ i).cauchySeq η hη
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have hIco : ∀ a b : ℕ, a ≤ b →
        dist (∑ j ∈ Finset.range a, A i j • (w j - w₀))
          (∑ j ∈ Finset.range b, A i j • (w j - w₀)) ≤
        dist (∑ j ∈ Finset.range a, A i j • d₁ j)
          (∑ j ∈ Finset.range b, A i j • d₁ j) := fun a b hab ↦ by
      rw [dist_comm, dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hab,
        dist_comm (∑ j ∈ Finset.range a, A i j • d₁ j), dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hab]
      exact hsum_abs_le (Finset.Ico a b) i d₁ hd₁
    rcases le_total m n with hmn | hnm
    · exact (hIco m n hmn).trans_lt (hN₀ m hm n hn)
    · rw [dist_comm]; exact (hIco n m hnm).trans_lt (hN₀ n hn m hm)
  choose τ hτ using hrow_conv
  have hτ_zero : Tendsto τ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨d, Ld, hd, ⟨σd, hσd, hLd_lim⟩, hLd_norm⟩ := h (η / 2) (half_pos hη)
    obtain ⟨I₀, hI₀⟩ := Metric.tendsto_atTop.mp hLd_lim (η / 2) (half_pos hη)
    refine ⟨I₀, fun i hi ↦ ?_⟩; rw [dist_zero_right]
    have hle_i : ‖τ i‖ ≤ ‖σd i‖ := le_of_tendsto_of_tendsto (hτ i).norm (hσd i).norm
      (Eventually.of_forall fun N ↦ hsum_abs_le (Finset.range N) i d hd)
    calc ‖τ i‖ ≤ ‖(σd i - Ld) + Ld‖ := by rwa [sub_add_cancel]
      _ ≤ ‖σd i - Ld‖ + ‖Ld‖ := norm_add_le _ _
      _ < η := (add_lt_add (by simpa [dist_eq_norm] using hI₀ i hi)
          hLd_norm).trans_eq (add_halves η)
  refine ⟨fun i ↦ τ i + (∑' j, A i j) • w₀, fun i ↦ ?_,
    by simpa only [zero_add, one_smul] using hτ_zero.add (hrow_one.smul_const w₀)⟩
  exact ((hτ i).add ((hM i).1.of_abs.hasSum.tendsto_sum_nat.smul_const w₀)).congr fun N ↦ by
    simp only [Finset.sum_smul, ← Finset.sum_add_distrib, smul_sub, sub_add_cancel]
/-- On any complete real normed lattice with solid norm, `matrixMethod A E` satisfies
`PreservesOrderSandwich` for every nonnegative regular real matrix `A`. -/
theorem preservesOrderSandwich_matrixMethod [CompleteSpace E] {A : ℕ → ℕ → ℝ}
    (hA : IsRegularRealMatrix A) (hnonneg : ∀ i j : ℕ, 0 ≤ A i j) :
    PreservesOrderSandwich (matrixMethod A E) :=
  preservesOrderSandwich_of_sandwich
    (fun c ↦ (rConvergesTo_matrixMethod_iff A _ c).mpr (isMatrixConvergentTo_const hA c))
    (fun T _ x₀ hx ↦ by
      rw [rConvergesTo_matrixMethod_iff, isMatrixConvergentTo_def] at hx ⊢
      rcases hx with ⟨σ, hσ, hlim⟩
      refine ⟨fun i ↦ T (σ i), fun i ↦ ?_, (T.continuous.tendsto x₀).comp hlim⟩
      exact ((T.continuous.tendsto (σ i)).comp (hσ i)).congr fun N ↦ by
        simp only [Function.comp_apply, map_sum, map_smul])
    (fun _ _ h ↦ (rConvergesTo_matrixMethod_iff A _ _).mpr
      (isMatrixConvergentTo_of_abs_sub_le hA hnonneg fun η hη ↦ by
        obtain ⟨d, Ld, hd, hconv, hnorm⟩ := h η hη
        exact ⟨d, Ld, hd, (rConvergesTo_matrixMethod_iff A _ _).mp hconv, hnorm⟩))
/-- On any complete real normed lattice with solid norm, `matrixMethod A E` satisfies
`PreservesOrderInequalities` for every nonnegative regular real matrix `A`. -/
theorem preservesOrderInequalities_matrixMethod [CompleteSpace E] {A : ℕ → ℕ → ℝ}
    (hA : IsRegularRealMatrix A) (hnonneg : ∀ i j : ℕ, 0 ≤ A i j) :
    PreservesOrderInequalities (matrixMethod A E) :=
  (preservesOrderSandwich_matrixMethod hA hnonneg).preservesOrderInequalities
/-- Korovkin's equivalence on `C([0, 1], ℝ)` for any nonnegative regular real matrix `A`. -/
theorem korovkin_Icc_matrix_nonneg {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A)
    (hnonneg : ∀ i j : ℕ, 0 ≤ A i j) (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ),
        RConvergesTo (matrixMethod A C(unitInterval, ℝ)) (fun n ↦ L n f) f) ↔
      RConvergesTo (matrixMethod A C(unitInterval, ℝ)) (fun n ↦ L n 1) 1 ∧
      RConvergesTo (matrixMethod A C(unitInterval, ℝ)) (fun n ↦ L n τ₀) τ₀ ∧
      RConvergesTo (matrixMethod A C(unitInterval, ℝ)) (fun n ↦ L n (τ₀ ^ 2)) (τ₀ ^ 2) :=
  korovkin_Icc_of_preservesOrderSandwich (preservesOrderSandwich_matrixMethod hA hnonneg) L
end AlmostAndMatrixSummability

end Papers.arxiv_2307_02237
