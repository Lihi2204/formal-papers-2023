module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valérie Berthé, Karma Dajani, Charlene
   Kalle, Ela Krawczyk, Hamide Suluyer (H. Kuru), Andrea Thevis, "Rational approximations,
   multidimensional continued fractions and lattice reduction", arXiv:2303.07777,
   https://arxiv.org/abs/2303.07777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07777.Defs
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import PaperLib.Algebra.ContinuedFractions.Cylinders
import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Algebra.GeneralisedGaussKuzmin.KhinchinLaw
import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import PaperLib.Probability.Ergodic.KingmanSubadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Int

/-!
# Ergodic Theory, Lyapunov Exponents, Digit Densities, Lévy's and Lochs's Theorems

Formalization of the ergodic-theoretic results from Berthé–Dajani–Kalle–Krawczyk–Kuru–Thevis
(arXiv:2303.07777), proved under standard Lean axioms:
- Section 3.3 (Theorem 3.3, Arnold 1998 Thm 3.4.11): exterior-power compound operator properties,
  almost-everywhere existence of Lyapunov exponents (`lyapunov_exponents_exist_ae`) via Kingman's
  subadditive ergodic theorem, and a non-vacuity witness (`lyapunov_exponents_exist_ae_witness`).
- Section 4.4: Birkhoff's pointwise ergodic theorem (Theorem 4.3, `birkhoff_ergodic_theorem`),
  Gauss–Kuzmin digit density (Theorem 4.4, `cf_digit_density_ae`), Lévy's theorem (Eq. (4.3),
  `levy_theorem_ae`), and Lochs's theorem (Theorem 4.5, `lochs_theorem_ae`).
-/

namespace Papers.arxiv_2303_07777

public section

open scoped Matrix Matrix.Norms.Elementwise Topology ENNReal
open MeasureTheory Set Filter Function

/-! ### Section 3.3: Exterior powers and Lyapunov exponents (Theorem 3.3) -/

/-- The `k`-th exterior power matrix of the identity matrix is the identity matrix. -/
theorem exteriorPowerMatrix_one (d k : ℕ) : exteriorPowerMatrix d k 1 = 1 := by
  rw [exteriorPowerMatrix_def, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- Multiplicativity of the `k`-th exterior power compound matrix:
`⋀^k (A B) = (⋀^k A)(⋀^k B)`. -/
theorem exteriorPowerMatrix_mul (d k : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    exteriorPowerMatrix d k (A * B) =
      exteriorPowerMatrix d k A * exteriorPowerMatrix d k B := by
  classical
  let b := (Pi.basisFun ℝ (Fin d)).exteriorPower k
  rw [exteriorPowerMatrix_def, exteriorPowerMatrix_def, exteriorPowerMatrix_def,
    Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp b b b]

/-- Functoriality of `exteriorPowerCLM`: `⋀^k (A B) = (⋀^k A) ∘ (⋀^k B)`. -/
theorem exteriorPowerCLM_mul (d k : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    exteriorPowerCLM d k (A * B) = (exteriorPowerCLM d k A).comp (exteriorPowerCLM d k B) := by
  ext v s; simp [exteriorPowerCLM_def, exteriorPowerMatrix_mul, Matrix.toLin'_mul]

/-- Submultiplicativity of the operator norm of `k`-th exterior powers. -/
theorem norm_exteriorPowerCLM_mul_le (d k : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ‖exteriorPowerCLM d k (A * B)‖ ≤ ‖exteriorPowerCLM d k A‖ * ‖exteriorPowerCLM d k B‖ := by
  rw [exteriorPowerCLM_mul]; exact ContinuousLinearMap.opNorm_comp_le _ _

private lemma norm_exteriorPowerCLM_one {d k : ℕ} (hk : k ≤ d) :
    ‖exteriorPowerCLM d k (1 : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
  have : Nonempty (powersetCard (Fin d) k) := ⟨powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hk)⟩
  rw [show exteriorPowerCLM d k 1 = ContinuousLinearMap.id ℝ _ from by
    ext v s; simp [exteriorPowerCLM_def, exteriorPowerMatrix_one], ContinuousLinearMap.norm_id]

private abbrev glToReal {d : ℕ} (A : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  (A : Matrix (Fin d) (Fin d) ℤ).map Int.cast

private lemma map_intCast_one (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma glToReal_mul_inv {d : ℕ} (A : GL (Fin d) ℤ) : glToReal A * glToReal A⁻¹ = 1 := by
  have hmul : ∀ B C : Matrix (Fin d) (Fin d) ℤ,
      (B * C).map (Int.cast : ℤ → ℝ) = B.map Int.cast * C.map Int.cast := fun B C => by
    ext i j; simp [Matrix.mul_apply]
  rw [← hmul, Units.mul_inv, map_intCast_one]

private lemma norm_exteriorPowerCLM_pos_of_mul_eq_one {d k : ℕ} (hk : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A * B = 1) :
    0 < ‖exteriorPowerCLM d k A‖ ∧ 0 < ‖exteriorPowerCLM d k B‖ ∧
      (1 : ℝ) ≤ ‖exteriorPowerCLM d k A‖ * ‖exteriorPowerCLM d k B‖ := by
  have h1 : (1 : ℝ) ≤ ‖exteriorPowerCLM d k A‖ * ‖exteriorPowerCLM d k B‖ := by
    rw [← norm_exteriorPowerCLM_one hk, ← hAB]; exact norm_exteriorPowerCLM_mul_le d k A B
  refine ⟨?_, ?_, h1⟩ <;> (by_contra hle; push Not at hle)
  · rw [le_antisymm hle (norm_nonneg _), zero_mul] at h1; linarith
  · rw [le_antisymm hle (norm_nonneg _), mul_zero] at h1; linarith

/-- For `k ≤ d` and `A ∈ GL(d, ℤ)`, the operator norm `‖⋀^k A‖` is strictly positive. -/
theorem norm_exteriorPowerCLM_pos_of_isUnit {d k : ℕ} (hk : k ≤ d)
    (A : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    0 < ‖exteriorPowerCLM d k ((A : Matrix (Fin d) (Fin d) ℤ).map Int.cast)‖ :=
  (norm_exteriorPowerCLM_pos_of_mul_eq_one hk (glToReal_mul_inv A)).1

private lemma abs_exteriorPowerMatrix_entry_le (d k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (s t : powersetCard (Fin d) k) :
    |exteriorPowerMatrix d k M s t| ≤ (k.factorial : ℝ) * (matSupNorm M) ^ k := by
  let e := powersetCard.ofFinEmbEquiv (I := Fin d) (n := k)
  have hentry : exteriorPowerMatrix d k M s t =
      (Matrix.of fun i j : Fin k => M (e.symm s j) (e.symm t i)).det := by
    rw [exteriorPowerMatrix_def, LinearMap.toMatrix_apply, exteriorPower.basis_apply,
      exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_repr_apply,
      exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
    congr 1; ext i j; simp [e, Matrix.toLin'_apply, Matrix.mulVec_single]
  rw [hentry, Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (matSupNorm M) ^ k) fun σ _ => ?_).trans
      (by simp [Fintype.card_perm, Fintype.card_fin]))
  simp only [Matrix.of_apply]
  have hsign : |Equiv.Perm.sign σ • ∏ i : Fin k, M (e.symm s i) (e.symm t (σ i))| =
      ∏ i : Fin k, |M (e.symm s i) (e.symm t (σ i))| := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Units.smul_def, Finset.abs_prod]
  rw [hsign]
  exact (Finset.prod_le_prod₀ (g := fun _ => matSupNorm M) (fun _ _ => abs_nonneg _) fun i _ => by
    rw [matSupNorm_def]
    exact (norm_le_pi_norm (M (e.symm s i)) _).trans (norm_le_pi_norm M _)).trans_eq (by simp)

/-- Upper bound on the operator norm `‖⋀^k M‖` in terms of `matSupNorm M`. -/
theorem norm_exteriorPowerCLM_le (d k : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖exteriorPowerCLM d k M‖ ≤
      (Fintype.card (powersetCard (Fin d) k) : ℝ) * (k.factorial : ℝ) * (matSupNorm M) ^ k := by
  have hM : 0 ≤ matSupNorm M := by rw [matSupNorm_def]; exact norm_nonneg M
  have hC : 0 ≤ (Fintype.card (powersetCard (Fin d) k) : ℝ) * (k.factorial : ℝ) *
      (matSupNorm M) ^ k := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))]; intro s
  have hval : (exteriorPowerCLM d k M v) s =
      ∑ t : powersetCard (Fin d) k, exteriorPowerMatrix d k M s t * v t := by
    simp [exteriorPowerCLM_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [hval, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (k.factorial : ℝ) * (matSupNorm M) ^ k * ‖v‖) fun t _ => ?_).trans
      (by simp [mul_assoc]))
  rw [abs_mul]
  exact mul_le_mul (abs_exteriorPowerMatrix_entry_le d k M s t)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v t) (abs_nonneg _) (by positivity)

private lemma one_le_matSupNorm_of_gl {d : ℕ} (hd : 1 ≤ d) (A : GL (Fin d) ℤ) :
    1 ≤ matSupNorm (glToReal A) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hprod : ((A : Matrix (Fin d) (Fin d) ℤ) * (A⁻¹ : GL (Fin d) ℤ)) i₀ i₀ = 1 := by
    rw [Units.mul_inv]; simp
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (A : Matrix (Fin d) (Fin d) ℤ) i₀ j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ((A : Matrix (Fin d) (Fin d) ℤ) * (A⁻¹ : GL (Fin d) ℤ)) i₀ i₀ = 0 := by
      simp [Matrix.mul_apply, hall]
    omega
  rw [matSupNorm_def]
  exact (show (1 : ℝ) ≤ |((A : Matrix (Fin d) (Fin d) ℤ) i₀ j : ℝ)| by
    exact_mod_cast Int.one_le_abs hj).trans
    ((norm_le_pi_norm (glToReal A i₀) j).trans (norm_le_pi_norm (glToReal A) i₀))

private lemma matSeqProd_add {d : ℕ} {R : Type*} [CommRing R]
    (M : ℕ → Matrix (Fin d) (Fin d) R) (m n : ℕ) :
    matSeqProd M (m + n) = matSeqProd M m * matSeqProd (fun j => M (m + j)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, matSeqProd_succ, matSeqProd_succ, ih, Matrix.mul_assoc]

private def matSeqInvProd {d : ℕ} (M : ℕ → GL (Fin d) ℤ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | n + 1 => glToReal (M n)⁻¹ * matSeqInvProd M n

private lemma matSeqProd_mul_invProd {d : ℕ} (M : ℕ → GL (Fin d) ℤ) (n : ℕ) :
    matSeqProd (fun j => glToReal (M j)) n * matSeqInvProd M n = 1 := by
  induction n with
  | zero => simp [matSeqInvProd]
  | succ n ih =>
    rw [matSeqProd_succ, matSeqInvProd, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (matSeqInvProd M n), glToReal_mul_inv, Matrix.one_mul, ih]

private lemma log_norm_exteriorPowerCLM_le {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d)
    (A : GL (Fin d) ℤ) :
    Real.log ‖exteriorPowerCLM d k (glToReal A)‖ ≤
      Real.log ((Fintype.card (powersetCard (Fin d) k) : ℝ) * (k.factorial : ℝ)) +
        (k : ℝ) * Real.log (matSupNorm (glToReal A)) := by
  have : Nonempty (powersetCard (Fin d) k) := ⟨powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hk)⟩
  have hcard : 0 < (Fintype.card (powersetCard (Fin d) k) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := powersetCard (Fin d) k)
  have hmat : 0 < matSupNorm (glToReal A) := zero_lt_one.trans_le (one_le_matSupNorm_of_gl hd A)
  have hle := Real.log_le_log (norm_exteriorPowerCLM_pos_of_isUnit hk A)
    (norm_exteriorPowerCLM_le d k (glToReal A))
  rwa [Real.log_mul (by positivity) (pow_pos hmat k).ne', Real.log_pow] at hle

/-- Theorem 3.3 (`theo:genly`, Arnold 1998 Theorem 3.4.11, `Wine.tex:781-792`):
For an ergodic shift-invariant probability measure `ν` on a shift-invariant subset
`D ⊆ GL(d, ℤ)^ℕ` (in particular, any closed shift-invariant subset) satisfying the
log-integrability condition `∫ log max(‖M_0‖_∞, ‖M_0⁻¹‖_∞) dν < ∞`, the Lyapunov exponents
`θ_1, ..., θ_d` defined recursively by
`θ_1 + ⋯ + θ_k = lim_{n→∞} (1/n) log ‖⋀^k (M_0 ⋯ M_{n-1})‖` exist and are constant `ν`-a.e. -/
theorem lyapunov_exponents_exist_ae {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Matrix.GeneralLinearGroup (Fin d) ℤ)]
    [DiscreteMeasurableSpace (Matrix.GeneralLinearGroup (Fin d) ℤ)]
    {D : Set (ℕ → Matrix.GeneralLinearGroup (Fin d) ℤ)}
    (hD_shift : MapsTo leftShift D D)
    {ν : Measure D} [IsProbabilityMeasure ν]
    (hErg : Ergodic (fun M : D => (⟨leftShift M.1, hD_shift M.2⟩ : D)) ν)
    (hLogInt : Integrable (fun M : D =>
      Real.log (max
        (matSupNorm ((M.1 0 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)))
        (matSupNorm ((((M.1 0)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
          Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))) ν) :
    ∃ θ : Fin d → ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ d →
      ∀ᵐ M ∂ν, Tendsto (fun n : ℕ =>
        (1 / (n : ℝ)) * Real.log ‖exteriorPowerCLM d k
          (matSeqProd (fun j => (M.1 j : Matrix (Fin d) (Fin d) ℤ).map Int.cast) n)‖)
        atTop (𝓝 (∑ i : Fin d with i.1 < k, θ i)) := by
  let S : D → D := fun M => ⟨leftShift M.1, hD_shift M.2⟩
  have hS_iter : ∀ (m : ℕ) (M : D) (j : ℕ), (S^[m] M).1 j = M.1 (j + m) := by
    intro m; induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro M j; rw [Function.iterate_succ_apply, ih]; simp only [S, leftShift_apply, Nat.add_assoc]
  let g : D → ℝ := fun M =>
    Real.log (max (matSupNorm (glToReal (M.1 0))) (matSupNorm (glToReal (M.1 0)⁻¹)))
  let F : ℕ → ℕ → D → ℝ := fun k n M =>
    Real.log ‖exteriorPowerCLM d k (matSeqProd (fun j => glToReal (M.1 j)) n)‖
  have hg_shift : ∀ j : ℕ, Integrable (fun M : D => g (S^[j] M)) ν ∧
      ∫ M, g (S^[j] M) ∂ν = ∫ M, g M ∂ν := fun j => by
    have hmp := hErg.toMeasurePreserving.iterate j
    have h1 : Integrable g (Measure.map (S^[j]) ν) := by rwa [hmp.map_eq]
    have h2 := integral_map hmp.measurable.aemeasurable h1.1
    rw [hmp.map_eq] at h2
    exact ⟨(integrable_map_measure h1.1 hmp.measurable.aemeasurable).mp h1, h2.symm⟩
  have hF_cocycle : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      IsSubadditiveCocycle S (F k) ν ∧
        BddBelow ((fun n : ℕ => (∫ M, F k n M ∂ν) / (n : ℝ)) '' Set.Ici 1) := by
    intro k hk1 hkd
    let Ck : ℝ := Real.log ((Fintype.card (powersetCard (Fin d) k) : ℝ) * (k.factorial : ℝ))
    have hstep : ∀ A : GL (Fin d) ℤ, ∀ (inv : Bool),
        Real.log ‖exteriorPowerCLM d k (glToReal (if inv then A⁻¹ else A))‖ ≤
          Ck + (k : ℝ) * Real.log (max (matSupNorm (glToReal A)) (matSupNorm (glToReal A⁻¹))) := by
      intro A inv; cases inv
      · exact (log_norm_exteriorPowerCLM_le hd hkd A).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le
            (one_le_matSupNorm_of_gl hd _)) (le_max_left _ _)) (Nat.cast_nonneg _)))
      · exact (log_norm_exteriorPowerCLM_le hd hkd A⁻¹).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le
            (one_le_matSupNorm_of_gl hd _)) (le_max_right _ _)) (Nat.cast_nonneg _)))
    have hbounds : ∀ n M,
        F k n M ≤ ∑ j ∈ Finset.range n, (Ck + (k : ℝ) * g (S^[j] M)) ∧
        Real.log ‖exteriorPowerCLM d k (matSeqInvProd M.1 n)‖ ≤
          ∑ j ∈ Finset.range n, (Ck + (k : ℝ) * g (S^[j] M)) := fun n => by
      induction n with
      | zero => intro M; simp [F, matSeqInvProd, norm_exteriorPowerCLM_one hkd]
      | succ n ih =>
        intro M
        obtain ⟨hp1, hq1, _⟩ :=
          norm_exteriorPowerCLM_pos_of_mul_eq_one hkd (matSeqProd_mul_invProd M.1 n)
        obtain ⟨hp12, hq12, _⟩ :=
          norm_exteriorPowerCLM_pos_of_mul_eq_one hkd (matSeqProd_mul_invProd M.1 (n + 1))
        rw [matSeqProd_succ] at hp12
        have hSn : (S^[n] M).1 0 = M.1 n := by simpa using hS_iter n M 0
        have hst1 := hstep (M.1 n) false; have hst2 := hstep (M.1 n) true
        simp only [Bool.false_eq_true, ↓reduceIte] at hst1 hst2
        have hsub1 : F k (n + 1) M ≤
            F k n M + Real.log ‖exteriorPowerCLM d k (glToReal (M.1 n))‖ := by
          dsimp only [F]; rw [matSeqProd_succ,
            ← Real.log_mul hp1.ne' (norm_exteriorPowerCLM_pos_of_isUnit hkd (M.1 n)).ne']
          exact Real.log_le_log hp12 (norm_exteriorPowerCLM_mul_le d k _ _)
        have hsub2 : Real.log ‖exteriorPowerCLM d k (matSeqInvProd M.1 (n + 1))‖ ≤
            Real.log ‖exteriorPowerCLM d k (glToReal (M.1 n)⁻¹)‖ +
              Real.log ‖exteriorPowerCLM d k (matSeqInvProd M.1 n)‖ := by
          rw [matSeqInvProd, ← Real.log_mul
            (norm_exteriorPowerCLM_pos_of_isUnit hkd (M.1 n)⁻¹).ne' hq1.ne']
          exact Real.log_le_log hq12 (norm_exteriorPowerCLM_mul_le d k _ _)
        rw [Finset.sum_range_succ]; dsimp only [g]; rw [hSn]
        exact ⟨by linarith [(ih M).1], by linarith [(ih M).2]⟩
    have habs : ∀ n M, |F k n M| ≤ ∑ j ∈ Finset.range n, (Ck + (k : ℝ) * g (S^[j] M)) := by
      intro n M; rw [abs_le]; refine ⟨?_, (hbounds n M).1⟩
      obtain ⟨hp1, hp2, h1⟩ :=
        norm_exteriorPowerCLM_pos_of_mul_eq_one hkd (matSeqProd_mul_invProd M.1 n)
      have hlog : 0 ≤ F k n M + Real.log ‖exteriorPowerCLM d k (matSeqInvProd M.1 n)‖ := by
        dsimp only [F]; rw [← Real.log_mul hp1.ne' hp2.ne', ← Real.log_one]
        exact Real.log_le_log zero_lt_one h1
      linarith [(hbounds n M).2]
    have hdom : ∀ n : ℕ,
        Integrable (fun M : D => ∑ j ∈ Finset.range n, (Ck + (k : ℝ) * g (S^[j] M))) ν ∧
        ∫ M, (∑ j ∈ Finset.range n, (Ck + (k : ℝ) * g (S^[j] M))) ∂ν =
          (n : ℝ) * (Ck + (k : ℝ) * ∫ M, g M ∂ν) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have ht : Integrable (fun M : D => Ck + (k : ℝ) * g (S^[n] M)) ν :=
          (integrable_const Ck).add ((hg_shift n).1.const_mul _)
        rw [show (fun M : D => ∑ j ∈ Finset.range (n + 1), (Ck + (k : ℝ) * g (S^[j] M))) =
          fun M => (∑ j ∈ Finset.range n, (Ck + (k : ℝ) * g (S^[j] M))) +
            (Ck + (k : ℝ) * g (S^[n] M)) from funext fun M => Finset.sum_range_succ _ n]
        refine ⟨ih.1.add ht, ?_⟩
        rw [integral_add ih.1 ht, ih.2,
          integral_add (integrable_const Ck) ((hg_shift n).1.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, (hg_shift n).2]
        push_cast; ring
    have hF_meas : ∀ n : ℕ, Measurable (F k n) := fun n => by
      have : Countable (Matrix (Fin d) (Fin d) ℤ) :=
        Function.Injective.countable (f := fun A i j => A i j) fun _ _ h =>
          Matrix.ext fun i j => congrFun (congrFun h i) j
      have : Countable (GL (Fin d) ℤ) :=
        Function.Injective.countable (f := Units.val) fun _ _ h => Units.ext h
      let φ : (Fin n → GL (Fin d) ℤ) → ℝ := fun u => Real.log ‖exteriorPowerCLM d k
        (matSeqProd (fun j => if hj : j < n then glToReal (u ⟨j, hj⟩) else 1) n)‖
      have hFeq : F k n = φ ∘ fun (M : D) (j : Fin n) => M.1 j.1 := by
        ext M; dsimp only [F, φ, Function.comp_apply]; congr 3
        have hcongr : ∀ m ≤ n, matSeqProd (fun j => glToReal (M.1 j)) m =
            matSeqProd (fun j => if hj : j < n then glToReal (M.1 j) else 1) m := fun m hm => by
          induction m with
          | zero => simp [matSeqProd_zero]
          | succ m ihm =>
            rw [matSeqProd_succ, matSeqProd_succ, ihm (Nat.le_of_succ_le hm)]
            simp [show m < n by omega]
        exact hcongr n le_rfl
      rw [hFeq]; exact (measurable_of_countable φ).comp
        (Measurable.of_eval fun j => (measurable_pi_apply j.1).comp measurable_subtype_coe)
    have hF_int : ∀ ⦃n : ℕ⦄, 1 ≤ n → Integrable (F k n) ν := fun n _ =>
      (hdom n).1.mono' (hF_meas n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun M => by simpa [Real.norm_eq_abs] using habs n M)
    have hF_sub : IsSubadditiveCocycle S (F k) ν :=
      IsSubadditiveCocycle.of_forall_le hF_int fun m n _ _ M => by
        have hsplit : matSeqProd (fun j => glToReal (M.1 j)) (m + n) =
            matSeqProd (fun j => glToReal (M.1 j)) m *
              matSeqProd (fun j => glToReal ((S^[m] M).1 j)) n := by
          rw [matSeqProd_add]; congr 1
          exact congrArg (fun f => matSeqProd f n)
            (funext fun j => by rw [hS_iter m M j, Nat.add_comm])
        have hpos := fun (A : ℕ → GL (Fin d) ℤ) (r : ℕ) =>
          (norm_exteriorPowerCLM_pos_of_mul_eq_one hkd (matSeqProd_mul_invProd A r)).1
        have hp12 := hpos M.1 (m + n)
        dsimp only [F]; rw [hsplit] at hp12 ⊢
        rw [← Real.log_mul (hpos M.1 m).ne' (hpos (S^[m] M).1 n).ne']
        exact Real.log_le_log hp12 (norm_exteriorPowerCLM_mul_le d k _ _)
    refine ⟨hF_sub, ?_⟩; rw [bddBelow_integral_div_Ici_iff]
    refine ⟨-(Ck + (k : ℝ) * ∫ M, g M ∂ν), fun n hn => ?_⟩
    have hneg : Integrable (fun M : D => -(∑ j ∈ Finset.range n, (Ck + (k : ℝ) * g (S^[j] M)))) ν :=
      (hdom n).1.neg
    have hle := integral_mono hneg (hF_int hn) fun M => by linarith [(abs_le.mp (habs n M)).1]
    rw [integral_neg, (hdom n).2] at hle; linarith
  let lam : ℕ → ℝ := fun k => if k = 0 then 0 else subadditiveConstant (F k) ν
  refine ⟨fun i => lam (i.1 + 1) - lam i.1, fun k hk1 hkd => ?_⟩
  have hsum : ∑ i : Fin d with i.1 < k, (lam (i.1 + 1) - lam i.1) = lam k := by
    have hbij : ∑ i : Fin d with i.1 < k, (lam (i.1 + 1) - lam i.1) =
        ∑ j ∈ Finset.range k, (lam (j + 1) - lam j) := Finset.sum_nbij (fun i => i.1)
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hkd⟩,
        by simp [Finset.mem_range.mp hj], rfl⟩) (fun _ _ => rfl)
    rw [hbij, Finset.sum_range_sub]; simp [lam]
  rw [hsum, show lam k = subadditiveConstant (F k) ν by simp [lam, Nat.ne_of_gt hk1]]
  rcases hF_cocycle k hk1 hkd with ⟨hsub, hbdd⟩
  filter_upwards [hErg.ae_tendsto_div_subadditiveConstant hsub hbdd] with M hM
  simpa [one_div, div_eq_inv_mul] using hM

/-- Non-vacuity witness for `lyapunov_exponents_exist_ae` on the non-identity unimodular matrix
`A₀ = !![1, 1; 1, 2] ∈ GL(2, ℤ)` (which has `det = 1`, `A₀ ≠ 1`), verifying all hypotheses
(closed shift-invariant `D`, ergodic probability measure `ν`, and log-integrability) and applying
`lyapunov_exponents_exist_ae`. -/
theorem lyapunov_exponents_exist_ae_witness :
    let _ : MeasurableSpace (Matrix.GeneralLinearGroup (Fin 2) ℤ) := ⊤
    let A₀ : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
      ⟨!![1, 1; 1, 2], !![2, -1; -1, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> decide,
        by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
    let D : Set (ℕ → Matrix.GeneralLinearGroup (Fin 2) ℤ) := {fun _ => A₀}
    let hD_shift : MapsTo leftShift D D := fun _ hM => by
      simp only [D, mem_singleton_iff] at hM ⊢; ext n; rw [leftShift_apply, hM]
    let x0 : D := ⟨fun _ => A₀, rfl⟩
    let ν : Measure D := Measure.dirac x0
    A₀ ≠ 1 ∧ IsClosed D ∧ IsProbabilityMeasure ν ∧
    Ergodic (fun M : D => (⟨leftShift M.1, hD_shift M.2⟩ : D)) ν ∧
    Integrable (fun M : D =>
      Real.log (max
        (matSupNorm ((M.1 0 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)))
        (matSupNorm ((((M.1 0)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))))) ν ∧
    ∃ θ : Fin 2 → ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ᵐ M ∂ν, Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * Real.log ‖exteriorPowerCLM 2 k
        (matSeqProd (fun j => (M.1 j : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast) n)‖)
      atTop (𝓝 (∑ i : Fin 2 with i.1 < k, θ i)) := by
  let _ : MeasurableSpace (GL (Fin 2) ℤ) := ⊤
  have : DiscreteMeasurableSpace (GL (Fin 2) ℤ) := ⟨fun _ => trivial⟩
  let A₀ : GL (Fin 2) ℤ :=
    ⟨!![1, 1; 1, 2], !![2, -1; -1, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> decide,
      by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  let D : Set (ℕ → GL (Fin 2) ℤ) := {fun _ => A₀}
  have hD_shift : MapsTo leftShift D D := fun _ hM => by
    simp only [D, mem_singleton_iff] at hM ⊢; ext n; rw [leftShift_apply, hM]
  let x0 : D := ⟨fun _ => A₀, rfl⟩; let S : D → D := fun M => ⟨leftShift M.1, hD_shift M.2⟩
  let ν : Measure D := Measure.dirac x0
  have hne : A₀ ≠ 1 := by
    intro h
    have h01 : (A₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
      rw [h]; rfl
    norm_num [A₀] at h01
  have hS_meas : Measurable S := Measurable.subtype_mk (Measurable.of_eval fun n => by
    convert (measurable_pi_apply (n + 1)).comp (measurable_subtype_coe (p := (· ∈ D))) using 1
    funext M; exact leftShift_apply M.1 n)
  have hErg : Ergodic S ν :=
    ⟨⟨hS_meas, by rw [Measure.map_dirac' hS_meas, show S x0 = x0 by ext n; simp [S, x0]]⟩,
     ⟨fun s _ _ => by
      rw [Filter.eventuallyEmptyOrUniv_iff]
      by_cases hx : x0 ∈ s <;> [left; right] <;>
        exact (ae_dirac_iff MeasurableSet.of_discrete).mpr hx⟩⟩
  have hLogInt : Integrable (fun M : D =>
      Real.log (max
        (matSupNorm ((M.1 0 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)))
        (matSupNorm ((((M.1 0)⁻¹ : GL (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ))))) ν :=
    integrable_dirac (by norm_num)
  exact ⟨hne, isClosed_singleton, inferInstance, hErg, hLogInt,
    lyapunov_exponents_exist_ae (by omega) hD_shift hErg hLogInt⟩

/-! ### Section 4.4: Birkhoff, digit densities, Lévy's theorem, and Lochs's theorem -/

/-- Theorem 4.3 (`ch0:the:Birkhoff`, `Wine.tex:1229-1239`): Birkhoff's pointwise ergodic theorem
for an ergodic probability-measure-preserving transformation and an integrable real observable. -/
theorem birkhoff_ergodic_theorem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, f (T^[k] x))
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [hT.ae_tendsto_bochner_birkhoffAverage_integral hf] with x hx
  simpa [birkhoffAverage, birkhoffSum, one_div] using hx

/-- Theorem 4.4 (`Wine.tex:1249-1251`): for Lebesgue-almost every `α ∈ [0, 1]`, each digit
`j ≥ 1` occurs in the regular continued fraction expansion of `α` with asymptotic density
`(1 / log 2) * (2 log(1 + j) - log j - log(2 + j))`. -/
theorem cf_digit_density_ae :
    ∀ᵐ α ∂volume.restrict (Icc (0 : ℝ) 1), ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun n : ℕ =>
          ((Finset.range n).filter (fun k => α.partialQuotient k = j)).card / (n : ℝ))
        atTop (𝓝 ((1 / Real.log 2) *
          (2 * Real.log (1 + (j : ℝ)) - Real.log (j : ℝ) - Real.log (2 + (j : ℝ))))) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  filter_upwards [GenContFract.ae_tendsto_freq_partialQuotient] with α hα j hj
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hprob : GenContFract.gaussKuzminProb j = (1 / Real.log 2) *
      (2 * Real.log (1 + (j : ℝ)) - Real.log (j : ℝ) - Real.log (2 + (j : ℝ))) := by
    rw [GenContFract.gaussKuzminProb_of_pos hj,
      show 1 + 1 / ((j : ℝ) * ((j : ℝ) + 2)) = (1 + (j : ℝ)) ^ 2 / ((j : ℝ) * (2 + (j : ℝ)))
        by field_simp; ring,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hj0.ne' (by positivity)]
    ring
  rw [← hprob]; exact hα j hj

/-- Eq. (4.3) (`eq:levy`, `Wine.tex:1253`): Lévy's theorem on the exponential growth rate of
regular continued fraction convergent denominators for Lebesgue-a.e. `x ∈ (0, 1)`. -/
theorem levy_theorem_ae :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n : ℕ => Real.log ((x.convergent n).den : ℝ) / (n : ℝ))
        atTop (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]
  exact GenContFract.ae_tendsto_log_den_convergent_div

/-! ### Section 4.4: Lochs's theorem (Theorem 4.5) -/

section Lochs

open GenContFract

private lemma lt_of_ceil_add_one_le {a : ℝ} {n : ℕ} (hn : ⌈a⌉₊ + 1 ≤ n) : a < (n : ℝ) :=
  lt_of_le_of_lt (Nat.le_ceil a) (by exact_mod_cast Nat.lt_of_succ_le hn)

private lemma le_cfDenSeq {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → 1 ≤ a j) : ∀ m : ℕ, m ≤ cfDenSeq a m
  | 0 => by simp [cfDenSeq_zero]
  | 1 => by simpa [cfDenSeq_one] using ha 1 le_rfl
  | m + 2 => by
    rw [cfDenSeq_add_two]
    nlinarith [le_cfDenSeq ha (m + 1), cfDenSeq_pos (a := a) (n := m) fun j hj _ => ha j hj,
      ha (m + 2) (by omega)]

private lemma digit_le_cfDenSeq {a : ℕ → ℕ} {m j : ℕ}
    (ha : ∀ r, 1 ≤ r → r ≤ m → 1 ≤ a r) (hj1 : 1 ≤ j) (hjm : j ≤ m) : a j ≤ cfDenSeq a m := by
  have hmono : ∀ k ≤ m, ∀ r ≤ k, cfDenSeq a r ≤ cfDenSeq a k := fun k => by
    induction k with
    | zero => intro _ r hr; simp [Nat.eq_zero_of_le_zero hr]
    | succ k ih =>
      intro hk r hr; rcases eq_or_lt_of_le hr with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) r (Nat.le_of_lt_succ hlt)).trans
          (by rw [cfDenSeq_succ_eq_mul_add_prev]; nlinarith [ha (k + 1) (by omega) hk])
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1) with ⟨j, rfl⟩
  refine (?_ : a (j + 1) ≤ cfDenSeq a (j + 1)).trans (hmono m le_rfl (j + 1) hjm)
  rw [cfDenSeq_succ_eq_mul_add_prev]
  nlinarith [cfDenSeq_pos (a := a) (n := j) fun r hr1 hrj => ha r hr1 (by omega)]

private lemma cfDenSeq_sq_le_and_bddAbove {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hirr : Irrational x)
    (n : ℕ) :
    BddAbove {m : ℕ | decimalCylinder n x ∩ Ioo (0 : ℝ) 1 ⊆ cfDigitCylinder m x} ∧
    (cfDenSeq (cfDigit x) (lochsCount n x) : ℝ) ^ 2 ≤ (10 : ℝ) ^ n := by
  have hdig := (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hirr
  have h10 : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have hsq : ∀ m, decimalCylinder n x ∩ Ioo (0 : ℝ) 1 ⊆ cfDigitCylinder m x →
      (cfDenSeq (cfDigit x) m : ℝ) ^ 2 ≤ (10 : ℝ) ^ n := fun m hm => by
    have hdec : Ioo ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n)
        (((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n) ⊆
        decimalCylinder n x ∩ Ioo (0 : ℝ) 1 := by
      have hfl0 : (0 : ℤ) ≤ ⌊(10 : ℝ) ^ n * x⌋ := Int.floor_nonneg.mpr (by nlinarith [hx.1])
      have hfl1 : ⌊(10 : ℝ) ^ n * x⌋ + 1 ≤ (10 : ℤ) ^ n := by
        have := Int.floor_lt.mpr (show (10 : ℝ) ^ n * x < (((10 : ℤ) ^ n : ℤ) : ℝ) by
          push_cast; nlinarith [hx.2])
        omega
      intro y hy
      refine ⟨by rw [decimalCylinder_def]; exact Ioo_subset_Ico_self hy, ?_, ?_⟩
      · exact lt_of_le_of_lt (div_nonneg (by exact_mod_cast hfl0) h10.le) hy.1
      · exact lt_of_lt_of_le hy.2 ((div_le_one h10).mpr (by exact_mod_cast hfl1))
    have hcl : cfDigitCylinder m x ⊆ closedCylinder (cfDigit x) m := fun y hy => by
      rw [cfDigitCylinder_def] at hy
      have hcyl := mem_cylinder_of_cfDigit_eq (Ioo_subset_Ico_self hy.1)
        (fun j hj _ => hdig j hj) fun k hk1 hkm => by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
          exact hy.2 j (Nat.lt_of_succ_le hkm)
      rw [closedCylinder_def]; rw [cylinder_def] at hcyl
      split_ifs at hcyl <;> [exact Ico_subset_Icc_self hcyl; exact Ioc_subset_Icc_self hcyl]
    have hvol := measure_mono (μ := volume) (hdec.trans (hm.trans hcl))
    rw [Real.volume_Ioo, volume_closedCylinder (fun j hj _ => hdig j hj),
      show (((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n) -
        ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n) = 1 / (10 : ℝ) ^ n by ring] at hvol
    have hqpos : (0 : ℝ) < (cfDenSeq (cfDigit x) m : ℝ) := by
      exact_mod_cast cfDenSeq_pos (fun j hj _ => hdig j hj)
    have hqprev : (0 : ℝ) ≤ (cfDenPrev (cfDigit x) m : ℝ) := by positivity
    have hreal : 1 / (10 : ℝ) ^ n ≤ 1 / ((cfDenSeq (cfDigit x) m : ℝ) *
        ((cfDenSeq (cfDigit x) m : ℝ) + (cfDenPrev (cfDigit x) m : ℝ))) := by
      rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
    have hreal2 : 1 / (10 : ℝ) ^ n ≤ 1 / (cfDenSeq (cfDigit x) m : ℝ) ^ 2 :=
      hreal.trans (by rw [one_div_le_one_div (by positivity) (by positivity)]; nlinarith)
    rwa [one_div_le_one_div h10 (by positivity)] at hreal2
  have hbdd : BddAbove {m : ℕ | decimalCylinder n x ∩ Ioo (0 : ℝ) 1 ⊆ cfDigitCylinder m x} :=
    ⟨10 ^ n, fun m hm => by
      have hmle : (m : ℝ) ≤ (cfDenSeq (cfDigit x) m : ℝ) := by exact_mod_cast le_cfDenSeq hdig m
      have hm1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        cases m with
        | zero => simp
        | succ k => nlinarith [show (1 : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast Nat.succ_pos k]
      exact_mod_cast (show (m : ℝ) ≤ ((10 ^ n : ℕ) : ℝ) by push_cast; nlinarith [hsq m hm])⟩
  have hne : {m : ℕ | decimalCylinder n x ∩ Ioo (0 : ℝ) 1 ⊆ cfDigitCylinder m x}.Nonempty :=
    ⟨0, fun _ hy => by
      rw [cfDigitCylinder_def]; exact ⟨hy.2, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  exact ⟨hbdd, hsq _ (by rw [lochsCount_def]; exact Nat.sSup_mem hne hbdd)⟩

private lemma le_lochsCount_of_dist_endpoints {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational x) (n m : ℕ)
    (hL : cylinderLeft (cfDigit x) m + (10 : ℝ)⁻¹ ^ n ≤ x)
    (hR : x + (10 : ℝ)⁻¹ ^ n ≤ cylinderRight (cfDigit x) m) : m ≤ lochsCount n x := by
  have hdig := (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hirr
  rw [lochsCount_def]; refine le_csSup (cfDenSeq_sq_le_and_bddAbove hx hirr n).1 fun y hy => ?_
  have hyopen : y ∈ openCylinder (cfDigit x) m := by
    rw [openCylinder_def]; have h10 : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    have hfl_le : (⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n ≤ x := by
      rw [div_le_iff₀ h10]; simp [mul_comm, Int.floor_le]
    have hfl_lt : x < ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n := by
      rw [lt_div_iff₀ h10]; simp [mul_comm, Int.lt_floor_add_one]
    have hydec : y ∈ Ico ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n)
        (((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n) := by simpa [decimalCylinder_def] using hy.1
    have hdiff : ((⌊(10 : ℝ) ^ n * x⌋ : ℝ) + 1) / (10 : ℝ) ^ n -
        (⌊(10 : ℝ) ^ n * x⌋ : ℝ) / (10 : ℝ) ^ n = (10 : ℝ)⁻¹ ^ n := by rw [inv_pow, ← one_div]; ring
    exact ⟨by linarith [hydec.1], by linarith [hydec.2]⟩
  rw [cfDigitCylinder_def]
  exact ⟨openCylinder_subset_Ioo_zero_one (fun j hj _ => hdig j hj) hyopen, fun j hj =>
    (cfDigit_eq_of_mem_openCylinder (fun r hr _ => hdig r hr) hyopen).2 (j + 1) (Nat.succ_pos j) hj⟩

private lemma cylinderRight_sub_cylinderLeft_eq {a : ℕ → ℕ} {m : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) :
    cylinderRight a m - cylinderLeft a m =
      1 / ((cfDenSeq a m : ℝ) * ((cfDenSeq a m : ℝ) + (cfDenPrev a m : ℝ))) := by
  have h1 := volume_openCylinder ha; rw [openCylinder_def, Real.volume_Ioo] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (sub_nonneg.mpr (cylinderLeft_lt_cylinderRight ha).le) (by positivity)).mp h1

private def extendWord {m : ℕ} (w : Fin m → ℕ) : ℕ → ℕ :=
  fun j => if h : 1 ≤ j ∧ j ≤ m then w ⟨j - 1, by omega⟩ else 1

private lemma ae_eventually_not_in_boundary_strip {c r : ℝ} (hr10 : r < Real.log 10) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ᶠ n : ℕ in atTop,
        let m := ⌊c * (n : ℝ)⌋₊; let a := cfDigit x
        (Irrational x ∧ x ∈ Ioo (0 : ℝ) 1 ∧
          Real.exp (-r * (n : ℝ)) ≤ cylinderRight a m - cylinderLeft a m) →
        cylinderLeft a m + (10 : ℝ)⁻¹ ^ n ≤ x ∧ x + (10 : ℝ)⁻¹ ^ n ≤ cylinderRight a m := by
  classical
  let mOf : ℕ → ℕ := fun n => ⌊c * (n : ℝ)⌋₊
  let goodWords : (n : ℕ) → Finset (Fin (mOf n) → ℕ) := fun n =>
    (Fintype.piFinset fun _ : Fin (mOf n) => Finset.Icc 1 ⌈Real.exp (r * (n : ℝ))⌉₊).filter
      fun w => Real.exp (-r * (n : ℝ)) ≤
        cylinderRight (extendWord w) (mOf n) - cylinderLeft (extendWord w) (mOf n)
  let strip : (n : ℕ) → (Fin (mOf n) → ℕ) → Set ℝ := fun n w =>
    let L := cylinderLeft (extendWord w) (mOf n); let R := cylinderRight (extendWord w) (mOf n)
    Ioo L (L + (10 : ℝ)⁻¹ ^ n) ∪ Ioo (R - (10 : ℝ)⁻¹ ^ n) R
  let badSet : ℕ → Set ℝ := fun n => ⋃ w ∈ goodWords n, strip n w
  have hbad_vol : ∀ n : ℕ, volume (badSet n) ≤
      ENNReal.ofReal (2 * (Real.exp r / 10) ^ n) := fun n => by
    have hw_pos : ∀ w ∈ goodWords n, ∀ j : ℕ, 1 ≤ extendWord w j := fun w hw j => by
      dsimp only [extendWord]; split_ifs
      · exact (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) _)).1
      · exact le_rfl
    have hdisj : Set.PairwiseDisjoint (goodWords n : Set (Fin (mOf n) → ℕ))
        (fun w => openCylinder (extendWord w) (mOf n)) := fun w₁ hw₁ w₂ hw₂ hne => by
      obtain ⟨i, hi⟩ : ∃ i : Fin (mOf n), w₁ i ≠ w₂ i := by
        by_contra h; push Not at h; exact hne (funext h)
      exact disjoint_openCylinder_of_exists_ne (fun j _ _ => hw_pos w₁ hw₁ j)
        (fun j _ _ => hw_pos w₂ hw₂ j) ⟨i.1 + 1, by omega, by omega, by
          simpa [extendWord, show 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ mOf n by omega] using hi⟩
    have hle1 : ((goodWords n).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-r * (n : ℝ))) ≤ 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun w hw => ?_).trans ((measure_biUnion_finset hdisj fun _ _ => by
        rw [openCylinder_def]; exact measurableSet_Ioo).symm.trans_le
        ((volume.mono (Set.iUnion₂_subset fun w hw =>
          openCylinder_subset_Ioo_zero_one (fun j _ _ => hw_pos w hw j))).trans_eq
          (by simp [Real.volume_Ioo])))
      rw [openCylinder_def, Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hw).2
    have hcard : ((goodWords n).card : ℝ) ≤ Real.exp (r * (n : ℝ)) := by
      have hle_r : ((goodWords n).card : ℝ) * Real.exp (-r * (n : ℝ)) ≤ 1 :=
        (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by
          rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_one])
      have hmul := mul_le_mul_of_nonneg_right hle_r (Real.exp_pos (r * (n : ℝ))).le
      rwa [mul_assoc, ← Real.exp_add, show -r * (n : ℝ) + r * (n : ℝ) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at hmul
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => ENNReal.ofReal (2 * (10 : ℝ)⁻¹ ^ n)) fun w _ => (measure_union_le _ _).trans
        (by rw [Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, sub_sub_cancel,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : Real.exp (r * (n : ℝ)) * (10 : ℝ)⁻¹ ^ n = (Real.exp r / 10) ^ n := by
      rw [div_eq_mul_inv, mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) r]
    nlinarith [show (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ n by positivity]
  have htsum_ne_top : ∑' n : ℕ, volume (badSet n) ≠ ⊤ := by
    have hq_lt : Real.exp r / 10 < 1 := (div_lt_one (by norm_num : (0 : ℝ) < 10)).mpr
      ((Real.exp_lt_exp.mpr hr10).trans_eq (Real.exp_log (by norm_num)))
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbad_vol)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left 2)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_restrict_of_ae (MeasureTheory.ae_eventually_notMem htsum_ne_top)] with x hx
  filter_upwards [hx] with n hxn; dsimp only; rintro ⟨hirr, hx01, hlen⟩
  let m := mOf n; let wx : Fin m → ℕ := fun i => cfDigit x (i.1 + 1)
  have hdig := (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx01)).mp hirr
  have hhab : ∀ j, 1 ≤ j → j ≤ m → extendWord wx j = cfDigit x j := fun j hj1 hjm => by
    simp only [extendWord, hj1, hjm, and_self, ↓reduceDIte, wx]; congr 1; omega
  have hparam : ∀ t, cylinderParamEval (extendWord wx) m t = cylinderParamEval (cfDigit x) m t :=
    fun t => by simp [cylinderParamEval_def, cfDenSeq_congr hhab, cfNumSeqInt_zero_congr hhab,
      cfDenPrev_congr (fun j hj1 hjm => hhab j hj1 hjm.le),
      cfNumZeroPrev_congr (fun j hj1 hjm => hhab j hj1 hjm.le)]
  have hLR : cylinderLeft (extendWord wx) m = cylinderLeft (cfDigit x) m ∧
      cylinderRight (extendWord wx) m = cylinderRight (cfDigit x) m :=
    ⟨by simp [cylinderLeft_def, hparam], by simp [cylinderRight_def, hparam]⟩
  have hwx_good : wx ∈ goodWords n := by
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr
      ⟨hdig (i.1 + 1) (Nat.succ_pos _), ?_⟩, by rw [hLR.1, hLR.2]; exact hlen⟩
    have hq1 : (1 : ℝ) ≤ (cfDenSeq (cfDigit x) m : ℝ) := by
      exact_mod_cast cfDenSeq_pos (fun j hj _ => hdig j hj)
    have hqpos : (0 : ℝ) < (cfDenSeq (cfDigit x) m : ℝ) := by linarith
    have hqprev : (0 : ℝ) ≤ (cfDenPrev (cfDigit x) m : ℝ) := by positivity
    have hinv_le : Real.exp (-r * (n : ℝ)) ≤ 1 / (cfDenSeq (cfDigit x) m : ℝ) := hlen.trans (by
      rw [cylinderRight_sub_cylinderLeft_eq (fun j hj _ => hdig j hj),
        one_div_le_one_div (by positivity) hqpos]; nlinarith)
    rw [show -r * (n : ℝ) = -(r * (n : ℝ)) by ring, Real.exp_neg, ← one_div,
      one_div_le_one_div (Real.exp_pos _) hqpos] at hinv_le
    exact_mod_cast ((show (wx i : ℝ) ≤ (cfDenSeq (cfDigit x) m : ℝ) by
      exact_mod_cast digit_le_cfDenSeq (fun j hj _ => hdig j hj)
        (Nat.succ_pos i.1) i.isLt).trans hinv_le).trans (Nat.le_ceil _)
  have hx_mem : x ∈ Ioo (cylinderLeft (cfDigit x) m) (cylinderRight (cfDigit x) m) := by
    rw [← openCylinder_def]; exact (mem_openCylinder_iff_of_irrational (Ioo_subset_Ico_self hx01)
      hirr (fun j hj _ => hdig j hj)).mpr fun _ _ _ => rfl
  have hns : x ∉ strip n wx := fun h => hxn (Set.mem_biUnion hwx_good h)
  dsimp only [strip] at hns; rw [hLR.1, hLR.2, Set.mem_union, not_or] at hns
  exact ⟨by by_contra h; push Not at h; exact hns.1 ⟨hx_mem.1, h⟩,
    by by_contra h; push Not at h; exact hns.2 ⟨by linarith, hx_mem.2⟩⟩

/-- Theorem 4.5 (`Wine.tex:1297-1299`, Lochs's theorem): for Lebesgue-almost every `x ∈ (0, 1)`,
the number `lochsCount n x` of regular continued fraction digits determined by the first `n`
decimal digits satisfies `lochsCount n x / n → 6 log 2 log 10 / π²`. -/
theorem lochs_theorem_ae :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n : ℕ => (lochsCount n x : ℝ) / (n : ℝ))
        atTop (𝓝 (6 * Real.log 2 * Real.log 10 / Real.pi ^ 2)) := by
  let L : ℝ := 6 * Real.log 2 * Real.log 10 / Real.pi ^ 2
  let γ : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); have hpi : 0 < Real.pi := Real.pi_pos
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hL_eq : L = Real.log 10 / (2 * γ) := by dsimp only [L, γ]; field_simp; ring
  have hae_irr : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), Irrational x :=
    ae_restrict_of_ae (ae_iff.mpr (measure_mono_null (fun x hx => by simpa [Irrational] using hx)
      (Set.Countable.measure_zero (Set.countable_range _) volume)))
  have hae_levy : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun m : ℕ => Real.log (Dynamics.convDen x m : ℝ) / (m : ℝ)) atTop (𝓝 γ) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]; exact ae_tendsto_log_convDen_div
  have hae_strips : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ c : ℚ, 0 < (c : ℝ) → (c : ℝ) < L → ∀ᶠ n : ℕ in atTop,
        let m := ⌊(c : ℝ) * (n : ℝ)⌋₊; let a := cfDigit x
        let r := (2 * γ * (c : ℝ) + Real.log 10) / 2
        (Irrational x ∧ x ∈ Ioo (0 : ℝ) 1 ∧
          Real.exp (-r * (n : ℝ)) ≤ cylinderRight a m - cylinderLeft a m) →
        cylinderLeft a m + (10 : ℝ)⁻¹ ^ n ≤ x ∧ x + (10 : ℝ)⁻¹ ^ n ≤ cylinderRight a m := by
    rw [ae_all_iff]; intro c; by_cases hc : 0 < (c : ℝ) ∧ (c : ℝ) < L
    · have hr10 : (2 * γ * (c : ℝ) + Real.log 10) / 2 < Real.log 10 := by
        rw [hL_eq] at hc; linarith [(lt_div_iff₀ (by positivity : 0 < 2 * γ)).mp hc.2]
      filter_upwards [ae_eventually_not_in_boundary_strip (c := (c : ℝ)) hr10] with x hx _ _
      exact hx
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_irr, hae_levy, hae_strips]
    with x hx01 hirr hlevy hstrips
  have hdig := (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx01)).mp hirr
  rw [Metric.tendsto_atTop]; intro ε hε
  have hupper : ∀ᶠ n : ℕ in atTop, (lochsCount n x : ℝ) / (n : ℝ) < L + ε := by
    let ε' : ℝ := ε / 2; have hε' : 0 < ε' := half_pos hε
    let η : ℝ := min (γ / 2) (γ * ε' / (L + ε'))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_lt : η < γ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hbound_η : Real.log 10 / (2 * (γ - η)) ≤ L + ε' := by
      have h1 : η * (L + ε') ≤ γ * ε' := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hL2 : 2 * γ * L = Real.log 10 := by rw [hL_eq]; field_simp
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rcases (Metric.tendsto_atTop.mp hlevy) η hη_pos with ⟨M₀, hM₀⟩; let M₁ : ℕ := max M₀ 1
    refine Filter.eventually_atTop.mpr ⟨max 1 (⌈(M₁ : ℝ) / (L + ε')⌉₊ + 1), fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hε'_lt : L + ε' < L + ε := by dsimp only [ε']; linarith
    by_cases hml : lochsCount n x < M₁
    · have hdiv : (M₁ : ℝ) / (n : ℝ) < L + ε' := (div_lt_iff₀ hn_pos).mpr (by
        have := (div_lt_iff₀ (by positivity : 0 < L + ε')).mp
          (lt_of_ceil_add_one_le (le_trans (le_max_right _ _) hn)); linarith)
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hml.le) hn_pos.le).trans_lt
        (hdiv.trans hε'_lt)
    · push Not at hml
      have hm1 : 0 < (lochsCount n x : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hml
      have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hM₀ _ (le_trans (le_max_left _ _) hml))
      have h1 : (γ - η) * (lochsCount n x : ℝ) ≤
          Real.log (cfDenSeq (cfDigit x) (lochsCount n x) : ℝ) := by
        rw [cfDenSeq_cfDigit_eq_convDen (Ioo_subset_Ico_self hx01)]
        linarith [(lt_div_iff₀ hm1).mp (by linarith [hdist.1] : γ - η < _)]
      have hqpos : (0 : ℝ) < (cfDenSeq (cfDigit x) (lochsCount n x) : ℝ) := by
        exact_mod_cast cfDenSeq_pos (fun j hj _ => hdig j hj)
      have hlog_sq : 2 * Real.log (cfDenSeq (cfDigit x) (lochsCount n x) : ℝ) ≤
          (n : ℝ) * Real.log 10 := by
        have h := Real.log_le_log (pow_pos hqpos 2) (cfDenSeq_sq_le_and_bddAbove hx01 hirr n).2
        rw [Real.log_pow, Real.log_pow] at h; simpa using h
      exact ((div_le_div_iff₀ hn_pos (by positivity)).mpr (by linarith : _ ≤ _) |>.trans
        hbound_η).trans_lt hε'_lt
  have hlower : ∀ᶠ n : ℕ in atTop, L - ε < (lochsCount n x : ℝ) / (n : ℝ) := by
    obtain ⟨c, hc_lo, hc_hi⟩ := exists_rat_btwn (max_lt hL_pos (show L - ε / 2 < L by linarith))
    have hc_pos : 0 < (c : ℝ) := lt_of_le_of_lt (le_max_left _ _) hc_lo
    let r : ℝ := (2 * γ * (c : ℝ) + Real.log 10) / 2
    have h2γc_lt_r : 2 * γ * (c : ℝ) < r := by
      dsimp only [r]; rw [hL_eq] at hc_hi
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * γ)).mp hc_hi]
    let η : ℝ := (r - 2 * γ * (c : ℝ)) / (4 * (c : ℝ)); have hη_pos : 0 < η := by positivity
    have hgap_pos : 0 < r - 2 * (γ + η) * (c : ℝ) := by
      have : 2 * (γ + η) * (c : ℝ) = (2 * γ * (c : ℝ) + r) / 2 := by
        dsimp only [η]; field_simp; ring
      linarith
    rcases (Metric.tendsto_atTop.mp hlevy) η hη_pos with ⟨M₀, hM₀⟩
    let N₁ : ℕ := max (max 1 (⌈((M₀ : ℝ) + 1) / (c : ℝ)⌉₊ + 1))
      (max (⌈Real.log 2 / (r - 2 * (γ + η) * (c : ℝ))⌉₊ + 1) (⌈2 / ε⌉₊ + 1))
    filter_upwards [hstrips c hc_pos hc_hi, Filter.eventually_ge_atTop N₁] with n hstrip hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    let m : ℕ := ⌊(c : ℝ) * (n : ℝ)⌋₊
    have hm_ge : M₀ ≤ m := Nat.le_floor (by
      have := (div_le_iff₀ hc_pos).mp (lt_of_ceil_add_one_le
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)).le; linarith)
    have hlen : Real.exp (-r * (n : ℝ)) ≤
        cylinderRight (cfDigit x) m - cylinderLeft (cfDigit x) m := by
      have hqpos : (0 : ℝ) < (cfDenSeq (cfDigit x) m : ℝ) := by
        exact_mod_cast cfDenSeq_pos (fun j hj _ => hdig j hj)
      have hqprev_le : (cfDenPrev (cfDigit x) m : ℝ) ≤ (cfDenSeq (cfDigit x) m : ℝ) := by
        exact_mod_cast cfDenPrev_le_cfDenSeq (fun j hj _ => hdig j hj)
      have hlogq : Real.log (cfDenSeq (cfDigit x) m : ℝ) ≤ (γ + η) * (c : ℝ) * (n : ℝ) := by
        by_cases hm0 : m = 0
        · simp only [hm0, cfDenSeq_zero, Nat.cast_one, Real.log_one]; positivity
        · have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hM₀ m hm_ge)
          rw [cfDenSeq_cfDigit_eq_convDen (Ioo_subset_Ico_self hx01)]
          have h1 := (div_lt_iff₀ (show (0 : ℝ) < m by exact_mod_cast Nat.pos_of_ne_zero hm0)).mp
            (by linarith [hdist.2] : _ < γ + η)
          nlinarith [Nat.floor_le (a := (c : ℝ) * (n : ℝ)) (by positivity)]
      have hlog2_le : Real.log 2 ≤ (r - 2 * (γ + η) * (c : ℝ)) * (n : ℝ) := by
        rw [mul_comm]; exact (div_le_iff₀ hgap_pos).mp
          (lt_of_ceil_add_one_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)).le
      have h2q2 : 2 * (cfDenSeq (cfDigit x) m : ℝ) ^ 2 ≤ Real.exp (r * (n : ℝ)) := by
        rw [← Real.exp_log (show 0 < 2 * (cfDenSeq (cfDigit x) m : ℝ) ^ 2 by positivity)]
        refine Real.exp_le_exp.mpr ?_
        rw [Real.log_mul (by norm_num) (pow_pos hqpos 2).ne', Real.log_pow]; push_cast; linarith
      rw [cylinderRight_sub_cylinderLeft_eq (fun j hj _ => hdig j hj),
        show -r * (n : ℝ) = -(r * (n : ℝ)) by ring, Real.exp_neg, ← one_div,
        one_div_le_one_div (Real.exp_pos _) (by positivity)]; nlinarith
    obtain ⟨hL_ok, hR_ok⟩ := hstrip ⟨hirr, hx01, hlen⟩
    have hinv_n : 1 / (n : ℝ) < ε / 2 := (div_lt_iff₀ hn_pos).mpr (by
      have := (div_lt_iff₀ hε).mp (lt_of_ceil_add_one_le
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)); linarith)
    have hsub_r : (c : ℝ) - 1 / (n : ℝ) < (m : ℝ) / (n : ℝ) := by
      rw [show (c : ℝ) - 1 / (n : ℝ) = ((c : ℝ) * (n : ℝ) - 1) / (n : ℝ) by field_simp]
      exact div_lt_div_of_pos_right (by linarith [Nat.lt_floor_add_one ((c : ℝ) * (n : ℝ))]) hn_pos
    have hml_r : (m : ℝ) / (n : ℝ) ≤ (lochsCount n x : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right
      (by exact_mod_cast le_lochsCount_of_dist_endpoints hx01 hirr n m hL_ok hR_ok) hn_pos.le
    linarith [lt_of_le_of_lt (le_max_right _ _) hc_lo]
  rcases Filter.eventually_atTop.mp (hupper.and hlower) with ⟨N, hN⟩
  exact ⟨N, fun n hn => by
    rcases hN n hn with ⟨hu, hl⟩; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩

end Lochs
end
end Papers.arxiv_2303_07777
