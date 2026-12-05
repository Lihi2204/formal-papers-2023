module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.SystemScheme
public import Papers.arxiv_2306_06287.FEMPositivity

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coupled and Sequential Step A Solvers for System ALG2 (§3.2)

Coupled global Step A elliptic system `(eqn-Phi)` and its sequential componentwise Gauss–Seidel
solvers `(eqn-phi1)` and `(eqn-sigma1)`, `(k + 1)`-point coercivity and unique solvability, and
Gauss–Seidel fixed-point equivalence on `(V_h^k × [V_h^k]_0^d)^M` from `arXiv:2306.06287v1`
(§3.2), verified under standard Lean axioms.

## Main declarations

* **Coupled global Step A & coercivity**: `IsSystemCoupledStepA`, `isSystemCoupledStepA_def`,
  `isSystemCoupledStepA_iff_isAlg2StepA`, `injective_systemDiscreteOpCLM`,
  `coercive_systemDiscreteOpCLM`, `existsUnique_isSystemCoupledStepA`.
* **Sequential specieswise Step A solvers**: `IsSystemCompPhiStep`, `isSystemCompPhiStep_def`,
  `IsSystemCompSigmaStep`, `isSystemCompSigmaStep_def`, `existsUnique_isSystemCompPhiStep`,
  `existsUnique_isSystemCompSigmaStep`, `isSystemCompStepA_fixed_iff_isSystemCoupledStepA`,
  `systemCompPhiStep`, `systemCompSigmaStep`, `systemCompPhiSweep`, `systemCompStepA`,
  `systemCompStepA_eq_self_iff_isSystemCoupledStepA`.

## Source correspondence

* `arXiv:2306.06287v1`, Section 3.2: `eqn-Phi`–`eqn-sigma1` (`ams.tex:1768-1832`) and
  Algorithm 2 `alg:2` Step A (`ams.tex:1906-1909`). In `eqn-Phi` (`ams.tex:1790`) and `eqn-phi1`
  (`ams.tex:1813`), the initial-density boundary term uses `- (ρ0 i / r) ψ(0, ·)` (vanishing
  `ρ_{i,0}^* = 0`); in `eqn-phi1` (`ams.tex:1814`), previous-iterate variables carry `ℓ - 1`.
  `IsSystemCompSigmaStep` repairs the stray `\sum_{i=1}^M` in `eqn-sigma1` (`ams.tex:1828`) to
  the single species `i`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti AugmentedLagrangian
open scoped NNReal InnerProductSpace

/-! ### 1. Coupled Global Step A, Coercivity, and `(k + 1)`-Point Unique Solvability -/

private lemma coercive_of_injective_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hinj : Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖L x‖ := by
  obtain ⟨K, hKpos, hKanti⟩ := (LinearMap.injective_iff_antilipschitz L.toLinearMap).mp hinj
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr hKpos), fun x ↦ ?_⟩
  have hd := hKanti.le_mul_dist x 0; rw [dist_zero_right, map_zero, dist_zero_right] at hd
  exact (inv_mul_le_iff₀ (NNReal.coe_pos.mpr hKpos)).mpr hd

private lemma eq_zero_of_core_quad_eq_zero {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (u : SpaceTimeFEMFun d T N_T N_s k)
    (hst0 : spaceTimeGLQuad T N_T N_s (k + 1)
      (fun p ↦ u.dt p * u.dt p + ⟪u.gradX p, u.gradX p⟫_ℝ) = 0)
    (hsp0 : spatialGLQuad N_s (k + 1) (fun x ↦ u (spaceTimePair T x) * u (spaceTimePair T x)) =
      0) : u = 0 := by
  have hq : 1 ≤ k + 1 := Nat.le_add_left 1 k
  obtain ⟨q_tr, hq_tr_mem, hq_tr_eq⟩ := u.terminalTrace_mem_piecewise_coordPoly hT hNT hNs
  have htr_cell : ∀ α : Fin d → Fin N_s, ∀ x ∈ cartesianCellBox N_s α,
      u (spaceTimePair T x) = 0 := fun α x hx ↦ mul_self_eq_zero.mp <|
    eq_zero_on_cartesianCellBox_of_spatialGLQuad_eq_zero hNs hq (fun α x ↦ (q_tr α x) ^ 2)
      (fun α ↦ by
        simpa only [sq] using coordPolySubmodule_mono (fun _ ↦ by dsimp; omega)
          (mul_mem_coordPolySubmodule (hq_tr_mem α) (hq_tr_mem α)))
      (fun α y hy ↦ by
        have hqy : u (spaceTimePair T y) = q_tr α y := hq_tr_eq α hy
        dsimp only; rw [hqy, sq])
      (fun _ _ _ ↦ mul_self_nonneg _) hsp0 α x hx
  choose p_u hp_mem hp_eq using u.cell_mem_coordPoly
  have hdt_quad0 : spaceTimeGLQuad T N_T N_s (k + 1) (fun p ↦ (u.dt p) ^ 2) = 0 := by
    refine le_antisymm ?_ (spaceTimeGLQuad_nonneg hT hNT hNs (k + 1) fun _ ↦ sq_nonneg _)
    calc spaceTimeGLQuad T N_T N_s (k + 1) (fun p ↦ (u.dt p) ^ 2)
        ≤ spaceTimeGLQuad T N_T N_s (k + 1)
            (fun p ↦ u.dt p * u.dt p + ⟪u.gradX p, u.gradX p⟫_ℝ) :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_left
            (by dsimp only; rw [sq]; exact le_add_of_nonneg_right real_inner_self_nonneg)
            (spaceTimeGLWeight_pos hT hNT hNs (k + 1) idx).le
      _ = 0 := hst0
  obtain ⟨hdt_int, hdt_eq⟩ := spaceTimeGLQuad_eq_integral_of_piecewise_coordPoly hT hNT hNs hq
    (f := fun p ↦ (u.dt p) ^ 2)
    (fun j α x ↦ (fderiv ℝ (p_u j α) x (EuclideanSpace.single 0 1)) ^ 2)
    (fun j α ↦ by
      have hf := fderiv_single_mem_coordPolySubmodule (hp_mem j α) 0
      simpa only [sq] using coordPolySubmodule_mono (fun _ ↦ by dsimp; omega)
        (mul_mem_coordPolySubmodule hf hf))
    (fun j α p hp ↦ by
      have hf := u.fderiv_eq_poly_on_cell j α (hp_eq j α) hp
      dsimp only; rw [SpaceTimeFEMFun.dt_def, hf])
  rw [hdt_quad0, setIntegral_spaceTimeBox_eq_sum_cells hT hNT hNs hdt_int] at hdt_eq
  have hdt_sum0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦
    setIntegral_nonneg (spaceTimeCellBox T N_T N_s j α).isOpen.measurableSet fun _ _ ↦
      sq_nonneg _).mp hdt_eq.symm
  have hdt_cell : ∀ j α, ∀ p ∈ spaceTimeCellBox T N_T N_s j α, u.dt p = 0 := fun j α p hp ↦ by
    have hcell0 := (Finset.sum_eq_zero_iff_of_nonneg fun α' _ ↦
      setIntegral_nonneg (spaceTimeCellBox T N_T N_s j α').isOpen.measurableSet fun _ _ ↦
        sq_nonneg _).mp (hdt_sum0 j (Finset.mem_univ j)) α (Finset.mem_univ α)
    have hp0 : Continuous fun q ↦
        (fderiv ℝ (p_u j α) q (EuclideanSpace.single 0 1)) ^ 2 :=
      (((contDiff_of_mem_coordPolySubmodule (hp_mem j α)).continuous_fderiv
        (by simp)).clm_apply continuous_const).pow 2
    have hcont : ContinuousOn (fun q ↦ (u.dt q) ^ 2)
        (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      hp0.continuousOn.congr fun q hq' ↦ by
        have hf := u.fderiv_eq_poly_on_cell j α (hp_eq j α) hq'
        dsimp only; rw [SpaceTimeFEMFun.dt_def, hf]
    exact sq_eq_zero_iff.mp <| eq_zero_on_open_of_continuousOn_nonneg_integral_eq_zero hcont
      (fun _ _ ↦ sq_nonneg _)
      (hdt_int.mono_set (SetLike.coe_subset_coe.mpr
        (spaceTimeCellBox_le_spaceTimeBox hT hNT hNs j α))) hcell0 p hp
  have hconst_line : ∀ (α : Fin d → Fin N_s) {x : EuclideanSpace ℝ (Fin d)}
      (hx : x ∈ cartesianCellBox N_s α) (j : Fin N_T) {t : ℝ},
      t ∈ Icc (uniformMeshNode 0 T N_T j.val) (uniformMeshNode 0 T N_T (j.val + 1)) →
      u (spaceTimePair t x) = u (spaceTimePair (uniformMeshNode 0 T N_T (j.val + 1)) x) := by
    intro α x hx j t ht
    let a := uniformMeshNode 0 T N_T j.val; let b := uniformMeshNode 0 T N_T (j.val + 1)
    have hIcc_T : ∀ s ∈ Icc a b, s ∈ Icc (0 : ℝ) T := fun s hs ↦ by
      have ha0 : 0 ≤ a := by dsimp [a]; rw [uniformMeshNode_def, zero_add, sub_zero]; positivity
      have hbT : b ≤ T := by
        dsimp [b]; rw [uniformMeshNode_def, zero_add, sub_zero]
        have hle : ((j.val + 1 : ℕ) : ℝ) / (N_T : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast j.isLt) (Nat.cast_nonneg _)
        calc ((j.val + 1 : ℕ) : ℝ) * (T / N_T) = (((j.val + 1 : ℕ) : ℝ) / N_T) * T := by ring
          _ ≤ 1 * T := by gcongr
          _ = T := one_mul T
      exact ⟨ha0.trans hs.1, hs.2.trans hbT⟩
    have hx_clos := subset_closure (cartesianCellBox_le_openBox hNs α hx)
    let g : ℝ → ℝ := fun s ↦ u (spaceTimePair s x)
    have hcont_all : Continuous fun s : ℝ ↦ spaceTimePair s x :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi_iff.mpr fun i ↦ by
        induction i using Fin.cases with
        | zero => exact continuous_id
        | succ _ => exact continuous_const)
    have hg_cont' : ContinuousOn g (Icc t b) :=
      (u.continuousOn_closure.comp hcont_all.continuousOn fun s hs ↦
        spaceTimePair_mem_closure_spaceTimeBox hT (hIcc_T s hs) hx_clos).mono
        (Icc_subset_Icc ht.1 le_rfl)
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · rfl
    · have hderiv : ∀ s ∈ Ioo t b, HasDerivAt g 0 s := fun s hs ↦ by
        have hs_mem : spaceTimePair s x ∈ spaceTimeCellBox T N_T N_s j α :=
          (mem_spaceTimeCellBox_iff T N_T N_s j α _).mpr ⟨⟨ht.1.trans_lt hs.1, hs.2⟩, hx⟩
        have hline : HasDerivAt (fun w : ℝ ↦ spaceTimePair w x)
            (EuclideanSpace.single 0 1) s := by
          have h0 := ((hasDerivAt_id s).smul_const (EuclideanSpace.single 0 1)).const_add
            (spaceTimePair 0 x)
          rw [one_smul] at h0
          exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
            ext i; induction i using Fin.cases <;> simp)
        have hd := (u.differentiableAt_of_mem_cell j α hs_mem).hasFDerivAt.comp_hasDerivAt s hline
        have h0 : fderiv ℝ u (spaceTimePair s x) (EuclideanSpace.single 0 1) = 0 := by
          rw [← SpaceTimeFEMFun.dt_def]; exact hdt_cell j α _ hs_mem
        rwa [h0] at hd
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g 0 htb hg_cont' hderiv
      have heq : (g b - g t) / (b - t) = 0 := hc.symm
      rw [div_eq_zero_iff] at heq
      exact (sub_eq_zero.mp (heq.resolve_right (sub_ne_zero.mpr htb.ne'))).symm
  have hnode_zero : ∀ α : Fin d → Fin N_s, ∀ {x : EuclideanSpace ℝ (Fin d)},
      x ∈ cartesianCellBox N_s α → ∀ m ≤ N_T,
      u (spaceTimePair (uniformMeshNode 0 T N_T (N_T - m)) x) = 0 := by
    intro α x hx m; induction m with
    | zero => intro _; rw [Nat.sub_zero, uniformMeshNode_last 0 T hNT]; exact htr_cell α x hx
    | succ m ih =>
      intro hm
      let j : Fin N_T := ⟨N_T - (m + 1), by omega⟩
      have hleft := hconst_line α hx j (Set.left_mem_Icc.mpr (by
        rw [uniformMeshNode_succ, sub_zero]
        exact le_add_of_nonneg_right (div_nonneg hT.le (Nat.cast_nonneg _))))
      dsimp only [j] at hleft; rw [show N_T - (m + 1) + 1 = N_T - m by omega] at hleft
      exact hleft.trans (ih (Nat.le_of_succ_le hm))
  have hcell_zero : ∀ j α, ∀ p ∈ spaceTimeCellBox T N_T N_s j α, u p = 0 := fun j α p hp ↦ by
    have hmem := (mem_spaceTimeCellBox_iff T N_T N_s j α p).mp hp
    have hj_node := hnode_zero α hmem.2 (N_T - (j.val + 1)) (by omega)
    rw [show N_T - (N_T - (j.val + 1)) = j.val + 1 by omega] at hj_node
    rw [← spaceTimePair_timeCoord_spaceCoord p, hconst_line α hmem.2 j ⟨hmem.1.1.le, hmem.1.2.le⟩,
      hj_node]
  have hint_sq : IntegrableOn (fun p ↦ (u p) ^ 2)
      (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume :=
    IntegrableOn.congr_fun ((u.memLp_spaceTimeFEMFun).norm.integrable_sq)
      (fun _ _ ↦ by simp) (spaceTimeBox T d).isOpen.measurableSet
  refine u.eq_zero_of_integral_sq_eq_zero ?_
  rw [setIntegral_spaceTimeBox_eq_sum_cells hT hNT hNs hint_sq]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  rw [setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ))
    (spaceTimeCellBox T N_T N_s j α).isOpen.measurableSet
    (fun p hp ↦ by simp [hcell_zero j α p hp]), integral_zero]

/-- Coupled global Step A elliptic variational equation on `(V_h^k × [V_h^k]_0^d)^M`. -/
def IsSystemCoupledStepA (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) : Prop :=
  ∀ Ψ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs,
    (∑ i : Fin M,
      (spaceTimeGLQuad T N_T N_s q (fun p ↦
        ((Φ i).1.val.dt p + β * (Φ i).2.val.divX p) *
          ((Ψ i).1.val.dt p + β * (Ψ i).2.val.divX p) +
        ⟪(Φ i).1.val.gradX p, (Ψ i).1.val.gradX p⟫_ℝ + ⟪(Φ i).2.val p, (Ψ i).2.val p⟫_ℝ) +
      spatialGLQuad N_s q (fun x ↦
        (Φ i).1.val (spaceTimePair T x) * (Ψ i).1.val (spaceTimePair T x)))) +
    ∑ p : Fin R, spaceTimeGLQuad T N_T N_s q (fun x ↦
      (∑ i : Fin M, Γ i p * (Φ i).1.val x) * (∑ i : Fin M, Γ i p * (Ψ i).1.val x)) =
    (∑ i : Fin M,
      ((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ((((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r) *
          ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
            β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) +
          ⟪((WithLp.fst zStar).toFun idx).m i - r⁻¹ • ((WithLp.fst z).toFun idx).m i,
            (Ψ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
          ⟪((WithLp.fst zStar).toFun idx).n i - r⁻¹ • ((WithLp.fst z).toFun idx).n i,
            (Ψ i).2.val (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
      (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        (((WithLp.snd zStar).toFun ix i - (WithLp.snd z).toFun ix i / r) *
          (Ψ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)))) -
      spatialGLQuad N_s q (fun x ↦ (ρ0 i x / r) * (Ψ i).1.val (spaceTimePair 0 x)))) +
    ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (((WithLp.fst zStar).toFun idx).s p - ((WithLp.fst z).toFun idx).s p / r) *
        (∑ i : Fin M, Γ i p * (Ψ i).1.val (spaceTimeGLNode T N_T N_s q idx))

/-- Definitional unfolding of `IsSystemCoupledStepA`. -/
theorem isSystemCoupledStepA_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    IsSystemCoupledStepA β r T Γ hT hNT hNs ρ0 z zStar Φ ↔
      ∀ Ψ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs,
        (∑ i : Fin M,
          (spaceTimeGLQuad T N_T N_s q (fun p ↦
            ((Φ i).1.val.dt p + β * (Φ i).2.val.divX p) *
              ((Ψ i).1.val.dt p + β * (Ψ i).2.val.divX p) +
            ⟪(Φ i).1.val.gradX p, (Ψ i).1.val.gradX p⟫_ℝ + ⟪(Φ i).2.val p, (Ψ i).2.val p⟫_ℝ) +
          spatialGLQuad N_s q (fun x ↦
            (Φ i).1.val (spaceTimePair T x) * (Ψ i).1.val (spaceTimePair T x)))) +
        ∑ p : Fin R, spaceTimeGLQuad T N_T N_s q (fun x ↦
          (∑ i : Fin M, Γ i p * (Φ i).1.val x) * (∑ i : Fin M, Γ i p * (Ψ i).1.val x)) =
        (∑ i : Fin M,
          ((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
            ((((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r) *
              ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
                β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) +
              ⟪((WithLp.fst zStar).toFun idx).m i - r⁻¹ • ((WithLp.fst z).toFun idx).m i,
                (Ψ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
              ⟪((WithLp.fst zStar).toFun idx).n i - r⁻¹ • ((WithLp.fst z).toFun idx).n i,
                (Ψ i).2.val (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
          (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
            (((WithLp.snd zStar).toFun ix i - (WithLp.snd z).toFun ix i / r) *
              (Ψ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)))) -
          spatialGLQuad N_s q (fun x ↦ (ρ0 i x / r) * (Ψ i).1.val (spaceTimePair 0 x)))) +
        ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          (((WithLp.fst zStar).toFun idx).s p - ((WithLp.fst z).toFun idx).s p / r) *
            (∑ i : Fin M, Γ i p * (Ψ i).1.val (spaceTimeGLNode T N_T N_s q idx)) := by rfl

private lemma inner_systemDiscreteOpCLM_eq (β : ℝ) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (Φ Ψ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    ⟪systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Φ,
      systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ⟫_ℝ =
    (∑ i : Fin M,
      (spaceTimeGLQuad T N_T N_s q (fun p ↦
        ((Φ i).1.val.dt p + β * (Φ i).2.val.divX p) *
          ((Ψ i).1.val.dt p + β * (Ψ i).2.val.divX p) +
        ⟪(Φ i).1.val.gradX p, (Ψ i).1.val.gradX p⟫_ℝ + ⟪(Φ i).2.val p, (Ψ i).2.val p⟫_ℝ) +
      spatialGLQuad N_s q (fun x ↦
        (Φ i).1.val (spaceTimePair T x) * (Ψ i).1.val (spaceTimePair T x)))) +
    ∑ p : Fin R, spaceTimeGLQuad T N_T N_s q (fun x ↦
      (∑ i : Fin M, Γ i p * (Φ i).1.val x) * (∑ i : Fin M, Γ i p * (Ψ i).1.val x)) := by
  rw [WithLp.prod_inner_apply, WeightedPiL2.inner_eq, WeightedPiL2.inner_eq]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  have hst : ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ⟪(WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Φ)).toFun idx,
        (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ)).toFun idx⟫_ℝ =
      (∑ i : Fin M, spaceTimeGLQuad T N_T N_s q (fun p ↦
        ((Φ i).1.val.dt p + β * (Φ i).2.val.divX p) *
          ((Ψ i).1.val.dt p + β * (Ψ i).2.val.divX p) +
        ⟪(Φ i).1.val.gradX p, (Ψ i).1.val.gradX p⟫_ℝ + ⟪(Φ i).2.val p, (Ψ i).2.val p⟫_ℝ)) +
      ∑ p : Fin R, spaceTimeGLQuad T N_T N_s q (fun x ↦
        (∑ i : Fin M, Γ i p * (Φ i).1.val x) * (∑ i : Fin M, Γ i p * (Ψ i).1.val x)) := by
    have hidx (idx : STNodeIdx d N_T N_s q) :
        spaceTimeGLWeight T N_T N_s q idx *
          ⟪(WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Φ)).toFun idx,
            (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ)).toFun idx⟫_ℝ =
        (∑ i : Fin M, spaceTimeGLWeight T N_T N_s q idx *
          (((Φ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
              β * (Φ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) *
            ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
              β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) +
           ⟪(Φ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx),
             (Ψ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
           ⟪(Φ i).2.val (spaceTimeGLNode T N_T N_s q idx),
             (Ψ i).2.val (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) +
        ∑ p : Fin R, spaceTimeGLWeight T N_T N_s q idx *
          ((∑ i : Fin M, Γ i p * (Φ i).1.val (spaceTimeGLNode T N_T N_s q idx)) *
            (∑ i : Fin M, Γ i p * (Ψ i).1.val (spaceTimeGLNode T N_T N_s q idx))) := by
      calc spaceTimeGLWeight T N_T N_s q idx *
          ⟪(WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Φ)).toFun idx,
            (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ)).toFun idx⟫_ℝ
          = spaceTimeGLWeight T N_T N_s q idx *
              ((∑ i : Fin M,
                  (((Φ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
                      β * (Φ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) *
                    ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
                      β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) +
                   ⟪(Φ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx),
                     (Ψ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
                   ⟪(Φ i).2.val (spaceTimeGLNode T N_T N_s q idx),
                     (Ψ i).2.val (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) +
               ∑ p : Fin R,
                 (∑ i : Fin M, Γ i p * (Φ i).1.val (spaceTimeGLNode T N_T N_s q idx)) *
                   (∑ i : Fin M, Γ i p * (Ψ i).1.val (spaceTimeGLNode T N_T N_s q idx))) := by
              congr 1; rw [SystemPointSpace.inner_eq]
              simp only [systemDiscreteOpCLM_fst_toFun, systemDiffOp_ρ_apply, systemDiffOp_m_apply,
                systemDiffOp_s_apply, systemDiffOp_n_apply, Finset.sum_add_distrib]; ring
        _ = _ := by rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun idx _ ↦ hidx idx, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; simp_rw [spaceTimeGLQuad_apply]
    · rw [Finset.sum_comm]; simp_rw [spaceTimeGLQuad_apply]
  have hsp : ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
      ⟪(WithLp.snd (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Φ)).toFun ix,
        (WithLp.snd (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ)).toFun ix⟫_ℝ =
      ∑ i : Fin M, spatialGLQuad N_s q (fun x ↦
        (Φ i).1.val (spaceTimePair T x) * (Ψ i).1.val (spaceTimePair T x)) := by
    simp only [systemDiscreteOpCLM_snd_toFun, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.mul_sum, spatialGLQuad_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ix _ ↦ by ring
  rw [hst, hsp, add_right_comm _ (∑ p : Fin R, _), ← Finset.sum_add_distrib]

private lemma inner_dual_systemDiscreteOpCLM_apply (β : ℝ) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (w : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Ψ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    ⟪w, systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ⟫_ℝ =
      (∑ i : Fin M,
        ((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          (((WithLp.fst w).toFun idx).ρ i *
            ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
              β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) +
            ⟪((WithLp.fst w).toFun idx).m i,
              (Ψ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
            ⟪((WithLp.fst w).toFun idx).n i,
              (Ψ i).2.val (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
        ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
          ((WithLp.snd w).toFun ix i *
            (Ψ i).1.val (spaceTimePair T (spatialGLNode N_s q ix))))) +
      ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ((WithLp.fst w).toFun idx).s p *
          (∑ i : Fin M, Γ i p * (Ψ i).1.val (spaceTimeGLNode T N_T N_s q idx)) := by
  rw [WithLp.prod_inner_apply, WeightedPiL2.inner_eq, WeightedPiL2.inner_eq]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  have h1 : ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ⟪(WithLp.fst w).toFun idx,
        (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ)).toFun idx⟫_ℝ =
      (∑ i : Fin M, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (((WithLp.fst w).toFun idx).ρ i *
          ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
            β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) +
          ⟪((WithLp.fst w).toFun idx).m i,
            (Ψ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
          ⟪((WithLp.fst w).toFun idx).n i,
            (Ψ i).2.val (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) +
      ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ((WithLp.fst w).toFun idx).s p *
          (∑ i : Fin M, Γ i p * (Ψ i).1.val (spaceTimeGLNode T N_T N_s q idx)) := by
    have hidx (idx : STNodeIdx d N_T N_s q) :
        spaceTimeGLWeight T N_T N_s q idx *
          ⟪(WithLp.fst w).toFun idx,
            (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ)).toFun idx⟫_ℝ =
        (∑ i : Fin M, spaceTimeGLWeight T N_T N_s q idx *
          (((WithLp.fst w).toFun idx).ρ i *
            ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
              β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) +
           ⟪((WithLp.fst w).toFun idx).m i,
             (Ψ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
           ⟪((WithLp.fst w).toFun idx).n i,
             (Ψ i).2.val (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) +
        ∑ p : Fin R, spaceTimeGLWeight T N_T N_s q idx * ((WithLp.fst w).toFun idx).s p *
          (∑ i : Fin M, Γ i p * (Ψ i).1.val (spaceTimeGLNode T N_T N_s q idx)) := by
      rw [systemDiscreteOpCLM_fst_toFun, inner_systemDiffOp_eq, mul_add, Finset.mul_sum,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_congr rfl fun idx _ ↦ hidx idx, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1; exact Finset.sum_comm
  have h2 : ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
      ⟪(WithLp.snd w).toFun ix,
        (WithLp.snd (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ)).toFun ix⟫_ℝ =
      - ∑ i : Fin M, ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ((WithLp.snd w).toFun ix i *
          (Ψ i).1.val (spaceTimePair T (spatialGLNode N_s q ix))) := by
    simp only [systemDiscreteOpCLM_snd_toFun, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ix _ ↦ by ring
  rw [h1, h2, ← sub_eq_add_neg, add_sub_right_comm, ← Finset.sum_sub_distrib]

private lemma inner_dual_systemDiscreteOpCLM_eq (β r : ℝ) (hr : 0 < r) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Ψ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    r * ⟪zStar - r⁻¹ • z, systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Ψ⟫_ℝ +
      systemInitCLM (q := q) ρ0 T hT hNT hNs Ψ =
    r * ((∑ i : Fin M,
      ((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ((((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r) *
          ((Ψ i).1.val.dt (spaceTimeGLNode T N_T N_s q idx) +
            β * (Ψ i).2.val.divX (spaceTimeGLNode T N_T N_s q idx)) +
          ⟪((WithLp.fst zStar).toFun idx).m i - r⁻¹ • ((WithLp.fst z).toFun idx).m i,
            (Ψ i).1.val.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ +
          ⟪((WithLp.fst zStar).toFun idx).n i - r⁻¹ • ((WithLp.fst z).toFun idx).n i,
            (Ψ i).2.val (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
      (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        (((WithLp.snd zStar).toFun ix i - (WithLp.snd z).toFun ix i / r) *
          (Ψ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)))) -
      spatialGLQuad N_s q (fun x ↦ (ρ0 i x / r) * (Ψ i).1.val (spaceTimePair 0 x)))) +
    ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (((WithLp.fst zStar).toFun idx).s p - ((WithLp.fst z).toFun idx).s p / r) *
        (∑ i : Fin M, Γ i p * (Ψ i).1.val (spaceTimeGLNode T N_T N_s q idx))) := by
  rw [inner_dual_systemDiscreteOpCLM_apply, systemInitCLM_apply]
  simp only [WithLp.sub_fst, WithLp.smul_fst, WithLp.sub_snd, WithLp.smul_snd,
    WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun, SystemPointSpace.ρ_sub,
    SystemPointSpace.ρ_smul, SystemPointSpace.m_sub, SystemPointSpace.m_smul,
    SystemPointSpace.s_sub, SystemPointSpace.s_smul, SystemPointSpace.n_sub,
    SystemPointSpace.n_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  have h3 : r * ∑ i : Fin M, spatialGLQuad N_s q (fun x ↦
      (ρ0 i x / r) * (Ψ i).1.val (spaceTimePair 0 x)) =
      spatialGLQuad N_s q (fun x ↦ ∑ i : Fin M, ρ0 i x * (Ψ i).1.val (spaceTimePair 0 x)) := by
    simp_rw [spatialGLQuad_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ix _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hr.ne']
  rw [← h3]; simp_rw [Finset.sum_sub_distrib]; ring

/-- Equivalence between `IsSystemCoupledStepA` and `IsAlg2StepA` for `0 < r`. -/
theorem isSystemCoupledStepA_iff_isAlg2StepA (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    IsSystemCoupledStepA β r T Γ hT hNT hNs ρ0 z zStar Φ ↔
      IsAlg2StepA (systemDiscreteOpCLM β T Γ hT hNT hNs)
        (systemInitCLM (q := q) ρ0 T hT hNT hNs) r z zStar Φ := by
  rw [isSystemCoupledStepA_def, isAlg2StepA_def]
  refine forall_congr' fun Ψ ↦ ?_
  rw [← mul_right_inj' hr.ne', ← inner_systemDiscreteOpCLM_eq β hT Γ hNT hNs Φ Ψ,
    ← inner_dual_systemDiscreteOpCLM_eq β r hr hT Γ hNT hNs ρ0 z zStar Ψ, eq_comm]

/-- Injectivity of `systemDiscreteOpCLM` under `(k + 1)`-point Gauss–Legendre quadrature. -/
theorem injective_systemDiscreteOpCLM (β : ℝ) {T : ℝ} (hT : 0 < T) {M R d N_T N_s k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    Function.Injective (systemDiscreteOpCLM (M := M) (R := R) (d := d) (q := k + 1) (k := k)
      β T Γ hT hNT hNs) := by
  rw [injective_iff_map_eq_zero]; intro Φ h0
  have hinner0 : ⟪systemDiscreteOpCLM β T Γ hT hNT hNs (q := k + 1) Φ,
      systemDiscreteOpCLM β T Γ hT hNT hNs (q := k + 1) Φ⟫_ℝ = 0 := by rw [h0, inner_zero_left]
  rw [inner_systemDiscreteOpCLM_eq] at hinner0
  have hpt : ∀ idx, (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := k + 1) Φ)).toFun idx =
      0 := fun idx ↦ by rw [h0]; rfl
  have hσ0 : ∀ i : Fin M, (Φ i).2 = 0 := fun i ↦ FEMEvalHilbert.ext
    (injective_evalNormalZeroFEMGL hT hNT hNs (WithLp.ofLp_injective (p := 2) (funext fun r ↦
      WithLp.ofLp_injective (p := 2) (funext fun idx ↦ by
        have h := congrArg (fun u : SystemPointSpace M R d ↦ u.n i r) (hpt idx)
        change (Φ i).2.val (spaceTimeGLNode T N_T N_s (k + 1) idx) r = 0
        simpa only [systemDiscreteOpCLM_fst_toFun, systemDiffOp_n_apply,
          SystemPointSpace.n_zero, PiLp.zero_apply] using h))))
  have hφ_sum0 : (∑ i : Fin M,
      (spaceTimeGLQuad T N_T N_s (k + 1) (fun p ↦
        (Φ i).1.val.dt p * (Φ i).1.val.dt p + ⟪(Φ i).1.val.gradX p, (Φ i).1.val.gradX p⟫_ℝ) +
      spatialGLQuad N_s (k + 1) (fun x ↦
        (Φ i).1.val (spaceTimePair T x) * (Φ i).1.val (spaceTimePair T x)))) = 0 := by
    have hnn1 : ∀ i : Fin M, 0 ≤ spaceTimeGLQuad T N_T N_s (k + 1) (fun p ↦
        ((Φ i).1.val.dt p + β * (Φ i).2.val.divX p) *
          ((Φ i).1.val.dt p + β * (Φ i).2.val.divX p) +
        ⟪(Φ i).1.val.gradX p, (Φ i).1.val.gradX p⟫_ℝ + ⟪(Φ i).2.val p, (Φ i).2.val p⟫_ℝ) +
        spatialGLQuad N_s (k + 1) (fun x ↦
          (Φ i).1.val (spaceTimePair T x) * (Φ i).1.val (spaceTimePair T x)) := fun i ↦
      add_nonneg (spaceTimeGLQuad_nonneg hT hNT hNs (k + 1) fun _ ↦
        add_nonneg (add_nonneg (mul_self_nonneg _) real_inner_self_nonneg) real_inner_self_nonneg)
        (spatialGLQuad_nonneg hNs (k + 1) fun _ ↦ mul_self_nonneg _)
    have hrhs_nn : 0 ≤ ∑ p : Fin R, spaceTimeGLQuad T N_T N_s (k + 1) (fun x ↦
        (∑ i : Fin M, Γ i p * (Φ i).1.val x) * (∑ i : Fin M, Γ i p * (Φ i).1.val x)) :=
      Finset.sum_nonneg fun p _ ↦ spaceTimeGLQuad_nonneg hT hNT hNs (k + 1)
        fun _ ↦ mul_self_nonneg _
    have hle0 := le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hnn1 i)
    refine hle0.symm ▸ Finset.sum_congr rfl fun i _ ↦ ?_
    have hσi : (Φ i).2.val = 0 := by rw [hσ0 i]; rfl
    simp [hσi]
  have hφ0 : ∀ i : Fin M, (Φ i).1 = 0 := fun i ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ add_nonneg
      (spaceTimeGLQuad_nonneg hT hNT hNs (k + 1) fun _ ↦
        add_nonneg (mul_self_nonneg _) real_inner_self_nonneg)
      (spatialGLQuad_nonneg hNs (k + 1) fun _ ↦ mul_self_nonneg _)).mp hφ_sum0 i
        (Finset.mem_univ i)
    have h1 := le_antisymm (le_trans (le_add_of_nonneg_right
      (spatialGLQuad_nonneg hNs (k + 1) fun _ ↦ mul_self_nonneg _)) hi0.le)
      (spaceTimeGLQuad_nonneg hT hNT hNs (k + 1) fun _ ↦
        add_nonneg (mul_self_nonneg _) real_inner_self_nonneg)
    have h2 := le_antisymm (le_trans (le_add_of_nonneg_left
      (spaceTimeGLQuad_nonneg hT hNT hNs (k + 1) fun _ ↦
        add_nonneg (mul_self_nonneg _) real_inner_self_nonneg)) hi0.le)
      (spatialGLQuad_nonneg hNs (k + 1) fun _ ↦ mul_self_nonneg _)
    exact FEMEvalHilbert.ext (eq_zero_of_core_quad_eq_zero hT hNT hNs (Φ i).1.val h1 h2)
  exact WithLp.ofLp_injective (p := 2) (funext fun i ↦ Prod.ext (hφ0 i) (hσ0 i))

/-- Coercivity of `systemDiscreteOpCLM` under `(k + 1)`-point Gauss–Legendre quadrature. -/
theorem coercive_systemDiscreteOpCLM (β : ℝ) {T : ℝ} (hT : 0 < T) {M R d N_T N_s k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    ∃ c : ℝ, 0 < c ∧ ∀ Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs,
      c * ‖Φ‖ ≤ ‖systemDiscreteOpCLM β T Γ hT hNT hNs (q := k + 1) Φ‖ :=
  coercive_of_injective_clm _ (injective_systemDiscreteOpCLM β hT Γ hNT hNs)

/-- Unique solvability of the coupled global Step A system under `(k + 1)`-point quadrature. -/
theorem existsUnique_isSystemCoupledStepA (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {M R d N_T N_s k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s (k + 1) hT hNT hNs) :
    ∃! Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs,
      IsSystemCoupledStepA β r T Γ hT hNT hNs (q := k + 1) ρ0 z zStar Φ := by
  let Λ := (systemDiscreteOpCLM (M := M) (R := R) (d := d) (q := k + 1) (k := k)
    β T Γ hT hNT hNs).toLinearMap
  let rhs : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs →ₗ[ℝ] ℝ :=
    ((innerSL ℝ (zStar - r⁻¹ • z)).toLinearMap.comp Λ) +
      r⁻¹ • (systemInitCLM (q := k + 1) ρ0 T hT hNT hNs).toLinearMap
  have heq : ∀ Φ, IsSystemCoupledStepA β r T Γ hT hNT hNs (q := k + 1) ρ0 z zStar Φ ↔
      ∀ Ψ, ⟪Λ Φ, Λ Ψ⟫_ℝ = rhs Ψ := fun Φ ↦ by
    rw [isSystemCoupledStepA_iff_isAlg2StepA β hr hT Γ hNT hNs ρ0 z zStar Φ, isAlg2StepA_def]
    refine forall_congr' fun Ψ ↦ ?_
    have hmul : r * rhs Ψ = r * ⟪zStar - r⁻¹ • z, Λ Ψ⟫_ℝ +
        systemInitCLM (q := k + 1) ρ0 T hT hNT hNs Ψ := by
      dsimp [rhs]; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    conv_rhs => rw [← mul_right_inj' hr.ne', hmul]
    rfl
  simp_rw [heq]
  exact existsUnique_of_core_isometry Λ (injective_systemDiscreteOpCLM β hT Γ hNT hNs)
    Λ (fun Φ Ψ ↦ ⟪Λ Φ, Λ Ψ⟫_ℝ) (fun _ _ ↦ rfl)
    (fun {Φ} hne ↦ lt_of_le_of_ne real_inner_self_nonneg fun h0 ↦ hne
      (injective_systemDiscreteOpCLM β hT Γ hNT hNs
        ((inner_self_eq_zero.mp h0.symm).trans (map_zero _).symm))) rhs

/-! ### 2. Sequential Componentwise Solvers and Gauss–Seidel Fixed-Point Equivalence -/

/-- Sequential `i`-th component scalar reaction-diffusion solver on `V_h^k`. -/
def IsSystemCompPhiStep (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (σPrev_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φCurLt φPrevGt : Fin M → SpaceTimeFEMFun d T N_T N_s k)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k) : Prop :=
  ∀ ψ : SpaceTimeFEMFun d T N_T N_s k,
    spaceTimeGLQuad T N_T N_s q (fun p ↦ φNext_i.dt p * ψ.dt p + ⟪φNext_i.gradX p, ψ.gradX p⟫_ℝ) +
    spatialGLQuad N_s q (fun x ↦ φNext_i (spaceTimePair T x) * ψ (spaceTimePair T x)) +
    ∑ p : Fin R, spaceTimeGLQuad T N_T N_s q (fun x ↦ (Γ i p) ^ 2 * (φNext_i x * ψ x)) =
    (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ((((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r -
          β * σPrev_i.divX (spaceTimeGLNode T N_T N_s q idx)) *
          ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst zStar).toFun idx).m i - r⁻¹ • ((WithLp.fst z).toFun idx).m i,
          ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
    (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
      (((WithLp.snd zStar).toFun ix i - (WithLp.snd z).toFun ix i / r) *
        ψ (spaceTimePair T (spatialGLNode N_s q ix)))) -
    spatialGLQuad N_s q (fun x ↦ (ρ0 i x / r) * ψ (spaceTimePair 0 x)) +
    ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (((WithLp.fst zStar).toFun idx).s p - ((WithLp.fst z).toFun idx).s p / r -
        (∑ j ∈ Finset.Iio i, Γ j p * φCurLt j (spaceTimeGLNode T N_T N_s q idx)) -
        (∑ j ∈ Finset.Ioi i, Γ j p * φPrevGt j (spaceTimeGLNode T N_T N_s q idx))) *
      (Γ i p * ψ (spaceTimeGLNode T N_T N_s q idx))

/-- Definitional unfolding of `IsSystemCompPhiStep`. -/
theorem isSystemCompPhiStep_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (σPrev_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φCurLt φPrevGt : Fin M → SpaceTimeFEMFun d T N_T N_s k)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k) :
    IsSystemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i σPrev_i φCurLt φPrevGt φNext_i ↔
      ∀ ψ : SpaceTimeFEMFun d T N_T N_s k,
        spaceTimeGLQuad T N_T N_s q
          (fun p ↦ φNext_i.dt p * ψ.dt p + ⟪φNext_i.gradX p, ψ.gradX p⟫_ℝ) +
        spatialGLQuad N_s q (fun x ↦ φNext_i (spaceTimePair T x) * ψ (spaceTimePair T x)) +
        ∑ p : Fin R, spaceTimeGLQuad T N_T N_s q (fun x ↦ (Γ i p) ^ 2 * (φNext_i x * ψ x)) =
        (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          ((((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r -
              β * σPrev_i.divX (spaceTimeGLNode T N_T N_s q idx)) *
              ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
            ⟪((WithLp.fst zStar).toFun idx).m i - r⁻¹ • ((WithLp.fst z).toFun idx).m i,
              ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
        (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
          (((WithLp.snd zStar).toFun ix i - (WithLp.snd z).toFun ix i / r) *
            ψ (spaceTimePair T (spatialGLNode N_s q ix)))) -
        spatialGLQuad N_s q (fun x ↦ (ρ0 i x / r) * ψ (spaceTimePair 0 x)) +
        ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          (((WithLp.fst zStar).toFun idx).s p - ((WithLp.fst z).toFun idx).s p / r -
            (∑ j ∈ Finset.Iio i, Γ j p * φCurLt j (spaceTimeGLNode T N_T N_s q idx)) -
            (∑ j ∈ Finset.Ioi i, Γ j p * φPrevGt j (spaceTimeGLNode T N_T N_s q idx))) *
          (Γ i p * ψ (spaceTimeGLNode T N_T N_s q idx)) := by rfl

/-- Repaired sequential `i`-th component `H(div)`-elliptic solver on `[V_h^k]_0^d`. -/
def IsSystemCompSigmaStep (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k)
    (σNext_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k) : Prop :=
  ∀ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k, stepA2Bilin β T N_T N_s q k σNext_i τ =
    ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (β * (((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r -
          φNext_i.dt (spaceTimeGLNode T N_T N_s q idx)) *
          τ.divX (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst zStar).toFun idx).n i - r⁻¹ • ((WithLp.fst z).toFun idx).n i,
          τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)

/-- Definitional unfolding of `IsSystemCompSigmaStep`. -/
theorem isSystemCompSigmaStep_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k)
    (σNext_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    IsSystemCompSigmaStep β r T hT hNT hNs z zStar i φNext_i σNext_i ↔
      ∀ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k, stepA2Bilin β T N_T N_s q k σNext_i τ =
        ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
          (β * (((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r -
              φNext_i.dt (spaceTimeGLNode T N_T N_s q idx)) *
              τ.divX (spaceTimeGLNode T N_T N_s q idx) +
            ⟪((WithLp.fst zStar).toFun idx).n i - r⁻¹ • ((WithLp.fst z).toFun idx).n i,
              τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ) := by rfl

private def singleSpeciesFstLinear {T : ℝ} {M d N_T N_s k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (i : Fin M) :
    SpaceTimeFEMFun d T N_T N_s k →ₗ[ℝ] SystemDiscreteH1 T M d N_T N_s k hT hNT hNs where
  toFun φ := WithLp.toLp 2 fun j : Fin M ↦ if j = i then (⟨φ⟩, 0) else 0
  map_add' φ₁ φ₂ := WithLp.ofLp_injective (p := 2) (funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact Prod.ext (FEMEvalHilbert.ext (by simp)) (by simp)
    · simp [hj])
  map_smul' c φ := WithLp.ofLp_injective (p := 2) (funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact Prod.ext (FEMEvalHilbert.ext (by simp)) (by simp)
    · simp [hj])

private lemma singleSpeciesFstLinear_fst_val {T : ℝ} {M d N_T N_s k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (i j : Fin M)
    (φ : SpaceTimeFEMFun d T N_T N_s k) :
    (singleSpeciesFstLinear hT hNT hNs i φ j).1.val = if j = i then φ else 0 := by
  dsimp [singleSpeciesFstLinear]; split_ifs <;> rfl

private lemma singleSpeciesFstLinear_snd_val {T : ℝ} {M d N_T N_s k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (i j : Fin M)
    (φ : SpaceTimeFEMFun d T N_T N_s k) :
    (singleSpeciesFstLinear hT hNT hNs i φ j).2.val = 0 := by
  dsimp [singleSpeciesFstLinear]; split_ifs <;> rfl

private def singleSpeciesSndLinear {T : ℝ} {M d N_T N_s k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (i : Fin M) :
    SpaceTimeNormalZeroFEMFun d T N_T N_s k →ₗ[ℝ]
      SystemDiscreteH1 T M d N_T N_s k hT hNT hNs where
  toFun τ := WithLp.toLp 2 fun j : Fin M ↦ if j = i then (0, ⟨τ⟩) else 0
  map_add' τ₁ τ₂ := WithLp.ofLp_injective (p := 2) (funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact Prod.ext (by simp) (FEMEvalHilbert.ext (by simp))
    · simp [hj])
  map_smul' c τ := WithLp.ofLp_injective (p := 2) (funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact Prod.ext (by simp) (FEMEvalHilbert.ext (by simp))
    · simp [hj])

private lemma singleSpeciesSndLinear_fst_val {T : ℝ} {M d N_T N_s k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (i j : Fin M)
    (τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    (singleSpeciesSndLinear hT hNT hNs i τ j).1.val = 0 := by
  dsimp [singleSpeciesSndLinear]; split_ifs <;> rfl

private lemma singleSpeciesSndLinear_snd_val {T : ℝ} {M d N_T N_s k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (i j : Fin M)
    (τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    (singleSpeciesSndLinear hT hNT hNs i τ j).2.val = if j = i then τ else 0 := by
  dsimp [singleSpeciesSndLinear]; split_ifs <;> rfl

private def compPhiRest {T : ℝ} {M d N_T N_s k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (i : Fin M) (σPrev_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φCurLt φPrevGt : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs :=
  WithLp.toLp 2 fun j ↦
    (⟨if j < i then φCurLt j else if j = i then 0 else φPrevGt j⟩,
      ⟨if j = i then σPrev_i else 0⟩)

private def compSigmaFst {T : ℝ} {M d N_T N_s k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (i : Fin M) (φNext_i : SpaceTimeFEMFun d T N_T N_s k) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs :=
  WithLp.toLp 2 fun j ↦ if j = i then (⟨φNext_i⟩, 0) else 0

private lemma sum_fin_trichotomy {M : ℕ} (i : Fin M) (f : Fin M → ℝ) (hi : f i = 0) :
    ∑ j : Fin M, f j = ∑ j ∈ Finset.Iio i, f j + ∑ j ∈ Finset.Ioi i, f j := by
  have heq : ∑ j : Fin M, f j =
      ∑ j : Fin M, ((if j < i then f j else 0) + (if i < j then f j else 0)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [hlt, hlt.not_gt]
      · simp [hi]
      · simp [hgt, hgt.not_gt]
  rw [heq, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1 <;> [change ∑ j ∈ Finset.univ.filter (· < i), f j = _;
    change ∑ j ∈ Finset.univ.filter (i < ·), f j = _] <;>
    exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma inner_dual_singleSpeciesFst (β : ℝ) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (w : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (ψ : SpaceTimeFEMFun d T N_T N_s k) :
    ⟪w, systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
        (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ =
      (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (((WithLp.fst w).toFun idx).ρ i * ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst w).toFun idx).m i, ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
      (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ((WithLp.snd w).toFun ix i * ψ (spaceTimePair T (spatialGLNode N_s q ix)))) +
      ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ((WithLp.fst w).toFun idx).s p * (Γ i p * ψ (spaceTimeGLNode T N_T N_s q idx)) := by
  rw [inner_dual_systemDiscreteOpCLM_apply]
  simp only [singleSpeciesFstLinear_fst_val, singleSpeciesFstLinear_snd_val,
    SpaceTimeNormalZeroFEMFun.divX_zero, mul_zero, add_zero, SpaceTimeNormalZeroFEMFun.zero_apply,
    inner_zero_right]
  have h1 : (∑ j : Fin M,
      ((∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (((WithLp.fst w).toFun idx).ρ j *
            (if j = i then ψ else 0).dt (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst w).toFun idx).m j,
            (if j = i then ψ else 0).gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
      ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ((WithLp.snd w).toFun ix j *
          (if j = i then ψ else 0) (spaceTimePair T (spatialGLNode N_s q ix))))) =
      (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (((WithLp.fst w).toFun idx).ρ i * ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst w).toFun idx).m i, ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
      ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ((WithLp.snd w).toFun ix i * ψ (spaceTimePair T (spatialGLNode N_s q ix))) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have h2 : ∀ (p : Fin R) (idx : STNodeIdx d N_T N_s q),
      (∑ j : Fin M, Γ j p * (if j = i then ψ else 0) (spaceTimeGLNode T N_T N_s q idx)) =
        Γ i p * ψ (spaceTimeGLNode T N_T N_s q idx) := fun p idx ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [h1]; congr 1; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun idx _ ↦ by
    rw [h2 p idx]

private lemma systemInitCLM_singleSpeciesFst {M d N_T N_s q k : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) {T : ℝ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (i : Fin M) (ψ : SpaceTimeFEMFun d T N_T N_s k) :
    systemInitCLM (q := q) ρ0 T hT hNT hNs (singleSpeciesFstLinear hT hNT hNs i ψ) =
      - spatialGLQuad N_s q (fun x ↦ ρ0 i x * ψ (spaceTimePair 0 x)) := by
  rw [systemInitCLM_apply, spatialGLQuad_apply, spatialGLQuad_apply]
  congr 1; refine Finset.sum_congr rfl fun ix _ ↦ ?_
  congr 1; simp only [singleSpeciesFstLinear_fst_val]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private lemma inner_dual_singleSpeciesSnd (β : ℝ) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (w : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    ⟪w, systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
        (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ =
      ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (β * ((WithLp.fst w).toFun idx).ρ i * τ.divX (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst w).toFun idx).n i, τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ) := by
  rw [inner_dual_systemDiscreteOpCLM_apply]
  simp only [singleSpeciesSndLinear_fst_val, singleSpeciesSndLinear_snd_val,
    SpaceTimeFEMFun.dt_zero, SpaceTimeFEMFun.gradX_zero, SpaceTimeFEMFun.zero_apply,
    mul_zero, zero_add, inner_zero_right, add_zero, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro j _ hj
    simp [hj, SpaceTimeNormalZeroFEMFun.divX_zero, SpaceTimeNormalZeroFEMFun.zero_apply]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private lemma systemInitCLM_singleSpeciesSnd {M d N_T N_s q k : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) {T : ℝ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (i : Fin M) (τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    systemInitCLM (q := q) ρ0 T hT hNT hNs (singleSpeciesSndLinear hT hNT hNs i τ) = 0 := by
  rw [systemInitCLM_apply, spatialGLQuad_apply]
  simp [singleSpeciesSndLinear_fst_val, SpaceTimeFEMFun.zero_apply]

private lemma isSystemCompPhiStep_iff_inner (β : ℝ) {r T : ℝ} (hT : 0 < T)
    {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (σPrev_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φCurLt φPrevGt : Fin M → SpaceTimeFEMFun d T N_T N_s k)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k) :
    IsSystemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i σPrev_i φCurLt φPrevGt φNext_i ↔
      ∀ ψ : SpaceTimeFEMFun d T N_T N_s k,
        ⟪systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesFstLinear hT hNT hNs i φNext_i),
          systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ =
        ⟪zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (compPhiRest hT hNT hNs i σPrev_i φCurLt φPrevGt),
          systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ +
        r⁻¹ * systemInitCLM (q := q) ρ0 T hT hNT hNs
          (singleSpeciesFstLinear hT hNT hNs i ψ) := by
  rw [isSystemCompPhiStep_def]
  refine forall_congr' fun ψ ↦ ?_
  rw [inner_dual_singleSpeciesFst, inner_dual_singleSpeciesFst, systemInitCLM_singleSpeciesFst]
  have hL : (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (((WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
          (singleSpeciesFstLinear hT hNT hNs i φNext_i))).toFun idx).ρ i *
          ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesFstLinear hT hNT hNs i φNext_i))).toFun idx).m i,
          ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) -
      (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        ((WithLp.snd (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesFstLinear hT hNT hNs i φNext_i))).toFun ix i *
          ψ (spaceTimePair T (spatialGLNode N_s q ix)))) +
      ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ((WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesFstLinear hT hNT hNs i φNext_i))).toFun idx).s p *
          (Γ i p * ψ (spaceTimeGLNode T N_T N_s q idx)) =
      spaceTimeGLQuad T N_T N_s q
        (fun p ↦ φNext_i.dt p * ψ.dt p + ⟪φNext_i.gradX p, ψ.gradX p⟫_ℝ) +
      spatialGLQuad N_s q (fun x ↦ φNext_i (spaceTimePair T x) * ψ (spaceTimePair T x)) +
      ∑ p : Fin R, spaceTimeGLQuad T N_T N_s q (fun x ↦ (Γ i p) ^ 2 * (φNext_i x * ψ x)) := by
    simp only [systemDiscreteOpCLM_fst_toFun, systemDiscreteOpCLM_snd_toFun,
      systemDiffOp_ρ_apply, systemDiffOp_m_apply, systemDiffOp_s_apply,
      singleSpeciesFstLinear_fst_val, singleSpeciesFstLinear_snd_val, ite_true,
      SpaceTimeNormalZeroFEMFun.divX_zero, mul_zero, add_zero, PiLp.toLp_apply,
      spaceTimeGLQuad_apply, spatialGLQuad_apply]
    congr 1
    · rw [sub_eq_add_neg]; congr 1
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
  have hR_st : (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (((WithLp.fst (zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
          (compPhiRest hT hNT hNs i σPrev_i φCurLt φPrevGt))).toFun idx).ρ i *
          ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst (zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (compPhiRest hT hNT hNs i σPrev_i φCurLt φPrevGt))).toFun idx).m i,
          ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) =
      ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        ((((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r -
            β * σPrev_i.divX (spaceTimeGLNode T N_T N_s q idx)) *
            ψ.dt (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst zStar).toFun idx).m i - r⁻¹ • ((WithLp.fst z).toFun idx).m i,
            ψ.gradX (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ) := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [WithLp.sub_fst, WithLp.smul_fst, WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun,
      SystemPointSpace.ρ_sub, SystemPointSpace.ρ_smul, SystemPointSpace.m_sub,
      SystemPointSpace.m_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      systemDiscreteOpCLM_fst_toFun, systemDiffOp_ρ_apply, systemDiffOp_m_apply,
      compPhiRest, lt_self_iff_false, ite_false, ite_true,
      SpaceTimeFEMFun.dt_zero, SpaceTimeFEMFun.gradX_zero, sub_zero, zero_add, ← div_eq_inv_mul]
  have hR_sp : (∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
      ((WithLp.snd (zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
          (compPhiRest hT hNT hNs i σPrev_i φCurLt φPrevGt))).toFun ix i *
          ψ (spaceTimePair T (spatialGLNode N_s q ix)))) =
      ∑ ix : SNodeIdx d N_s q, spatialGLWeight N_s q ix *
        (((WithLp.snd zStar).toFun ix i - (WithLp.snd z).toFun ix i / r) *
          ψ (spaceTimePair T (spatialGLNode N_s q ix))) := by
    refine Finset.sum_congr rfl fun ix _ ↦ ?_
    simp only [WithLp.sub_snd, WithLp.smul_snd, WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, systemDiscreteOpCLM_snd_toFun,
      compPhiRest, lt_self_iff_false, ite_false, ite_true,
      SpaceTimeFEMFun.zero_apply, neg_zero, sub_zero, ← div_eq_inv_mul]
  have hR_s : (∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      ((WithLp.fst (zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
          (compPhiRest hT hNT hNs i σPrev_i φCurLt φPrevGt))).toFun idx).s p *
        (Γ i p * ψ (spaceTimeGLNode T N_T N_s q idx))) =
      ∑ p : Fin R, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (((WithLp.fst zStar).toFun idx).s p - ((WithLp.fst z).toFun idx).s p / r -
          (∑ j ∈ Finset.Iio i, Γ j p * φCurLt j (spaceTimeGLNode T N_T N_s q idx)) -
          (∑ j ∈ Finset.Ioi i, Γ j p * φPrevGt j (spaceTimeGLNode T N_T N_s q idx))) *
        (Γ i p * ψ (spaceTimeGLNode T N_T N_s q idx)) := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    have hsplit : (∑ j : Fin M, Γ j p *
        ((compPhiRest hT hNT hNs i σPrev_i φCurLt φPrevGt j).1.val
          (spaceTimeGLNode T N_T N_s q idx))) =
        (∑ j ∈ Finset.Iio i, Γ j p * φCurLt j (spaceTimeGLNode T N_T N_s q idx)) +
          ∑ j ∈ Finset.Ioi i, Γ j p * φPrevGt j (spaceTimeGLNode T N_T N_s q idx) := by
      rw [sum_fin_trichotomy i _ (by simp [compPhiRest])]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j < i := Finset.mem_Iio.mp hj; simp [compPhiRest, hlt]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hgt : i < j := Finset.mem_Ioi.mp hj
        simp [compPhiRest, not_lt_of_gt hgt, hgt.ne']
    simp only [WithLp.sub_fst, WithLp.smul_fst, WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun,
      SystemPointSpace.s_sub, SystemPointSpace.s_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, systemDiscreteOpCLM_fst_toFun, systemDiffOp_s_apply]
    rw [hsplit, ← div_eq_inv_mul]; ring
  have hR_init : r⁻¹ * - spatialGLQuad N_s q (fun x ↦ ρ0 i x * ψ (spaceTimePair 0 x)) =
      - spatialGLQuad N_s q (fun x ↦ (ρ0 i x / r) * ψ (spaceTimePair 0 x)) := by
    rw [mul_neg, neg_inj, ← spatialGLQuad_smul]
    exact spatialGLQuad_congr N_s q fun ix ↦ by simp only [div_eq_inv_mul]; ring
  rw [hL, hR_st, hR_sp, hR_s, hR_init]; constructor <;> intro h <;> linarith

private lemma isSystemCompSigmaStep_iff_inner (β : ℝ) {r T : ℝ} (hT : 0 < T)
    {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k)
    (σNext_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    IsSystemCompSigmaStep β r T hT hNT hNs z zStar i φNext_i σNext_i ↔
      ∀ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k,
        ⟪systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesSndLinear hT hNT hNs i σNext_i),
          systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ =
        ⟪zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (compSigmaFst hT hNT hNs i φNext_i),
          systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ +
        r⁻¹ * systemInitCLM (q := q) ρ0 T hT hNT hNs
          (singleSpeciesSndLinear hT hNT hNs i τ) := by
  rw [isSystemCompSigmaStep_def]
  refine forall_congr' fun τ ↦ ?_
  rw [inner_dual_singleSpeciesSnd, inner_dual_singleSpeciesSnd, systemInitCLM_singleSpeciesSnd,
    mul_zero, add_zero]
  have hL : (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (β * ((WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
          (singleSpeciesSndLinear hT hNT hNs i σNext_i))).toFun idx).ρ i *
          τ.divX (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (singleSpeciesSndLinear hT hNT hNs i σNext_i))).toFun idx).n i,
          τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) =
      stepA2Bilin β T N_T N_s q k σNext_i τ := by
    rw [stepA2Bilin_def, spaceTimeGLQuad_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [systemDiscreteOpCLM_fst_toFun, systemDiffOp_ρ_apply, systemDiffOp_n_apply,
      singleSpeciesSndLinear_fst_val, singleSpeciesSndLinear_snd_val, ite_true,
      SpaceTimeFEMFun.dt_zero, zero_add]; ring
  have hR : (∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (β * ((WithLp.fst (zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
          (compSigmaFst hT hNT hNs i φNext_i))).toFun idx).ρ i *
          τ.divX (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst (zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := q)
            (compSigmaFst hT hNT hNs i φNext_i))).toFun idx).n i,
          τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)) =
      ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
        (β * (((WithLp.fst zStar).toFun idx).ρ i - ((WithLp.fst z).toFun idx).ρ i / r -
            φNext_i.dt (spaceTimeGLNode T N_T N_s q idx)) *
            τ.divX (spaceTimeGLNode T N_T N_s q idx) +
          ⟪((WithLp.fst zStar).toFun idx).n i - r⁻¹ • ((WithLp.fst z).toFun idx).n i,
            τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ) := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [WithLp.sub_fst, WithLp.smul_fst, WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun,
      SystemPointSpace.ρ_sub, SystemPointSpace.ρ_smul, SystemPointSpace.n_sub,
      SystemPointSpace.n_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      systemDiscreteOpCLM_fst_toFun, systemDiffOp_ρ_apply, systemDiffOp_n_apply, compSigmaFst,
      ite_true, ← div_eq_inv_mul]
    have h0 : ((⟨φNext_i⟩ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs),
        (0 : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs)).2.val = 0 := rfl
    rw [h0, SpaceTimeNormalZeroFEMFun.divX_zero, SpaceTimeNormalZeroFEMFun.zero_apply,
      mul_zero, add_zero, sub_zero]
  rw [hL, hR]

/-- Unique solvability of the `i`-th component scalar reaction-diffusion solver under
`(k + 1)`-point quadrature. -/
theorem existsUnique_isSystemCompPhiStep (β r : ℝ) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s (k + 1) hT hNT hNs) (i : Fin M)
    (σPrev_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φCurLt φPrevGt : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    ∃! φNext_i : SpaceTimeFEMFun d T N_T N_s k,
      IsSystemCompPhiStep β r T Γ hT hNT hNs (q := k + 1) ρ0 z zStar i
        σPrev_i φCurLt φPrevGt φNext_i := by
  let Λ := (systemDiscreteOpCLM (M := M) (R := R) (d := d) (q := k + 1) (k := k)
    β T Γ hT hNT hNs).toLinearMap.comp (singleSpeciesFstLinear hT hNT hNs i)
  let rhs : SpaceTimeFEMFun d T N_T N_s k →ₗ[ℝ] ℝ :=
    ((innerSL ℝ (zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ hT hNT hNs (q := k + 1)
      (compPhiRest hT hNT hNs i σPrev_i φCurLt φPrevGt))).toLinearMap.comp Λ) +
      r⁻¹ • (systemInitCLM (q := k + 1) ρ0 T hT hNT hNs).toLinearMap.comp
        (singleSpeciesFstLinear hT hNT hNs i)
  have hinj : Function.Injective Λ := fun φ₁ φ₂ heq ↦ by
    have h1 := injective_systemDiscreteOpCLM β hT Γ hNT hNs heq
    have h2 := congrArg (fun Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs ↦ (Φ i).1.val) h1
    simpa [singleSpeciesFstLinear_fst_val] using h2
  simp_rw [isSystemCompPhiStep_iff_inner β hT Γ hNT hNs ρ0 z zStar i σPrev_i φCurLt φPrevGt]
  exact existsUnique_of_core_isometry evalSpaceTimeFEMGL
    (injective_evalSpaceTimeFEMGL hT hNT hNs) Λ (fun φ ψ ↦ ⟪Λ φ, Λ ψ⟫_ℝ) (fun _ _ ↦ rfl)
    (fun {φ} hne ↦ lt_of_le_of_ne real_inner_self_nonneg fun h0 ↦ hne
      (hinj ((inner_self_eq_zero.mp h0.symm).trans (map_zero _).symm))) rhs

/-- Unique solvability of the repaired `i`-th component `H(div)`-elliptic solver under
`(k + 1)`-point quadrature. -/
theorem existsUnique_isSystemCompSigmaStep (β r : ℝ) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : SystemDiscreteDual T M R d N_T N_s (k + 1) hT hNT hNs) (i : Fin M)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k) :
    ∃! σNext_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k,
      IsSystemCompSigmaStep β r T hT hNT hNs (q := k + 1) z zStar i φNext_i σNext_i := by
  let Γ₀ : Matrix (Fin M) (Fin R) ℝ := 0
  let Λ := (systemDiscreteOpCLM (M := M) (R := R) (d := d) (q := k + 1) (k := k)
    β T Γ₀ hT hNT hNs).toLinearMap.comp (singleSpeciesSndLinear hT hNT hNs i)
  let rhs : SpaceTimeNormalZeroFEMFun d T N_T N_s k →ₗ[ℝ] ℝ :=
    ((innerSL ℝ (zStar - r⁻¹ • z - systemDiscreteOpCLM β T Γ₀ hT hNT hNs (q := k + 1)
      (compSigmaFst hT hNT hNs i φNext_i))).toLinearMap.comp Λ) +
      r⁻¹ • (systemInitCLM (q := k + 1) 0 T hT hNT hNs).toLinearMap.comp
        (singleSpeciesSndLinear hT hNT hNs i)
  have hinj : Function.Injective Λ := fun σ₁ σ₂ heq ↦ by
    have h1 := injective_systemDiscreteOpCLM β hT Γ₀ hNT hNs heq
    have h2 := congrArg (fun Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs ↦ (Φ i).2.val) h1
    simpa [singleSpeciesSndLinear_snd_val] using h2
  simp_rw [isSystemCompSigmaStep_iff_inner β hT Γ₀ hNT hNs 0 z zStar i φNext_i]
  exact existsUnique_of_core_isometry evalNormalZeroFEMGL
    (injective_evalNormalZeroFEMGL hT hNT hNs) Λ (fun σ τ ↦ ⟪Λ σ, Λ τ⟫_ℝ) (fun _ _ ↦ rfl)
    (fun {σ} hne ↦ lt_of_le_of_ne real_inner_self_nonneg fun h0 ↦ hne
      (hinj ((inner_self_eq_zero.mp h0.symm).trans (map_zero _).symm))) rhs

/-- Gauss–Seidel fixed-point equivalence between the sequential specieswise solvers and the
coupled global Step A variational equation. -/
theorem isSystemCompStepA_fixed_iff_isSystemCoupledStepA (β : ℝ) {r T : ℝ} (hr : 0 < r)
    (hT : 0 < T) {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    (∀ i : Fin M,
        IsSystemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i (Φ i).2.val
          (fun j ↦ (Φ j).1.val) (fun j ↦ (Φ j).1.val) (Φ i).1.val ∧
        IsSystemCompSigmaStep β r T hT hNT hNs z zStar i (Φ i).1.val (Φ i).2.val) ↔
      IsSystemCoupledStepA β r T Γ hT hNT hNs ρ0 z zStar Φ := by
  let Λ := systemDiscreteOpCLM (M := M) (R := R) (d := d) (q := q) (k := k) β T Γ hT hNT hNs
  let ℓ := systemInitCLM (q := q) (k := k) ρ0 T hT hNT hNs
  have hfst : ∀ i : Fin M,
      IsSystemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i (Φ i).2.val
        (fun j ↦ (Φ j).1.val) (fun j ↦ (Φ j).1.val) (Φ i).1.val ↔
      ∀ ψ : SpaceTimeFEMFun d T N_T N_s k,
        ⟪Λ Φ, Λ (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ =
          ⟪zStar - r⁻¹ • z, Λ (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ +
            r⁻¹ * ℓ (singleSpeciesFstLinear hT hNT hNs i ψ) := fun i ↦ by
    rw [isSystemCompPhiStep_iff_inner β hT Γ hNT hNs ρ0 z zStar i (Φ i).2.val
      (fun j ↦ (Φ j).1.val) (fun j ↦ (Φ j).1.val) (Φ i).1.val]
    refine forall_congr' fun ψ ↦ ?_
    let Φrest := compPhiRest hT hNT hNs i (Φ i).2.val (fun j ↦ (Φ j).1.val)
      (fun j ↦ (Φ j).1.val)
    let Φloc := Φrest + singleSpeciesFstLinear hT hNT hNs i (Φ i).1.val
    have hdiff : ∀ j : Fin M, (Φloc j).1.val = (Φ j).1.val ∧ (Φloc i).2.val = (Φ i).2.val := by
      intro j; constructor
      · change (Φrest j).1.val + (singleSpeciesFstLinear hT hNT hNs i (Φ i).1.val j).1.val = _
        rw [singleSpeciesFstLinear_fst_val]
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · simp [Φrest, compPhiRest, hlt, hlt.ne]
        · simp [Φrest, compPhiRest]
        · simp [Φrest, compPhiRest, not_lt_of_gt hgt, hgt.ne']
      · change (Φrest i).2.val + (singleSpeciesFstLinear hT hNT hNs i (Φ i).1.val i).2.val = _
        rw [singleSpeciesFstLinear_snd_val, add_zero]; simp [Φrest, compPhiRest]
    have hloc : ⟪Λ Φloc, Λ (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ =
        ⟪Λ Φ, Λ (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ := by
      rw [inner_dual_singleSpeciesFst, inner_dual_singleSpeciesFst]
      simp only [Λ, systemDiscreteOpCLM_fst_toFun, systemDiscreteOpCLM_snd_toFun,
        systemDiffOp_ρ_apply, systemDiffOp_m_apply, systemDiffOp_s_apply, PiLp.toLp_apply,
        (hdiff i).1, (hdiff i).2]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hdiff j).1]
    have hadd : ⟪Λ Φloc, Λ (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ =
        ⟪Λ Φrest, Λ (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ +
        ⟪Λ (singleSpeciesFstLinear hT hNT hNs i (Φ i).1.val),
          Λ (singleSpeciesFstLinear hT hNT hNs i ψ)⟫_ℝ := by
      rw [show Λ Φloc = Λ Φrest + Λ (singleSpeciesFstLinear hT hNT hNs i (Φ i).1.val) from
        map_add Λ _ _, inner_add_left]
    rw [← hloc, hadd, inner_sub_left]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hsnd : ∀ i : Fin M,
      IsSystemCompSigmaStep β r T hT hNT hNs z zStar i (Φ i).1.val (Φ i).2.val ↔
      ∀ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k,
        ⟪Λ Φ, Λ (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ =
          ⟪zStar - r⁻¹ • z, Λ (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ +
            r⁻¹ * ℓ (singleSpeciesSndLinear hT hNT hNs i τ) := fun i ↦ by
    rw [isSystemCompSigmaStep_iff_inner β hT Γ hNT hNs ρ0 z zStar i (Φ i).1.val (Φ i).2.val]
    refine forall_congr' fun τ ↦ ?_
    let Φfst := compSigmaFst hT hNT hNs i (Φ i).1.val
    let Φloc := Φfst + singleSpeciesSndLinear hT hNT hNs i (Φ i).2.val
    have hdiff : (Φloc i).1.val = (Φ i).1.val ∧ (Φloc i).2.val = (Φ i).2.val := by
      constructor
      · change (Φfst i).1.val + (singleSpeciesSndLinear hT hNT hNs i (Φ i).2.val i).1.val = _
        rw [singleSpeciesSndLinear_fst_val, add_zero]; simp [Φfst, compSigmaFst]
      · change (Φfst i).2.val + (singleSpeciesSndLinear hT hNT hNs i (Φ i).2.val i).2.val = _
        rw [singleSpeciesSndLinear_snd_val]; simp [Φfst, compSigmaFst]
    have hloc : ⟪Λ Φloc, Λ (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ =
        ⟪Λ Φ, Λ (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ := by
      rw [inner_dual_singleSpeciesSnd, inner_dual_singleSpeciesSnd]
      simp only [Λ, systemDiscreteOpCLM_fst_toFun, systemDiffOp_ρ_apply, systemDiffOp_n_apply,
        hdiff.1, hdiff.2]
    have hadd : ⟪Λ Φloc, Λ (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ =
        ⟪Λ Φfst, Λ (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ +
        ⟪Λ (singleSpeciesSndLinear hT hNT hNs i (Φ i).2.val),
          Λ (singleSpeciesSndLinear hT hNT hNs i τ)⟫_ℝ := by
      rw [show Λ Φloc = Λ Φfst + Λ (singleSpeciesSndLinear hT hNT hNs i (Φ i).2.val) from
        map_add Λ _ _, inner_add_left]
    rw [← hloc, hadd, inner_sub_left]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hfst, hsnd, isSystemCoupledStepA_iff_isAlg2StepA β hr hT Γ hNT hNs ρ0 z zStar,
    isAlg2StepA_def]
  constructor
  · intro h Ψ
    have hdecomp : Ψ = ∑ i : Fin M, (singleSpeciesFstLinear hT hNT hNs i (Ψ i).1.val +
        singleSpeciesSndLinear hT hNT hNs i (Ψ i).2.val) := by
      apply WithLp.ofLp_injective (p := 2); ext j : 1
      have hsum : ((∑ i : Fin M, (singleSpeciesFstLinear hT hNT hNs i (Ψ i).1.val +
          singleSpeciesSndLinear hT hNT hNs i (Ψ i).2.val)).ofLp j) =
          ∑ i : Fin M, ((singleSpeciesFstLinear hT hNT hNs i (Ψ i).1.val j) +
            (singleSpeciesSndLinear hT hNT hNs i (Ψ i).2.val j)) := by
        simp
      rw [hsum, Finset.sum_eq_single j]
      · refine Prod.ext (FEMEvalHilbert.ext ?_) (FEMEvalHilbert.ext ?_) <;>
          simp [singleSpeciesFstLinear_fst_val, singleSpeciesSndLinear_fst_val,
            singleSpeciesFstLinear_snd_val, singleSpeciesSndLinear_snd_val]
      · intro i _ hi
        refine Prod.ext (FEMEvalHilbert.ext ?_) (FEMEvalHilbert.ext ?_) <;>
          simp [singleSpeciesFstLinear_fst_val, singleSpeciesSndLinear_fst_val,
            singleSpeciesFstLinear_snd_val, singleSpeciesSndLinear_snd_val, Ne.symm hi]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [map_sum, map_add, inner_sum, inner_add_right, Finset.mul_sum, mul_add]
    have hl : (∑ i : Fin M, r * ⟪Λ Φ, Λ (singleSpeciesFstLinear hT hNT hNs i (Ψ i).1.val)⟫_ℝ) =
        ∑ i : Fin M,
          (r * ⟪zStar - r⁻¹ • z, Λ (singleSpeciesFstLinear hT hNT hNs i (Ψ i).1.val)⟫_ℝ +
          ℓ (singleSpeciesFstLinear hT hNT hNs i (Ψ i).1.val)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hmul := congrArg (r * ·) ((h i).1 (Ψ i).1.val)
        rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hmul
    have hr_s : (∑ i : Fin M, r * ⟪Λ Φ, Λ (singleSpeciesSndLinear hT hNT hNs i (Ψ i).2.val)⟫_ℝ) =
        ∑ i : Fin M,
          (r * ⟪zStar - r⁻¹ • z, Λ (singleSpeciesSndLinear hT hNT hNs i (Ψ i).2.val)⟫_ℝ +
          ℓ (singleSpeciesSndLinear hT hNT hNs i (Ψ i).2.val)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hmul := congrArg (r * ·) ((h i).2 (Ψ i).2.val)
        rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hmul
    rw [Finset.sum_add_distrib, hl, hr_s]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · intro h i
    constructor <;> intro v
    · have hv := h (singleSpeciesFstLinear hT hNT hNs i v)
      rw [← mul_right_inj' hr.ne', mul_add, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      exact hv
    · have hv := h (singleSpeciesSndLinear hT hNT hNs i v)
      rw [← mul_right_inj' hr.ne', mul_add, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      exact hv

/-- Unique `i`-th component scalar reaction-diffusion solution (`0` outside unique-solvability
locus). -/
def systemCompPhiStep (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (σPrev_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φCurLt φPrevGt : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    SpaceTimeFEMFun d T N_T N_s k :=
  @dite _ (∃! φNext_i : SpaceTimeFEMFun d T N_T N_s k,
      IsSystemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i σPrev_i φCurLt φPrevGt φNext_i)
    (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `systemCompPhiStep`. -/
theorem systemCompPhiStep_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (σPrev_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φCurLt φPrevGt : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    systemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i σPrev_i φCurLt φPrevGt =
      @dite _ (∃! φNext_i : SpaceTimeFEMFun d T N_T N_s k,
          IsSystemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i σPrev_i φCurLt φPrevGt φNext_i)
        (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rfl

private lemma isSystemCompPhiStep_systemCompPhiStep (β r : ℝ) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s (k + 1) hT hNT hNs) (i : Fin M)
    (σPrev_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φCurLt φPrevGt : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    IsSystemCompPhiStep β r T Γ hT hNT hNs (q := k + 1) ρ0 z zStar i σPrev_i φCurLt φPrevGt
      (systemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i σPrev_i φCurLt φPrevGt) := by
  have hex :=
    existsUnique_isSystemCompPhiStep β r hT Γ hNT hNs ρ0 z zStar i σPrev_i φCurLt φPrevGt
  rw [systemCompPhiStep_def]; split_ifs; exact hex.exists.choose_spec

/-- Unique `i`-th component `H(div)`-elliptic solution (`0` outside unique-solvability locus). -/
def systemCompSigmaStep (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k) :
    SpaceTimeNormalZeroFEMFun d T N_T N_s k :=
  @dite _ (∃! σNext_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k,
      IsSystemCompSigmaStep β r T hT hNT hNs z zStar i φNext_i σNext_i)
    (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `systemCompSigmaStep`. -/
theorem systemCompSigmaStep_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (i : Fin M)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k) :
    systemCompSigmaStep β r T hT hNT hNs z zStar i φNext_i =
      @dite _ (∃! σNext_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k,
          IsSystemCompSigmaStep β r T hT hNT hNs z zStar i φNext_i σNext_i)
        (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rfl

private lemma isSystemCompSigmaStep_systemCompSigmaStep (β r : ℝ) {T : ℝ}
    (hT : 0 < T) {M R d N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z zStar : SystemDiscreteDual T M R d N_T N_s (k + 1) hT hNT hNs) (i : Fin M)
    (φNext_i : SpaceTimeFEMFun d T N_T N_s k) :
    IsSystemCompSigmaStep β r T hT hNT hNs (q := k + 1) z zStar i φNext_i
      (systemCompSigmaStep β r T hT hNT hNs z zStar i φNext_i) := by
  have hex := existsUnique_isSystemCompSigmaStep (M := M) (R := R) β r hT hNT hNs z zStar i φNext_i
  rw [systemCompSigmaStep_def]; split_ifs; exact hex.exists.choose_spec

/-- Partial Gauss–Seidel sequential update of `(φ_0, ..., φ_{m-1})` across species `0 ≤ m ≤ M`. -/
def systemCompPhiSweep (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (σPrev : Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φPrev : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    ℕ → (Fin M → SpaceTimeFEMFun d T N_T N_s k)
  | 0 => φPrev
  | m + 1 =>
    let cur := systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev m
    if hm : m < M then
      Function.update cur ⟨m, hm⟩
        (systemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar ⟨m, hm⟩ (σPrev ⟨m, hm⟩) cur φPrev)
    else cur

@[simp, grind =] theorem systemCompPhiSweep_zero (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (σPrev : Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φPrev : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev 0 = φPrev := by rfl

@[simp, grind =] theorem systemCompPhiSweep_succ (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (σPrev : Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φPrev : Fin M → SpaceTimeFEMFun d T N_T N_s k) (m : ℕ) :
    systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev (m + 1) =
      let cur := systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev m
      if hm : m < M then
        Function.update cur ⟨m, hm⟩
          (systemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar ⟨m, hm⟩ (σPrev ⟨m, hm⟩) cur φPrev)
      else cur := by rfl

private lemma systemCompPhiSweep_eq_of_lt (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (σPrev : Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φPrev : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    ∀ {m : ℕ} {i : Fin M}, i.val < m →
      systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev m i =
        systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev (i.val + 1) i := by
  intro m; induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [systemCompPhiSweep_succ]
      split_ifs with hm
      · rw [Function.update_of_ne (Fin.ext_iff.not.mpr hlt.ne), ih hlt]
      · exact ih hlt
    · simp [heq]

private lemma systemCompPhiSweep_eq_self_iff (β r : ℝ) {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s (k + 1) hT hNT hNs)
    (σPrev : Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (φPrev : Fin M → SpaceTimeFEMFun d T N_T N_s k) :
    systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev M = φPrev ↔
      ∀ i : Fin M, IsSystemCompPhiStep β r T Γ hT hNT hNs (q := k + 1) ρ0 z zStar i
        (σPrev i) φPrev φPrev (φPrev i) := by
  let S := systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev
  constructor
  · intro heq i
    have hi : S M i = S (i.val + 1) i := systemCompPhiSweep_eq_of_lt β r T Γ hT hNT hNs ρ0 z zStar
      σPrev φPrev i.isLt
    have hstep : S (i.val + 1) i =
        systemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i (σPrev i) (S i.val) φPrev := by
      dsimp [S]; simp only [systemCompPhiSweep_succ, i.isLt, ↓reduceDIte, Function.update_self]
    have hspec := isSystemCompPhiStep_systemCompPhiStep β r hT Γ hNT hNs ρ0 z zStar i (σPrev i)
      (S i.val) φPrev
    change S M = φPrev at heq
    rw [← hstep, ← hi, heq] at hspec
    intro ψ
    refine (hspec ψ).trans ?_
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    congr 3; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
    have hS : S i.val j = φPrev j := by
      dsimp only [S]
      rw [systemCompPhiSweep_eq_of_lt β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev hji,
        ← systemCompPhiSweep_eq_of_lt β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev j.isLt]
      exact congrFun heq j
    rw [hS]
  · intro hforall
    suffices h : ∀ m ≤ M, S m = φPrev from h M le_rfl
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hcur : S m = φPrev := ih (Nat.le_of_succ_le hm)
      rw [show S (m + 1) = Function.update (S m) ⟨m, hm⟩ (systemCompPhiStep β r T Γ hT hNT hNs ρ0
          z zStar ⟨m, hm⟩ (σPrev ⟨m, hm⟩) (S m) φPrev) from by
        dsimp only [S]; rw [systemCompPhiSweep_succ]; split_ifs with h
        · rfl
        · exact absurd hm h]
      rw [hcur]
      have huniq := (existsUnique_isSystemCompPhiStep β r hT Γ hNT hNs ρ0 z zStar ⟨m, hm⟩
        (σPrev ⟨m, hm⟩) φPrev φPrev).unique
        (isSystemCompPhiStep_systemCompPhiStep β r hT Γ hNT hNs ρ0 z zStar ⟨m, hm⟩
          (σPrev ⟨m, hm⟩) φPrev φPrev)
        (hforall ⟨m, hm⟩)
      rw [huniq, Function.update_eq_self]

/-- Full sequential Gauss–Seidel Step A sweep computing `(φ_i^ℓ, σ_i^ℓ)` across
`i = 0, ..., M - 1`. -/
def systemCompStepA (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs :=
  let φPrev : Fin M → SpaceTimeFEMFun d T N_T N_s k := fun i ↦ (Φ i).1.val
  let σPrev : Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k := fun i ↦ (Φ i).2.val
  let φNext := systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev M
  WithLp.toLp 2 fun i : Fin M ↦
    (⟨φNext i⟩, ⟨systemCompSigmaStep β r T hT hNT hNs z zStar i (φNext i)⟩)

/-- Definitional unfolding of `systemCompStepA`. -/
theorem systemCompStepA_def (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    systemCompStepA β r T Γ hT hNT hNs ρ0 z zStar Φ =
      let φPrev : Fin M → SpaceTimeFEMFun d T N_T N_s k := fun i ↦ (Φ i).1.val
      let σPrev : Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k := fun i ↦ (Φ i).2.val
      let φNext := systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev M
      WithLp.toLp 2 fun i : Fin M ↦
        (⟨φNext i⟩, ⟨systemCompSigmaStep β r T hT hNT hNs z zStar i (φNext i)⟩) := by rfl

/-- Exact fixed-point equivalence between the sequential `systemCompStepA` sweep and the coupled
global Step A system under `(k + 1)`-point quadrature. -/
theorem systemCompStepA_eq_self_iff_isSystemCoupledStepA (β : ℝ) {r T : ℝ} (hr : 0 < r)
    (hT : 0 < T) {M R d N_T N_s k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z zStar : SystemDiscreteDual T M R d N_T N_s (k + 1) hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    systemCompStepA β r T Γ hT hNT hNs ρ0 z zStar Φ = Φ ↔
      IsSystemCoupledStepA β r T Γ hT hNT hNs ρ0 z zStar Φ := by
  rw [← isSystemCompStepA_fixed_iff_isSystemCoupledStepA β hr hT Γ hNT hNs ρ0 z zStar Φ]
  let φPrev : Fin M → SpaceTimeFEMFun d T N_T N_s k := fun i ↦ (Φ i).1.val
  let σPrev : Fin M → SpaceTimeNormalZeroFEMFun d T N_T N_s k := fun i ↦ (Φ i).2.val
  let φNext := systemCompPhiSweep β r T Γ hT hNT hNs ρ0 z zStar σPrev φPrev M
  have heq : systemCompStepA β r T Γ hT hNT hNs ρ0 z zStar Φ = Φ ↔
      φNext = φPrev ∧ ∀ i : Fin M,
        systemCompSigmaStep β r T hT hNT hNs z zStar i (φNext i) = σPrev i := by
    rw [systemCompStepA_def]; constructor
    · intro h
      refine ⟨funext fun i ↦ congrArg (fun Ψ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs ↦
          (Ψ i).1.val) h,
        fun i ↦ congrArg (fun Ψ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs ↦ (Ψ i).2.val) h⟩
    · rintro ⟨h1, h2⟩
      apply WithLp.ofLp_injective (p := 2); ext i : 1
      exact Prod.ext (FEMEvalHilbert.ext (congrFun h1 i)) (FEMEvalHilbert.ext (h2 i))
  rw [heq, systemCompPhiSweep_eq_self_iff β r hT Γ hNT hNs ρ0 z zStar σPrev φPrev]
  constructor
  · rintro ⟨hφ, hσ⟩ i; refine ⟨hφ i, ?_⟩
    have hcomp := isSystemCompSigmaStep_systemCompSigmaStep β r hT hNT hNs z zStar i (φPrev i)
    have hσi : systemCompSigmaStep β r T hT hNT hNs z zStar i (φPrev i) = σPrev i := by
      have hi := hσ i; dsimp [φNext] at hi; rw [show systemCompPhiSweep β r T Γ hT hNT hNs
        ρ0 z zStar σPrev φPrev M = φPrev from (systemCompPhiSweep_eq_self_iff β r hT Γ hNT hNs
          ρ0 z zStar σPrev φPrev).mpr hφ] at hi; exact hi
    rwa [hσi] at hcomp
  · intro h; refine ⟨fun i ↦ (h i).1, fun i ↦ ?_⟩
    exact (existsUnique_isSystemCompSigmaStep β r hT hNT hNs z zStar i (φNext i)).unique
      (isSystemCompSigmaStep_systemCompSigmaStep β r hT hNT hNs z zStar i (φNext i))
      (by have hsi := (h i).2; rwa [show φNext i = φPrev i from
        congrFun ((systemCompPhiSweep_eq_self_iff β r hT Γ hNT hNs ρ0 z zStar σPrev
          φPrev).mpr fun j ↦ (h j).1) i])

end Papers.arxiv_2306_06287

end
end
