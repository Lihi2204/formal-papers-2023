module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalSpatialHolder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Compactness.Compact

/-!
# Local Velocity Commutativity, Multi-Index Velocity Taylor, and Existence Predicates

Open-domain congruence lemmas for directional/coordinate flow derivatives, Schwarz commutativity
of coordinate velocity derivatives (`ZBiDeriv_comm`, `ZBiDeriv_iter_comm`), multi-index partial
update rule (`partialVB_ZBiDeriv_eq_update`), directional velocity expansion
(`localIterZBDeriv_eq_sum_partialVB`), multi-index local velocity Taylor remainder bound
(`abs_sub_taylorZB_le`), and local mixed-derivative existence predicates (`localPartialXExists`,
`localPartialVExists`, `localIterYExists`, `localMixedDerivExists`, `LocalSpatialPart1Qual`,
`LocalPart1Qual`) for `arXiv:2309.16350v2` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Open-Domain Congruence and Multi-Index Utilities -/

private lemma continuous_kolmogorov_mk {B : BlockDrift d} {X : Type*} [TopologicalSpace X]
    {ft : X → ℝ} {fξ : X → VecSpace d × VecSpace d}
    (ht : Continuous ft) (hξ : Continuous fξ) :
    Continuous (fun a ↦ (⟨ft a, fξ a⟩ : KolmogorovGroup B.toCLM)) := by
  have hcomp : Continuous fun a ↦ (homeomorphProdKolmogorovGroup B.toCLM).symm (ft a, fξ a) :=
    (homeomorphProdKolmogorovGroup B.toCLM).symm.continuous.comp (ht.prodMk hξ)
  simpa only [homeomorphProdKolmogorovGroup_symm_apply] using hcomp

private lemma continuous_expXB (B : BlockDrift d) (h : VecSpace d) :
    Continuous (fun p : ℝ × KolmogorovGroup B.toCLM ↦ expXB B h p.1 p.2) := by
  refine continuous_kolmogorov_mk ((continuous_kolmogorovGroup_t B.toCLM).comp continuous_snd) ?_
  have hξ : Continuous (fun p : ℝ × KolmogorovGroup B.toCLM ↦ p.2.ξ) :=
    (continuous_kolmogorovGroup_ξ B.toCLM).comp continuous_snd
  exact ((continuous_fst.comp hξ).add (continuous_fst.smul continuous_const)).prodMk
    (continuous_snd.comp hξ)

private lemma ZBiDeriv_congrOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) (i : Fin d) :
    Set.EqOn (ZBiDeriv B i f) (ZBiDeriv B i g) Ω := fun z hz ↦ by
  have hcont : Continuous fun r : ℝ ↦ expZB B (coordBasis i) r z :=
    (continuous_expZB B (coordBasis i)).comp (continuous_id.prodMk continuous_const)
  have hev : (fun r : ℝ ↦ f (expZB B (coordBasis i) r z)) =ᶠ[𝓝 0]
      fun r : ℝ ↦ g (expZB B (coordBasis i) r z) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (by simpa [expZB_zero] using hΩ.mem_nhds hz)] with r hr
    exact hfg hr
  rw [ZBiDeriv_apply, ZBDeriv_def, ZBiDeriv_apply, ZBDeriv_def]; exact hev.deriv_eq

private lemma XBiDeriv_congrOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) (i : Fin d) :
    Set.EqOn (XBiDeriv B i f) (XBiDeriv B i g) Ω := fun z hz ↦ by
  have hcont : Continuous fun r : ℝ ↦ expXB B (coordBasis i) r z :=
    (continuous_expXB B (coordBasis i)).comp (continuous_id.prodMk continuous_const)
  have hz0 : expXB B (coordBasis i) 0 z = z := by ext <;> simp
  have hev : (fun r : ℝ ↦ f (expXB B (coordBasis i) r z)) =ᶠ[𝓝 0]
      fun r : ℝ ↦ g (expXB B (coordBasis i) r z) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (by simpa [hz0] using hΩ.mem_nhds hz)]
      with r hr
    exact hfg hr
  rw [XBiDeriv_apply, XBDeriv_def, XBiDeriv_apply, XBDeriv_def]; exact hev.deriv_eq

private lemma ZBDeriv_congrOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) (w : VecSpace d) :
    Set.EqOn (ZBDeriv B w f) (ZBDeriv B w g) Ω := fun z hz ↦ by
  have hcont : Continuous fun r : ℝ ↦ expZB B w r z :=
    (continuous_expZB B w).comp (continuous_id.prodMk continuous_const)
  have hev : (fun r : ℝ ↦ f (expZB B w r z)) =ᶠ[𝓝 0] fun r : ℝ ↦ g (expZB B w r z) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (by simpa [expZB_zero] using hΩ.mem_nhds hz)] with r hr
    exact hfg hr
  rw [ZBDeriv_def, ZBDeriv_def]; exact hev.deriv_eq

private lemma iterZBDeriv_congrOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (w : VecSpace d) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    ∀ k : ℕ, Set.EqOn (iterZBDeriv B w k f) (iterZBDeriv B w k g) Ω
  | 0 => fun z hz ↦ by simpa [iterZBDeriv_zero] using hfg hz
  | k + 1 => fun z hz ↦ by
    rw [iterZBDeriv_succ, iterZBDeriv_succ]
    exact ZBDeriv_congrOn hΩ (iterZBDeriv_congrOn hΩ w hfg k) w hz

private lemma foldr_ZBiDeriv_congrOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (β : Fin d → ℕ) :
    ∀ (l : List (Fin d)) {f g : KolmogorovGroup B.toCLM → ℝ}, Set.EqOn f g Ω →
      Set.EqOn (l.foldr (fun m h ↦ (ZBiDeriv B m)^[β m] h) f)
        (l.foldr (fun m h ↦ (ZBiDeriv B m)^[β m] h) g) Ω
  | [], _, _, hfg => hfg
  | a :: l, f, g, hfg => by
    have hiter : ∀ (r : ℕ) {p q : KolmogorovGroup B.toCLM → ℝ}, Set.EqOn p q Ω →
        Set.EqOn ((ZBiDeriv B a)^[r] p) ((ZBiDeriv B a)^[r] q) Ω := by
      intro r; induction r with
      | zero => intro _ _ hpq; exact hpq
      | succ r ih =>
        intro _ _ hpq z hz; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ZBiDeriv_congrOn hΩ (ih hpq) a hz
    exact fun z hz ↦ hiter (β a) (foldr_ZBiDeriv_congrOn hΩ β l hfg) hz

private lemma multiNorm_update_add_loc (β : Fin d → ℕ) (i : Fin d) (v : ℕ) :
    multiNorm (Function.update β i v) + β i = multiNorm β + v := by
  simp only [multiNorm_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update β i v j =
      ∑ j ∈ Finset.univ.erase i, β j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v β
  rw [hrest]; omega

private lemma multiNorm_update_succ_loc (β : Fin d → ℕ) (i : Fin d) :
    multiNorm (Function.update β i (β i + 1)) = multiNorm β + 1 := by
  have := multiNorm_update_add_loc β i (β i + 1); omega

private lemma mem_Iic_update_sub_loc {m k : ℕ} {γ : Fin d → ℕ} (hγ_le : γ ≤ fun _ ↦ m + 1)
    (hγ_norm : multiNorm γ = k + 1) (hkm : k ≤ m) {i : Fin d} (hγi : 1 ≤ γ i) :
    Function.update γ i (γ i - 1) ∈
      (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun β ↦ multiNorm β = k) := by
  have hmn := multiNorm_update_add_loc γ i (γ i - 1)
  refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun j ↦ ?_, by omega⟩
  by_cases hji : j = i
  · subst hji; rw [Function.update_self]
    have hle : γ j ≤ (fun _ : Fin d ↦ m + 1) j := hγ_le j
    dsimp only at hle ⊢; omega
  · rw [Function.update_of_ne hji]
    have hadd := Finset.add_le_sum (fun l _ ↦ Nat.zero_le (γ l))
      (Finset.mem_univ j) (Finset.mem_univ i) hji
    simp only [multiNorm_apply] at hγ_norm
    have hle_sum : γ j + γ i ≤ k + 1 := hadd.trans_eq hγ_norm
    dsimp only; omega

/-! ### 2. Local Velocity Commutativity and Multi-Index Taylor Bound (`abs_sub_taylorZB_le`) -/

/-- Mixed coordinate velocity derivatives commute on open $\Omega$:
$Z_{B,i}(Z_{B,j} u)(z) = Z_{B,j}(Z_{B,i} u)(z)$ for $u \in C^\alpha(\Omega)$ with $\alpha > 2$
and non-degenerate drift $B$. -/
theorem ZBiDeriv_comm {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 2 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    (i j : Fin d) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    ZBiDeriv B i (ZBiDeriv B j u) z = ZBiDeriv B j (ZBiDeriv B i u) z := by
  have h1 : 1 < α := by linarith
  have h1' : 1 < α - 1 := by linarith
  have h2' : 0 < α - 2 := by linarith
  obtain ⟨hdZ, hZ_reg, _, _⟩ := localStepZBi_of_one_lt hθ h1 hu
  obtain ⟨hdZZ, hZZ_reg, _, _⟩ := localStepZBi_of_one_lt hθ h1' (hZ_reg j)
  have hZZ_cont : ContinuousOn (ZBiDeriv B i (ZBiDeriv B j u)) Ω :=
    continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ (by linarith : 0 < (α - 1) - 1) (hZZ_reg i)
  let U_v : Set (VecSpace d) :=
    {v' : VecSpace d | (⟨z.t, (z.ξ.1, v')⟩ : KolmogorovGroup B.toCLM) ∈ Ω}
  have hmk_cont : Continuous fun v' : VecSpace d ↦
      (⟨z.t, (z.ξ.1, v')⟩ : KolmogorovGroup B.toCLM) :=
    continuous_kolmogorov_mk continuous_const (continuous_const.prodMk continuous_id)
  have hU_open : IsOpen U_v := hΩ.preimage hmk_cont
  obtain ⟨R₀, hR₀, hR₀_ball⟩ := Metric.isOpen_iff.mp hU_open z.ξ.2 (by simpa [U_v] using hz)
  let R : ℝ := R₀ / 3
  have hR : 0 < R := by positivity
  have hmem : ∀ s t : ℝ, |s| < R → |t| < R →
      (⟨z.t, (z.ξ.1, z.ξ.2 + t • coordBasis j + s • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈
        Ω := fun s t hs ht ↦ by
    refine hR₀_ball (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, show z.ξ.2 + t • coordBasis j + s • coordBasis i - z.ξ.2 =
      t • coordBasis j + s • coordBasis i by abel]
    calc ‖t • coordBasis j + s • coordBasis i‖
      _ ≤ ‖t • coordBasis j‖ + ‖s • coordBasis i‖ := norm_add_le _ _
      _ = |t| + |s| := by simp [norm_smul, Real.norm_eq_abs, norm_coordBasis]
      _ < R₀ := by dsimp [R] at hs ht; linarith
  let φ : ℝ → ℝ → ℝ := fun s t ↦
    u ⟨z.t, (z.ξ.1, z.ξ.2 + t • coordBasis j + s • coordBasis i)⟩
  let φs : ℝ → ℝ → ℝ := fun s t ↦
    ZBiDeriv B i u ⟨z.t, (z.ξ.1, z.ξ.2 + t • coordBasis j + s • coordBasis i)⟩
  let φt : ℝ → ℝ → ℝ := fun s t ↦
    ZBiDeriv B j u ⟨z.t, (z.ξ.1, z.ξ.2 + t • coordBasis j + s • coordBasis i)⟩
  let ψ : ℝ → ℝ → ℝ := fun s t ↦
    ZBiDeriv B i (ZBiDeriv B j u) ⟨z.t, (z.ξ.1, z.ξ.2 + t • coordBasis j + s • coordBasis i)⟩
  have hφt : ∀ s t : ℝ, |s| < R → |t| < R → HasDerivAt (fun r ↦ φ s r) (φt s t) t :=
    fun s t hs ht ↦ by
      let q : KolmogorovGroup B.toCLM := ⟨z.t, (z.ξ.1, z.ξ.2 + t • coordBasis j + s • coordBasis i)⟩
      have hd0 : HasDerivAt (fun r ↦ u (expZB B (coordBasis j) r q)) (φt s t) ((-t) + t) := by
        rw [neg_add_cancel]; exact hdZ j q (hmem s t hs ht)
      have hd : HasDerivAt (fun r : ℝ ↦ (-t) + r) 1 t := by
        simpa using (hasDerivAt_id t).const_add (-t)
      refine ((hd0.comp t hd).congr_deriv (mul_one _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ congrArg u (KolmogorovGroup.ext ?_ (Prod.ext ?_ ?_)))
      · simp [q]
      · simp [q]
      · simp only [q, expZB_ξ]
        rw [add_right_comm (z.ξ.2 + t • coordBasis j) (s • coordBasis i),
          add_assoc z.ξ.2 (t • coordBasis j), ← add_smul, add_neg_cancel_left]
  have hφs : ∀ t : ℝ, |t| < R → HasDerivAt (fun r ↦ φ r t) (φs 0 t) 0 := fun t ht ↦ by
    have hd0 := hdZ i ⟨z.t, (z.ξ.1, z.ξ.2 + t • coordBasis j)⟩
      (by simpa using hmem 0 t (by simpa using hR) ht)
    simpa [φ, φs, expZB_def, zero_smul, add_zero] using hd0
  have hψ : ∀ s t : ℝ, |s| < R → |t| < R → HasDerivAt (fun r ↦ φt r t) (ψ s t) s :=
    fun s t hs ht ↦ by
      let q : KolmogorovGroup B.toCLM := ⟨z.t, (z.ξ.1, z.ξ.2 + t • coordBasis j + s • coordBasis i)⟩
      have hd0 : HasDerivAt (fun r ↦ ZBiDeriv B j u (expZB B (coordBasis i) r q))
          (ψ s t) ((-s) + s) := by
        rw [neg_add_cancel]; exact hdZZ i q (hmem s t hs ht)
      have hd : HasDerivAt (fun r : ℝ ↦ (-s) + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add (-s)
      refine ((hd0.comp s hd).congr_deriv (mul_one _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦
          congrArg (ZBiDeriv B j u) (KolmogorovGroup.ext ?_ (Prod.ext ?_ ?_)))
      · simp [q]
      · simp [q]
      · simp only [q, expZB_ξ, add_assoc, ← add_smul, add_neg_cancel_left]
  have hψ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (0, 0) := by
    have hmap : Continuous fun p : ℝ × ℝ ↦
        (⟨z.t, (z.ξ.1, z.ξ.2 + p.2 • coordBasis j + p.1 • coordBasis i)⟩ :
          KolmogorovGroup B.toCLM) :=
      continuous_kolmogorov_mk continuous_const (continuous_const.prodMk
        ((continuous_const.add (continuous_snd.smul continuous_const)).add
          (continuous_fst.smul continuous_const)))
    have h0 : (⟨z.t, (z.ξ.1, z.ξ.2 + (0 : ℝ) • coordBasis j + (0 : ℝ) • coordBasis i)⟩ :
        KolmogorovGroup B.toCLM) = z := by ext <;> simp
    have hca := hZZ_cont.continuousAt (hΩ.mem_nhds hz)
    have hcomp : ContinuousAt
        (fun p : ℝ × ℝ ↦ ZBiDeriv B i (ZBiDeriv B j u)
          ⟨z.t, (z.ξ.1, z.ξ.2 + p.2 • coordBasis j + p.1 • coordBasis i)⟩) (0, 0) :=
      ContinuousAt.comp (by simpa only [h0] using hca) hmap.continuousAt
    exact hcomp
  have hcl := (clairaut_2d_ball hR hφt hφs hψ hψ_cont).deriv
  have hright := ((localStepZBi_of_one_lt hθ h1' (hZ_reg i)).1 j z hz).deriv
  have hcl' : ZBiDeriv B j (ZBiDeriv B i u) z = ψ 0 0 := by
    rw [← hcl, ZBiDeriv_apply, ZBDeriv_def]
    congr 1; ext t; simp [φs, expZB_def]
  rw [hcl']; simp [ψ]

/-- Iterated coordinate velocity derivative commutes with another coordinate velocity
derivative on open $\Omega$ for $u \in C^\delta(\Omega)$ with $r + 1 < \delta$. -/
theorem ZBiDeriv_iter_comm {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ} (hθ : 0 < θ) {r : ℕ}
    (hr : (r : ℝ) + 1 < δ) {φ : KolmogorovGroup B.toCLM → ℝ}
    (hφ : InLocalIntrinsicHolder B Ω θ δ φ) (b a : Fin d) {p : KolmogorovGroup B.toCLM}
    (hp : p ∈ Ω) :
    (ZBiDeriv B b)^[r] (ZBiDeriv B a φ) p = ZBiDeriv B a ((ZBiDeriv B b)^[r] φ) p := by
  induction r generalizing φ δ p with
  | zero => simp
  | succ r ihr =>
    push_cast at hr; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcongr : Set.EqOn ((ZBiDeriv B b)^[r] (ZBiDeriv B a φ))
        (ZBiDeriv B a ((ZBiDeriv B b)^[r] φ)) Ω := fun q hq ↦ ihr (by linarith) hφ hq
    rw [ZBiDeriv_congrOn hΩ hcongr b hp]
    have hreg_r : InLocalIntrinsicHolder B Ω θ (δ - (r : ℝ)) ((ZBiDeriv B b)^[r] φ) := by
      have hφ' : InLocalIntrinsicHolder B Ω θ ((r : ℝ) + (δ - (r : ℝ))) φ := by
        convert hφ using 2; ring
      simpa using localIterZBiDeriv_inLocalIntrinsicHolder hθ (by linarith) hφ' b le_rfl
    exact ZBiDeriv_comm hB hΩ hθ (by linarith) hreg_r b a hp

/-- Local multi-index velocity partial-derivative update rule
$\partial_v^\beta (Z_{B, i} u)(z) = \partial_v^{\beta + e_i} u(z)$ on open $\Omega$. -/
theorem partialVB_ZBiDeriv_eq_update {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    (β : Fin d → ℕ) (hβ : (multiNorm β : ℝ) + 1 < α) (i : Fin d)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    partialVB B β (ZBiDeriv B i u) z = partialVB B (Function.update β i (β i + 1)) u z := by
  simp only [partialVB_apply]
  suffices hlist : ∀ (l : List (Fin d)), l.Nodup → i ∈ l → ∀ (γ : ℝ)
      (f : KolmogorovGroup B.toCLM → ℝ), (∑ m ∈ l.toFinset, (β m : ℝ)) + 1 < γ →
      InLocalIntrinsicHolder B Ω θ γ f → ∀ w ∈ Ω,
      l.foldr (fun m g ↦ (ZBiDeriv B m)^[β m] g) (ZBiDeriv B i f) w =
        l.foldr (fun m g ↦ (ZBiDeriv B m)^[Function.update β i (β i + 1) m] g) f w from
    hlist (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i) α u
      (by simpa [multiNorm_apply, List.toFinset_finRange] using hβ) hu z hz
  have hfold_upd : ∀ (l : List (Fin d)), i ∉ l → ∀ f : KolmogorovGroup B.toCLM → ℝ,
      l.foldr (fun m g ↦ (ZBiDeriv B m)^[Function.update β i (β i + 1) m] g) f =
        l.foldr (fun m g ↦ (ZBiDeriv B m)^[β m] g) f := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons b l ih =>
      intro hnot f; have hbi : b ≠ i := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
      simp only [List.foldr_cons, Function.update_of_ne hbi]
      rw [ih (fun h ↦ hnot (List.mem_cons_of_mem _ h))]
  have htail_ih : ∀ (l : List (Fin d)), l.Nodup → ∀ (γ : ℝ) (f : KolmogorovGroup B.toCLM → ℝ),
      ∑ m ∈ l.toFinset, (β m : ℝ) < γ → InLocalIntrinsicHolder B Ω θ γ f →
      InLocalIntrinsicHolder B Ω θ (γ - ∑ m ∈ l.toFinset, (β m : ℝ))
        (l.foldr (fun m g ↦ (ZBiDeriv B m)^[β m] g) f) := by
    intro l; induction l with
    | nil => intro _ γ f _ hf; simpa using hf
    | cons c l ih =>
      intro hnd γ f hγ hf; rw [List.nodup_cons] at hnd
      have hsum_c : ∑ m ∈ (c :: l).toFinset, (β m : ℝ) =
          (β c : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ) := by
        rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
      rw [hsum_c] at hγ ⊢
      have hrec := ih hnd.2 γ f (by linarith [Nat.cast_nonneg (α := ℝ) (β c)]) hf
      have hreg : InLocalIntrinsicHolder B Ω θ
          ((β c : ℝ) + (γ - (β c : ℝ) - ∑ m ∈ l.toFinset, (β m : ℝ)))
          (l.foldr (fun m g ↦ (ZBiDeriv B m)^[β m] g) f) := by convert hrec using 2; ring
      have hiter := localIterZBiDeriv_inLocalIntrinsicHolder hθ (by linarith) hreg c le_rfl
      have heq_sub : γ - ((β c : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ)) =
          γ - (β c : ℝ) - ∑ m ∈ l.toFinset, (β m : ℝ) := by ring
      rw [List.foldr_cons, heq_sub]; simpa using hiter
  have hcomm_l : ∀ (l : List (Fin d)), l.Nodup → i ∉ l → ∀ (γ : ℝ)
      (f : KolmogorovGroup B.toCLM → ℝ), (∑ m ∈ l.toFinset, (β m : ℝ)) + 1 < γ →
      InLocalIntrinsicHolder B Ω θ γ f → ∀ w ∈ Ω,
      l.foldr (fun m g ↦ (ZBiDeriv B m)^[β m] g) (ZBiDeriv B i f) w =
        ZBiDeriv B i (l.foldr (fun m g ↦ (ZBiDeriv B m)^[β m] g) f) w := by
    intro l; induction l with
    | nil => intro _ _ _ _ _ _ _ _; rfl
    | cons b l ih =>
      intro hnd hnot γ f hγ hf w hw; rw [List.nodup_cons] at hnd
      have hbi : b ≠ i := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
      have hnot' : i ∉ l := fun h ↦ hnot (List.mem_cons_of_mem _ h)
      have hsum_b : ∑ m ∈ (b :: l).toFinset, (β m : ℝ) =
          (β b : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ) := by
        rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
      rw [hsum_b] at hγ; simp only [List.foldr_cons]
      have hrec_iter : ∀ (r : ℕ) {p q : KolmogorovGroup B.toCLM → ℝ}, Set.EqOn p q Ω →
          Set.EqOn ((ZBiDeriv B b)^[r] p) ((ZBiDeriv B b)^[r] q) Ω := by
        intro r; induction r with
        | zero => intro _ _ hpq; exact hpq
        | succ r ihr =>
          intro _ _ hpq q' hq'
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact ZBiDeriv_congrOn hΩ (ihr hpq) b hq'
      rw [hrec_iter (β b) (fun q hq ↦ ih hnd.2 hnot' γ f
        (by linarith [Nat.cast_nonneg (α := ℝ) (β b)]) hf q hq) hw]
      exact ZBiDeriv_iter_comm hB hΩ hθ (by linarith) (htail_ih l hnd.2 γ f (by linarith) hf)
        b i hw
  intro l hnd hi; induction l with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons a l ih =>
    intro γ f hγ hf w hw; rw [List.nodup_cons] at hnd
    have hsum_a : ∑ m ∈ (a :: l).toFinset, (β m : ℝ) =
        (β a : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    rw [hsum_a] at hγ; simp only [List.foldr_cons]
    have hrec_iter : ∀ (r : ℕ) {p q : KolmogorovGroup B.toCLM → ℝ}, Set.EqOn p q Ω →
        Set.EqOn ((ZBiDeriv B a)^[r] p) ((ZBiDeriv B a)^[r] q) Ω := by
      intro r; induction r with
      | zero => intro _ _ hpq; exact hpq
      | succ r ihr =>
        intro _ _ hpq q' hq'
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ZBiDeriv_congrOn hΩ (ihr hpq) a hq'
    by_cases hai : a = i
    · subst hai
      rw [hfold_upd l hnd.1 f, Function.update_self, Function.iterate_succ_apply]
      exact hrec_iter (β a) (fun q hq ↦ hcomm_l l hnd.2 hnd.1 γ f (by linarith) hf q hq) hw
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      rw [Function.update_of_ne hai]
      exact hrec_iter (β a) (fun q hq ↦ ih hnd.2 hil γ f
        (by linarith [Nat.cast_nonneg (α := ℝ) (β a)]) hf q hq) hw

private lemma iterZBDeriv_lincomb_eqOn {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {m : ℕ} (c₁ c₂ : ℝ) {f g : KolmogorovGroup B.toCLM → ℝ}
    (hf : InLocalIntrinsicHolder B Ω θ ((m : ℝ) + γ) f)
    (hg : InLocalIntrinsicHolder B Ω θ ((m : ℝ) + γ) g)
    (w : VecSpace d) {r : ℕ} (hr : r ≤ m) :
    Set.EqOn (iterZBDeriv B w r (c₁ • f + c₂ • g))
      (c₁ • iterZBDeriv B w r f + c₂ • iterZBDeriv B w r g) Ω := by
  induction r with
  | zero => intro z _; simp [iterZBDeriv_zero]
  | succ r ih =>
    intro z hz
    have hr_lt : r < m := Nat.lt_of_succ_le hr
    have hfr := localIterZBDeriv_inLocalIntrinsicHolder hB hΩ hθ hγ hf w hr_lt.le
    have hgr := localIterZBDeriv_inLocalIntrinsicHolder hB hΩ hθ hγ hg w hr_lt.le
    have hαr : 1 < (((m - r : ℕ) : ℝ) + γ) := by
      have : (1 : ℝ) ≤ ((m - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr_lt
      linarith
    have hcomb := inLocalIntrinsicHolder_add hΩ (inLocalIntrinsicHolder_smul hΩ c₁ hfr)
      (inLocalIntrinsicHolder_smul hΩ c₂ hgr)
    rw [iterZBDeriv_succ, ZBDeriv_congrOn hΩ (ih hr_lt.le) w hz,
      ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ hαr hcomb w hz]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, iterZBDeriv_succ,
      ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ hαr hfr w hz,
      ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ hαr hgr w hz, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdf : ZBDifferentiableAt B (coordBasis i) (c₁ • iterZBDeriv B w r f) z := by
      rw [zBDifferentiableAt_def]
      exact ((localStepZBi_of_one_lt hθ hαr hfr).1 i z hz).differentiableAt.const_mul c₁
    have hdg : ZBDifferentiableAt B (coordBasis i) (c₂ • iterZBDeriv B w r g) z := by
      rw [zBDifferentiableAt_def]
      exact ((localStepZBi_of_one_lt hθ hαr hgr).1 i z hz).differentiableAt.const_mul c₂
    rw [ZBiDeriv_apply, ZBiDeriv_apply, ZBiDeriv_apply, ZBDeriv_add hdf hdg,
      ZBDeriv_smul, ZBDeriv_smul]; ring

/-- Expansion of local iterated directional velocity derivative $Z_{B, h}^k u(z)$ into coordinate
multi-index partial derivatives $\partial_v^\beta u(z)$ on open $\Omega$. -/
theorem localIterZBDeriv_eq_sum_partialVB {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {n : ℕ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    (h : VecSpace d) {k : ℕ} (hk : k ≤ n) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    iterZBDeriv B h k u z =
      ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β = k),
        ((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β * partialVB B β u z := by
  induction k generalizing n u with
  | zero =>
    have hfilt : (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β = 0) = {0} := by
      ext β; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, multiNorm_apply]
      exact ⟨fun hβ ↦ funext fun i ↦ Finset.sum_eq_zero_iff.mp hβ.2 i (Finset.mem_univ i),
        fun h0 ↦ by subst h0; simp⟩
    rw [hfilt, Finset.sum_singleton, iterZBDeriv_zero, partialVB_zero_idx]
    simp [multiFactorial_apply, multiPow_apply]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (Nat.succ_pos k) hk))
    have hkm : k ≤ m := Nat.le_of_succ_le_succ hk
    have hα : 1 < (((m + 1 : ℕ) : ℝ) + γ) := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    have hZ := (localStepZBi_of_one_lt hθ hα hu).2.1
    have hZ_reg : ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ ((m : ℝ) + γ) (ZBiDeriv B i u) :=
      fun i ↦ by have hi := hZ i; convert hi using 2; push_cast; ring
    have hcomm : iterZBDeriv B h (k + 1) u z = iterZBDeriv B h k (ZBDeriv B h u) z := by
      simp only [iterZBDeriv_apply, Function.iterate_succ_apply]
    have hZ_eqOn : Set.EqOn (ZBDeriv B h u) (∑ i : Fin d, h.ofLp i • ZBiDeriv B i u) Ω :=
      fun p hp ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ hα hu h hp
    have h0_ih : InLocalIntrinsicHolder B Ω θ ((m : ℝ) + γ) (0 : KolmogorovGroup B.toCLM → ℝ) :=
      (inLocalIntrinsicHolder_zero B Ω hθ (by positivity)).1
    have hlin_sum : ∀ s : Finset (Fin d),
        InLocalIntrinsicHolder B Ω θ ((m : ℝ) + γ) (∑ i ∈ s, h.ofLp i • ZBiDeriv B i u) ∧
        iterZBDeriv B h k (∑ i ∈ s, h.ofLp i • ZBiDeriv B i u) z =
          ∑ i ∈ s, h.ofLp i * iterZBDeriv B h k (ZBiDeriv B i u) z := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]; refine ⟨h0_ih, ?_⟩
        have h0_eq : (0 : KolmogorovGroup B.toCLM → ℝ) =
            (0 : ℝ) • (0 : KolmogorovGroup B.toCLM → ℝ) +
              (0 : ℝ) • (0 : KolmogorovGroup B.toCLM → ℝ) := by simp
        rw [h0_eq, iterZBDeriv_lincomb_eqOn hB hΩ hθ hγ 0 0 h0_ih h0_ih h hkm hz]; simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have ha_reg := inLocalIntrinsicHolder_smul hΩ (h.ofLp a) (hZ_reg a)
        refine ⟨inLocalIntrinsicHolder_add hΩ ha_reg ihs.1, ?_⟩
        have h1 : (h.ofLp a • ZBiDeriv B a u + ∑ i ∈ s, h.ofLp i • ZBiDeriv B i u) =
            h.ofLp a • ZBiDeriv B a u + (1 : ℝ) • (∑ i ∈ s, h.ofLp i • ZBiDeriv B i u) := by
          simp
        rw [h1, iterZBDeriv_lincomb_eqOn hB hΩ hθ hγ (h.ofLp a) 1 (hZ_reg a) ihs.1 h hkm hz]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, ihs.2]
    rw [hcomm, iterZBDeriv_congrOn hΩ h hZ_eqOn k hz, (hlin_sum Finset.univ).2]
    simp_rw [fun i ↦ ih (hZ_reg i) hkm]
    let S_prev := (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun β ↦ multiNorm β = k)
    let S_curr := (Finset.Iic (fun _ : Fin d ↦ m + 1)).filter (fun γ ↦ multiNorm γ = k + 1)
    have hterm_eq : ∀ (i : Fin d) (β : Fin d → ℕ), β ∈ S_prev →
        h.ofLp i * (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
          partialVB B β (ZBiDeriv B i u) z) =
        (((k.factorial : ℝ) * ((Function.update β i (β i + 1) i : ℕ) : ℝ)) /
            (multiFactorial (Function.update β i (β i + 1)) : ℝ)) *
          multiPow h (Function.update β i (β i + 1)) *
          partialVB B (Function.update β i (β i + 1)) u z := by
      intro i β hβ
      have hβ_norm : multiNorm β = k := (Finset.mem_filter.mp hβ).2
      have hβ_lt : (multiNorm β : ℝ) + 1 < ((m + 1 : ℕ) : ℝ) + γ := by
        rw [hβ_norm]
        have : (k + 1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hkm
        linarith
      rw [partialVB_ZBiDeriv_eq_update hB hΩ hθ hu β hβ_lt i hz]
      have hfac : (multiFactorial (Function.update β i (β i + 1)) : ℝ) =
          ((β i + 1 : ℕ) : ℝ) * (multiFactorial β : ℝ) := by
        simp only [multiFactorial_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          Function.update_self, Nat.factorial_succ, Nat.cast_mul]
        have hrest : ∏ j ∈ Finset.univ.erase i, (Function.update β i (β i + 1) j).factorial =
            ∏ j ∈ Finset.univ.erase i, (β j).factorial :=
          Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]; push_cast; ring
      have hpow : multiPow h (Function.update β i (β i + 1)) = h.ofLp i * multiPow h β := by
        simp only [multiPow_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          Function.update_self, pow_succ']
        have hrest : ∏ j ∈ Finset.univ.erase i, h.ofLp j ^ Function.update β i (β i + 1) j =
            ∏ j ∈ Finset.univ.erase i, h.ofLp j ^ β j :=
          Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]; ring
      have hfac_ne : (multiFactorial β : ℝ) ≠ 0 := by
        rw [multiFactorial_apply]
        exact_mod_cast Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (β j)
      have hb1_ne : ((β i + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β i)
      rw [hfac, hpow, Function.update_self]; field_simp [hfac_ne, hb1_ne]
    simp_rw [Finset.mul_sum]
    have hinner : ∀ i : Fin d,
        ∑ β ∈ S_prev, h.ofLp i * (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
            partialVB B β (ZBiDeriv B i u) z) =
        ∑ γ ∈ S_curr, (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
            multiPow h γ * partialVB B γ u z := by
      intro i; symm
      refine Finset.sum_bij_ne_zero
        (fun (γ : Fin d → ℕ) (_ : γ ∈ S_curr) (_ : _ ≠ 0) ↦ Function.update γ i (γ i - 1))
        ?_ ?_ ?_ ?_
      · intro γ hγ hγ_ne
        have hγ0 : γ i ≠ 0 := fun h0 ↦ by simp [h0] at hγ_ne
        obtain ⟨hγ_le, hγ_norm⟩ := Finset.mem_filter.mp hγ
        exact mem_Iic_update_sub_loc (Finset.mem_Iic.mp hγ_le) hγ_norm hkm
          (Nat.one_le_iff_ne_zero.mpr hγ0)
      · intro γ₁ _ h1 γ₂ _ h2 heq
        have h1_0 : γ₁ i ≠ 0 := fun h0 ↦ by simp [h0] at h1
        have h2_0 : γ₂ i ≠ 0 := fun h0 ↦ by simp [h0] at h2
        ext j; by_cases hji : j = i
        · subst hji; have := congrFun heq j; simp only [Function.update_self] at this; omega
        · simpa [Function.update_of_ne hji] using congrFun heq j
      · intro β hβ hβ_ne
        obtain ⟨hβ_le, hβ_norm⟩ := Finset.mem_filter.mp hβ; rw [Finset.mem_Iic] at hβ_le
        let γ := Function.update β i (β i + 1)
        have hmn := multiNorm_update_add_loc β i (β i + 1)
        have hγ_mem : γ ∈ S_curr := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun j ↦ ?_, by dsimp [γ]; omega⟩
          have hle : β j ≤ (fun _ : Fin d ↦ m) j := hβ_le j
          dsimp only at hle ⊢
          by_cases hji : j = i
          · subst hji; simp only [γ, Function.update_self]; omega
          · simp only [γ, Function.update_of_ne hji]; omega
        refine ⟨γ, hγ_mem, fun h0 ↦ hβ_ne (hterm_eq i β hβ ▸ h0), ?_⟩
        ext j; by_cases hji : j = i
        · subst hji; simp [γ]
        · simp [γ, Function.update_of_ne hji]
      · intro γ hγ hγ_ne
        have hγ0 : γ i ≠ 0 := fun h0 ↦ by simp [h0] at hγ_ne
        obtain ⟨hγ_le, hγ_norm⟩ := Finset.mem_filter.mp hγ
        rw [hterm_eq i _ (mem_Iic_update_sub_loc (Finset.mem_Iic.mp hγ_le) hγ_norm hkm
          (Nat.one_le_iff_ne_zero.mpr hγ0))]
        have hback : Function.update (Function.update γ i (γ i - 1)) i
            (Function.update γ i (γ i - 1) i + 1) = γ := by
          ext j; by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; omega
          · simp [Function.update_of_ne hji]
        rw [hback]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hγ_norm : multiNorm γ = k + 1 := (Finset.mem_filter.mp hγ).2
    have hsum_term : ∑ i : Fin d,
        (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) * multiPow h γ *
          partialVB B γ u z =
        ((k.factorial : ℝ) * (∑ i : Fin d, (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
          multiPow h γ * partialVB B γ u z := by
      have hfac_sum : ∑ i : Fin d,
          (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) * multiPow h γ *
            partialVB B γ u z =
          (∑ i : Fin d, (γ i : ℝ)) *
            (((k.factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * partialVB B γ u z) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac_sum]; ring
    have hcast_sum : (∑ i : Fin d, (γ i : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← multiNorm_apply, hγ_norm]
    rw [hsum_term, hcast_sum]; push_cast [Nat.factorial_succ]; ring

/-- Local multi-index velocity Taylor remainder bound on compact $K \subseteq \Omega$
for $n \in \mathbb{N}$, $\gamma \in (0, 1]$, and $u \in C^{n + \gamma}(\Omega)$. -/
theorem abs_sub_taylorZB_le {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) (h : VecSpace d)
    (hmemK : ∀ s : ℝ, |s| ≤ 1 → ∀ k ≤ d,
      (⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (h.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K)
    (hh : ‖h‖ < domainExitRadius B Ω K) :
    |u ⟨z.t, (z.ξ.1, z.ξ.2 + h)⟩ -
        ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n),
          (partialVB B β u z / (multiFactorial β : ℝ)) * multiPow h β| ≤
      (((Real.sqrt d) ^ ((n : ℝ) + γ) + 1) / (n.factorial : ℝ)) *
        localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u * ‖h‖ ^ ((n : ℝ) + γ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hpt : (⟨z.t, (z.ξ.1, z.ξ.2 + h)⟩ : KolmogorovGroup B.toCLM) = expZB B h 1 z := by
    ext <;> simp
  have hpoly :
      ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B h k u z =
        ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n),
          (partialVB B β u z / (multiFactorial β : ℝ)) * multiPow h β := by
    simp only [one_pow]
    have hpart : (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n) =
        (Finset.range (n + 1)).biUnion
          (fun k ↦ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β = k)) := by
      ext β; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨multiNorm β, Nat.lt_succ_of_le h2, ⟨h1, rfl⟩⟩,
        fun ⟨k, hk, h1, h2⟩ ↦ ⟨h1, h2 ▸ Nat.le_of_lt_succ hk⟩⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [localIterZBDeriv_eq_sum_partialVB hB hΩ hθ hγ hu h
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (hKΩ hz), Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp [hfac_ne]
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun β h1 h2 ↦
        hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpt, ← hpoly]
  have h1d := abs_sub_taylorZBDir_le hB hΩ hK hKne hKΩ hθ hγ hγ1 n hu h (τ := 1)
    (fun s hs ↦ hmemK s (by simpa using hs)) (by simpa using hh)
  simp only [abs_one, Real.one_rpow, mul_one] at h1d
  have hcs := sum_abs_ofLp_le_sqrt_mul_norm h
  have hrpow : (∑ i : Fin d, |h.ofLp i|) ^ ((n : ℝ) + γ) ≤
      ((Real.sqrt d) ^ ((n : ℝ) + γ) + 1) * ‖h‖ ^ ((n : ℝ) + γ) :=
    ((Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcs (by positivity)).trans_eq
      (Real.mul_rpow (Real.sqrt_nonneg d) (norm_nonneg h))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg h) _))
  exact h1d.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow hfac_pos.le)
    (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _)).trans_eq (by ring))

/-! ### 3. Local Derivative Existence Predicates and Part-1 Regularity Specifications -/

/-- Local iterated directional differentiability along a coordinate list. -/
def LocalFoldDiffExists {B : BlockDrift d}
    (Diff : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → Prop)
    (Deriv : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → ℝ)
    (Ω : Set (KolmogorovGroup B.toCLM)) (idx : Fin d → ℕ) :
    List (Fin d) → (KolmogorovGroup B.toCLM → ℝ) → Prop
  | [], _ => True
  | i :: l, u =>
      LocalFoldDiffExists Diff Deriv Ω idx l u ∧
        ∀ r < idx i, ∀ z ∈ Ω,
          Diff i ((Deriv i)^[r] (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u)) z

@[simp] theorem localFoldDiffExists_nil {B : BlockDrift d}
    (Diff : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → Prop)
    (Deriv : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → ℝ)
    (Ω : Set (KolmogorovGroup B.toCLM)) (idx : Fin d → ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    LocalFoldDiffExists Diff Deriv Ω idx [] u ↔ True := by
  rw [LocalFoldDiffExists]

theorem localFoldDiffExists_cons {B : BlockDrift d}
    (Diff : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → Prop)
    (Deriv : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → ℝ)
    (Ω : Set (KolmogorovGroup B.toCLM)) (idx : Fin d → ℕ) (i : Fin d) (l : List (Fin d))
    (u : KolmogorovGroup B.toCLM → ℝ) :
    LocalFoldDiffExists Diff Deriv Ω idx (i :: l) u ↔
      LocalFoldDiffExists Diff Deriv Ω idx l u ∧
        ∀ r < idx i, ∀ z ∈ Ω,
          Diff i ((Deriv i)^[r] (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u)) z := by
  rw [LocalFoldDiffExists]

/-- Existence on $\Omega$ of all intermediate coordinate spatial derivatives along
`partialXB B γ u`. -/
def localPartialXExists (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (γ : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  LocalFoldDiffExists (XBiDifferentiableAt B) (XBiDeriv B) Ω γ (List.finRange d) u

theorem localPartialXExists_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (γ : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localPartialXExists B Ω γ u =
      LocalFoldDiffExists (XBiDifferentiableAt B) (XBiDeriv B) Ω γ (List.finRange d) u := by
  rw [localPartialXExists]

/-- Existence on $\Omega$ of all intermediate coordinate velocity derivatives along
`partialVB B β u`. -/
def localPartialVExists (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (β : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  LocalFoldDiffExists (ZBiDifferentiableAt B) (ZBiDeriv B) Ω β (List.finRange d) u

theorem localPartialVExists_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (β : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localPartialVExists B Ω β u =
      LocalFoldDiffExists (ZBiDifferentiableAt B) (ZBiDeriv B) Ω β (List.finRange d) u := by
  rw [localPartialVExists]

/-- Existence on $\Omega$ of all intermediate drift derivatives along `iterYBDeriv B k u`. -/
def localIterYExists (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (k : ℕ) (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ j < k, ∀ z ∈ Ω, YBDifferentiableAt B (iterYBDeriv B j u) z

/-- Existence on $\Omega$ of all intermediate spatial, velocity, and drift derivatives along
`mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u))`. -/
def localMixedDerivExists (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (k : ℕ) (γ β : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  localPartialXExists B Ω γ u ∧
    localPartialVExists B Ω β (partialXB B γ u) ∧
    localIterYExists B Ω k (partialVB B β (partialXB B γ u))

private lemma localFoldDiffExists_zero {B : BlockDrift d}
    (Diff : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → Prop)
    (Deriv : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → ℝ)
    (Ω : Set (KolmogorovGroup B.toCLM)) (u : KolmogorovGroup B.toCLM → ℝ) :
    ∀ l : List (Fin d), LocalFoldDiffExists Diff Deriv Ω 0 l u
  | [] => trivial
  | _ :: l => ⟨localFoldDiffExists_zero Diff Deriv Ω u l,
      fun _ hr _ _ ↦ absurd hr (Nat.not_lt_zero _)⟩

theorem localPartialXExists_zero (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : localPartialXExists B Ω 0 u :=
  localFoldDiffExists_zero (XBiDifferentiableAt B) (XBiDeriv B) Ω u (List.finRange d)

theorem localPartialVExists_zero (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : localPartialVExists B Ω 0 u :=
  localFoldDiffExists_zero (ZBiDifferentiableAt B) (ZBiDeriv B) Ω u (List.finRange d)

theorem localIterYExists_iff (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (k : ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localIterYExists B Ω k u ↔ ∀ j < k, ∀ z ∈ Ω, YBDifferentiableAt B (iterYBDeriv B j u) z := by
  rw [localIterYExists]

theorem localIterYExists_zero (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : localIterYExists B Ω 0 u :=
  (localIterYExists_iff B Ω 0 u).mpr fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

theorem localIterYExists_succ (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (k : ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localIterYExists B Ω (k + 1) u ↔
      localIterYExists B Ω k u ∧ ∀ z ∈ Ω, YBDifferentiableAt B (iterYBDeriv B k u) z := by
  rw [localIterYExists_iff, localIterYExists_iff]
  exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) (fun h ↦ h ▸ h2)⟩

theorem localMixedDerivExists_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (k : ℕ) (γ β : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localMixedDerivExists B Ω k γ β u =
      (localPartialXExists B Ω γ u ∧ localPartialVExists B Ω β (partialXB B γ u) ∧
        localIterYExists B Ω k (partialVB B β (partialXB B γ u))) := by
  rw [localMixedDerivExists]

theorem localMixedDerivExists_iff (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (k : ℕ) (γ β : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    localMixedDerivExists B Ω k γ β u ↔
      localPartialXExists B Ω γ u ∧ localPartialVExists B Ω β (partialXB B γ u) ∧
        localIterYExists B Ω k (partialVB B β (partialXB B γ u)) := by
  rw [localMixedDerivExists]

private lemma localFoldDiffExists_of_step {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)}
    {Diff : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → Prop}
    {Deriv : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → ℝ}
    {θ α step : ℝ} (hstep_pos : 0 < step)
    (N2 : Set (KolmogorovGroup B.toCLM) → ℝ → (KolmogorovGroup B.toCLM → ℝ) → ℝ)
    (hN2 : ∀ K δ f, 0 ≤ N2 K δ f)
    (hstep : ∀ {f : KolmogorovGroup B.toCLM → ℝ} {δ : ℝ},
      step < δ → δ ≤ α → InLocalIntrinsicHolder B Ω θ δ f →
      (∀ i, ∀ z ∈ Ω, Diff i f z) ∧
      (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - step) (Deriv i f)) ∧
      (∀ K, ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - step) (Deriv i f) ≤
        localIntrinsicHolderSeminorm B Ω K θ δ f) ∧
      ∀ K, ∑ i : Fin d, N2 K (δ - step) (Deriv i f) ≤ N2 K δ f)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → step * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      LocalFoldDiffExists Diff Deriv Ω idx l u ∧
        InLocalIntrinsicHolder B Ω θ (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
          (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ∧
        (∀ K, localIntrinsicHolderSeminorm B Ω K θ (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
            (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ≤
          localIntrinsicHolderSeminorm B Ω K θ α u) ∧
        ∀ K, N2 K (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
            (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ≤
          N2 K α u := by
  intro l; induction l with
  | nil =>
    intro _ _
    simp only [LocalFoldDiffExists, List.toFinset_nil, Finset.sum_empty, mul_zero, sub_zero,
      List.foldr_nil]
    exact ⟨trivial, hu, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : step * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ step * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨hfd, hreg0, hsem0, hnorm0⟩ := ih hnd.2 hlt'
    let f₀ := l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u
    let δ₀ := α - step * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hstep_i : ∀ r : ℕ, r ≤ idx i → (∀ m < r, ∀ z ∈ Ω, Diff i ((Deriv i)^[m] f₀) z) ∧
        InLocalIntrinsicHolder B Ω θ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ∧
        (∀ K, localIntrinsicHolderSeminorm B Ω K θ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ≤
          localIntrinsicHolderSeminorm B Ω K θ α u) ∧
        ∀ K, N2 K (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ≤
          N2 K α u := by
      intro r; induction r with
      | zero =>
        intro _; exact ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
          by simpa [δ₀, f₀] using hreg0, fun K ↦ by simpa [δ₀, f₀] using hsem0 K,
          fun K ↦ by simpa [δ₀, f₀] using hnorm0 K⟩
      | succ r ihr =>
        intro hr; obtain ⟨hm, hreg_r, hsem_r, hnorm_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : step < δ₀ - step * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        have hle_α : δ₀ - step * (r : ℝ) ≤ α := by
          have : 0 ≤ step * (∑ j ∈ l.toFinset, (idx j : ℝ)) :=
            mul_nonneg hstep_pos.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          have : 0 ≤ step * (r : ℝ) := by positivity
          dsimp [δ₀]; linarith
        obtain ⟨hd_r, hreg_n, hsum_n, hnsum_n⟩ := hstep hgt hle_α hreg_r
        have hsingle : ∀ K, localIntrinsicHolderSeminorm B Ω K θ (δ₀ - step * (r : ℝ) - step)
              (Deriv i ((Deriv i)^[r] f₀)) ≤
            localIntrinsicHolderSeminorm B Ω K θ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) :=
          fun K ↦ (Finset.single_le_sum (f := fun m ↦ localIntrinsicHolderSeminorm B Ω K θ
              (δ₀ - step * (r : ℝ) - step) (Deriv m ((Deriv i)^[r] f₀)))
            (fun m _ ↦ localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _)
            (Finset.mem_univ i)).trans (hsum_n K)
        have hnsingle : ∀ K, N2 K (δ₀ - step * (r : ℝ) - step)
              (Deriv i ((Deriv i)^[r] f₀)) ≤
            N2 K (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) :=
          fun K ↦ (Finset.single_le_sum (f := fun m ↦ N2 K (δ₀ - step * (r : ℝ) - step)
              (Deriv m ((Deriv i)^[r] f₀)))
            (fun m _ ↦ hN2 K _ _) (Finset.mem_univ i)).trans (hnsum_n K)
        have heq_sub : δ₀ - step * (r : ℝ) - step = δ₀ - step * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [Function.iterate_succ_apply', ← heq_sub]
        exact ⟨fun m hmlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hmlt).elim (hm m) (fun h ↦ h ▸ hd_r i),
          hreg_n i, fun K ↦ (hsingle K).trans (hsem_r K), fun K ↦ (hnsingle K).trans (hnorm_r K)⟩
    obtain ⟨hdiff_i, hreg_f, hsem_f, hnorm_f⟩ := hstep_i (idx i) le_rfl
    have heq_tot :
        δ₀ - step * (idx i : ℝ) = α - step * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    rw [List.foldr_cons, ← heq_tot]
    exact ⟨⟨hfd, hdiff_i⟩, hreg_f, hsem_f, hnorm_f⟩

/-- Local coordinate velocity derivatives up to `|β| < α` exist on $\Omega$ and satisfy both the
homogeneous seminorm and inhomogeneous norm bounds. -/
theorem localPartialVExists_of_inLocalIntrinsicHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    {β : Fin d → ℕ} (hβ : (multiNorm β : ℝ) < α) :
    localPartialVExists B Ω β u ∧
      InLocalIntrinsicHolder B Ω θ (α - (multiNorm β : ℝ)) (partialVB B β u) ∧
      (∀ K, localIntrinsicHolderSeminorm B Ω K θ (α - (multiNorm β : ℝ)) (partialVB B β u) ≤
        localIntrinsicHolderSeminorm B Ω K θ α u) ∧
      ∀ K, localInhomogeneousNorm B Ω K θ (α - (multiNorm β : ℝ)) (partialVB B β u) ≤
        localInhomogeneousNorm B Ω K θ α u := by
  have hstep : ∀ {f : KolmogorovGroup B.toCLM → ℝ} {δ : ℝ}, (1 : ℝ) < δ → δ ≤ α →
      InLocalIntrinsicHolder B Ω θ δ f →
      (∀ i, ∀ z ∈ Ω, ZBiDifferentiableAt B i f z) ∧
      (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - 1) (ZBiDeriv B i f)) ∧
      (∀ K, ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - 1) (ZBiDeriv B i f) ≤
        localIntrinsicHolderSeminorm B Ω K θ δ f) ∧
      ∀ K, ∑ i : Fin d, localInhomogeneousNorm B Ω K θ (δ - 1) (ZBiDeriv B i f) ≤
        localInhomogeneousNorm B Ω K θ δ f := fun {f _} h1 _ hf ↦ by
    obtain ⟨hd, hreg, hsum, hnsum⟩ := localStepZBi_of_one_lt hθ h1 hf
    exact ⟨fun i z hz ↦ (zBiDifferentiableAt_def B i f z).mpr (hd i z hz).differentiableAt,
      hreg, hsum, hnsum⟩
  have hmain := localFoldDiffExists_of_step zero_lt_one
    (fun K δ f ↦ localInhomogeneousNorm B Ω K θ δ f)
    (fun K δ f ↦ localInhomogeneousNorm_nonneg B Ω K θ δ f) hstep hu β (List.finRange d)
    (List.nodup_finRange d) (by simpa [multiNorm_apply, List.toFinset_finRange] using hβ)
  have hpv : partialVB B β u =
      (List.finRange d).foldr (fun i f ↦ (ZBiDeriv B i)^[β i] f) u :=
    funext fun z ↦ partialVB_apply B β u z
  rw [localPartialVExists, hpv]; simpa [multiNorm_apply, List.toFinset_finRange] using hmain

/-- Local iterated drift derivatives up to `θ * k < α` exist on $\Omega$ and satisfy both the
homogeneous seminorm and inhomogeneous norm bounds. -/
theorem localIterYExists_of_inLocalIntrinsicHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    {k : ℕ} (hk : θ * (k : ℝ) < α) :
    localIterYExists B Ω k u ∧
      InLocalIntrinsicHolder B Ω θ (α - θ * (k : ℝ)) (iterYBDeriv B k u) ∧
      (∀ K, localIntrinsicHolderSeminorm B Ω K θ (α - θ * (k : ℝ)) (iterYBDeriv B k u) ≤
        localIntrinsicHolderSeminorm B Ω K θ α u) ∧
      ∀ K, localInhomogeneousNorm B Ω K θ (α - θ * (k : ℝ)) (iterYBDeriv B k u) ≤
        localInhomogeneousNorm B Ω K θ α u := by
  induction k with
  | zero =>
    exact ⟨localIterYExists_zero B Ω u, by simpa [iterYBDeriv_zero] using hu,
      fun K ↦ by simp [iterYBDeriv_zero], fun K ↦ by simp [iterYBDeriv_zero]⟩
  | succ k ih =>
    have hk_lt : θ * (k : ℝ) < α := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith
    obtain ⟨hex, hreg, hsem, hnorm⟩ := ih hk_lt
    have hgt : θ < α - θ * (k : ℝ) := by push_cast at hk; linarith
    obtain ⟨hd, hreg', hsem', hnorm'⟩ := localStepYB_of_theta_lt hθ hgt hreg
    have heq : α - θ * (k : ℝ) - θ = α - θ * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [localIterYExists_succ, iterYBDeriv_succ, ← heq]
    exact ⟨⟨hex, fun z hz ↦ (yBDifferentiableAt_def B _ z).mpr (hd z hz).differentiableAt⟩,
      hreg', fun K ↦ (hsem' K).trans (hsem K), fun K ↦ (hnorm' K).trans (hnorm K)⟩

/-- Qualitative spatial Part-1 hypothesis on $\Omega$: every `partialXB B γ u` with
$(1 + \vartheta)|\gamma| < \alpha$ exists on $\Omega$ and lies in
$C^{\alpha - (1 + \vartheta)|\gamma|}(\Omega)$. -/
def LocalSpatialPart1Qual (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
    localPartialXExists B Ω γ u ∧
      InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u)

theorem localSpatialPart1Qual_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    LocalSpatialPart1Qual B Ω θ α u =
      (∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
        localPartialXExists B Ω γ u ∧
          InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u)) := by
  rw [LocalSpatialPart1Qual]

theorem localSpatialPart1Qual_iff (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    LocalSpatialPart1Qual B Ω θ α u ↔
      ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
        localPartialXExists B Ω γ u ∧
          InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) := by
  rw [LocalSpatialPart1Qual]

/-- Qualitative mixed-derivative Part-1 hypothesis on $\Omega$: every `mixedDerivB B k γ β u` with
`homDeg θ k γ β < α` exists on $\Omega$ and lies in $C^{\alpha - \deg}(\Omega)$. -/
def LocalPart1Qual (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
    localMixedDerivExists B Ω k γ β u ∧
      InLocalIntrinsicHolder B Ω θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u)

theorem localPart1Qual_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    LocalPart1Qual B Ω θ α u =
      (∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
        localMixedDerivExists B Ω k γ β u ∧
          InLocalIntrinsicHolder B Ω θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u)) := by
  rw [LocalPart1Qual]

theorem localPart1Qual_iff (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    LocalPart1Qual B Ω θ α u ↔
      ∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
        localMixedDerivExists B Ω k γ β u ∧
          InLocalIntrinsicHolder B Ω θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) := by
  rw [LocalPart1Qual]

/-- Restricting `LocalPart1Qual` to `k = 0, β = 0` yields `LocalSpatialPart1Qual`. -/
theorem LocalPart1Qual.spatialPart1 {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ} (hu : LocalPart1Qual B Ω θ α u) :
    LocalSpatialPart1Qual B Ω θ α u := by
  rw [localSpatialPart1Qual_iff]; intro γ hγ
  have h := hu 0 γ 0 (by simpa [homDeg_apply, multiNorm_apply] using hγ)
  rw [localMixedDerivExists_iff] at h
  have hdeg0 : homDeg θ 0 γ 0 = (1 + θ) * (multiNorm γ : ℝ) := by
    simp [homDeg_apply, multiNorm_apply]
  have hmd0 : mixedDerivB B 0 γ 0 u = partialXB B γ u := by
    ext z; simp [mixedDerivB_apply, partialVB_zero_idx]
  rw [hmd0, hdeg0] at h
  exact ⟨h.1.1, h.2⟩

private lemma foldr_append_zero_prefix_loc {B : BlockDrift d}
    (Diff : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → Prop)
    (Deriv : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → ℝ)
    (Ω : Set (KolmogorovGroup B.toCLM)) (ν : Fin d → ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) (l₂ : List (Fin d)) :
    ∀ l₁ : List (Fin d), (∀ j ∈ l₁, ν j = 0) →
      (l₁ ++ l₂).foldr (fun j f ↦ (Deriv j)^[ν j] f) u =
        l₂.foldr (fun j f ↦ (Deriv j)^[ν j] f) u ∧
      (LocalFoldDiffExists Diff Deriv Ω ν (l₁ ++ l₂) u ↔
        LocalFoldDiffExists Diff Deriv Ω ν l₂ u) := by
  intro l₁; induction l₁ with
  | nil => intro _; exact ⟨rfl, Iff.rfl⟩
  | cons a l₁ ih =>
    intro h0; have ha : ν a = 0 := h0 a (List.mem_cons_self ..)
    obtain ⟨hf, hi⟩ := ih fun j hj ↦ h0 j (List.mem_cons_of_mem _ hj)
    exact ⟨by simp only [List.cons_append, List.foldr_cons, ha, Function.iterate_zero, id_eq, hf],
      by simp only [List.cons_append, LocalFoldDiffExists, ha, Nat.not_lt_zero, false_implies,
        implies_true, and_true, hi]⟩

private lemma partialXB_eq_drop {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {k : ℕ} {ν : Fin d → ℕ} (h0 : ∀ p : Fin d, (p : ℕ) < k → ν p = 0)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    partialXB B ν u = ((List.finRange d).drop k).foldr (fun j f ↦ (XBiDeriv B j)^[ν j] f) u ∧
      (localPartialXExists B Ω ν u ↔
        LocalFoldDiffExists (XBiDifferentiableAt B) (XBiDeriv B) Ω ν
          ((List.finRange d).drop k) u) := by
  have hsplit : List.finRange d = (List.finRange d).take k ++ (List.finRange d).drop k :=
    (List.take_append_drop k (List.finRange d)).symm
  have htake0 : ∀ j ∈ (List.finRange d).take k, ν j = 0 := fun j hj ↦ by
    obtain ⟨m, hm, hmj⟩ := List.mem_take_iff_getElem.mp hj
    rw [List.getElem_finRange] at hmj
    have hm_val : (j : ℕ) = m := by rw [← hmj]; rfl
    exact h0 j (hm_val ▸ lt_of_lt_of_le hm (min_le_left _ _))
  have htr := foldr_append_zero_prefix_loc (XBiDifferentiableAt B) (XBiDeriv B) Ω ν u
    ((List.finRange d).drop k) ((List.finRange d).take k) htake0
  have hpx : partialXB B ν u = (List.finRange d).foldr (fun j f ↦ (XBiDeriv B j)^[ν j] f) u :=
    funext fun z ↦ partialXB_apply B ν u z
  rw [hpx, localPartialXExists]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hsplit]
    exact htr.1
  · conv_lhs => rw [hsplit]
    exact htr.2

/-- Extracting coordinate differentiability `XBiDifferentiableAt B i (partialXB B ν u)` and the
update identity when `ν p = 0` for all `p < i`. -/
theorem xBiDifferentiableAt_partialXB_of_eq_zero_lt {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {u : KolmogorovGroup B.toCLM → ℝ}
    {ν : Fin d → ℕ} {i : Fin d}
    (h0 : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → ν p = 0)
    (hex : localPartialXExists B Ω (Function.update ν i (ν i + 1)) u) :
    partialXB B (Function.update ν i (ν i + 1)) u = XBiDeriv B i (partialXB B ν u) ∧
      ∀ z ∈ Ω, XBiDifferentiableAt B i (partialXB B ν u) z := by
  let ν' := Function.update ν i (ν i + 1)
  have h0' : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → ν' p = 0 := fun p hp ↦ by
    simp [ν', Function.update_of_ne (Fin.ne_of_val_ne hp.ne), h0 p hp]
  have hdrop : (List.finRange d).drop (i : ℕ) = i :: (List.finRange d).drop ((i : ℕ) + 1) := by
    have hcons := (@List.cons_getElem_drop_succ _ (List.finRange d) (i : ℕ) (by simp)).symm
    have hget : (List.finRange d)[(i : ℕ)]'(by simp) = i := by rw [List.getElem_finRange]; rfl
    rwa [hget] at hcons
  let tail := (List.finRange d).drop ((i : ℕ) + 1)
  have hi_not : i ∉ tail := (List.nodup_cons.mp (hdrop ▸ (List.nodup_finRange d).drop)).1
  have htail_eq : tail.foldr (fun j f ↦ (XBiDeriv B j)^[ν j] f) u =
      tail.foldr (fun j f ↦ (XBiDeriv B j)^[ν' j] f) u := by
    suffices hs : ∀ l : List (Fin d), i ∉ l →
        l.foldr (fun j f ↦ (XBiDeriv B j)^[ν j] f) u =
        l.foldr (fun j f ↦ (XBiDeriv B j)^[ν' j] f) u from hs tail hi_not
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hna; have hai : a ≠ i := fun h ↦ hna (h ▸ List.mem_cons_self ..)
      simp only [List.foldr_cons, ν', Function.update_of_ne hai,
        ih fun h ↦ hna (List.mem_cons_of_mem _ h)]
  have hp_ν := partialXB_eq_drop (Ω := Ω) h0 u
  have hp_ν' := partialXB_eq_drop (Ω := Ω) h0' u
  have hfold_ν : partialXB B ν u =
      (XBiDeriv B i)^[ν i] (tail.foldr (fun j f ↦ (XBiDeriv B j)^[ν' j] f) u) := by
    rw [hp_ν.1, hdrop, List.foldr_cons, htail_eq]
  have hν'i : ν' i = ν i + 1 := Function.update_self ..
  have hfold_ν' : partialXB B ν' u = XBiDeriv B i (partialXB B ν u) := by
    rw [hp_ν'.1, hdrop, List.foldr_cons, hν'i, Function.iterate_succ_apply', hfold_ν]
  have hfd := hp_ν'.2.mp hex
  rw [hdrop, LocalFoldDiffExists] at hfd
  refine ⟨hfold_ν', fun z hz ↦ ?_⟩
  have h1 := hfd.2 (ν i) (by simp [hν'i]) z hz
  rwa [← hfold_ν] at h1

private lemma localFoldDiffExists_of_step_norm {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)}
    {Diff : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → Prop}
    {Deriv : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → ℝ}
    {θ α step : ℝ} (hstep_pos : 0 < step)
    (N : Set (KolmogorovGroup B.toCLM) → ℝ → (KolmogorovGroup B.toCLM → ℝ) → ℝ)
    (hstep : ∀ δ : ℝ, step < δ → δ ≤ α → ∃ C_δ ≥ (1 : ℝ),
      ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i, ∀ z ∈ Ω, Diff i f z) ∧
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - step) (Deriv i f)) ∧
        (∀ i : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          N K (δ - step) (Deriv i f) ≤ C_δ * N K δ f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → step * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      ∃ C_l ≥ (1 : ℝ),
        LocalFoldDiffExists Diff Deriv Ω idx l u ∧
          InLocalIntrinsicHolder B Ω θ (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
            (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
            N K (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
              (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ≤ C_l * N K α u := by
  intro l; induction l with
  | nil =>
    intro _ _
    simp only [LocalFoldDiffExists, List.toFinset_nil, Finset.sum_empty, mul_zero, sub_zero,
      List.foldr_nil]
    exact ⟨1, le_rfl, trivial, hu, fun K _ _ _ ↦ by rw [one_mul]⟩
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : step * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ step * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨C_l, hCl_ge1, hfd, hreg0, hnorm0⟩ := ih hnd.2 hlt'
    let f₀ := l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u
    let δ₀ := α - step * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hstep_i : ∀ r : ℕ, r ≤ idx i → ∃ C_r ≥ (1 : ℝ),
        (∀ m < r, ∀ z ∈ Ω, Diff i ((Deriv i)^[m] f₀) z) ∧
        InLocalIntrinsicHolder B Ω θ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          N K (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ≤ C_r * N K α u := by
      intro r; induction r with
      | zero =>
        intro _
        exact ⟨C_l, hCl_ge1, fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
          by simpa [δ₀, f₀] using hreg0,
          fun K hK hKne hKΩ ↦ by simpa [δ₀, f₀] using hnorm0 K hK hKne hKΩ⟩
      | succ r ihr =>
        intro hr; obtain ⟨C_r, hCr_ge1, hm, hreg_r, hnorm_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : step < δ₀ - step * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        have hle_α : δ₀ - step * (r : ℝ) ≤ α := by
          have : 0 ≤ step * (∑ j ∈ l.toFinset, (idx j : ℝ)) :=
            mul_nonneg hstep_pos.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          have : 0 ≤ step * (r : ℝ) := by positivity
          dsimp [δ₀]; linarith
        obtain ⟨C_δ, hCδ_ge1, hspec⟩ := hstep (δ₀ - step * (r : ℝ)) hgt hle_α
        obtain ⟨hd_r, hreg_n, hnorm_n⟩ := hspec hreg_r
        have heq_sub : δ₀ - step * (r : ℝ) - step = δ₀ - step * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        refine ⟨C_δ * C_r, one_le_mul_of_one_le_of_one_le hCδ_ge1 hCr_ge1,
          fun m hmlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hmlt).elim (hm m) (fun h ↦ h ▸ hd_r i),
          ?_, fun K hK hKne hKΩ ↦ ?_⟩
        · rw [Function.iterate_succ_apply', ← heq_sub]; exact hreg_n i
        · rw [Function.iterate_succ_apply', ← heq_sub]
          calc N K (δ₀ - step * (r : ℝ) - step) (Deriv i ((Deriv i)^[r] f₀))
            _ ≤ C_δ * N K (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) := hnorm_n i K hK hKne hKΩ
            _ ≤ C_δ * (C_r * N K α u) :=
              mul_le_mul_of_nonneg_left (hnorm_r K hK hKne hKΩ) (by linarith)
            _ = C_δ * C_r * N K α u := by ring
    obtain ⟨C_tot, hCtot, hdiff_i, hreg_f, hnorm_f⟩ := hstep_i (idx i) le_rfl
    have heq_tot :
        δ₀ - step * (idx i : ℝ) = α - step * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    rw [List.foldr_cons, ← heq_tot]
    exact ⟨C_tot, hCtot, ⟨hfd, hdiff_i⟩, hreg_f, hnorm_f⟩

/-- Local spatial partial-derivative induction helper with inhomogeneous-norm bound independent
of `u` and compact `K ⊆ Ω`. -/
theorem localPartialXExists_of_step {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ)
    (hstep : ∀ δ : ℝ, 1 + θ < δ → δ ≤ α → ∃ C_δ ≥ (1 : ℝ),
      ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i, ∀ z ∈ Ω, XBiDifferentiableAt B i f z) ∧
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
        (∀ i : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
            C_δ * localInhomogeneousNorm B Ω K θ δ f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    {γ : Fin d → ℕ} (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) :
    ∃ C_γ ≥ (1 : ℝ),
      localPartialXExists B Ω γ u ∧
        InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
            C_γ * localInhomogeneousNorm B Ω K θ α u := by
  have hmain := localFoldDiffExists_of_step_norm (by linarith : 0 < 1 + θ)
    (fun K δ f ↦ localInhomogeneousNorm B Ω K θ δ f) hstep hu γ (List.finRange d)
    (List.nodup_finRange d) (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ)
  have hpx : partialXB B γ u =
      (List.finRange d).foldr (fun i f ↦ (XBiDeriv B i)^[γ i] f) u :=
    funext fun z ↦ partialXB_apply B γ u z
  rw [localPartialXExists, hpx]
  simpa [multiNorm_apply, List.toFinset_finRange] using hmain

/-- Local spatial partial-derivative induction helper with homogeneous seminorm constant `1`
(used for the Galilean block drift). -/
theorem localPartialXExists_of_step_seminorm {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ)
    (hstep : ∀ {f : KolmogorovGroup B.toCLM → ℝ} {δ : ℝ}, 1 + θ < δ → δ ≤ α →
      InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i, ∀ z ∈ Ω, XBiDifferentiableAt B i f z) ∧
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
        (∀ K, ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
          localIntrinsicHolderSeminorm B Ω K θ δ f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    {γ : Fin d → ℕ} (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) :
    localPartialXExists B Ω γ u ∧
      InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
      ∀ K, localIntrinsicHolderSeminorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ))
          (partialXB B γ u) ≤
        localIntrinsicHolderSeminorm B Ω K θ α u := by
  have hmain := localFoldDiffExists_of_step (B := B) (Ω := Ω) (θ := θ)
    (Deriv := XBiDeriv B) (Diff := XBiDifferentiableAt B)
    (by linarith : 0 < 1 + θ) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ le_rfl)
    (fun {f δ} h1 h2 hf ↦
      ⟨(hstep h1 h2 hf).1, (hstep h1 h2 hf).2.1, (hstep h1 h2 hf).2.2, fun _ ↦ by simp⟩)
    hu γ (List.finRange d) (List.nodup_finRange d)
    (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ)
  have hpx : partialXB B γ u =
      (List.finRange d).foldr (fun i f ↦ (XBiDeriv B i)^[γ i] f) u :=
    funext fun z ↦ partialXB_apply B γ u z
  have hnorm_sum : (multiNorm γ : ℝ) = ∑ j ∈ (List.finRange d).toFinset, (γ j : ℝ) := by
    simp [multiNorm_apply, List.toFinset_finRange]
  rw [localPartialXExists, hpx, hnorm_sum]
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1⟩

end Papers.arxiv_2309_16350
