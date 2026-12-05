module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.OMinimalKL

import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2307_15596.TameClosure

/-!
# Polynomially Bounded O-Minimal Power-Law Kurdyka–Łojasiewicz Theorem

Formalization of the power-law KL theorem in arbitrary polynomially bounded o-minimal
structures (underlying `Remarks 2.14–2.15` and `Remark 3.23` for globally subanalytic `ℝ_an`
functionals) for `arXiv:2307.15596v1` ("Inexact Proximal Methods for Weakly Convex Functions" by
Pham Duy Khanh, Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal_of_isPolynomiallyBounded`:
  every `D`-definable functional in a polynomially bounded o-minimal structure `D` satisfies the
  power-law subdifferential KL inequality `SatisfiesSubdiffKLOn φ U (φ x₀).toReal η
  (TauCeti.lojasiewiczProfile c θ)` near every point `x₀`, with `0 < c` and `θ ∈ [0, 1)`.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set Real.OMinimalStructure
open scoped Topology

section OMinimalKLSection

private lemma isDefinableFun_l1Norm {D : Real.OMinimalStructure} (n : ℕ) :
    D.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ ∑ i : Fin n, |v i|) := by
  have hsum : ∀ s : Finset (Fin n),
      D.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ ∑ i ∈ s, |v i|) := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty => simpa using IsDefinableFun.const (IsDefinable.univ D n) 0
    | insert a s ha ih =>
      exact ((IsDefinableFun.proj (IsDefinable.univ D n) a).abs.add ih).congr fun v _ ↦ by
        simp [Finset.sum_insert ha]
  exact hsum Finset.univ

private lemma isEventuallyDefinableFun_inv {D : Real.OMinimalStructure} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ f (u 0))) :
    D.IsEventuallyDefinableFun (fun u ↦ f u⁻¹) := by
  let U : Set (Fin 1 → ℝ) := {u | δ₀⁻¹ < u 0}
  have hU : D.IsDefinable U := IsDefinable.const_lt_coord D δ₀⁻¹ 0
  have hinv : D.IsDefinableMap U (fun u : Fin 1 → ℝ ↦ ![(u 0)⁻¹]) :=
    ⟨hU, fun i ↦ by
      fin_cases i; exact (IsDefinableFun.proj hU 0).inv fun _ hu ↦ ((inv_pos.2 hδ₀).trans hu).ne'⟩
  refine ⟨δ₀⁻¹, hf.comp_map hinv fun _ hu ↦ ?_⟩
  have hpos : (0 : ℝ) < _ := (inv_pos.2 hδ₀).trans hu
  exact ⟨inv_pos.2 hpos, (inv_lt_comm₀ hpos hδ₀).2 hu⟩

private lemma exists_Ioo_subset_or_disjoint_of_fupi {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    ∃ δ > (0 : ℝ), Set.Ioo 0 δ ⊆ S ∨ Set.Ioo 0 δ ∩ S = ∅ := by
  obtain ⟨δ, hδ, hsub | hdisj⟩ := hS.exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
  · exact ⟨δ, hδ.1, Or.inl hsub⟩
  · exact ⟨δ, hδ.1, Or.inr hdisj.inter_eq⟩

private lemma eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun
    {D : Real.OMinimalStructure} {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) :
    (∀ᶠ u in atTop, f u = 0) ∨ (∀ᶠ u in atTop, f u ≠ 0) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1
  have hM : 0 < M := by positivity
  let U : Set (Fin 1 → ℝ) := {t | 0 < t 0 ∧ t 0 < M⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 M⁻¹)
  have hf_inv : D.IsDefinableFun U (fun t ↦ f (t 0)⁻¹) :=
    ha.comp_map (f := fun t : Fin 1 → ℝ ↦ ![(t 0)⁻¹])
      ⟨hU, fun i ↦ by fin_cases i; exact (IsDefinableFun.proj hU 0).inv fun _ h ↦ h.1.ne'⟩
      fun _ ht ↦ ((le_max_left a 0).trans_lt (lt_add_one _)).trans ((lt_inv_comm₀ ht.1 hM).mp ht.2)
  have hZ : D.IsDefinable {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0} :=
    IsDefinable.eq_fun hf_inv (IsDefinableFun.const hU 0)
  obtain ⟨δ, hδ, hsub | hdisj⟩ :=
    exists_Ioo_subset_or_disjoint_of_fupi hZ.isFiniteUnionOfPointsAndIntervals_fin_one
  · left; refine (eventually_gt_atTop δ⁻¹).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := (inv_pos.2 hδ).trans hu
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero, inv_inv] using
      (hsub ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ).2 hu⟩).2
  · right; refine (eventually_gt_atTop (max M δ⁻¹)).mono fun u hu h0 ↦ ?_
    have huM : M < u := (le_max_left _ _).trans_lt hu
    have hu_pos : 0 < u := hM.trans huM
    have hmem : u⁻¹ ∈ Set.Ioo 0 δ ∩ {t : ℝ | ![t] ∈ {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0}} :=
      ⟨⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ).2 ((le_max_right _ _).trans_lt hu)⟩,
        ⟨inv_pos.2 hu_pos, inv_strictAnti₀ hM huM⟩, by simpa using h0⟩
    rw [hdisj] at hmem; exact hmem

private lemma tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun
    {D : Real.OMinimalStructure} (hpoly : D.IsPolynomiallyBounded)
    {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) (hbdd : ∃ M : ℝ, ∀ᶠ u in atTop, |f u| ≤ M) :
    ∃ a > (0 : ℝ), (∀ u > a, DifferentiableAt ℝ f u) ∧
      Tendsto (fun u ↦ u * deriv f u) atTop (𝓝 0) := by
  rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hf with hzero | hne
  · obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hzero
    let a : ℝ := max a₀ 0 + 1
    have hda (u : ℝ) (hu : u > a) : HasDerivAt f 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        exact ha₀ v (by rw [mem_Ioi] at hv; dsimp [a] at hv; linarith [le_max_left a₀ 0]))
    exact ⟨a, by positivity, fun u hu ↦ (hda u hu).differentiableAt,
      tendsto_const_nhds.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hda u hu).deriv, mul_zero])⟩
  · obtain ⟨a, ha_pos, f', _, hf'_deriv, e, ⟨c, ⟨_, hc_ne, hpow, _, hlog⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded hpoly hf hne
    have he_le : e ≤ 0 := by
      by_contra! he_pos
      obtain ⟨M, hM⟩ := hbdd; have hc_half : 0 < |c| / 2 := half_pos (abs_pos.2 hc_ne)
      obtain ⟨u, hu_pos, h1, h2, h3⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        ((hpow.abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.2 hc_ne)))).and
        (((tendsto_rpow_atTop he_pos).eventually
          (eventually_gt_atTop ((|M| + 1) / (|c| / 2)))).and hM))).exists
      have hfu : |f u| = |f u * u ^ (-e)| * u ^ e := by
        rw [abs_mul, mul_assoc, abs_of_pos (Real.rpow_pos_of_pos hu_pos (-e)),
          ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hmul := mul_lt_mul'' h1 h2 hc_half.le (by positivity)
      rw [mul_div_cancel₀ _ hc_half.ne'] at hmul; linarith [le_abs_self M]
    have hlim_u : Tendsto (fun u ↦ u * f' u) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le he_le with rfl | he_neg
      · have hmul := hlog.mul (by simpa using hpow : Tendsto f atTop (𝓝 c))
        rw [zero_mul] at hmul; exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
      · have hf_lim : Tendsto f atTop (𝓝 0) := by
          have hprod := hpow.mul
            (by simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.2 he_neg))
          rw [mul_zero] at hprod
          exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
            rw [mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, mul_one])
        have hmul := hlog.mul hf_lim; rw [mul_zero] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
    exact ⟨a, ha_pos, fun u hu ↦ (hf'_deriv u hu).differentiableAt,
      hlim_u.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hf'_deriv u hu).deriv])⟩

private lemma tendsto_mul_deriv_nhdsGT_zero_of_bounded {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {γ : ℝ → ℝ}
    (hγ_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0)))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 δ₀, |γ t| ≤ M) :
    ∃ δ₁ ∈ Set.Ioo 0 δ₀, (∀ t ∈ Set.Ioo 0 δ₁, DifferentiableAt ℝ γ t) ∧
      Tendsto (fun t ↦ t * deriv γ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨a, ha_pos, hdiff_f, hlim_f⟩ := tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun
    hpoly (isEventuallyDefinableFun_inv hδ₀ hγ_def) ⟨M, (eventually_gt_atTop δ₀⁻¹).mono fun u hu ↦
      hM u⁻¹ ⟨inv_pos.2 ((inv_pos.2 hδ₀).trans hu),
        (inv_lt_comm₀ ((inv_pos.2 hδ₀).trans hu) hδ₀).2 hu⟩⟩
  let δ₁ : ℝ := min (δ₀ / 2) (a⁻¹ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos (inv_pos.2 ha_pos))
  have hδ₁_lt : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁_inv : δ₁ < a⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.2 ha_pos))
  have hchain (t : ℝ) (ht : t ∈ Set.Ioo 0 δ₁) :
      HasDerivAt γ (deriv (fun u ↦ γ u⁻¹) t⁻¹ * (-(t ^ 2)⁻¹)) t := by
    refine ((hdiff_f t⁻¹ ((lt_inv_comm₀ ha_pos ht.1).2 (ht.2.trans hδ₁_inv))).hasDerivAt.comp t
      (hasDerivAt_inv ht.1.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with r hr; simp [Function.comp_apply]
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun t ht ↦ (hchain t ht).differentiableAt, ?_⟩
  have hneg : Tendsto (fun t : ℝ ↦ -(t⁻¹ * deriv (fun u ↦ γ u⁻¹) t⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (hlim_f.comp tendsto_inv_nhdsGT_zero).neg
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
  rw [(hchain t ht).deriv]; field_simp [ht.1.ne']

private lemma shift_satisfiesSubdiffKLOn_iff {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {U : Set (Fin n → ℝ)} {c_star η : ℝ} {ψ : ℝ → ℝ} :
    VariationalAnalysis.SatisfiesSubdiffKLOn (fun x ↦ φ x + ((-c_star : ℝ) : EReal)) U 0 η ψ ↔
      VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η ψ := by
  have hsub (x : Fin n → ℝ) : VariationalAnalysis.limitingSubdiff
      (fun y ↦ φ y + ((-c_star : ℝ) : EReal)) x = VariationalAnalysis.limitingSubdiff φ x := by
    ext ξ; rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt contDiffAt_const,
      fderiv_const_apply, sub_zero]
  have hb (x : Fin n → ℝ) : φ x + ((-c_star : ℝ) : EReal) ≠ ⊥ ↔ φ x ≠ ⊥ := by
    induction φ x <;> simp
  have ht (x : Fin n → ℝ) : φ x + ((-c_star : ℝ) : EReal) ≠ ⊤ ↔ φ x ≠ ⊤ := by
    induction φ x <;> simp
  have hr (x : Fin n → ℝ) (hbx : φ x ≠ ⊥) (htx : φ x ≠ ⊤) :
      (φ x + ((-c_star : ℝ) : EReal)).toReal = (φ x).toReal - c_star := by
    conv_lhs => rw [← EReal.coe_toReal htx hbx, ← EReal.coe_add, EReal.toReal_coe]
    ring
  simp only [VariationalAnalysis.satisfiesSubdiffKLOn_iff, hsub, hb, ht, zero_add, sub_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    forall_congr' fun hbx ↦ forall_congr' fun htx ↦ ?_
  rw [hr x hbx htx, show ((φ x).toReal - c_star ∈ Set.Ioo 0 η) ↔
    (φ x).toReal ∈ Set.Ioo c_star (c_star + η) from
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]

private lemma isDefinable_subdiff_level_fiber {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : VariationalAnalysis.IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
      φ (splitLeft (splitRight w)) = (w 0 : EReal) ∧
      coordDual (splitRight (splitRight w)) ∈
        VariationalAnalysis.frechetSubdiff φ (splitLeft (splitRight w))} := by
  have h1 : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | 0 < w 0} := IsDefinable.const_lt_coord D 0 0
  have h2 : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | dist (splitLeft (splitRight w)) x₀ ≤ 1} := by
    refine ((isDefinable_pi_Icc D (fun i ↦ x₀ i - 1) (fun i ↦ x₀ i + 1)).preimage_coord
      (fun i : Fin n ↦ Fin.natAdd 1 (Fin.castAdd n i))).of_eq (Set.ext fun w ↦ ?_)
    simp only [mem_ofPred_eq, mem_univ_pi, mem_Icc, Function.comp_apply,
      dist_pi_le_iff zero_le_one, Real.dist_eq, abs_le]
    exact forall_congr' fun i ↦ by
      change (x₀ i - 1 ≤ w _ ∧ w _ ≤ x₀ i + 1) ↔ (-1 ≤ w _ - x₀ i ∧ w _ - x₀ i ≤ 1)
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let σφ : Fin (n + 1) → Fin (1 + (n + n)) :=
    Fin.lastCases 0 (fun i ↦ Fin.natAdd 1 (Fin.castAdd n i))
  have h3 : D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | φ (splitLeft (splitRight w)) = (w 0 : EReal)} :=
    (hφ.2.preimage_coord σφ).of_eq (Set.ext fun w ↦ by
      have hinit : Fin.init (w ∘ σφ) = splitLeft (splitRight w) := funext fun i ↦ by
        simp only [Fin.init, Function.comp_apply, σφ, Fin.lastCases_castSucc]; rfl
      change (φ (Fin.init (w ∘ σφ)) = ((w ∘ σφ) (Fin.last n) : EReal)) ↔ _
      rw [hinit]; simp [σφ])
  have h4 := (isDefinable_frechetSubdiff_graph hφ).preimage_splitRight (p := 1)
  exact ((h1.inter h2).inter (h3.inter h4)).of_eq (by ext w; simp [mem_inter_iff]; tauto)

private lemma exists_skolem_of_fiber_inf {D : Real.OMinimalStructure} {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + (n + n)) → ℝ)} {g : ℝ → ℝ}
    (hA : D.IsDefinable A)
    (hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)))
    (hex : ∀ t ∈ Set.Ioo 0 δ₀, ∃ z : Fin (n + n) → ℝ,
      Fin.append ![t] z ∈ A ∧ ∑ i : Fin n, |splitRight z i| ≤ 2 * g t + t) :
    ∃ s : (Fin 1 → ℝ) → (Fin (n + n) → ℝ), D.IsDefinableMap Set.univ s ∧
      ∀ t ∈ Set.Ioo 0 δ₀, Fin.append ![t] (s ![t]) ∈ A ∧
        ∑ i : Fin n, |splitRight (s ![t]) i| ≤ 2 * g t + t := by
  let W₁ : Set (Fin (1 + (n + n)) → ℝ) := {w | 0 < w 0 ∧ w 0 < δ₀}
  have hW₁ : D.IsDefinable W₁ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  have hl1_W : D.IsDefinableFun W₁ (fun w ↦ ∑ i : Fin n, |splitRight (splitRight w) i|) :=
    (isDefinableFun_l1Norm (D := D) n).comp_map
      ⟨hW₁, fun i ↦ IsDefinableFun.proj hW₁ (Fin.natAdd 1 (Fin.natAdd n i))⟩ (fun _ _ ↦ trivial)
  have hg_W : D.IsDefinableFun W₁ (fun w ↦ g (w 0)) :=
    hg_def.comp_map (f := fun w : Fin (1 + (n + n)) → ℝ ↦ ![w 0])
      ⟨hW₁, fun i ↦ by fin_cases i; exact IsDefinableFun.proj hW₁ 0⟩ (fun _ hw ↦ hw)
  have hrhs_W : D.IsDefinableFun W₁ (fun w ↦ 2 * g (w 0) + w 0) :=
    ((IsDefinableFun.const hW₁ 2).mul hg_W).add (IsDefinableFun.proj hW₁ 0)
  have hB : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | w 0 ∈ Set.Ioo 0 δ₀ ∧ w ∈ A ∧
      ∑ i : Fin n, |splitRight (splitRight w) i| ≤ 2 * g (w 0) + w 0} :=
    (hA.inter (IsDefinable.le_fun hl1_W hrhs_W)).of_eq (by
      ext w; simp only [W₁, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; tauto)
  obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem (p := 1) (m := n + n) hB
  refine ⟨s, hs_map, fun t ht ↦ ?_⟩
  obtain ⟨z, hzA, hzle⟩ := hex t ht
  have hsel := hs_sel ![t] ⟨z, ht, hzA, by
    rw [show Fin.append ![t] z 0 = t from rfl, splitRight_append]; exact hzle⟩
  exact ⟨hsel.2.1, by
    simpa only [splitRight_append, show Fin.append ![t] (s ![t]) 0 = t from rfl] using hsel.2.2⟩

private lemma exists_lojasiewiczProfile_subdiffKL_of_zero {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : VariationalAnalysis.IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn φ U 0 η (TauCeti.lojasiewiczProfile c θ) := by
  let A : Set (Fin (1 + (n + n)) → ℝ) :=
    {w | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
      φ (splitLeft (splitRight w)) = (w 0 : EReal) ∧
      coordDual (splitRight (splitRight w)) ∈
        VariationalAnalysis.frechetSubdiff φ (splitLeft (splitRight w))}
  have hA_def : D.IsDefinable A := isDefinable_subdiff_level_fiber hφ x₀
  obtain ⟨δ₀, hδ₀, hsub | hdisj⟩ := exists_Ioo_subset_or_disjoint_of_fupi
    hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one
  · let l1Fun : (Fin (1 + (n + n)) → ℝ) → ℝ := fun w ↦ ∑ i : Fin n, |splitRight (splitRight w) i|
    have hl1_def : D.IsDefinableFun Set.univ l1Fun :=
      (isDefinableFun_l1Norm (D := D) n).comp_map
        ⟨IsDefinable.univ D _, fun i ↦
          IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 1 (Fin.natAdd n i))⟩
        (fun _ _ ↦ trivial)
    let f_inf : (Fin 1 → ℝ) → EReal := fun u ↦
      ⨅ z : {z : Fin (n + n) → ℝ // Fin.append u z ∈ A}, (l1Fun (Fin.append u z.1) : EReal)
    have hf_nonneg (u : Fin 1 → ℝ) : (0 : EReal) ≤ f_inf u := le_iInf fun _ ↦
      EReal.coe_nonneg.2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hf_inf : VariationalAnalysis.IsDefinableEReal D f_inf :=
      isDefinableEReal_marginal_inf hA_def (VariationalAnalysis.isDefinableEReal_coe hl1_def)
        fun u hbot ↦ by
          have h0 := hf_nonneg u; dsimp only [f_inf] at h0; rw [hbot] at h0
          exact absurd h0 (by decide)
    let g : ℝ → ℝ := fun t ↦ (f_inf ![t]).toReal
    have hg_fin (t : ℝ) (ht : t ∈ Set.Ioo 0 δ₀) : f_inf ![t] = (g t : EReal) := by
      obtain ⟨z₀, hz₀⟩ := hsub ht
      have htop : f_inf ![t] ≠ ⊤ := ne_of_lt ((iInf_le (fun z : {z // Fin.append ![t] z ∈ A} ↦
        (l1Fun (Fin.append ![t] z.1) : EReal)) ⟨z₀, hz₀⟩).trans_lt (EReal.coe_lt_top _))
      exact (EReal.coe_toReal htop (hf_inf.1 ![t])).symm
    have hg_nn (t : ℝ) (ht : t ∈ Set.Ioo 0 δ₀) : 0 ≤ g t :=
      EReal.coe_nonneg.1 (hg_fin t ht ▸ hf_nonneg ![t])
    have hg_le (t : ℝ) (ht : t ∈ Set.Ioo 0 δ₀) (z : Fin (n + n) → ℝ)
        (hz : Fin.append ![t] z ∈ A) : g t ≤ ∑ i : Fin n, |splitRight z i| := by
      have hle := iInf_le (fun z' : {z' // Fin.append ![t] z' ∈ A} ↦
        (l1Fun (Fin.append ![t] z'.1) : EReal)) ⟨z, hz⟩
      change f_inf ![t] ≤ ((l1Fun (Fin.append ![t] z) : ℝ) : EReal) at hle
      rw [hg_fin t ht, show l1Fun (Fin.append ![t] z) = ∑ i, |splitRight z i| by simp [l1Fun]]
        at hle
      exact EReal.coe_le_coe_iff.1 hle
    let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
    have hU₀ : D.IsDefinable U₀ :=
      (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
    have hg_def : D.IsDefinableFun U₀ (fun u ↦ g (u 0)) := by
      refine ((hU₀.preimage_coord Fin.castSucc).inter hf_inf.2).of_eq (Set.ext fun z ↦ ?_)
      simp only [mem_inter_iff, mem_ofPred_eq]
      refine and_congr_right fun hzU ↦ ?_
      have hu : Fin.init z = ![Fin.init z 0] := funext fun i ↦ by fin_cases i; rfl
      rw [show f_inf (Fin.init z) = (g (Fin.init z 0) : EReal) from hu ▸ hg_fin _ hzU]
      exact ⟨fun h ↦ (EReal.coe_eq_coe_iff.1 h).symm, fun h ↦ EReal.coe_eq_coe_iff.2 h.symm⟩
    obtain ⟨s, hs_map, hs_sel⟩ := exists_skolem_of_fiber_inf hA_def hg_def fun t ht ↦ by
      have hlt : f_inf ![t] < ((2 * g t + t : ℝ) : EReal) := by
        rw [hg_fin t ht, EReal.coe_lt_coe_iff]; linarith [hg_nn t ht, ht.1]
      obtain ⟨⟨z, hzA⟩, hzlt⟩ := iInf_lt_iff.1 hlt
      exact ⟨z, hzA, by simpa [l1Fun] using (EReal.coe_lt_coe_iff.1 hzlt).le⟩
    let γ : ℝ → Fin n → ℝ := fun t ↦ splitLeft (s ![t])
    let v : ℝ → Fin n → ℝ := fun t ↦ splitRight (s ![t])
    have hγ_coord (i : Fin n) : ∃ δi ∈ Set.Ioo 0 δ₀,
        (∀ t ∈ Set.Ioo 0 δi, DifferentiableAt ℝ (fun r ↦ γ r i) t) ∧
        Tendsto (fun t ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) := by
      have hdef_i : D.IsDefinableFun U₀ (fun u ↦ γ (u 0) i) :=
        ((hs_map.2 (Fin.castAdd n i)).mono hU₀ (subset_univ _)).congr fun u _ ↦ by
          have hu : ![u 0] = u := by ext j; fin_cases j; rfl
          dsimp [γ]; rw [hu]; rfl
      refine tendsto_mul_deriv_nhdsGT_zero_of_bounded hpoly hδ₀ hdef_i ⟨|x₀ i| + 1, fun t ht ↦ ?_⟩
      have hi : |γ t i - x₀ i| ≤ 1 := by
        have hd : dist (γ t) x₀ ≤ 1 := by simpa [γ] using (hs_sel t ht).1.2.1
        simpa [Real.dist_eq] using (dist_pi_le_iff zero_le_one).1 hd i
      linarith [abs_sub_abs_le_abs_sub (γ t i) (x₀ i)]
    choose δc hδc_mem hδc_diff hδc_lim using hγ_coord
    let δ₂ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty
      then Finset.univ.inf' h δc else δ₀ / 2
    have hδ₂_pos : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1
      · exact half_pos hδ₀
    have hδ₂_le (i : Fin n) : δ₂ ≤ δc i := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [δ₂, hne, ↓reduceDIte]; exact Finset.inf'_le δc (Finset.mem_univ i)
    have hδ₂_lt : δ₂ < δ₀ := by
      dsimp [δ₂]; split_ifs with h
      · obtain ⟨i, hi⟩ := h; exact (Finset.inf'_le δc hi).trans_lt (hδc_mem i).2
      · exact half_lt_self hδ₀
    have hcurve_ineq (t : ℝ) (ht : t ∈ Set.Ioo 0 δ₂) : 1 ≤ (2 * g t + t) * ‖deriv γ t‖ := by
      have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans hδ₂_lt⟩
      have hγ_deriv : HasDerivAt γ (fun i ↦ deriv (fun r ↦ γ r i) t) t :=
        hasDerivAt_pi.2 fun i ↦ (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt
      have hξ_mem : coordDual (v t) ∈ VariationalAnalysis.frechetSubdiff φ (γ t) := by
        simpa [γ, v] using (hs_sel t ht₀).1.2.2.2
      have hφγ (r : ℝ) (hr : r ∈ Set.Ioo 0 δ₀) : φ (γ r) = (r : EReal) := by
        simpa [γ, show Fin.append ![r] (s ![r]) 0 = r from rfl] using (hs_sel r hr).1.2.2.1
      have h1_le : 1 ≤ coordDual (v t) (deriv γ t) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let ξ := coordDual (v t); let ε' : ℝ := ε / (‖deriv γ t‖ + 1)
        have hε' : 0 < ε' := div_pos hε (by positivity)
        have hev1 : ∀ᶠ r in 𝓝 t,
            ((t + ξ (γ r - γ t) - ε' * ‖γ r - γ t‖ : ℝ) : EReal) ≤ φ (γ r) := by
          have hsub' := hξ_mem.2.2 ε' hε'; rw [hφγ t ht₀, EReal.toReal_coe] at hsub'
          exact hγ_deriv.continuousAt.eventually hsub'
        have hev2 : ∀ᶠ r in 𝓝[<] t, 1 ≤ ξ (slope γ t r) + ε' * ‖slope γ t r‖ := by
          filter_upwards [nhdsWithin_le_nhds hev1,
            nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀), self_mem_nhdsWithin] with r hr1 hr2 hrt
          rw [hφγ r hr2, EReal.coe_le_coe_iff] at hr1
          have htr : 0 < t - r := sub_pos.2 hrt
          have hsub_ineq : t - r ≤ ξ (γ t - γ r) + ε' * ‖γ t - γ r‖ := by
            have hneg : ξ (γ r - γ t) = -ξ (γ t - γ r) := by rw [← map_neg, neg_sub]
            rw [hneg, norm_sub_rev] at hr1; linarith
          have hdiv := div_le_div_of_nonneg_right hsub_ineq htr.le
          rw [div_self htr.ne', add_div] at hdiv
          have hsl : slope γ t r = (t - r)⁻¹ • (γ t - γ r) := by
            rw [slope_def_module, ← neg_sub t r, inv_neg, neg_smul, ← smul_neg, neg_sub]
          rwa [show ξ (γ t - γ r) / (t - r) = ξ (slope γ t r) by
              rw [hsl, map_smul, smul_eq_mul, div_eq_inv_mul],
            show ε' * ‖γ t - γ r‖ / (t - r) = ε' * ‖slope γ t r‖ by
              rw [hsl, norm_smul, Real.norm_of_nonneg (inv_pos.2 htr).le]; ring] at hdiv
        have hslope_lim : Tendsto (slope γ t) (𝓝[<] t) (𝓝 (deriv γ t)) :=
          (hasDerivAt_iff_tendsto_slope.1 (hγ_deriv.deriv ▸ hγ_deriv)).mono_left
            (nhdsWithin_mono t fun r (hr : r < t) ↦ ne_of_lt hr)
        have hlim_le := ge_of_tendsto (((ξ.continuous.tendsto _).comp hslope_lim).add
          (tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp hslope_lim))) hev2
        have hε'_bound : ε' * ‖deriv γ t‖ ≤ ε := by
          dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (deriv γ t)]
        linarith
      calc 1 ≤ coordDual (v t) (deriv γ t) := h1_le
        _ ≤ ‖coordDual (v t) (deriv γ t)‖ := Real.le_norm_self _
        _ ≤ ‖coordDual (v t)‖ * ‖deriv γ t‖ := (coordDual (v t)).le_opNorm _
        _ ≤ (2 * g t + t) * ‖deriv γ t‖ := mul_le_mul_of_nonneg_right
            (by rw [norm_coordDual]; exact (hs_sel t ht₀).2) (norm_nonneg _)
    have ht_deriv_lim : Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0) := by
      have hnorm := (continuous_norm.tendsto (0 : Fin n → ℝ)).comp
        (tendsto_pi_nhds.2 fun i ↦ by simpa using hδc_lim i)
      rw [norm_zero] at hnorm
      refine hnorm.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₂_pos) fun t ht ↦ ?_)
      have hdp : deriv γ t = fun i ↦ deriv (fun r ↦ γ r i) t :=
        (hasDerivAt_pi.2 fun i ↦ (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt).deriv
      change ‖t • (fun i ↦ deriv (fun r ↦ γ r i) t)‖ = t * ‖deriv γ t‖
      rw [hdp, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hG_def : D.IsEventuallyDefinableFun (fun u ↦ g u⁻¹) :=
      isEventuallyDefinableFun_inv hδ₀ hg_def
    rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hG_def with hG0 | hGne
    · exfalso
      have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ t * ‖deriv γ t‖ := by
        filter_upwards [Ioo_mem_nhdsGT hδ₂_pos,
          (tendsto_inv_nhdsGT_zero.eventually hG0).mono fun t ht ↦ by simpa using ht] with t ht hgt0
        have := hcurve_ineq t ht; rwa [hgt0, mul_zero, zero_add] at this
      exact absurd (ge_of_tendsto ht_deriv_lim hge1) (by norm_num)
    · obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne, hpow, _, _⟩, _⟩, _⟩ :=
        exists_unique_power_asymptotics_of_isPolynomiallyBounded hpoly hG_def hGne
      have hg_lim : Tendsto (fun t : ℝ ↦ g t * t ^ e) (𝓝[>] 0) (𝓝 c) :=
        (hpow.comp tendsto_inv_nhdsGT_zero).congr'
          (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
            dsimp; rw [inv_inv, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv])
      have hc_pos : 0 < c := lt_of_le_of_ne (ge_of_tendsto hg_lim <| by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
        exact mul_nonneg (hg_nn t ht) (Real.rpow_pos_of_pos ht.1 e).le) (Ne.symm hc_ne)
      let θ : ℝ := -e
      have hθ_lt : θ < 1 := by
        by_contra! hθ_ge
        have hgt_bdd : ∀ᶠ t in 𝓝[>] 0, g t ≤ (c + 1) * t := by
          filter_upwards [hg_lim.eventually (Iio_mem_nhds (lt_add_one c)),
            Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)] with t hlt ht
          have hexp : t ^ (θ - 1) ≤ 1 :=
            Real.rpow_le_one ht.1.le (ht.2.trans_le (min_le_right _ _)).le (sub_nonneg.2 hθ_ge)
          have hdiv : g t / t ≤ c + 1 := by
            rw [show g t / t = (g t * t ^ e) * t ^ (θ - 1) by
              rw [mul_assoc, ← Real.rpow_add ht.1, show e + (θ - 1) = -1 by dsimp [θ]; ring,
                Real.rpow_neg_one, div_eq_mul_inv]]
            exact (mul_le_mul_of_nonneg_left hexp (mul_nonneg (hg_nn t
              ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩) (Real.rpow_pos_of_pos ht.1 e).le)).trans
              (by linarith)
          rwa [div_le_iff₀ ht.1] at hdiv
        have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ (2 * (c + 1) + 1) * (t * ‖deriv γ t‖) := by
          filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hgt_bdd] with t ht hgt
          calc (1 : ℝ) ≤ (2 * g t + t) * ‖deriv γ t‖ := hcurve_ineq t ht
            _ ≤ ((2 * (c + 1) + 1) * t) * ‖deriv γ t‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ = (2 * (c + 1) + 1) * (t * ‖deriv γ t‖) := by ring
        exact absurd (ge_of_tendsto (by simpa using ht_deriv_lim.const_mul (2 * (c + 1) + 1)) hge1)
          (by norm_num)
      let θ₀ : ℝ := max θ 0
      have hθ₀_mem : θ₀ ∈ Set.Ico 0 1 := ⟨le_max_right _ _, max_lt hθ_lt zero_lt_one⟩
      obtain ⟨η₁, hη₁_pos, hη₁_bound⟩ := Metric.mem_nhdsWithin_iff.1
        ((hg_lim.eventually (Ioi_mem_nhds (half_lt_self hc_pos))).and
          (Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)))
      have hlb_all (t : ℝ) (ht : t ∈ Set.Ioo 0 η₁) : (c / 2) * t ^ θ₀ ≤ g t := by
        have hspec := hη₁_bound
          ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
        have hrpow_le : t ^ θ₀ ≤ t ^ θ := Real.rpow_le_rpow_of_exponent_ge ht.1
          (hspec.2.2.trans_le (min_le_right _ _)).le (le_max_left θ 0)
        have hmul := mul_le_mul_of_nonneg_right hspec.1.le (Real.rpow_pos_of_pos ht.1 θ).le
        rw [mul_assoc, ← Real.rpow_add ht.1, show e + θ = 0 by dsimp [θ]; ring,
          Real.rpow_zero, mul_one] at hmul
        exact (mul_le_mul_of_nonneg_left hrpow_le (half_pos hc_pos).le).trans hmul
      have hc'_pos : 0 < 2 / c := div_pos two_pos hc_pos
      refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity),
        η₁ / 2, 2 / c, θ₀, hc'_pos, hθ₀_mem,
        TauCeti.isDesingularizingOn_lojasiewiczProfile (half_pos hη₁_pos) hc'_pos hθ₀_mem,
        fun x hx _ _ hval ξ hξ ↦ ?_⟩
      rcases hξ with ⟨_, _, u, η_seq, hmem, hu, hφu, hη_lim⟩
      have hdist_ev : ∀ᶠ k in atTop, dist (u k) x₀ ≤ 1 :=
        (hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
          (Metric.mem_ball.1 hk).le.trans (by norm_num)
      have hval_ev : ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 η₁ :=
        hφu.eventually (isOpen_Ioo.mem_nhds ⟨hval.1, by linarith [hval.2, hη₁_pos]⟩)
      have hseq_le : ∀ᶠ k in atTop, (c / 2) * (φ (u k)).toReal ^ θ₀ ≤ ‖η_seq k‖ := by
        filter_upwards [hdist_ev, hval_ev] with k hk_dist hk_val
        let vk : Fin n → ℝ := fun i ↦ η_seq k (Pi.single i 1)
        have hvk : coordDual vk = η_seq k := coordDual_of_clm (η_seq k)
        have hmemA : Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) ∈ A :=
          ⟨hk_val.1, by simpa using hk_dist,
            by simpa [splitLeft_append, splitRight_append,
                show Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) 0 =
                  (φ (u k)).toReal from rfl] using
              (EReal.coe_toReal (hmem k).2.1 (hmem k).1).symm,
            by simpa [hvk] using hmem k⟩
        have hnorm_eq : ∑ i : Fin n, |splitRight (Fin.append (u k) vk) i| = ‖η_seq k‖ := by
          rw [splitRight_append, ← norm_coordDual, hvk]
        have hmem_ball : (φ (u k)).toReal ∈ Metric.ball 0 η₁ := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hk_val.1] using hk_val.2
        have hk_val0 : (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ :=
          ⟨hk_val.1, (hη₁_bound ⟨hmem_ball, hk_val.1⟩).2.2.trans_le (min_le_left _ _)⟩
        exact (hlb_all _ hk_val).trans (hnorm_eq ▸ hg_le _ hk_val0 (Fin.append (u k) vk) hmemA)
      have hlhs_lim : Tendsto (fun k ↦ (c / 2) * (φ (u k)).toReal ^ θ₀) atTop
          (𝓝 ((c / 2) * (φ x).toReal ^ θ₀)) := tendsto_const_nhds.mul
        (((Real.hasDerivAt_rpow_const (Or.inl hval.1.ne')).continuousAt.tendsto).comp hφu)
      have hξ_lb : (c / 2) * (φ x).toReal ^ θ₀ ≤ ‖ξ‖ :=
        le_of_tendsto_of_tendsto hlhs_lim ((continuous_norm.tendsto ξ).comp hη_lim) hseq_le
      rw [sub_zero, TauCeti.deriv_lojasiewiczProfile hθ₀_mem.2 hval.1]
      have hmul := mul_le_mul_of_nonneg_left hξ_lb
        (mul_pos hc'_pos (Real.rpow_pos_of_pos hval.1 (-θ₀))).le
      have hcancel : (2 / c) * (φ x).toReal ^ (-θ₀) * ((c / 2) * (φ x).toReal ^ θ₀) = 1 := by
        calc (2 / c) * (φ x).toReal ^ (-θ₀) * ((c / 2) * (φ x).toReal ^ θ₀)
            = ((2 / c) * (c / 2)) * ((φ x).toReal ^ (-θ₀) * (φ x).toReal ^ θ₀) := by ring
          _ = 1 := by rw [← Real.rpow_add hval.1, neg_add_cancel, Real.rpow_zero]; field_simp
      rwa [hcancel] at hmul
  · refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity),
      δ₀ / 2, 1, 0, one_pos, ⟨le_rfl, zero_lt_one⟩,
      TauCeti.isDesingularizingOn_lojasiewiczProfile (half_pos hδ₀) one_pos ⟨le_rfl, zero_lt_one⟩,
      fun x hx _ _ hval ξ hξ ↦ ?_⟩
    rcases hξ with ⟨_, _, u, η, hmem, hu, hφu, _⟩
    have hball_ev : ∀ᶠ k in atTop, dist (u k) x₀ ≤ 1 :=
      (hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
        (Metric.mem_ball.1 hk).le.trans (by norm_num)
    have hval_ev : ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ :=
      hφu.eventually (isOpen_Ioo.mem_nhds ⟨hval.1, hval.2.trans (by linarith)⟩)
    obtain ⟨k, hk_dist, hk_val⟩ := (hball_ev.and hval_ev).exists
    let vk : Fin n → ℝ := fun i ↦ η k (Pi.single i 1)
    have hvk : coordDual vk = η k := coordDual_of_clm (η k)
    have hk_T : (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ ∩
        {t : ℝ | ![t] ∈ {u | ∃ z : Fin (n + n) → ℝ, Fin.append u z ∈ A}} :=
      ⟨hk_val, Fin.append (u k) vk, hk_val.1, by simpa using hk_dist,
        by simpa [splitLeft_append, splitRight_append,
            show Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) 0 =
              (φ (u k)).toReal from rfl] using
          (EReal.coe_toReal (hmem k).2.1 (hmem k).1).symm,
        by simpa [hvk] using hmem k⟩
    rw [hdisj] at hk_T; exact False.elim hk_T

/-- **Polynomially Bounded O-Minimal Power-Law KL Theorem**: in any polynomially bounded
o-minimal structure `D` on `ℝ` (e.g., `Real.restrictedAnalyticOMinimalStructure` for globally
subanalytic functions), every `D`-definable extended-real functional satisfies the subdifferential
KL inequality near every point `x₀` with a power-law profile `TauCeti.lojasiewiczProfile c θ`
(`0 < c`, `θ ∈ [0, 1)`). -/
theorem exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal_of_isPolynomiallyBounded
    {D : Real.OMinimalStructure} (hpoly : D.IsPolynomiallyBounded) {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : VariationalAnalysis.IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn φ U (φ x₀).toReal η
        (TauCeti.lojasiewiczProfile c θ) := by
  have hshift := VariationalAnalysis.isDefinableEReal_add hφ
    (VariationalAnalysis.isDefinableEReal_const D (-(φ x₀).toReal))
  obtain ⟨U, hU, η, c, θ, hc, hθ, hkl⟩ :=
    exists_lojasiewiczProfile_subdiffKL_of_zero hpoly hshift x₀
  exact ⟨U, hU, η, c, θ, hc, hθ, shift_satisfiesSubdiffKLOn_iff.1 hkl⟩

end OMinimalKLSection

end Papers.arxiv_2307_15596
