module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08449.ConjugationDHR
public import Papers.arxiv_2306_08449.LatticeAlgebra

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinite-Dimensional Lattice Net and Non-Degenerate Sector Witnesses

Constructs the genuine infinite-dimensional observable net `latticeNet` over `OpenBall3` on
`LatticeHilbert`, proves `latticeNet.HasNonTrivialLocalAlgebras` via single-site projections and a
Borchers shell bijection, and builds non-degenerate witnesses of `CovariantCocycle`,
`FiniteStatCocycle`, direct-sum reducibility, and `CovariantNetMorphism` on `latticeNet`.

## Main declarations

* `closedBall_sdiff_equiv`, `latticeNet`, `latticeNet_hasNonTrivialLocalAlgebras`
* `localPauliZ`, `latticePhaseCocycle`, `latticePhaseCocycle_roberts_ne_one`,
  `isEmpty_unitaryIso_unit_latticePhase`, `latticePhaseCocycle_isSimpleWith`,
  `latticePhaseCocycle_isIrreducible`, `latticePhaseCocycle_hasFiniteStatistics`
* `unitFiniteStatCocycle`, `latticePhaseFiniteStatCocycle`, `exists_directSum_latticePhase_unit`
* `latticePhaseNetMorphism`, `latticePhaseNetMorphism_transporter_ne_one`,
  `latticePhaseNetMorphism_map_ne_self`
-/

public section

namespace Papers.arxiv_2306_08449

open scoped Cardinal ENNReal InnerProduct InnerProductSpace Papers.arxiv_2306_08449

/-! ### Cardinality shell bijection and Borchers shift isometries -/

section ShellAndBorchers

private theorem norm_e0Vec : ‖OpenBall3.e0Vec‖ = 1 := by
  have hsq : ‖OpenBall3.e0Vec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h0 : OpenBall3.e0Vec 0 = 1 := rfl
    have h1 : OpenBall3.e0Vec 1 = 0 := rfl
    have h2 : OpenBall3.e0Vec 2 = 0 := rfl
    rw [h0, h1, h2]
    norm_num
  nlinarith [norm_nonneg OpenBall3.e0Vec]

private theorem exists_unit_dir_ball (x y : EuclideanSpace ℝ (Fin 3)) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ x = y + dist x y • u := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨OpenBall3.e0Vec, norm_e0Vec, by simp⟩
  · have hd : dist x y ≠ 0 := dist_ne_zero.mpr hxy
    refine ⟨(dist x y)⁻¹ • (x - y), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg dist_nonneg, ← dist_eq_norm]
      exact inv_mul_cancel₀ hd
    · rw [smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]

private theorem mk_latticeSite : #LatticeSite = 𝔠 := by
  let e3 : LatticeSite ≃ ℝ × ℝ × ℝ :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).trans
      { toFun := fun f => (f 0, f 1, f 2)
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun f => by
          ext i
          fin_cases i <;> rfl
        right_inv := fun _ => rfl }
  calc #LatticeSite
    _ = #(ℝ × ℝ × ℝ) := Cardinal.mk_congr e3
    _ = #ℝ * (#ℝ * #ℝ) := by
      rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    _ = 𝔠 * (𝔠 * 𝔠) := by rw [Cardinal.mk_real]
    _ = 𝔠 := by rw [Cardinal.continuum_mul_self, Cardinal.continuum_mul_self]

private theorem closedBall_subset_of_strictRel {o a : OpenBall3} (hoa : CausalPoset.strictRel o a) :
    Metric.closedBall o.center o.radius ⊆ Metric.closedBall a.center a.radius := by
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  change dist o.center a.center + o.radius < a.radius at hoa
  have htri : dist x a.center ≤ dist x o.center + dist o.center a.center :=
    dist_triangle x o.center a.center
  linarith

/-- Whenever `strictRel o a` holds on `OpenBall3`, the closed ball `cl(a)` and the shell
`cl(a) \ cl(o)` have the same cardinality `𝔠` and hence admit a bijection. -/
theorem closedBall_sdiff_equiv {o a : OpenBall3} (hoa : CausalPoset.strictRel o a) :
    Nonempty
      (↥(Metric.closedBall a.center a.radius) ≃
        ↥(Metric.closedBall a.center a.radius \ Metric.closedBall o.center o.radius)) := by
  have hc_ball : #(Metric.closedBall a.center a.radius) = 𝔠 := by
    refine le_antisymm ?_ ?_
    · calc #(Metric.closedBall a.center a.radius)
        _ ≤ #LatticeSite := Cardinal.mk_subtype_le _
        _ = 𝔠 := mk_latticeSite
    · let f : ↥(Set.Ioo (0 : ℝ) a.radius) → ↥(Metric.closedBall a.center a.radius) :=
        fun t => ⟨a.center + t.1 • OpenBall3.e0Vec, by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e0Vec,
            mul_one, Real.norm_of_nonneg t.2.1.le]
          exact t.2.2.le⟩
      have hf : Function.Injective f := by
        intro t₁ t₂ h
        have h' : t₁.1 • OpenBall3.e0Vec = t₂.1 • OpenBall3.e0Vec :=
          add_left_cancel (congrArg Subtype.val h)
        have h0 : OpenBall3.e0Vec ≠ 0 := by
          intro hz
          have hn := norm_e0Vec
          rw [hz, norm_zero] at hn
          norm_num at hn
        exact Subtype.ext (smul_left_injective ℝ h0 h')
      calc 𝔠 = #(Set.Ioo (0 : ℝ) a.radius) := (Cardinal.mk_Ioo_real a.radius_pos).symm
        _ ≤ #(Metric.closedBall a.center a.radius) := Cardinal.mk_le_of_injective hf
  have hc_sdiff :
      #↥(Metric.closedBall a.center a.radius \ Metric.closedBall o.center o.radius) = 𝔠 := by
    refine le_antisymm ?_ ?_
    · calc #↥(Metric.closedBall a.center a.radius \ Metric.closedBall o.center o.radius)
        _ ≤ #LatticeSite := Cardinal.mk_subtype_le _
        _ = 𝔠 := mk_latticeSite
    · obtain ⟨u, hu, ho_eq⟩ := exists_unit_dir_ball o.center a.center
      let d : ℝ := dist o.center a.center
      have hd_lt : d + o.radius < a.radius := hoa
      have hlo_lt : max 0 (o.radius - d) < a.radius :=
        max_lt a.radius_pos (by linarith [@dist_nonneg _ _ o.center a.center])
      let f : ↥(Set.Ioo (max 0 (o.radius - d)) a.radius) →
          ↥(Metric.closedBall a.center a.radius \ Metric.closedBall o.center o.radius) :=
        fun t => ⟨a.center - t.1 • u, by
          have ht_pos : 0 < t.1 := lt_of_le_of_lt (le_max_left _ _) t.2.1
          have ht_sub : o.radius - d < t.1 := lt_of_le_of_lt (le_max_right _ _) t.2.1
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu,
              mul_one, Real.norm_of_nonneg ht_pos.le]
            exact t.2.2.le
          · rw [Metric.mem_closedBall, not_le, dist_eq_norm]
            have hdiff : (a.center - t.1 • u) - o.center = -((d + t.1) • u) := by
              rw [ho_eq, add_smul]
              abel
            rw [hdiff, norm_neg, norm_smul, hu, mul_one,
              Real.norm_of_nonneg (by linarith [@dist_nonneg _ _ o.center a.center])]
            linarith⟩
      have hf : Function.Injective f := by
        intro t₁ t₂ h
        have hv : a.center - t₁.1 • u = a.center - t₂.1 • u := congrArg Subtype.val h
        have h'' : t₁.1 • u = t₂.1 • u := sub_right_inj.mp hv
        have hu0 : u ≠ 0 := by
          intro hz
          rw [hz, norm_zero] at hu
          norm_num at hu
        exact Subtype.ext (smul_left_injective ℝ hu0 h'')
      calc 𝔠 = #(Set.Ioo (max 0 (o.radius - d)) a.radius) := (Cardinal.mk_Ioo_real hlo_lt).symm
        _ ≤ #↥(Metric.closedBall a.center a.radius \ Metric.closedBall o.center o.radius) :=
          Cardinal.mk_le_of_injective hf
  exact Cardinal.eq.mp (hc_ball.trans hc_sdiff.symm)

private theorem addConfig_mem_commutant_regionVN {K₀ : Set LatticeSite} {c : LatticeConfig}
    (hc : ∀ x ∈ K₀, c x = 0) :
    (permuteHilbertLIE (Equiv.addRight c) : LatticeHilbert →L[ℂ] LatticeHilbert) ∈
      (regionVN K₀).commutant := by
  rw [mem_commutant_regionVN_iff]
  intro x m n hx
  have hcx : c x = 0 := hc x hx
  refine clm_ext_basisVec fun f => ?_
  change siteOp x m n ((permuteHilbertLIE (Equiv.addRight c)) (basisVec f)) =
    (permuteHilbertLIE (Equiv.addRight c)) (siteOp x m n (basisVec f))
  have hadd : (Equiv.addRight c) f = f + c := rfl
  rw [permuteHilbertLIE_basisVec, hadd]
  have hfcx : (f + c) x = f x := by simp [Finsupp.add_apply, hcx]
  have hupd : (f + c).update x m = f.update x m + c := by
    refine Finsupp.ext fun y => ?_
    by_cases hy : y = x
    · subst hy; simp [Finsupp.update_apply, Finsupp.add_apply, hcx]
    · simp [Finsupp.update_apply, Finsupp.add_apply, hy]
  by_cases hfn : f x = n
  · simp [hfn, hfcx, hupd, permuteHilbertLIE_basisVec]
  · simp [hfn, hfcx]

private theorem fin_two_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem borchers_closedBall {o a : OpenBall3} (hoa : CausalPoset.strictRel o a)
    {E : LatticeHilbert →L[ℂ] LatticeHilbert}
    (hE_mem : E ∈ regionVN (Metric.closedBall o.center o.radius))
    (hE_proj : IsStarProjection E) (hE_ne : E ≠ 0) :
    ∃ V ∈ regionVN (Metric.closedBall a.center a.radius), star V * V = 1 ∧ V * star V = E := by
  classical
  let K₀ : Set LatticeSite := Metric.closedBall o.center o.radius
  let S : Set LatticeSite := Metric.closedBall a.center a.radius
  have hKS : K₀ ⊆ S := closedBall_subset_of_strictRel hoa
  have hf₀ : ∃ f₀ : LatticeConfig, E (basisVec f₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hE_ne (clm_ext_basisVec fun f => by simpa using hall f)
  obtain ⟨f₀, hf₀_ne⟩ := hf₀
  let c₀ : LatticeConfig := f₀.filter (· ∉ K₀)
  let f_in : LatticeConfig := f₀.filter (· ∈ K₀)
  have hf_add : f₀ + c₀ = f_in := by
    refine Finsupp.ext fun y => ?_
    by_cases hy : y ∈ K₀
    · simp [c₀, f_in, Finsupp.add_apply, hy]
    · simp [c₀, f_in, Finsupp.add_apply, hy, fin_two_add_self]
  have hc₀ : ∀ x ∈ K₀, c₀ x = 0 := fun x hx => by simp [c₀, hx]
  let U₀LIE := permuteHilbertLIE (Equiv.addRight c₀)
  let U₀ : LatticeHilbert →L[ℂ] LatticeHilbert := U₀LIE
  have hU₀_comm : U₀ ∈ (regionVN K₀).commutant := addConfig_mem_commutant_regionVN hc₀
  have hEU₀ : E * U₀ = U₀ * E := VonNeumannAlgebra.mem_commutant_iff.mp hU₀_comm E hE_mem
  have hU₀_f : U₀ (basisVec f₀) = basisVec f_in := by
    change U₀LIE (basisVec f₀) = basisVec f_in
    rw [permuteHilbertLIE_basisVec]
    exact congrArg basisVec hf_add
  let ζ : LatticeHilbert := E (basisVec f_in)
  have hζ_eq : ζ = U₀ (E (basisVec f₀)) := by
    calc ζ = (E * U₀) (basisVec f₀) := by
          change E (basisVec f_in) = E (U₀ (basisVec f₀)); rw [hU₀_f]
      _ = (U₀ * E) (basisVec f₀) := by rw [hEU₀]
      _ = U₀ (E (basisVec f₀)) := rfl
  have hζ_ne : ζ ≠ 0 := by
    rw [hζ_eq]
    intro hz
    have hnorm := U₀LIE.norm_map (E (basisVec f₀))
    change ‖U₀ (E (basisVec f₀))‖ = ‖E (basisVec f₀)‖ at hnorm
    rw [hz, norm_zero] at hnorm
    exact hf₀_ne (norm_eq_zero.mp hnorm.symm)
  let η : LatticeHilbert := (‖ζ‖⁻¹ : ℂ) • ζ
  have hη_norm : ‖η‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ζ)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζ_ne)
  have hEη : E η = η := by
    dsimp [η, ζ]
    rw [map_smul]
    congr 1
    change (E * E) (basisVec f_in) = E (basisVec f_in)
    rw [hE_proj.isIdempotentElem.eq]
  have hη_supp : ∀ g : LatticeConfig, (∃ x ∉ K₀, g x ≠ 0) → η g = 0 := by
    intro g ⟨x, hx, hgx⟩
    have hxK : x ∈ K₀ᶜ := hx
    have hs_mem : siteOp x 0 0 ∈ regionVN K₀ᶜ := siteOp_mem_regionVN hxK 0 0
    have hE_comm : E ∈ (regionVN K₀ᶜ).commutant :=
      regionVN_le_commutant disjoint_compl_right hE_mem
    have hcomm := (mem_commutant_regionVN_iff.mp hE_comm) x 0 0 hxK
    have hfin_x : f_in x = 0 := by simp [f_in, hx]
    have hupd_fin : f_in.update x 0 = f_in := by rw [← hfin_x, Finsupp.update_self]
    have hs_fin : siteOp x 0 0 (basisVec f_in) = basisVec f_in := by
      simp [hfin_x, hupd_fin]
    have hs_ζ : siteOp x 0 0 ζ = ζ := by
      change (siteOp x 0 0 * E) (basisVec f_in) = E (basisVec f_in)
      rw [hcomm]
      change E (siteOp x 0 0 (basisVec f_in)) = E (basisVec f_in)
      rw [hs_fin]
    have hs_η : siteOp x 0 0 η = η := by
      dsimp [η]
      rw [map_smul, hs_ζ]
    have hgx0 : g x ≠ 0 := hgx
    have hval := congrArg (fun φ : LatticeHilbert => φ g) hs_η
    simp only [siteOp_apply, hgx0, ↓reduceIte] at hval
    exact hval.symm
  obtain ⟨σ⟩ := closedBall_sdiff_equiv hoa
  let τ : LatticeSite → LatticeSite := fun x => if hx : x ∈ S then (σ ⟨x, hx⟩).1 else x
  have hτ_inj : Function.Injective τ := by
    intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [τ, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (σ.injective (Subtype.ext hxy))
    · simp only [τ, hx, hy, ↓reduceDIte] at hxy
      exact absurd (hxy ▸ (σ ⟨x, hx⟩).2.1) hy
    · simp only [τ, hx, hy, ↓reduceDIte] at hxy
      exact absurd (hxy.symm ▸ (σ ⟨y, hy⟩).2.1) hx
    · simp only [τ, hx, hy, ↓reduceDIte] at hxy
      exact hxy
  have hτ_not_K₀ : ∀ x : LatticeSite, τ x ∉ K₀ := by
    intro x
    by_cases hx : x ∈ S
    · simp only [τ, hx, ↓reduceDIte]
      exact (σ ⟨x, hx⟩).2.2
    · simp only [τ, hx, ↓reduceDIte]
      exact fun hxK => hx (hKS hxK)
  have hτ_outside : ∀ y ∉ S, ∀ x : LatticeSite, τ x = y ↔ x = y := by
    intro y hyS x
    by_cases hx : x ∈ S
    · simp only [τ, hx, ↓reduceDIte]
      exact ⟨fun h => absurd (h ▸ (σ ⟨x, hx⟩).2.1) hyS, fun h => absurd (h ▸ hx) hyS⟩
    · simp only [τ, hx, ↓reduceDIte]
  have hτ_range_compl : ∀ y ∉ K₀, ∃ x : LatticeSite, τ x = y := by
    intro y hyK
    by_cases hyS : y ∈ S
    · let z := σ.symm ⟨y, hyS, hyK⟩
      have hz : z.1 ∈ S := z.2
      refine ⟨z.1, ?_⟩
      simp only [τ, hz, ↓reduceDIte]
      exact congrArg Subtype.val (σ.apply_symm_apply ⟨y, hyS, hyK⟩)
    · exact ⟨y, by simp [τ, hyS]⟩
  let splitL : LatticeConfig → LatticeConfig := fun h => h.filter (· ∈ K₀)
  let splitR : LatticeConfig → LatticeConfig := fun h => h.comapDomain τ (hτ_inj.injOn)
  have hsplit_inv : ∀ h : LatticeConfig, splitL h + (splitR h).mapDomain τ = h := by
    intro h
    refine Finsupp.ext fun y => ?_
    rw [Finsupp.add_apply]
    by_cases hy : y ∈ K₀
    · have hyR : y ∉ Set.range τ := by
        rintro ⟨x, rfl⟩
        exact hτ_not_K₀ x hy
      simp [splitL, hy, Finsupp.mapDomain_of_notMem_range _ _ hyR]
    · obtain ⟨x, rfl⟩ := hτ_range_compl y hy
      rw [show (splitL h) (τ x) = 0 by simp [splitL, hτ_not_K₀ x], zero_add,
        Finsupp.mapDomain_apply_of_injective hτ_inj]
      rfl
  have hsplit_pair_inj : Function.Injective (fun h : LatticeConfig => (splitL h, splitR h)) := by
    intro h₁ h₂ h
    have hL : splitL h₁ = splitL h₂ := congrArg Prod.fst h
    have hR : splitR h₁ = splitR h₂ := congrArg Prod.snd h
    rw [← hsplit_inv h₁, ← hsplit_inv h₂, hL, hR]
  have hsplitL_cancel : ∀ {g f : LatticeConfig}, (∀ x ∉ K₀, g x = 0) →
      splitL (g + f.mapDomain τ) = g := by
    intro g f hg
    refine Finsupp.ext fun y => ?_
    by_cases hy : y ∈ K₀
    · have hyR : y ∉ Set.range τ := by
        rintro ⟨x, rfl⟩
        exact hτ_not_K₀ x hy
      simp [splitL, hy, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hyR]
    · simp [splitL, hy, hg y hy]
  have hsplitR_cancel : ∀ {g f : LatticeConfig}, (∀ x ∉ K₀, g x = 0) →
      splitR (g + f.mapDomain τ) = f := by
    intro g f hg
    refine Finsupp.ext fun x => ?_
    change (g + f.mapDomain τ) (τ x) = f x
    rw [Finsupp.add_apply, hg (τ x) (hτ_not_K₀ x), zero_add,
      Finsupp.mapDomain_apply_of_injective hτ_inj]
  have hsum_bound : ∀ (ψ : LatticeHilbert) (s : Finset LatticeConfig),
      ∑ h ∈ s, ‖η (splitL h) * ψ (splitR h)‖ ^ (2 : ℝ≥0∞).toReal ≤
        ‖ψ‖ ^ (2 : ℝ≥0∞).toReal := by
    intro ψ s
    let A : Finset LatticeConfig := s.image splitL
    let B : Finset LatticeConfig := s.image splitR
    have hsub_img : s.image (fun h => (splitL h, splitR h)) ⊆ A ×ˢ B :=
      Finset.image_subset_iff.mpr fun h hs =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hs⟩
    have hinj : Set.InjOn (fun h => (splitL h, splitR h)) s :=
      fun _ _ _ _ heq => hsplit_pair_inj heq
    have h1 :
        ∑ h ∈ s, ‖η (splitL h) * ψ (splitR h)‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ h ∈ s, ‖η (splitL h)‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ (splitR h)‖ ^ (2 : ℝ≥0∞).toReal := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    have himg :
        ∑ h ∈ s, ‖η (splitL h)‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ (splitR h)‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ p ∈ s.image (fun h => (splitL h, splitR h)),
            ‖η p.1‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ p.2‖ ^ (2 : ℝ≥0∞).toReal :=
      (Finset.sum_image (f := fun p : LatticeConfig × LatticeConfig =>
        ‖η p.1‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ p.2‖ ^ (2 : ℝ≥0∞).toReal) hinj).symm
    have hle_prod :
        ∑ p ∈ s.image (fun h => (splitL h, splitR h)),
            ‖η p.1‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ p.2‖ ^ (2 : ℝ≥0∞).toReal ≤
          ∑ p ∈ A ×ˢ B, ‖η p.1‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ p.2‖ ^ (2 : ℝ≥0∞).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hprod :
        ∑ p ∈ A ×ˢ B, ‖η p.1‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ p.2‖ ^ (2 : ℝ≥0∞).toReal =
          (∑ g ∈ A, ‖η g‖ ^ (2 : ℝ≥0∞).toReal) * (∑ f ∈ B, ‖ψ f‖ ^ (2 : ℝ≥0∞).toReal) :=
      (Finset.sum_product A B (fun p : LatticeConfig × LatticeConfig =>
        ‖η p.1‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ p.2‖ ^ (2 : ℝ≥0∞).toReal)).trans
        (Finset.sum_mul_sum A B (fun g => ‖η g‖ ^ (2 : ℝ≥0∞).toReal)
          (fun f => ‖ψ f‖ ^ (2 : ℝ≥0∞).toReal)).symm
    have hA : ∑ g ∈ A, ‖η g‖ ^ (2 : ℝ≥0∞).toReal ≤ 1 := by
      have h := fins_sum_sq_le_norm_sq η A
      simpa [hη_norm] using h
    have hB : ∑ f ∈ B, ‖ψ f‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖ψ‖ ^ (2 : ℝ≥0∞).toReal :=
      fins_sum_sq_le_norm_sq ψ B
    calc ∑ h ∈ s, ‖η (splitL h) * ψ (splitR h)‖ ^ (2 : ℝ≥0∞).toReal
      _ = ∑ p ∈ s.image (fun h => (splitL h, splitR h)),
            ‖η p.1‖ ^ (2 : ℝ≥0∞).toReal * ‖ψ p.2‖ ^ (2 : ℝ≥0∞).toReal := h1.trans himg
      _ ≤ (∑ g ∈ A, ‖η g‖ ^ (2 : ℝ≥0∞).toReal) * (∑ f ∈ B, ‖ψ f‖ ^ (2 : ℝ≥0∞).toReal) :=
          hle_prod.trans_eq hprod
      _ ≤ 1 * ‖ψ‖ ^ (2 : ℝ≥0∞).toReal :=
          mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            zero_le_one
      _ = ‖ψ‖ ^ (2 : ℝ≥0∞).toReal := one_mul _
  let Wlin : LatticeHilbert →ₗ[ℂ] LatticeHilbert :=
    { toFun := fun ψ =>
        ⟨fun h => η (splitL h) * ψ (splitR h), memℓp_gen' (hsum_bound ψ)⟩
      map_add' := fun ψ₁ ψ₂ => lp.ext (funext fun h => by
        change η (splitL h) * (ψ₁ (splitR h) + ψ₂ (splitR h)) =
          η (splitL h) * ψ₁ (splitR h) + η (splitL h) * ψ₂ (splitR h)
        ring)
      map_smul' := fun c ψ => lp.ext (funext fun h => by
        change η (splitL h) * (c * ψ (splitR h)) = c * (η (splitL h) * ψ (splitR h))
        ring) }
  let W : LatticeHilbert →L[ℂ] LatticeHilbert :=
    Wlin.mkContinuous 1 fun ψ => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ψ) fun s => ?_
      exact hsum_bound ψ s
  have hW_apply : ∀ ψ h, (W ψ) h = η (splitL h) * ψ (splitR h) := fun _ _ => rfl
  have hW_iso : star W * W = 1 := by
    refine clm_ext_inner_basisVec fun f₁ f₂ => ?_
    change ⟪basisVec f₁, (star W) (W (basisVec f₂))⟫_ℂ = ⟪basisVec f₁, basisVec f₂⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    by_cases h12 : f₁ = f₂
    · subst h12
      have hη_sq : ⟪η, η⟫_ℂ = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hη_norm]
        simp
      rw [inner_basisVec_left, basisVec_apply, ite_eq_left rfl]
      rw [← hη_sq, lp.inner_eq_tsum, lp.inner_eq_tsum]
      let G₀ : Set LatticeConfig := { g | ∀ x ∉ K₀, g x = 0 }
      let e_f : ↥G₀ ≃ { h : LatticeConfig // splitR h = f₁ } :=
        { toFun := fun g => ⟨g.1 + f₁.mapDomain τ, hsplitR_cancel g.2⟩
          invFun := fun h => ⟨splitL h.1, fun x hx => by simp [splitL, hx]⟩
          left_inv := fun g => Subtype.ext (hsplitL_cancel g.2)
          right_inv := fun h => Subtype.ext (by
            have hinv := hsplit_inv h.1
            have hr : splitR h.1 = f₁ := h.2
            change splitL h.1 + f₁.mapDomain τ = h.1
            rw [hr] at hinv
            exact hinv) }
      have hL : (∑' h : LatticeConfig, ⟪(W (basisVec f₁)) h, (W (basisVec f₁)) h⟫_ℂ) =
          ∑' h : { h : LatticeConfig // splitR h = f₁ },
            ⟪η (splitL h.1), η (splitL h.1)⟫_ℂ := by
        rw [← tsum_subtype_eq_of_support_subset (s := { h : LatticeConfig | splitR h = f₁ })
          (fun h hh => by
            by_contra hne
            have hne' : splitR h ≠ f₁ := hne
            exact (Function.mem_support.mp hh) (by simp [hW_apply, basisVec_apply, hne']))]
        exact tsum_congr fun h => by
          have hr : splitR h.1 = f₁ := h.2
          simp [hW_apply, basisVec_apply, hr]
      have hR : (∑' g : LatticeConfig, ⟪η g, η g⟫_ℂ) =
          ∑' g : ↥G₀, ⟪η g.1, η g.1⟫_ℂ := by
        rw [← tsum_subtype_eq_of_support_subset (s := G₀) (fun g hg => by
          by_contra hgG
          have hex : ∃ x ∉ K₀, g x ≠ 0 := by
            dsimp [G₀] at hgG
            push Not at hgG
            exact hgG
          exact (Function.mem_support.mp hg) (by simp [hη_supp g hex]))]
      rw [hL, hR]
      refine (e_f.tsum_eq (fun h : { h : LatticeConfig // splitR h = f₁ } =>
        ⟪η (splitL h.1), η (splitL h.1)⟫_ℂ)).symm.trans (tsum_congr fun g => ?_)
      simp [e_f, hsplitL_cancel g.2]
    · rw [lp.inner_eq_tsum, inner_basisVec_left, basisVec_apply, ite_eq_right h12]
      refine (tsum_congr fun h => ?_).trans tsum_zero
      by_cases hr : splitR h = f₁
      · simp [hW_apply, basisVec_apply, hr, h12]
      · simp [hW_apply, basisVec_apply, hr]
  have hW_mem : W ∈ regionVN S := by
    rw [regionVN_eq_commutant_compl S, mem_commutant_regionVN_iff]
    intro x m n hx
    have hxS : x ∉ S := hx
    have hxK : x ∉ K₀ := fun hxK₀ => hxS (hKS hxK₀)
    refine ContinuousLinearMap.ext fun ψ => lp.ext (funext fun h => ?_)
    change (siteOp x m n (W ψ)) h = (W (siteOp x m n ψ)) h
    rw [siteOp_apply, hW_apply, hW_apply, siteOp_apply]
    have hτ_self : τ x = x := by simp [τ, hxS]
    have hRx : (splitR h) x = h x := by
      change h (τ x) = h x
      rw [hτ_self]
    have hL_upd : splitL (h.update x n) = splitL h := by
      refine Finsupp.ext fun y => ?_
      by_cases hyK : y ∈ K₀
      · have hyx : y ≠ x := fun heq => hxK (heq ▸ hyK)
        simp [splitL, hyK, Finsupp.update_apply, hyx]
      · simp [splitL, hyK]
    have hR_upd : splitR (h.update x n) = (splitR h).update x n := by
      refine Finsupp.ext fun z => ?_
      change (h.update x n) (τ z) = ((splitR h).update x n) z
      by_cases hzx : z = x
      · subst hzx
        rw [hτ_self, Finsupp.update_apply, Finsupp.update_apply]
        simp
      · have hτzx : τ z ≠ x := fun h => hzx ((hτ_outside x hxS z).mp h)
        simp [splitR, Finsupp.update_apply, hzx, hτzx]
    rw [hRx, hL_upd, hR_upd]
    split_ifs <;> simp
  have hEW : E * W = W := by
    refine clm_ext_basisVec fun f => ?_
    change E (W (basisVec f)) = W (basisVec f)
    let c : LatticeConfig := f.mapDomain τ
    have hc : ∀ x ∈ K₀, c x = 0 := fun x hx => by
      have hxR : x ∉ Set.range τ := by
        rintro ⟨z, rfl⟩
        exact hτ_not_K₀ z hx
      exact Finsupp.mapDomain_of_notMem_range _ _ hxR
    let UfLIE := permuteHilbertLIE (Equiv.addRight c)
    let Uf : LatticeHilbert →L[ℂ] LatticeHilbert := UfLIE
    have hUf_comm : Uf ∈ (regionVN K₀).commutant := addConfig_mem_commutant_regionVN hc
    have hEUf : E * Uf = Uf * E := VonNeumannAlgebra.mem_commutant_iff.mp hUf_comm E hE_mem
    have hW_eq : W (basisVec f) = Uf η := by
      refine lp.ext (funext fun h => ?_)
      rw [hW_apply, basisVec_apply]
      change _ = η ((Equiv.addRight c).symm h)
      have hsymm : (Equiv.addRight c).symm h = h + c := by
        rw [Equiv.symm_apply_eq]
        refine Finsupp.ext fun y => ?_
        change h y = ((h + c) + c) y
        simp only [Finsupp.add_apply, add_assoc, fin_two_add_self, add_zero]
      rw [hsymm]
      by_cases hrf : splitR h = f
      · have hadd : h + c = splitL h := by
          refine Finsupp.ext fun y => ?_
          rw [Finsupp.add_apply]
          by_cases hyK : y ∈ K₀
          · simp [splitL, hyK, hc y hyK]
          · have hcy : c y = h y := by
              obtain ⟨z, rfl⟩ := hτ_range_compl y hyK
              rw [show c (τ z) = f z from Finsupp.mapDomain_apply_of_injective hτ_inj f z, ← hrf]
              rfl
            simp [splitL, hyK, hcy, fin_two_add_self]
        rw [ite_eq_left hrf, mul_one, hadd]
      · have hex : ∃ y ∉ K₀, (h + c) y ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hrf
          refine Finsupp.ext fun z => ?_
          have hz0 := hall (τ z) (hτ_not_K₀ z)
          rw [Finsupp.add_apply] at hz0
          have hcz : c (τ z) = f z := Finsupp.mapDomain_apply_of_injective hτ_inj f z
          change h (τ z) = f z
          rw [← hcz]
          generalize ha : h (τ z) = a
          generalize hb : c (τ z) = b
          rw [ha, hb] at hz0
          fin_cases a <;> fin_cases b <;> simp_all
        rw [ite_eq_right hrf, mul_zero, hη_supp (h + c) hex]
    rw [hW_eq]
    calc E (Uf η) = (E * Uf) η := rfl
      _ = (Uf * E) η := by rw [hEUf]
      _ = Uf (E η) := rfl
      _ = Uf η := by rw [hEη]
  exact exists_isometry_range_eq_of_isometry_le (regionVN_mono hKS hE_mem) hE_proj hW_mem hW_iso hEW

end ShellAndBorchers

/-! ### Genuine infinite-dimensional observable net `latticeNet` -/

section LatticeNetDefinition

/-- Genuine infinite-dimensional observable net over `OpenBall3` on `LatticeHilbert`,
assigning to each open 3-ball `o` the local von Neumann algebra `regionVN (closedBall o)` and
carrying the unitary spatial translation representation `latticeTranslRep`. -/
noncomputable def latticeNet :
    ObservableNet OpenBall3 (Multiplicative (EuclideanSpace ℝ (Fin 3))) LatticeHilbert where
  alg o := regionVN (Metric.closedBall o.center o.radius)
  isotony {o a} h := by
    rw [OpenBall3.le_iff] at h
    refine regionVN_mono fun x hx => ?_
    rw [Metric.mem_closedBall] at hx ⊢
    exact (dist_triangle x o.center a.center).trans (by linarith)
  causality {o a} h := by
    change OpenBall3.perp o a at h
    rw [OpenBall3.perp_iff] at h
    refine regionVN_le_commutant (Set.disjoint_left.mpr fun x hxo hxa => ?_)
    rw [Metric.mem_closedBall] at hxo hxa
    have htri : dist o.center a.center ≤ dist o.center x + dist x a.center :=
      dist_triangle o.center x a.center
    rw [dist_comm o.center x] at htri
    linarith
  rep := latticeTranslRep
  covariant g o A := by
    change ((latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) * A *
        star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) ∈
      regionVN (Metric.closedBall (g • o).center (g • o).radius) ↔
        A ∈ regionVN (Metric.closedBall o.center o.radius)
    rw [closedBall_translate_eq, latticeTranslRep_conj_mem_regionVN]
  factoriality := by
    rw [iSup_closedBall_regionVN_eq_top]
    exact VonNeumannAlgebra.isFactor_top
  borchers {o a} hoa E hEo hEproj hE0 := borchers_closedBall hoa hEo hEproj hE0
  relativeHaagDuality o := by
    rw [iSup_closedBall_regionVN_eq_top, top_inf_eq, ← VonNeumannAlgebra.commutant_iSup,
      ← regionVN_iUnion, ← closedBall_compl_eq_iUnion_perp, ← regionVN_eq_commutant_compl]

@[simp]
theorem latticeNet_alg (o : OpenBall3) :
    latticeNet.alg o = regionVN (Metric.closedBall o.center o.radius) := by
  dsimp [latticeNet]

@[simp]
theorem latticeNet_rep (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    latticeNet.rep g = latticeTranslRep g := by
  dsimp [latticeNet]

@[simp]
theorem latticeNet_repOp (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    latticeNet.repOp g = (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) := by
  rw [ObservableNet.repOp_def, latticeNet_rep]

theorem latticeNet_globalVN_eq_top : latticeNet.globalVN = ⊤ :=
  iSup_closedBall_regionVN_eq_top

/-- `latticeNet` satisfies `HasNonTrivialLocalAlgebras` via single-site projections
`siteOp o.center 0 0`. -/
theorem latticeNet_hasNonTrivialLocalAlgebras : latticeNet.HasNonTrivialLocalAlgebras := by
  intro o
  refine ⟨siteOp o.center 0 0, ?_, siteOp_isStarProjection o.center 0,
    siteOp_ne_zero o.center 0, siteOp_zero_zero_ne_one o.center⟩
  rw [latticeNet_alg]
  exact siteOp_mem_regionVN (Metric.mem_closedBall_self o.radius_pos.le) 0 0

end LatticeNetDefinition

/-! ### Non-degenerate `latticePhaseCocycle`, `FiniteStatCocycle`, and `CovariantNetMorphism` -/

section LatticeSectorWitnesses

/-- Local diagonal Pauli-Z reflection `|0⟩⟨0|_x - |1⟩⟨1|_x` at lattice site `x`. -/
@[expose] noncomputable def localPauliZ (x : LatticeSite) : LatticeHilbert →L[ℂ] LatticeHilbert :=
  siteOp x 0 0 - siteOp x 1 1

@[simp]
theorem localPauliZ_basisVec (x : LatticeSite) (f : LatticeConfig) :
    localPauliZ x (basisVec f) = (if f x = 0 then (1 : ℂ) else (-1 : ℂ)) • basisVec f := by
  change siteOp x 0 0 (basisVec f) - siteOp x 1 1 (basisVec f) = _
  have h01 : f x = 0 ∨ f x = 1 := by
    match f x with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases h01 with h | h
  · have hupd : f.update x 0 = f := by rw [← h, Finsupp.update_self]
    simp [h, hupd]
  · have hupd : f.update x 1 = f := by rw [← h, Finsupp.update_self]
    simp [h, hupd]

@[simp]
theorem localPauliZ_star (x : LatticeSite) : star (localPauliZ x) = localPauliZ x := by
  simp [localPauliZ]

@[simp]
theorem localPauliZ_mul_self (x : LatticeSite) : localPauliZ x * localPauliZ x = 1 := by
  refine clm_ext_basisVec fun f => ?_
  change localPauliZ x (localPauliZ x (basisVec f)) = basisVec f
  have h01 : f x = 0 ∨ f x = 1 := by
    match f x with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases h01 with h | h <;> simp [h]

theorem localPauliZ_comm (x y : LatticeSite) :
    localPauliZ x * localPauliZ y = localPauliZ y * localPauliZ x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · refine clm_ext_basisVec fun f => ?_
    change localPauliZ x (localPauliZ y (basisVec f)) = localPauliZ y (localPauliZ x (basisVec f))
    simp only [localPauliZ_basisVec, map_smul, smul_smul, mul_comm]

theorem localPauliZ_mem_alg {o : OpenBall3} {x : LatticeSite}
    (hx : x ∈ Metric.closedBall o.center o.radius) : localPauliZ x ∈ latticeNet.alg o := by
  rw [latticeNet_alg]
  exact sub_mem (siteOp_mem_regionVN hx 0 0) (siteOp_mem_regionVN hx 1 1)

theorem localPauliZ_center_mem_alg (o : OpenBall3) :
    localPauliZ o.center ∈ latticeNet.alg o :=
  localPauliZ_mem_alg (Metric.mem_closedBall_self o.radius_pos.le)

theorem localPauliZ_ne_zero (x : LatticeSite) : localPauliZ x ≠ 0 := by
  intro h
  have h1 : localPauliZ x * localPauliZ x = 1 := localPauliZ_mul_self x
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem localPauliZ_pair_mul_ne_one {x y : LatticeSite} (hxy : x ≠ y) :
    localPauliZ x * localPauliZ y ≠ 1 := by
  intro h
  have h0 := congrArg (fun T : LatticeHilbert →L[ℂ] LatticeHilbert =>
    T (basisVec (Finsupp.single x 1))) h
  change localPauliZ x (localPauliZ y (basisVec (Finsupp.single x 1))) =
    basisVec (Finsupp.single x 1) at h0
  have hx1 : (Finsupp.single x (1 : Fin 2)) x = 1 := Finsupp.single_eq_same
  have hy0 : (Finsupp.single x (1 : Fin 2)) y = 0 := Finsupp.single_eq_of_ne hxy.symm
  rw [localPauliZ_basisVec, hy0, ite_eq_left rfl, one_smul, localPauliZ_basisVec, hx1] at h0
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_right hne, neg_one_smul] at h0
  have h2 : (2 : ℂ) • basisVec (Finsupp.single x 1) = 0 := by
    calc (2 : ℂ) • basisVec (Finsupp.single x 1)
      _ = basisVec (Finsupp.single x 1) + basisVec (Finsupp.single x 1) := two_smul ℂ _
      _ = basisVec (Finsupp.single x 1) + -(basisVec (Finsupp.single x 1)) :=
        congrArg (basisVec (Finsupp.single x 1) + ·) h0.symm
      _ = 0 := add_neg_cancel _
  rcases smul_eq_zero.mp h2 with hz | hv
  · norm_num at hz
  · exact basisVec_ne_zero _ hv

@[simp]
theorem latticeNet_autInv_localPauliZ_add (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (x : LatticeSite) :
    latticeNet.autInv g (localPauliZ (Multiplicative.toAdd g + x)) = localPauliZ x := by
  have conj_siteOp : ∀ m n : Fin 2,
      latticeNet.autInv g (siteOp (Multiplicative.toAdd g + x) m n) = siteOp x m n := by
    intro m n
    rw [← latticeTranslRep_conj_siteOp g x m n, ObservableNet.autInv_def]
    calc star (latticeNet.repOp g) * ((latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) *
          siteOp x m n * star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) *
          latticeNet.repOp g
      _ = (star (latticeNet.repOp g) * latticeNet.repOp g) * siteOp x m n *
          (star (latticeNet.repOp g) * latticeNet.repOp g) := by
        simp only [latticeNet_repOp, mul_assoc]
      _ = siteOp x m n := by
        rw [latticeNet.star_repOp_mul_self g, one_mul, mul_one]
  dsimp only [localPauliZ]
  rw [ObservableNet.autInv_sub, conj_siteOp 0 0, conj_siteOp 1 1]

theorem latticeNet_autInv_localPauliZ (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (o : OpenBall3) :
    latticeNet.autInv g (localPauliZ (g • o).center) = localPauliZ o.center := by
  rw [OpenBall3.smul_center, latticeNet_autInv_localPauliZ_add]

private theorem center_mem_closedBall_of_le {o s : OpenBall3} (h : o ≤ s) :
    o.center ∈ Metric.closedBall s.center s.radius := by
  rw [OpenBall3.le_iff] at h
  rw [Metric.mem_closedBall]
  linarith [o.radius_pos]

/-- Non-degenerate covariant 1-cocycle on `latticeNet` with nontrivial Roberts transport
`localPauliZ b.d0.center * localPauliZ b.d1.center` and translation phase twist
`translationPhaseChar g`. -/
noncomputable def latticePhaseCocycle : CovariantCocycle latticeNet where
  op g b := translationPhaseChar g • (localPauliZ b.d0.center * localPauliZ b.d1.center)
  op_mem_alg g b :=
    SMulMemClass.smul_mem _ (mul_mem (localPauliZ_mem_alg (center_mem_closedBall_of_le b.d0_le))
      (localPauliZ_mem_alg (center_mem_closedBall_of_le b.d1_le)))
  star_op_mul_op g b := by
    rw [star_smul, star_mul, localPauliZ_star, localPauliZ_star, smul_mul_smul_comm,
      star_translationPhaseChar_mul, one_smul, mul_assoc (localPauliZ b.d1.center),
      ← mul_assoc (localPauliZ b.d0.center), localPauliZ_mul_self, one_mul, localPauliZ_mul_self]
  op_mul_star_op g b := by
    rw [star_smul, star_mul, localPauliZ_star, localPauliZ_star, smul_mul_smul_comm,
      translationPhaseChar_mul_star, one_smul, mul_assoc (localPauliZ b.d0.center),
      ← mul_assoc (localPauliZ b.d1.center), localPauliZ_mul_self, one_mul, localPauliZ_mul_self]
  cocycle_eq c σ g := by
    rw [ObservableNet.autInv_smul, ObservableNet.autInv_mul_op, Simplex1.smul_d0,
      Simplex1.smul_d1, latticeNet_autInv_localPauliZ, latticeNet_autInv_localPauliZ,
      smul_mul_smul_comm, ← translationPhaseChar_mul, c.d0_d0, c.d1_d1, mul_assoc,
      ← mul_assoc (localPauliZ c.d0.d1.center), c.d1_d0, localPauliZ_mul_self, one_mul]

@[simp]
theorem latticePhaseCocycle_op (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (b : Simplex1 OpenBall3) :
    latticePhaseCocycle.op g b =
      translationPhaseChar g • (localPauliZ b.d0.center * localPauliZ b.d1.center) := by
  dsimp [latticePhaseCocycle]

@[simp]
theorem latticePhaseCocycle_roberts (b : Simplex1 OpenBall3) :
    latticePhaseCocycle.roberts b = localPauliZ b.d0.center * localPauliZ b.d1.center := by
  simp [CovariantCocycle.roberts_def]

theorem latticePhaseCocycle_roberts_ne_one {b : Simplex1 OpenBall3}
    (hb : b.d0.center ≠ b.d1.center) : latticePhaseCocycle.roberts b ≠ 1 := by
  rw [latticePhaseCocycle_roberts]
  exact localPauliZ_pair_mul_ne_one hb

/-- Concrete 1-simplex in `OpenBall3` with distinct centers `0` and `e0Vec`, witnessing
`latticePhaseCocycle.roberts ≠ 1`. -/
@[expose] def nonDegenSimplex1 : Simplex1 OpenBall3 where
  d0 := OpenBall3.unitBall
  d1 := ⟨OpenBall3.e0Vec, 1, zero_lt_one⟩
  supp := ⟨0, 3, by norm_num⟩
  d0_le := by rw [OpenBall3.le_iff]; simp
  d1_le := by rw [OpenBall3.le_iff, dist_zero_right]; dsimp; rw [norm_e0Vec]; norm_num

theorem exists_latticePhaseCocycle_roberts_ne_one :
    ∃ b : Simplex1 OpenBall3, latticePhaseCocycle.roberts b ≠ 1 := by
  refine ⟨nonDegenSimplex1, latticePhaseCocycle_roberts_ne_one fun h => ?_⟩
  have hn := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) h
  dsimp [nonDegenSimplex1] at hn
  rw [norm_zero, norm_e0Vec] at hn
  norm_num at hn

@[simp]
theorem latticePhaseCocycle_evalPath {a o : OpenBall3} (p : CausalPath OpenBall3 a o) :
    latticePhaseCocycle.evalPath p = localPauliZ o.center * localPauliZ a.center := by
  induction p with
  | single b => simp
  | step b q ih =>
    simp [ih, ← mul_assoc, mul_assoc (localPauliZ b.d0.center), localPauliZ_mul_self]

@[simp]
theorem latticePhaseCocycle_transporter (a o : OpenBall3) :
    latticePhaseCocycle.transporter a o = localPauliZ o.center * localPauliZ a.center := by
  rw [← latticePhaseCocycle.evalPath_eq_transporter (CausalPoset.k6_total a o).some,
    latticePhaseCocycle_evalPath]

theorem latticePhaseCocycle_transporter_ne_one {a o : OpenBall3} (h : a.center ≠ o.center) :
    latticePhaseCocycle.transporter a o ≠ 1 := by
  rw [latticePhaseCocycle_transporter]
  exact localPauliZ_pair_mul_ne_one h.symm

/-- There is no unitary isomorphism between `unitCocycle latticeNet` and `latticePhaseCocycle`. -/
theorem isEmpty_unitaryIso_unit_latticePhase :
    IsEmpty ((covariantCocycleCStarCategory latticeNet).UnitaryIso
      (unitCocycle latticeNet) latticePhaseCocycle) := by
  refine ⟨fun u => ?_⟩
  let t : Intertwiner (unitCocycle latticeNet) latticePhaseCocycle := u.hom
  let o₀ : OpenBall3 := OpenBall3.unitBall
  let S : LatticeHilbert →L[ℂ] LatticeHilbert := localPauliZ o₀.center * t.app o₀
  have hS_const : ∀ a : OpenBall3, S = localPauliZ a.center * t.app a := fun a => by
    obtain ⟨p⟩ := CausalPoset.k6_total a o₀
    have hp := t.app_eq_conj_evalPath p
    simp only [unitCocycle_evalPath, latticePhaseCocycle_evalPath, star_one, mul_one] at hp
    dsimp only [S]
    calc localPauliZ o₀.center * t.app o₀
      _ = localPauliZ o₀.center * (localPauliZ o₀.center * localPauliZ a.center * t.app a) := by
          rw [hp]
      _ = (localPauliZ o₀.center * localPauliZ o₀.center) * (localPauliZ a.center * t.app a) := by
          simp only [mul_assoc]
      _ = localPauliZ a.center * t.app a := by rw [localPauliZ_mul_self, one_mul]
  have hS_mem : ∀ a : OpenBall3, S ∈ latticeNet.alg a := fun a => by
    rw [hS_const a]
    exact mul_mem (localPauliZ_center_mem_alg a) (t.mem_alg a)
  obtain ⟨c, hc⟩ := latticeNet.eq_smul_one_of_forall_mem_alg hS_mem
  have ht_eq : ∀ a : OpenBall3, t.app a = c • localPauliZ a.center := fun a => by
    calc t.app a = (localPauliZ a.center * localPauliZ a.center) * t.app a := by
          rw [localPauliZ_mul_self, one_mul]
      _ = localPauliZ a.center * S := by rw [mul_assoc, hS_const a]
      _ = c • localPauliZ a.center := by rw [hc, mul_smul_comm, mul_one]
  let g : Multiplicative (EuclideanSpace ℝ (Fin 3)) := Multiplicative.ofAdd !₂[Real.pi, 0, 0]
  have hinter := t.intertwine g (Simplex1.degen o₀)
  simp only [unitCocycle_op, mul_one, latticePhaseCocycle_op, localPauliZ_mul_self,
    smul_one_mul] at hinter
  rw [ht_eq (g • o₀), ht_eq o₀, ObservableNet.autInv_smul, latticeNet_autInv_localPauliZ] at hinter
  have hchr : translationPhaseChar g = -1 := by
    change Complex.exp ((Multiplicative.toAdd g 0 : ℂ) * Complex.I) = -1
    have hg0 : Multiplicative.toAdd g 0 = Real.pi := rfl
    rw [hg0, Complex.exp_pi_mul_I]
  rw [hchr, smul_smul, neg_one_mul] at hinter
  have hc0 : c = 0 := by
    have h2 : (2 * c) • localPauliZ o₀.center = 0 := by
      calc (2 * c) • localPauliZ o₀.center
        _ = c • localPauliZ o₀.center - (-c) • localPauliZ o₀.center := by
          rw [neg_smul, sub_neg_eq_add, ← add_smul]; ring_nf
        _ = 0 := by rw [hinter, sub_self]
    rcases smul_eq_zero.mp h2 with h2c | hZ0
    · exact mul_eq_zero.mp h2c |>.resolve_left (by norm_num)
    · exact absurd hZ0 (localPauliZ_ne_zero o₀.center)
  have ht0 : t.app o₀ = 0 := by rw [ht_eq o₀, hc0, zero_smul]
  have hu_iso := congrArg (fun f : Intertwiner (unitCocycle latticeNet) (unitCocycle latticeNet) =>
    f.app o₀) u.starHom_comp_hom
  change star (t.app o₀) * t.app o₀ = 1 at hu_iso
  rw [ht0, star_zero, zero_mul] at hu_iso
  exact zero_ne_one hu_iso

theorem latticePhaseCocycle_rhoAt (o a : OpenBall3) {A : LatticeHilbert →L[ℂ] LatticeHilbert}
    (hA : A ∈ latticeNet.alg a) :
    latticePhaseCocycle.rhoAt o a A =
      localPauliZ o.center * A * localPauliZ o.center := by
  rw [CovariantCocycle.rhoAt_def, latticePhaseCocycle_transporter, star_mul, localPauliZ_star,
    localPauliZ_star]
  have hcomm : localPauliZ (perpWitness a).center * A = A * localPauliZ (perpWitness a).center :=
    latticeNet.causality_comm (perp_perpWitness a)
      (localPauliZ_center_mem_alg (perpWitness a)) hA
  calc (localPauliZ o.center * localPauliZ (perpWitness a).center) * A *
        (localPauliZ (perpWitness a).center * localPauliZ o.center)
    _ = localPauliZ o.center * (localPauliZ (perpWitness a).center * A) *
        (localPauliZ (perpWitness a).center * localPauliZ o.center) := by simp only [mul_assoc]
    _ = localPauliZ o.center * (A * (localPauliZ (perpWitness a).center *
        localPauliZ (perpWitness a).center)) * localPauliZ o.center := by
      rw [hcomm]; simp only [mul_assoc]
    _ = localPauliZ o.center * A * localPauliZ o.center := by
      rw [localPauliZ_mul_self, mul_one]

private theorem localPauliZ_conj_pair (a x y : LatticeSite) :
    localPauliZ a * (localPauliZ x * localPauliZ y) * localPauliZ a =
      localPauliZ x * localPauliZ y := by
  rw [mul_assoc, mul_assoc (localPauliZ x), localPauliZ_comm y a, ← mul_assoc (localPauliZ x),
    localPauliZ_comm x a, ← mul_assoc, ← mul_assoc, localPauliZ_mul_self, one_mul]

/-- `latticePhaseCocycle` is simple with Bose statistics sign `χ = 1`. -/
theorem latticePhaseCocycle_isSimpleWith : latticePhaseCocycle.IsSimpleWith 1 := by
  refine ⟨Or.inl rfl, Intertwiner.ext (funext fun a => ?_)⟩
  rw [braiding_app, Int.cast_one, one_smul, Intertwiner.id_app, braidOp_def]
  let q := (CausalPoset.k6_total a (perpWitness a)).some
  have hevalRho : ∀ {a₂ o₂ : OpenBall3} (r : CausalPath OpenBall3 a₂ o₂),
      latticePhaseCocycle.evalRhoAt latticePhaseCocycle a r =
        latticePhaseCocycle.evalPath r := by
    intro a₂ o₂ r
    induction r with
    | single d =>
      rw [CovariantCocycle.evalRhoAt_single, CovariantCocycle.evalPath_single,
        latticePhaseCocycle_rhoAt a d.supp (latticePhaseCocycle.roberts_mem_alg d),
        latticePhaseCocycle_roberts, localPauliZ_conj_pair]
    | step d r ih =>
      rw [CovariantCocycle.evalRhoAt_step, CovariantCocycle.evalPath_step, ih,
        latticePhaseCocycle_rhoAt a d.supp (latticePhaseCocycle.roberts_mem_alg d),
        latticePhaseCocycle_roberts, localPauliZ_conj_pair]
  rw [CovariantCocycle.crossPath_eq_evalPath_mul_evalRhoAt,
    CovariantCocycle.crossPath_eq_evalPath_mul_evalRhoAt,
    hevalRho (CausalPath.single (Simplex1.degen a)), hevalRho q,
    latticePhaseCocycle_evalPath (CausalPath.single (Simplex1.degen a)),
    localPauliZ_mul_self, one_mul, mul_one, latticePhaseCocycle.star_evalPath_mul q]

theorem latticePhaseCocycle_isSimple : latticePhaseCocycle.IsSimple :=
  ⟨1, latticePhaseCocycle_isSimpleWith⟩

theorem latticePhaseCocycle_isIrreducible : latticePhaseCocycle.IsIrreducible :=
  latticePhaseCocycle_isSimple.isIrreducible

theorem latticePhaseCocycle_hasFiniteStatistics : latticePhaseCocycle.HasFiniteStatistics :=
  latticePhaseCocycle_isSimple.hasFiniteStatistics

theorem latticePhaseCocycle_statPhase :
    latticePhaseCocycle.statPhase latticePhaseCocycle_isIrreducible
      latticePhaseCocycle_hasFiniteStatistics = 1 :=
  CovariantCocycle.statPhase_of_isSimpleWith latticePhaseCocycle_isIrreducible
    latticePhaseCocycle_hasFiniteStatistics latticePhaseCocycle_isSimpleWith

theorem latticePhaseCocycle_statDim :
    latticePhaseCocycle.statDim latticePhaseCocycle_isIrreducible
      latticePhaseCocycle_hasFiniteStatistics = 1 :=
  CovariantCocycle.statDim_of_isSimpleWith latticePhaseCocycle_isIrreducible
    latticePhaseCocycle_hasFiniteStatistics latticePhaseCocycle_isSimpleWith

/-- The trivial object `I` in `FiniteStatCocycle latticeNet`. -/
@[reducible, expose] noncomputable def unitFiniteStatCocycle : FiniteStatCocycle latticeNet :=
  ⟨unitCocycle latticeNet, hasFiniteStatistics_unitCocycle latticeNet⟩

/-- The non-trivial simple object `latticePhaseCocycle` in `FiniteStatCocycle latticeNet`. -/
@[reducible, expose] noncomputable def latticePhaseFiniteStatCocycle :
    FiniteStatCocycle latticeNet :=
  ⟨latticePhaseCocycle, latticePhaseCocycle_hasFiniteStatistics⟩

private theorem binary_isDirectSum_two_iff {B : CStarCategory} [B.HasIdentities]
    (x y z : B.Obj) (ι : ∀ i : Fin ([x, y] : List B.Obj).length, B.Hom ([x, y].get i) z) :
    B.IsDirectSum [x, y] z ι ↔
      B.IsIsometry (ι 0) ∧ B.IsIsometry (ι 1) ∧
        B.comp (ι 0) (B.starHom (ι 0)) + B.comp (ι 1) (B.starHom (ι 1)) = B.idObj z := by
  have h2 : (∑ i : Fin ([x, y] : List B.Obj).length, B.comp (ι i) (B.starHom (ι i))) =
      B.comp (ι 0) (B.starHom (ι 0)) + B.comp (ι 1) (B.starHom (ι 1)) :=
    Fin.sum_univ_two _
  rw [CStarCategory.isDirectSum_iff, h2]
  exact ⟨fun ⟨hi, hs⟩ => ⟨hi 0, hi 1, hs⟩,
    fun ⟨h0, h1, hs⟩ => ⟨fun i => by fin_cases i <;> assumption, hs⟩⟩

/-- Explicit reducible binary direct-sum witness `I ⊕ latticePhaseCocycle` inside
`FiniteStatCocycle latticeNet`. -/
theorem exists_directSum_latticePhase_unit :
    ∃ (Z : FiniteStatCocycle latticeNet)
      (w : Intertwiner (unitCocycle latticeNet) Z.cocycle)
      (v : Intertwiner latticePhaseCocycle Z.cocycle),
      (finiteStatCocycleCStarCategory latticeNet).IsDirectSum
        [unitFiniteStatCocycle, latticePhaseFiniteStatCocycle] Z
        (finiteStatBinaryDirectSumIncl w v) ∧ ¬ Z.IsIrreducible := by
  obtain ⟨Z, w, v, hds⟩ :=
    isDirectSum_finiteStatCocycle latticeNet_hasNonTrivialLocalAlgebras
      unitFiniteStatCocycle latticePhaseFiniteStatCocycle
  refine ⟨Z, w, v, hds, fun hZ => ?_⟩
  rw [FiniteStatCocycle.isIrreducible_iff] at hZ
  obtain ⟨hw_iso, hv_iso, hsum⟩ := (binary_isDirectSum_two_iff
    (B := finiteStatCocycleCStarCategory latticeNet)
    unitFiniteStatCocycle latticePhaseFiniteStatCocycle Z _).mp hds
  change w.star.comp w = Intertwiner.id (unitCocycle latticeNet) at hw_iso
  change v.star.comp v = Intertwiner.id latticePhaseCocycle at hv_iso
  change w.comp w.star + v.comp v.star = Intertwiner.id Z.cocycle at hsum
  have hwv : w.star.comp v = 0 := by
    have hmul : (w.comp w.star).comp (v.comp v.star) = 0 := by
      calc (w.comp w.star).comp (v.comp v.star)
        _ = (w.comp w.star).comp (Intertwiner.id Z.cocycle - w.comp w.star) := by
          rw [eq_sub_of_add_eq' hsum]
        _ = w.comp w.star - (w.comp w.star).comp (w.comp w.star) := by
          rw [Intertwiner.comp_sub, Intertwiner.comp_id]
        _ = 0 := by
          rw [Intertwiner.comp_assoc, ← Intertwiner.comp_assoc w.star, hw_iso,
            Intertwiner.id_comp, sub_self]
    calc w.star.comp v
      _ = (w.star.comp w).comp ((w.star.comp v).comp (v.star.comp v)) := by
        rw [hw_iso, hv_iso, Intertwiner.id_comp, Intertwiner.comp_id]
      _ = w.star.comp (((w.comp w.star).comp (v.comp v.star)).comp v) := by
        simp only [Intertwiner.comp_assoc]
      _ = 0 := by rw [hmul, Intertwiner.zero_comp, Intertwiner.comp_zero]
  obtain ⟨c, hc⟩ := hZ (w.comp w.star)
  have hcv : (c • Intertwiner.id Z.cocycle).comp v = 0 := by
    rw [← hc, Intertwiner.comp_assoc, hwv, Intertwiner.comp_zero]
  rw [Intertwiner.smul_comp, Intertwiner.id_comp] at hcv
  have hv_ne : v ≠ 0 := by
    intro hz
    have h1 := congrArg (fun f : Intertwiner latticePhaseCocycle latticePhaseCocycle =>
      f.app OpenBall3.unitBall) hv_iso
    change star (v.app OpenBall3.unitBall) * v.app OpenBall3.unitBall = 1 at h1
    rw [hz] at h1
    simp only [Intertwiner.zero_app, star_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hc0 : c = 0 := (smul_eq_zero.mp hcv).resolve_right hv_ne
  have he0 : w.comp w.star = 0 := by rw [hc, hc0, zero_smul]
  have hw_zero : w = 0 := by
    calc w = (w.comp w.star).comp w := by
          rw [Intertwiner.comp_assoc, hw_iso, Intertwiner.comp_id]
      _ = 0 := by rw [he0, Intertwiner.zero_comp]
  have h1 := congrArg (fun f : Intertwiner (unitCocycle latticeNet) (unitCocycle latticeNet) =>
    f.app OpenBall3.unitBall) hw_iso
  change star (w.app OpenBall3.unitBall) * w.app OpenBall3.unitBall = 1 at h1
  rw [hw_zero] at h1
  simp only [Intertwiner.zero_app, star_zero, zero_mul] at h1
  exact zero_ne_one h1

/-- Concrete non-trivial localized, transportable, covariant net morphism in
`\Delta_c(latticeNet)` associated with `latticePhaseCocycle`. -/
noncomputable def latticePhaseNetMorphism : CovariantNetMorphism latticeNet :=
  cocycleToMorphism latticePhaseCocycle

theorem latticePhaseNetMorphism_transporter_ne_one {a o : OpenBall3} (h : a.center ≠ o.center) :
    latticePhaseNetMorphism.transporter a o ≠ 1 :=
  latticePhaseCocycle_transporter_ne_one h

theorem latticePhaseNetMorphism_map_ne_self (o : OpenBall3) :
    latticePhaseNetMorphism.map o o
        ⟨siteOp o.center 0 1, (latticeNet_alg o).symm ▸
          siteOp_mem_regionVN (Metric.mem_closedBall_self o.radius_pos.le) 0 1⟩ ≠
      siteOp o.center 0 1 := by
  have hxmem : siteOp o.center 0 1 ∈ latticeNet.alg o := by
    rw [latticeNet_alg]
    exact siteOp_mem_regionVN (Metric.mem_closedBall_self o.radius_pos.le) 0 1
  change latticePhaseCocycle.rhoAt o o (siteOp o.center 0 1) ≠ siteOp o.center 0 1
  rw [latticePhaseCocycle_rhoAt o o hxmem]
  intro heq
  have hvec := congrArg (fun T : LatticeHilbert →L[ℂ] LatticeHilbert =>
    T (basisVec (Finsupp.single o.center 1))) heq
  have hv1 : (Finsupp.single o.center (1 : Fin 2)) o.center = 1 := Finsupp.single_eq_same
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0_upd : ((Finsupp.single o.center (1 : Fin 2)).update o.center 0) o.center = 0 := by
    simp [Finsupp.update_apply]
  change (localPauliZ o.center) (siteOp o.center 0 1 (localPauliZ o.center
    (basisVec (Finsupp.single o.center 1)))) =
      siteOp o.center 0 1 (basisVec (Finsupp.single o.center 1)) at hvec
  rw [localPauliZ_basisVec, hv1, ite_eq_right h10, neg_one_smul, map_neg, siteOp_basisVec, hv1,
    ite_eq_left rfl, map_neg, localPauliZ_basisVec, h0_upd, ite_eq_left rfl, one_smul] at hvec
  let w0 : LatticeHilbert := basisVec ((Finsupp.single o.center (1 : Fin 2)).update o.center 0)
  have h2 : (2 : ℂ) • w0 = 0 := by
    calc (2 : ℂ) • w0
      _ = w0 + w0 := two_smul ℂ w0
      _ = w0 + -w0 := congrArg (w0 + ·) hvec.symm
      _ = 0 := add_neg_cancel _
  rcases smul_eq_zero.mp h2 with hz | hv
  · norm_num at hz
  · exact basisVec_ne_zero _ hv

theorem latticePhaseNetMorphism_isIrreducible : latticePhaseNetMorphism.IsIrreducible :=
  (isIrreducible_cocycleToMorphism_iff latticePhaseCocycle).mpr latticePhaseCocycle_isIrreducible

end LatticeSectorWitnesses

end Papers.arxiv_2306_08449
