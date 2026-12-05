module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v1), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.Reflexivity
public import Papers.arxiv_2306_06159.EnvironmentAnd1D

/-!
# GA Fitness Functions, Roulette Wheel Selection, Operators, and Errata Witnesses

Formalizes Section 2.2, Section 3.2, Section 4.4, and the `Eq. (2.3)` / `Eq. (2.5)` fitness and
selection phenomena of Berglund–He–Heyes–Hirst–Jejjala–Lukas,
*New Calabi--Yau Manifolds from Genetic Algorithms* (`arXiv:2306.06159v1`), under standard Lean
axioms:

* `basicFitness_nonpos`, `basicFitness_eq_zero_iff_reflexive`: basic GA fitness (`Eq. (2.2)`).
* `modifiedFitness_nonpos`, `modifiedFitness_eq_zero_iff`, `modifiedFitness_eq_zero_iff_points`,
  `modifiedFitness_eq_zero_iff_vertices`, `modifiedFitness_weight_swap_erratum`: targeted GA
  fitness (`Eq. (2.3)`) and `main.tex:278, 299` weight-swap erratum.
* `fluxFitness_nonpos`, `fluxFitness_eq_zero_iff`, `fluxFitness_eq_zero_iff_dvd_2016`: flux
  fitness (`Eq. (4.1)`).
* `popAvgFitness_le_popMaxFitness`, `exists_fittest_individual`, `rouletteProb_sum_eq_one`,
  `rouletteProb_fittest_ratio`, `rouletteProb_nonneg_iff`, `rouletteProb_nonneg_of_bound`,
  `rouletteProb_le_one_of_nonneg_weights`, `rouletteProb_eq_uniform_of_const`,
  `rouletteProb_negative_counterexample`: roulette selection (`Eq. (2.5)`) and negative-weight
  erratum (`main.tex:223-229`).
* `crossover_involution`, `mutate_involution`, `elitism_monotone`: GA operators & elitism.
-/

public section

open Set Toric.Duality Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding batyrevEulerFourfold crossPolytopePolytope
  finite_isExposed_latticePolytope isIntegralLattice_stdIncl stdIncl stdIncl_apply

namespace Papers.arxiv_2306_06159

section FitnessAndGA

private theorem facetsOf_finite_of_isLatticePolytope {n : ℕ}
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ) :
    (facetsOf Δ).Finite := by
  obtain ⟨T, hT⟩ := hlat
  exact (hT ▸ finite_isExposed_latticePolytope _ T).subset fun _ h ↦ (mem_facetsOf.mp h).1

private theorem ipIndicator_le_one {n : ℕ} (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    ipIndicator Δ ≤ 1 := by rw [ipIndicator_def]; split_ifs <;> norm_num

/-- The basic GA fitness `f(Δ)` (`Eq. (2.2)`) is always nonpositive for nonnegative weights. -/
theorem basicFitness_nonpos {n : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (Δ : Set (StrongDual ℝ (Fin n → ℝ))) : basicFitness w₁ w₂ Δ ≤ 0 := by
  rw [basicFitness_def]
  have h1 : w₁ * (ipIndicator Δ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw₁ (by linarith [ipIndicator_le_one Δ])
  have h2 : 0 ≤ (w₂ / (Set.ncard (facetsOf Δ) : ℝ)) *
      ∑' F : facetsOf Δ, |facetDistance Δ F.1 - 1| :=
    mul_nonneg (div_nonneg hw₂ (Nat.cast_nonneg _)) (tsum_nonneg fun _ ↦ abs_nonneg _)
  linarith

/-- For a lattice polytope `Δ` and positive weights `w₁, w₂ > 0`, `basicFitness w₁ w₂ Δ = 0` iff
`Δ` is reflexive (`main.tex:194-195`). -/
theorem basicFitness_eq_zero_iff_reflexive {n : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ) :
    basicFitness w₁ w₂ Δ = 0 ↔ IsReflexivePolytope (isIntegralLattice_stdIncl n) Δ := by
  rw [isReflexivePolytope_iff_hasIP_and_facetDistance_one hlat, basicFitness_def]
  have hfin := facetsOf_finite_of_isLatticePolytope hlat
  let _ : Fintype (facetsOf Δ) := hfin.fintype
  have hsum_eq : (∑' F : facetsOf Δ, |facetDistance Δ F.1 - 1|) =
      ∑ F : facetsOf Δ, |facetDistance Δ F.1 - 1| :=
    tsum_eq_sum fun _ h ↦ absurd (Finset.mem_univ _) h
  rw [hsum_eq]; constructor
  · intro hfit
    have h1 : w₁ * (ipIndicator Δ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw₁.le (by linarith [ipIndicator_le_one Δ])
    have h2 : 0 ≤ (w₂ / (Set.ncard (facetsOf Δ) : ℝ)) *
        ∑ F : facetsOf Δ, |facetDistance Δ F.1 - 1| :=
      mul_nonneg (div_nonneg hw₂.le (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hIP : HasIP (isIntegralLattice_stdIncl n) Δ := by
      by_contra hnot
      have h0 : ipIndicator Δ = 0 := by rw [ipIndicator_def]; split_ifs; rfl
      rw [h0] at hfit; linarith
    refine ⟨hIP, fun F hF ↦ ?_⟩
    have hw2_pos : 0 < w₂ / (Set.ncard (facetsOf Δ) : ℝ) :=
      div_pos hw₂ (Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr ⟨F, hF⟩))
    have hsum0 : ∑ F : facetsOf Δ, |facetDistance Δ F.1 - 1| = 0 :=
      (mul_eq_zero.mp (by linarith :
        (w₂ / (Set.ncard (facetsOf Δ) : ℝ)) *
          ∑ F : facetsOf Δ, |facetDistance Δ F.1 - 1| = 0)).resolve_left hw2_pos.ne'
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0
    exact sub_eq_zero.mp (abs_eq_zero.mp (hall ⟨F, hF⟩ (Finset.mem_univ _)))
  · rintro ⟨hIP, hdist⟩
    have h1 : ipIndicator Δ = 1 := by rw [ipIndicator_def]; split_ifs; rfl
    have hsum0 : ∑ F : facetsOf Δ, |facetDistance Δ F.1 - 1| = 0 :=
      Finset.sum_eq_zero fun F _ ↦ by simp [hdist F.1 F.2]
    rw [h1, hsum0]; ring

/-- The modified GA fitness `f̃(Δ)` (`Eq. (2.3)`) is always nonpositive for nonnegative weights.
-/
theorem modifiedFitness_nonpos {n : ℕ} {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) (Np₀ Nv₀ : ℕ)
    (Δ : Set (StrongDual ℝ (Fin n → ℝ))) : modifiedFitness w₁ w₂ w₃ w₄ Np₀ Nv₀ Δ ≤ 0 := by
  rw [modifiedFitness_def]
  linarith [basicFitness_nonpos hw₁ hw₂ Δ,
    mul_nonneg hw₃ (abs_nonneg ((numLatticePoints Δ : ℝ) - (Np₀ : ℝ))),
    mul_nonneg hw₄ (abs_nonneg ((numVertices Δ : ℝ) - (Nv₀ : ℝ)))]

/-- Terminal characterization for targeted search (`Eq. (2.3)`): for `w₁, w₂, w₃, w₄ > 0`,
`modifiedFitness = 0` iff `Δ` is reflexive with `N_p(Δ) = N_{p,0}` and `N_v(Δ) = N_{v,0}`. -/
theorem modifiedFitness_eq_zero_iff {n : ℕ} {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw₃ : 0 < w₃) (hw₄ : 0 < w₄) (Np₀ Nv₀ : ℕ) {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ) :
    modifiedFitness w₁ w₂ w₃ w₄ Np₀ Nv₀ Δ = 0 ↔
      IsReflexivePolytope (isIntegralLattice_stdIncl n) Δ ∧
        numLatticePoints Δ = Np₀ ∧ numVertices Δ = Nv₀ := by
  rw [modifiedFitness_def]; refine ⟨fun h ↦ ?_, fun ⟨href, hp, hv⟩ ↦ ?_⟩
  · have hf := basicFitness_nonpos hw₁.le hw₂.le Δ
    have h3 := mul_nonneg hw₃.le (abs_nonneg ((numLatticePoints Δ : ℝ) - (Np₀ : ℝ)))
    have h4 := mul_nonneg hw₄.le (abs_nonneg ((numVertices Δ : ℝ) - (Nv₀ : ℝ)))
    have hp0 := (mul_eq_zero.mp (by linarith :
      w₃ * |(numLatticePoints Δ : ℝ) - (Np₀ : ℝ)| = 0)).resolve_left hw₃.ne'
    have hv0 := (mul_eq_zero.mp (by linarith :
      w₄ * |(numVertices Δ : ℝ) - (Nv₀ : ℝ)| = 0)).resolve_left hw₄.ne'
    exact ⟨(basicFitness_eq_zero_iff_reflexive hw₁ hw₂ hlat).mp (by linarith),
      Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (abs_eq_zero.mp hp0)),
      Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (abs_eq_zero.mp hv0))⟩
  · rw [(basicFitness_eq_zero_iff_reflexive hw₁ hw₂ hlat).mpr href, hp, hv]; simp

/-- Point-targeted fitness variant (`w₃ > 0, w₄ = 0`; cf. `main.tex:278, 299`). -/
theorem modifiedFitness_eq_zero_iff_points {n : ℕ} {w₁ w₂ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw₃ : 0 < w₃) (Np₀ Nv₀ : ℕ) {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ) :
    modifiedFitness w₁ w₂ w₃ 0 Np₀ Nv₀ Δ = 0 ↔
      IsReflexivePolytope (isIntegralLattice_stdIncl n) Δ ∧ numLatticePoints Δ = Np₀ := by
  simpa [modifiedFitness_def] using
    modifiedFitness_eq_zero_iff hw₁ hw₂ hw₃ zero_lt_one Np₀ (numVertices Δ) hlat

/-- Vertex-targeted fitness variant (`w₃ = 0, w₄ > 0`; cf. `main.tex:278, 299`). -/
theorem modifiedFitness_eq_zero_iff_vertices {n : ℕ} {w₁ w₂ w₄ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw₄ : 0 < w₄) (Np₀ Nv₀ : ℕ) {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ) :
    modifiedFitness w₁ w₂ 0 w₄ Np₀ Nv₀ Δ = 0 ↔
      IsReflexivePolytope (isIntegralLattice_stdIncl n) Δ ∧ numVertices Δ = Nv₀ := by
  simpa [modifiedFitness_def] using
    modifiedFitness_eq_zero_iff hw₁ hw₂ zero_lt_one hw₄ (numLatticePoints Δ) Nv₀ hlat

/-- Source erratum counterexample (`main.tex:278, 299`): in `modifiedFitness`, `w₃` penalizes
`N_p` and `w₄` penalizes `N_v`, opposite to the prose swap in Section 3.2 (`main.tex:278`,
`w₃ > 0, w₄ = 0` for `N_{v,0} = 5`, and `main.tex:299`, `w₃ = 0, w₄ > 0` for `N_{p,0}`).
Witnessed on the 1D reflexive polytope `Δ₁ = [-1, 1]` (`N_p = 3`, `N_v = 2`). -/
theorem modifiedFitness_weight_swap_erratum :
    let Δ₁ := stdDotEquiv 1 '' crossPolytopePolytope 1
    IsReflexivePolytope (isIntegralLattice_stdIncl 1) Δ₁ ∧
      numVertices Δ₁ = 2 ∧ numLatticePoints Δ₁ = 3 ∧
      modifiedFitness 1 1 1 0 4 2 Δ₁ ≠ 0 ∧
      modifiedFitness 1 1 1 0 3 5 Δ₁ = 0 ∧
      modifiedFitness 1 1 0 1 3 5 Δ₁ ≠ 0 ∧
      modifiedFitness 1 1 0 1 99 2 Δ₁ = 0 := by
  dsimp only
  have href : IsReflexivePolytope (isIntegralLattice_stdIncl 1)
      (stdDotEquiv 1 '' crossPolytopePolytope 1) := (reflexive1D_unique.1 _).mpr rfl
  have hb : basicFitness 1 1 (stdDotEquiv 1 '' crossPolytopePolytope 1) = 0 :=
    (basicFitness_eq_zero_iff_reflexive zero_lt_one zero_lt_one href.isLatticePolytope).mpr href
  refine ⟨href, numVertices_crossPolytope1, numLatticePoints_crossPolytope1, ?_, ?_, ?_, ?_⟩ <;>
    · rw [modifiedFitness_def, hb, numLatticePoints_crossPolytope1, numVertices_crossPolytope1]
      norm_num

private lemma fluxMod_nonneg (chi : ℤ) : (0 : ℝ) ≤ ((chi % 24 : ℤ) : ℝ) ∧
    (0 : ℝ) ≤ ((chi % 224 : ℤ) : ℝ) ∧ (0 : ℝ) ≤ ((chi % 504 : ℤ) : ℝ) :=
  ⟨by exact_mod_cast Int.emod_nonneg chi (by decide),
   by exact_mod_cast Int.emod_nonneg chi (by decide),
   by exact_mod_cast Int.emod_nonneg chi (by decide)⟩

/-- The flux-divisibility targeted GA fitness (`Eq. (4.1)`, `main.tex:386-392`) is nonpositive
for nonnegative weights. -/
theorem fluxFitness_nonpos {w₁ w₂ w₅ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₅ : 0 ≤ w₅)
    (Δ : Set (StrongDual ℝ (Fin 5 → ℝ))) : fluxFitness w₁ w₂ w₅ Δ ≤ 0 := by
  rw [fluxFitness_def]; dsimp only
  set chi := batyrevEulerFourfold (isIntegralLattice_stdIncl 5) Δ
  obtain ⟨h24, h224, h504⟩ := fluxMod_nonneg chi
  have hpen : 0 ≤ w₅ * (((chi % 24 : ℤ) : ℝ) + ((chi % 224 : ℤ) : ℝ) +
      ((chi % 504 : ℤ) : ℝ)) := mul_nonneg hw₅ (by linarith)
  linarith [basicFitness_nonpos hw₁ hw₂ Δ]

/-- Terminal characterization of `fluxFitness` (`Eq. (4.1)`, `main.tex:386-392`): for positive
weights, `fluxFitness = 0` iff `Δ` is reflexive and `χ(Δ)` is divisible by `24`, `224`, and `504`.
-/
theorem fluxFitness_eq_zero_iff {w₁ w₂ w₅ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₅ : 0 < w₅)
    {Δ : Set (StrongDual ℝ (Fin 5 → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 5)) Δ) :
    fluxFitness w₁ w₂ w₅ Δ = 0 ↔
      IsReflexivePolytope (isIntegralLattice_stdIncl 5) Δ ∧
        ((24 : ℤ) ∣ batyrevEulerFourfold (isIntegralLattice_stdIncl 5) Δ ∧
          (224 : ℤ) ∣ batyrevEulerFourfold (isIntegralLattice_stdIncl 5) Δ ∧
          (504 : ℤ) ∣ batyrevEulerFourfold (isIntegralLattice_stdIncl 5) Δ) := by
  rw [fluxFitness_def]; dsimp only
  set chi := batyrevEulerFourfold (isIntegralLattice_stdIncl 5) Δ
  obtain ⟨h24, h224, h504⟩ := fluxMod_nonneg chi
  refine ⟨fun h ↦ ?_, fun ⟨href, hd24, hd224, hd504⟩ ↦ ?_⟩
  · have hbf := basicFitness_nonpos hw₁.le hw₂.le Δ
    have hpen : 0 ≤ w₅ * (((chi % 24 : ℤ) : ℝ) + ((chi % 224 : ℤ) : ℝ) +
        ((chi % 504 : ℤ) : ℝ)) := mul_nonneg hw₅.le (by linarith)
    have hbf0 : basicFitness w₁ w₂ Δ = 0 := by linarith
    have hsum0 : ((chi % 24 : ℤ) : ℝ) + ((chi % 224 : ℤ) : ℝ) + ((chi % 504 : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp (by linarith : w₅ * _ = 0)).resolve_left hw₅.ne'
    exact ⟨(basicFitness_eq_zero_iff_reflexive hw₁ hw₂ hlat).mp hbf0,
      Int.dvd_of_emod_eq_zero (Int.cast_eq_zero.mp (by linarith : ((chi % 24 : ℤ) : ℝ) = 0)),
      Int.dvd_of_emod_eq_zero (Int.cast_eq_zero.mp (by linarith : ((chi % 224 : ℤ) : ℝ) = 0)),
      Int.dvd_of_emod_eq_zero (Int.cast_eq_zero.mp (by linarith : ((chi % 504 : ℤ) : ℝ) = 0))⟩
  · rw [(basicFitness_eq_zero_iff_reflexive hw₁ hw₂ hlat).mpr href,
      Int.emod_eq_zero_of_dvd hd24, Int.emod_eq_zero_of_dvd hd224, Int.emod_eq_zero_of_dvd hd504]
    norm_num

/-- Equivalently (`lcm(24, 224, 504) = 2016`), `fluxFitness w₁ w₂ w₅ Δ = 0` iff `Δ` is reflexive
and `2016 ∣ χ(Δ)`. -/
theorem fluxFitness_eq_zero_iff_dvd_2016 {w₁ w₂ w₅ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw₅ : 0 < w₅) {Δ : Set (StrongDual ℝ (Fin 5 → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 5)) Δ) :
    fluxFitness w₁ w₂ w₅ Δ = 0 ↔
      IsReflexivePolytope (isIntegralLattice_stdIncl 5) Δ ∧
        (2016 : ℤ) ∣ batyrevEulerFourfold (isIntegralLattice_stdIncl 5) Δ := by
  rw [fluxFitness_eq_zero_iff hw₁ hw₂ hw₅ hlat]
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, h224, h504⟩ ↦ ?_, fun h2016 ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h224; obtain ⟨b, hb⟩ := h504
    exact ⟨a - 2 * b, by linear_combination 9 * ha - 8 * hb⟩
  · exact ⟨dvd_trans ⟨84, by norm_num⟩ h2016, dvd_trans ⟨9, by norm_num⟩ h2016,
      dvd_trans ⟨4, by norm_num⟩ h2016⟩

private theorem popAvgFitness_eq {nPop : ℕ} {α : Type*} (hn : 0 < nPop) (pop : Fin nPop → α)
    (fit : α → ℝ) : popAvgFitness pop fit = (∑ k : Fin nPop, fit (pop k)) / (nPop : ℝ) := by
  rw [popAvgFitness_def]; split_ifs <;> [omega; rfl]

private theorem popMaxFitness_eq {nPop : ℕ} {α : Type*} (hn : 0 < nPop) (pop : Fin nPop → α)
    (fit : α → ℝ) : let _ : Nonempty (Fin nPop) := ⟨⟨0, hn⟩⟩
    popMaxFitness pop fit = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ fit (pop k)) := by
  rw [popMaxFitness_def]; split_ifs; rfl

/-- For any nonempty population, `popAvgFitness pop fit ≤ popMaxFitness pop fit`. -/
theorem popAvgFitness_le_popMaxFitness {nPop : ℕ} {α : Type*} (hn : 0 < nPop)
    (pop : Fin nPop → α) (fit : α → ℝ) : popAvgFitness pop fit ≤ popMaxFitness pop fit := by
  let _ : Nonempty (Fin nPop) := ⟨⟨0, hn⟩⟩
  rw [popAvgFitness_eq hn, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  have hle : ∀ k : Fin nPop, fit (pop k) ≤ popMaxFitness pop fit := fun k ↦ by
    rw [popMaxFitness_eq hn]
    exact Finset.le_sup' (fun j : Fin nPop ↦ fit (pop j)) (Finset.mem_univ k)
  refine (Finset.sum_le_sum fun k _ ↦ hle k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Every nonempty population contains an individual achieving `popMaxFitness pop fit`. -/
theorem exists_fittest_individual {nPop : ℕ} {α : Type*} (hn : 0 < nPop)
    (pop : Fin nPop → α) (fit : α → ℝ) :
    ∃ k : Fin nPop, fit (pop k) = popMaxFitness pop fit := by
  let _ : Nonempty (Fin nPop) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin nPop ↦ fit (pop k))
  exact ⟨k, hk.symm.trans (popMaxFitness_eq hn pop fit).symm⟩

/-- Roulette wheel selection probabilities (`Eq. (2.5)`) sum to `1` on any nonempty population. -/
theorem rouletteProb_sum_eq_one {nPop : ℕ} {α : Type*} (hn : 0 < nPop)
    (pop : Fin nPop → α) (fit : α → ℝ) (alpha : ℝ) :
    ∑ k : Fin nPop, rouletteProb pop fit alpha k = 1 := by
  have hn_ne : (nPop : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [rouletteProb_def]; split_ifs with h0 heq
  · omega
  · simp [hn_ne]
  · have hsum_diff : ∑ k : Fin nPop, (fit (pop k) - popAvgFitness pop fit) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, popAvgFitness_eq hn, mul_div_cancel₀ _ hn_ne, sub_self]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_diff, mul_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_assoc, div_self (sub_ne_zero.mpr heq), mul_one, one_div,
      inv_mul_cancel₀ hn_ne]

/-- Fittest-to-average selection ratio (`main.tex:229`): when `fAvg < fMax`, the fittest
individual has selection probability `alpha / nPop`. -/
theorem rouletteProb_fittest_ratio {nPop : ℕ} {α : Type*} (hn : 0 < nPop)
    (pop : Fin nPop → α) (fit : α → ℝ) (alpha : ℝ)
    (hgap : popAvgFitness pop fit < popMaxFitness pop fit)
    {k : Fin nPop} (hk : fit (pop k) = popMaxFitness pop fit) :
    rouletteProb pop fit alpha k = alpha * (1 / (nPop : ℝ)) := by
  rw [rouletteProb_def]; dsimp only; split_ifs with h0 heq
  · omega
  · linarith
  · rw [hk]; field_simp [sub_ne_zero.mpr hgap.ne']; ring

/-- Nonnegativity criterion for roulette wheel selection probability at individual `k`. -/
theorem rouletteProb_nonneg_iff {nPop : ℕ} {α : Type*} (hn : 0 < nPop)
    (pop : Fin nPop → α) (fit : α → ℝ) (alpha : ℝ)
    (hgap : popAvgFitness pop fit < popMaxFitness pop fit) (k : Fin nPop) :
    0 ≤ rouletteProb pop fit alpha k ↔
      0 ≤ (alpha - 1) * (fit (pop k) - popAvgFitness pop fit) +
        (popMaxFitness pop fit - popAvgFitness pop fit) := by
  rw [rouletteProb_def]; dsimp only; split_ifs with h0 heq
  · omega
  · linarith
  · have hden : 0 < popMaxFitness pop fit - popAvgFitness pop fit := sub_pos.mpr hgap
    rw [mul_nonneg_iff_of_pos_left (one_div_pos.mpr (Nat.cast_pos.mpr hn)), div_nonneg_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith), fun h ↦ Or.inl ⟨h, hden.le⟩⟩

/-- Sufficient condition ensuring every roulette weight is nonnegative. -/
theorem rouletteProb_nonneg_of_bound {nPop : ℕ} {α : Type*} (hn : 0 < nPop)
    (pop : Fin nPop → α) (fit : α → ℝ) (alpha : ℝ)
    (hbound : ∀ k : Fin nPop,
      (alpha - 1) * (popAvgFitness pop fit - fit (pop k)) ≤
        popMaxFitness pop fit - popAvgFitness pop fit) :
    ∀ k : Fin nPop, 0 ≤ rouletteProb pop fit alpha k := fun k ↦ by
  rcases eq_or_lt_of_le (popAvgFitness_le_popMaxFitness hn pop fit) with heq | hgap
  · rw [rouletteProb_def]; dsimp only; split_ifs
    · omega
    · positivity
    · exact absurd heq.symm (by assumption)
  · rw [rouletteProb_nonneg_iff hn pop fit alpha hgap k]; linarith [hbound k]

/-- If all roulette probabilities are nonnegative, each individual probability is at most `1`. -/
theorem rouletteProb_le_one_of_nonneg_weights {nPop : ℕ} {α : Type*} (hn : 0 < nPop)
    (pop : Fin nPop → α) (fit : α → ℝ) (alpha : ℝ)
    (hnn : ∀ j : Fin nPop, 0 ≤ rouletteProb pop fit alpha j) (k : Fin nPop) :
    rouletteProb pop fit alpha k ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)).trans_eq
    (rouletteProb_sum_eq_one hn pop fit alpha)

/-- On a constant-fitness population, roulette selection reduces to `1 / nPop`. -/
theorem rouletteProb_eq_uniform_of_const {nPop : ℕ} {α : Type*} (hn : 0 < nPop)
    (pop : Fin nPop → α) (fit : α → ℝ) (alpha c : ℝ)
    (hconst : ∀ k : Fin nPop, fit (pop k) = c) (k : Fin nPop) :
    rouletteProb pop fit alpha k = 1 / (nPop : ℝ) := by
  have havg : popAvgFitness pop fit = c := by rw [popAvgFitness_eq hn]; simp [hconst, hn.ne']
  have hmax : popMaxFitness pop fit = c := by
    let _ : Nonempty (Fin nPop) := ⟨⟨0, hn⟩⟩
    rw [popMaxFitness_eq hn, show (fun j : Fin nPop ↦ fit (pop j)) = fun _ ↦ c from funext hconst]
    simp
  rw [rouletteProb_def]; dsimp only; split_ifs with h0 hfa
  · omega
  · rfl
  · exact absurd (by rw [havg, hmax]) hfa

private lemma isLatticePolytope_interval1D (a b : ℤ) :
    IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 1))
      (stdDotEquiv 1 '' latticePolytope (stdIncl 1) {fun _ ↦ a, fun _ ↦ b}) := by
  classical
  refine ⟨({fun _ ↦ a, fun _ ↦ b} : Finset (Fin 1 → ℤ)).image stdDotChar, ?_⟩
  rw [latticePolytope_def, latticePolytope_def]
  change (stdDotEquiv 1).toLinearEquiv.toLinearMap '' convexHull ℝ _ = _
  rw [(stdDotEquiv 1).toLinearEquiv.toLinearMap.image_convexHull, Set.image_image,
    Finset.coe_image, Set.image_image]
  congr 1; exact Set.image_congr fun w _ ↦ stdDotEquiv_stdIncl 1 w

private lemma mem_interval1D_iff {a b : ℤ} (hab : a < b) (y : Fin 1 → ℝ) :
    y ∈ latticePolytope (stdIncl 1) {fun _ ↦ a, fun _ ↦ b} ↔
      (a : ℝ) ≤ y 0 ∧ y 0 ≤ (b : ℝ) := by
  refine ⟨fun hy ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have hconv : Convex ℝ {x : Fin 1 → ℝ | (a : ℝ) ≤ x 0 ∧ x 0 ≤ (b : ℝ)} :=
      fun x₁ hx₁ x₂ hx₂ u v hu hv huv ↦ by
        rw [mem_ofPred_eq] at hx₁ hx₂ ⊢; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := add_le_add (mul_le_mul_of_nonneg_left hx₁.1 hu)
          (mul_le_mul_of_nonneg_left hx₂.1 hv)
        have h2 := add_le_add (mul_le_mul_of_nonneg_left hx₁.2 hu)
          (mul_le_mul_of_nonneg_left hx₂.2 hv)
        have ha_eq : u * (a : ℝ) + v * (a : ℝ) = (a : ℝ) := by linear_combination (a : ℝ) * huv
        have hb_eq : u * (b : ℝ) + v * (b : ℝ) = (b : ℝ) := by linear_combination (b : ℝ) * huv
        exact ⟨by linarith, by linarith⟩
    rw [latticePolytope_def] at hy; refine convexHull_min ?_ hconv hy
    rintro _ ⟨z, hz, rfl⟩; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp only [mem_ofPred_eq, stdIncl_apply]
    · exact ⟨le_rfl, by exact_mod_cast hab.le⟩
    · exact ⟨by exact_mod_cast hab.le, le_rfl⟩
  · have hden : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
    let t : ℝ := (y 0 - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hy_eq : y = (1 - t) • stdIncl 1 (fun _ ↦ a) + t • stdIncl 1 (fun _ ↦ b) := by
      ext j; fin_cases j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdIncl_apply]
      dsimp [t]; field_simp [hden.ne']; ring
    rw [hy_eq]; exact (convex_latticePolytope _ _) (mem_latticePolytope_of_mem
      (Finset.mem_insert_self _ _)) (mem_latticePolytope_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) (by linarith) ht0 (by ring)

private lemma basicFitness_interval1D {b : ℤ} (hb : 2 ≤ b) :
    basicFitness 1 1
        (stdDotEquiv 1 '' latticePolytope (stdIncl 1) {fun _ ↦ (-1 : ℤ), fun _ ↦ b}) =
      -(((b : ℝ) + 1) / 2) := by
  let P := latticePolytope (stdIncl 1) {fun _ ↦ (-1 : ℤ), fun _ ↦ b}
  let Δ := stdDotEquiv 1 '' P
  let pNeg : StrongDual ℝ (Fin 1 → ℝ) := stdDotEquiv 1 (fun _ ↦ -1)
  let pPos : StrongDual ℝ (Fin 1 → ℝ) := stdDotEquiv 1 (fun _ ↦ (b : ℝ))
  let u₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hab : (-1 : ℤ) < b := by omega
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hmem_iff : ∀ y : Fin 1 → ℝ, stdDotEquiv 1 y ∈ Δ ↔ (-1 : ℝ) ≤ y 0 ∧ y 0 ≤ (b : ℝ) :=
    fun y ↦ by simpa [Δ, P] using
      ((stdDotEquiv 1).injective.mem_set_image).trans (mem_interval1D_iff hab y)
  have hnot_IP : ¬ HasIP (isIntegralLattice_stdIncl 1) Δ := by
    intro hIP; let e₁ : Fin 1 → ℤ := fun _ ↦ 1; let p₁ := stdDotEquiv 1 u₁
    have hp₁_int : p₁ ∈ interior Δ := by
      rw [mem_interior]; refine ⟨Metric.ball p₁ (1 / 2), fun x hx ↦ ?_,
        Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
      obtain ⟨y, rfl⟩ := (stdDotEquiv 1).surjective x
      have hu₁ : ‖u₁‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num [u₁]
      have hd : ‖stdDotEquiv 1 y - p₁‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hv : |(stdDotEquiv 1 y - p₁) u₁| < 1 / 2 := by
        rw [← Real.norm_eq_abs]; exact (ContinuousLinearMap.le_opNorm _ _).trans_lt
          (by nlinarith [norm_nonneg (stdDotEquiv 1 y - p₁)])
      have hsub : (stdDotEquiv 1 y - p₁) u₁ = y 0 - 1 := by simp [p₁, stdDotEquiv_apply, u₁]
      rw [hsub, abs_lt] at hv; exact (hmem_iff y).mpr ⟨by linarith, by linarith⟩
    have hp₁_c : p₁ = dualCharacter (isIntegralLattice_stdIncl 1) (stdDotChar e₁) :=
      (congrArg (stdDotEquiv 1) (by ext j; dsimp [u₁]; simp [e₁])).trans
        (stdDotEquiv_stdIncl 1 e₁)
    have h1 := congrArg (· e₁) ((hasIP_def _ _).mp hIP |>.2 (stdDotChar e₁) (hp₁_c ▸ hp₁_int))
    simp [stdDotChar_apply, e₁] at h1
  have hip0 : ipIndicator Δ = 0 := by rw [ipIndicator_def]; split_ifs; rfl
  have hpNeg_mem : pNeg ∈ Δ := (hmem_iff _).mpr ⟨le_rfl, by exact_mod_cast hab.le⟩
  have hpPos_mem : pPos ∈ Δ := (hmem_iff _).mpr ⟨by exact_mod_cast hab.le, le_rfl⟩
  have hNeg_fac : {pNeg} ∈ facetsOf Δ := by
    rw [mem_facetsOf]; refine ⟨fun _ ↦ ⟨-evalStrongDual (Fin 1 → ℝ) u₁, ?_⟩,
      singleton_nonempty _, by rw [affineDim_singleton]⟩
    ext x; obtain ⟨y, rfl⟩ := (stdDotEquiv 1).surjective x
    simp only [mem_singleton_iff, mem_ofPred_eq, neg_apply, evalStrongDual_apply,
      stdDotEquiv_apply, Fin.sum_univ_one]
    refine ⟨fun h ↦ ?_, fun ⟨hy, hm⟩ ↦ ?_⟩
    · have hy0 : y 0 = -1 := congrFun ((stdDotEquiv 1).injective h) 0; rw [h]
      refine ⟨hpNeg_mem, fun z hz ↦ ?_⟩; obtain ⟨w, rfl⟩ := (stdDotEquiv 1).surjective z
      have hw := ((hmem_iff w).mp hz).1
      simp only [stdDotEquiv_apply, Fin.sum_univ_one, mul_one, u₁, hy0]; linarith
    · have hy1 := ((hmem_iff y).mp hy).1; have hmin := hm pNeg hpNeg_mem
      simp only [pNeg, stdDotEquiv_apply, Fin.sum_univ_one, mul_one, u₁] at hmin
      have hy0 : y 0 = -1 := by linarith
      congr 1; ext j; fin_cases j; exact hy0
  have hPos_fac : {pPos} ∈ facetsOf Δ := by
    rw [mem_facetsOf]; refine ⟨fun _ ↦ ⟨evalStrongDual (Fin 1 → ℝ) u₁, ?_⟩,
      singleton_nonempty _, by rw [affineDim_singleton]⟩
    ext x; obtain ⟨y, rfl⟩ := (stdDotEquiv 1).surjective x
    simp only [mem_singleton_iff, mem_ofPred_eq, evalStrongDual_apply, stdDotEquiv_apply,
      Fin.sum_univ_one]
    refine ⟨fun h ↦ ?_, fun ⟨hy, hm⟩ ↦ ?_⟩
    · have hy0 : y 0 = (b : ℝ) := congrFun ((stdDotEquiv 1).injective h) 0; rw [h]
      refine ⟨hpPos_mem, fun z hz ↦ ?_⟩; obtain ⟨w, rfl⟩ := (stdDotEquiv 1).surjective z
      have hw := ((hmem_iff w).mp hz).2
      simp only [stdDotEquiv_apply, Fin.sum_univ_one, mul_one, u₁, hy0]; exact hw
    · have hy2 := ((hmem_iff y).mp hy).2; have hmin := hm pPos hpPos_mem
      simp only [pPos, stdDotEquiv_apply, Fin.sum_univ_one, mul_one, u₁] at hmin
      have hy0 : y 0 = (b : ℝ) := by linarith
      congr 1; ext j; fin_cases j; exact hy0
  have hfac_or : ∀ F ∈ facetsOf Δ, F = {pNeg} ∨ F = {pPos} := fun F hF ↦ by
    rw [mem_facetsOf] at hF; obtain ⟨hF_exp, ⟨x₀, hx₀⟩, hdim⟩ := hF
    have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp (by rw [← affineDim_def]; omega)
    have hF_sing : F = {x₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ by
      have hs := vsub_mem_vectorSpan ℝ hx hx₀
      rw [hbot, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hs; exact hs⟩
    have hx₀_ext : x₀ ∈ Δ.extremePoints ℝ := exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.mpr (hF_sing ▸ hF_exp))
    have hΔ_hull : Δ = convexHull ℝ ({pNeg, pPos} : Set (StrongDual ℝ (Fin 1 → ℝ))) := by
      dsimp [Δ, P]; rw [latticePolytope_def]
      change (stdDotEquiv 1).toLinearEquiv.toLinearMap '' convexHull ℝ _ = _
      rw [(stdDotEquiv 1).toLinearEquiv.toLinearMap.image_convexHull, Set.image_image]
      refine congrArg (convexHull ℝ) ?_; ext x
      simp only [mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl | rfl, rfl⟩ <;> [left; right] <;>
          exact congrArg (stdDotEquiv 1) (by ext j; simp [stdIncl_apply])
      · rintro (rfl | rfl) <;> [refine ⟨_, Or.inl rfl, ?_⟩; refine ⟨_, Or.inr rfl, ?_⟩] <;>
          exact congrArg (stdDotEquiv 1) (by ext j; simp [stdIncl_apply])
    rcases extremePoints_convexHull_subset (hΔ_hull ▸ hx₀_ext) with rfl | rfl <;>
      [exact Or.inl hF_sing; exact Or.inr hF_sing]
  have hne_pts : pNeg ≠ pPos := fun h ↦ by
    have h1 := congrArg (· u₁) h; simp only [pNeg, pPos, u₁, stdDotEquiv_apply,
      Fin.sum_univ_one, mul_one] at h1; linarith
  have hne_fac : ({pNeg} : Set (StrongDual ℝ (Fin 1 → ℝ))) ≠ {pPos} :=
    fun h ↦ hne_pts (Set.singleton_eq_singleton_iff.mp h)
  have hfac_eq : facetsOf Δ = {({pNeg} : Set _), {pPos}} :=
    Set.ext fun F ↦ ⟨hfac_or F, fun h ↦ h.elim (· ▸ hNeg_fac) (· ▸ hPos_fac)⟩
  have hncard : Set.ncard (facetsOf Δ) = 2 := by rw [hfac_eq, Set.ncard_pair hne_fac]
  have hd_neg : facetDistance Δ {pNeg} = 1 := by
    refine facetDistance_eq_of_isValidPrimitiveHyperplane hNeg_fac (u := fun _ ↦ -1) ?_
    rw [isValidPrimitiveHyperplane_def]
    let fNeg : (Fin 1 → ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun z ↦ -z 0, map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ ↦ by simp }
    refine ⟨TauCeti.isPrimitive_def.mpr ⟨fNeg, by simp [fNeg]⟩,
      fun x hx ↦ ?_, ?_, pPos, hpPos_mem, ?_⟩
    · obtain ⟨y, rfl⟩ := (stdDotEquiv 1).surjective x; have hy := ((hmem_iff y).mp hx).1
      simp only [stdDotEquiv_apply, Fin.sum_univ_one, stdIncl_apply, Int.cast_neg, Int.cast_one]
      linarith
    · ext x; obtain ⟨y, rfl⟩ := (stdDotEquiv 1).surjective x
      simp only [mem_singleton_iff, mem_ofPred_eq, stdDotEquiv_apply, Fin.sum_univ_one,
        stdIncl_apply, Int.cast_neg, Int.cast_one]
      refine ⟨fun h ↦ ?_, fun ⟨_, hmy⟩ ↦ ?_⟩
      · have hy0 : y 0 = -1 := congrFun ((stdDotEquiv 1).injective h) 0
        rw [h]; exact ⟨hpNeg_mem, by simp [hy0]⟩
      · have hy0 : y 0 = -1 := by linarith
        congr 1; ext j; fin_cases j; exact hy0
    · simp only [pPos, stdDotEquiv_apply, Fin.sum_univ_one, stdIncl_apply, Int.cast_neg,
        Int.cast_one]; linarith
  have hd_pos : facetDistance Δ {pPos} = (b : ℝ) := by
    refine facetDistance_eq_of_isValidPrimitiveHyperplane hPos_fac (u := fun _ ↦ 1) ?_
    rw [isValidPrimitiveHyperplane_def]
    let fPos : (Fin 1 → ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun z ↦ z 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨TauCeti.isPrimitive_def.mpr ⟨fPos, rfl⟩, fun x hx ↦ ?_, ?_, pNeg, hpNeg_mem, ?_⟩
    · obtain ⟨y, rfl⟩ := (stdDotEquiv 1).surjective x
      simpa [stdDotEquiv_apply, stdIncl_apply] using ((hmem_iff y).mp hx).2
    · ext x; obtain ⟨y, rfl⟩ := (stdDotEquiv 1).surjective x
      simp only [mem_singleton_iff, mem_ofPred_eq, stdDotEquiv_apply, Fin.sum_univ_one,
        stdIncl_apply, Int.cast_one, mul_one]
      refine ⟨fun h ↦ ?_, fun ⟨_, hmy⟩ ↦ ?_⟩
      · have hy0 : y 0 = (b : ℝ) := congrFun ((stdDotEquiv 1).injective h) 0
        rw [h]; exact ⟨hpPos_mem, by simp [hy0]⟩
      · congr 1; ext j; fin_cases j; exact hmy
    · simp only [pNeg, stdDotEquiv_apply, Fin.sum_univ_one, stdIncl_apply, Int.cast_one, mul_one]
      exact_mod_cast hab
  let e : Bool ≃ facetsOf Δ :=
    { toFun := fun c ↦ if c then ⟨{pNeg}, hNeg_fac⟩ else ⟨{pPos}, hPos_fac⟩
      invFun := fun F ↦ decide (F.1 = {pNeg})
      left_inv := fun c ↦ by cases c <;> simp [hne_fac.symm]
      right_inv := fun F ↦ Subtype.ext (by
        rcases hfac_or F.1 F.2 with h | h <;> simp [h, hne_fac.symm]) }
  have htsum : (∑' F : facetsOf Δ, |facetDistance Δ F.1 - 1|) = (b : ℝ) - 1 := by
    rw [← e.tsum_eq, tsum_fintype, Fintype.sum_bool]; dsimp [e]; rw [hd_neg, hd_pos]
    rw [sub_self, abs_zero, zero_add, abs_of_nonneg (by linarith)]
  rw [basicFitness_def, hip0, hncard, htsum]; ring

/-- Source erratum counterexample (`main.tex:223-229`): at `α = 3, w₁ = w₂ = 1`, `rouletteProb`
(`Eq. (2.5)`) can be strictly negative on a 3-polytope population (`[-1, 1]`, `[-1, 2]`,
`[-1, 10]`). -/
theorem rouletteProb_negative_counterexample :
    let pop : Fin 3 → Set (StrongDual ℝ (Fin 1 → ℝ)) :=
      ![stdDotEquiv 1 '' crossPolytopePolytope 1,
        stdDotEquiv 1 '' latticePolytope (stdIncl 1) {fun _ ↦ -1, fun _ ↦ 2},
        stdDotEquiv 1 '' latticePolytope (stdIncl 1) {fun _ ↦ -1, fun _ ↦ 10}]
    (∀ k : Fin 3, IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 1)) (pop k)) ∧
      basicFitness 1 1 (pop 0) = 0 ∧
      basicFitness 1 1 (pop 1) = -3 / 2 ∧
      basicFitness 1 1 (pop 2) = -11 / 2 ∧
      rouletteProb pop (basicFitness 1 1) 3 2 = -4 / 7 ∧
      rouletteProb pop (basicFitness 1 1) 3 2 < 0 := by
  intro pop
  have h0_ref : IsReflexivePolytope (isIntegralLattice_stdIncl 1) (pop 0) :=
    (reflexive1D_unique.1 _).mpr rfl
  have hlat : ∀ k : Fin 3,
      IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 1)) (pop k) := fun k ↦ by
    fin_cases k
    · exact h0_ref.isLatticePolytope
    · exact isLatticePolytope_interval1D (-1) 2
    · exact isLatticePolytope_interval1D (-1) 10
  have hf0 : basicFitness 1 1 (pop 0) = 0 :=
    (basicFitness_eq_zero_iff_reflexive zero_lt_one zero_lt_one (hlat 0)).mpr h0_ref
  have hf1 : basicFitness 1 1 (pop 1) = -3 / 2 := by
    simpa [pop] using (basicFitness_interval1D (b := 2) (by decide)).trans (by norm_num)
  have hf2 : basicFitness 1 1 (pop 2) = -11 / 2 := by
    simpa [pop] using (basicFitness_interval1D (b := 10) (by decide)).trans (by norm_num)
  have havg : popAvgFitness pop (basicFitness 1 1) = -7 / 3 := by
    rw [popAvgFitness_eq (by decide), Fin.sum_univ_three, hf0, hf1, hf2]; norm_num
  have hmax : popMaxFitness pop (basicFitness 1 1) = 0 := le_antisymm
    (by rw [popMaxFitness_eq (by decide), Finset.sup'_le_iff]; intro k _
        exact basicFitness_nonpos zero_le_one zero_le_one (pop k))
    (by rw [← hf0, popMaxFitness_eq (by decide)]
        exact Finset.le_sup' (fun k : Fin 3 ↦ basicFitness 1 1 (pop k)) (Finset.mem_univ 0))
  refine ⟨hlat, hf0, hf1, hf2, ?_, ?_⟩ <;>
    · rw [rouletteProb_def]; dsimp only; rw [havg, hmax, hf2,
        ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      norm_num

/-- Single-point crossover at cut `l` is an involution on pairs of bit strings. -/
theorem crossover_involution {N : ℕ} (a b : Fin N → Bool) (l : Fin (N + 1)) :
    let p := crossover a b l
    crossover p.1 p.2 l = (a, b) := by
  dsimp only; rw [crossover_def, crossover_def]; ext i <;> by_cases hi : i.1 < l.1 <;> simp [hi]

/-- Bit-flip mutation with a fixed mask is an involution. -/
theorem mutate_involution {N : ℕ} (g mask : Fin N → Bool) :
    mutate (mutate g mask) mask = g := by
  ext i; rw [mutate_apply, mutate_apply]; cases g i <;> cases mask i <;> rfl

/-- Elitism preserves or improves the maximum population fitness (`main.tex:238`). -/
theorem elitism_monotone {nPop nPop' : ℕ} {α : Type*} (hn' : 0 < nPop')
    (pop : Fin nPop → α) (pop' : Fin nPop' → α) (fit : α → ℝ)
    (hcopy : ∃ k : Fin nPop,
      fit (pop k) = popMaxFitness pop fit ∧ ∃ k' : Fin nPop', pop' k' = pop k) :
    popMaxFitness pop fit ≤ popMaxFitness pop' fit := by
  let _ : Nonempty (Fin nPop') := ⟨⟨0, hn'⟩⟩
  obtain ⟨k, hk, k', hk'⟩ := hcopy
  rw [← hk, ← hk', popMaxFitness_eq hn']
  exact Finset.le_sup' (fun j : Fin nPop' ↦ fit (pop' j)) (Finset.mem_univ k')

end FitnessAndGA

end Papers.arxiv_2306_06159

end
