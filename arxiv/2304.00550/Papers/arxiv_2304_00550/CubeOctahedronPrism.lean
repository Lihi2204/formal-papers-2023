module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2304_00550.Faces

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular Cube, Regular Octahedron, and Three-Dimensional Prism Norms

Formalization of Propositions 4.3, 4.4, and 4.6 from Section 4 of Daniil A. Ilyukhin,
"The Fermat--Torricelli problem in normed spaces" (`arXiv:2304.00550v1`):

* **Regular cube norm (`PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)`)**: existence of a 3-point configuration
  with non-unique Fermat--Torricelli locus (`exists_not_subsingleton_fermatTorricelli_cube_three`,
  `exists_injective_not_subsingleton_fermatTorricelli_cube_three`) and segment rigidity whenever
  the locus is not a subsingleton
  (`isNondegenerateSegment_of_not_subsingleton_fermatTorricelli_cube_three`,
  `isNondegenerateSegment_fermatTorricelliFinset_of_not_subsingleton_cube_three`).
* **Regular octahedron norm (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`)**: uniqueness of the Fermat--Torricelli
  point for every 3-point (and general odd-cardinality) configuration
  (`subsingleton_fermatTorricelli_piLp_one_odd`,
  `subsingleton_fermatTorricelli_octahedron_three`,
  `subsingleton_fermatTorricelliFinset_octahedron_three`).
* **Three-dimensional prism norm (`Y × ℝ`, `Module.finrank ℝ Y = 2`)**: existence of an
  `n`-point configuration (`n ≥ 2`) with non-unique Fermat--Torricelli locus
  (`exists_not_subsingleton_fermatTorricelli_prism`,
  `exists_injective_not_subsingleton_fermatTorricelli_prism`), together with coordinate-free
  corollaries for any space linearly isometric to `Y × ℝ`
  (`exists_injective_not_subsingleton_fermatTorricelli_of_isometric_prism`,
  `exists_not_subsingleton_fermatTorricelliFinset_of_isometric_prism`).
-/

public section

namespace Papers.arxiv_2304_00550

open NormedSpace

/-! ### 1. Regular Cube Norm (`PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)`) -/

section RegularCube

private noncomputable def cubeVec (v : Fin 3 → ℝ) : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) :=
  WithLp.toLp ⊤ v

@[simp]
private lemma cubeVec_ofLp (v : Fin 3 → ℝ) (c : Fin 3) : (cubeVec v).ofLp c = v c := rfl

private noncomputable def cubeCoord (c : Fin 3) : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
    (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

@[simp]
private lemma cubeCoord_apply (c : Fin 3) (x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) :
    cubeCoord c x = x.ofLp c := rfl

private lemma abs_ofLp_le_norm_cube (x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) (c : Fin 3) :
    |x.ofLp c| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x c

private lemma norm_cube_le_one_of_forall {x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)}
    (h : ∀ c : Fin 3, |x.ofLp c| ≤ 1) : ‖x‖ ≤ 1 := by
  rw [PiLp.norm_eq_ciSup]
  refine ciSup_le fun c ↦ ?_
  simpa [Real.norm_eq_abs] using h c

private lemma norm_cube_eq_one_of_le_of_eq {x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)}
    (hle : ∀ c : Fin 3, |x.ofLp c| ≤ 1) {c₀ : Fin 3} (heq : |x.ofLp c₀| = 1) : ‖x‖ = 1 :=
  le_antisymm (norm_cube_le_one_of_forall hle) (heq ▸ abs_ofLp_le_norm_cube x c₀)

private lemma norm_cubeCoord_le_one (c : Fin 3) : ‖cubeCoord c‖ ≤ 1 :=
  (cubeCoord c).opNorm_le_bound zero_le_one fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_ofLp_le_norm_cube x c

private lemma cube_sum_single (x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) :
    ∑ c : Fin 3, (x.ofLp c) • PiLp.single ⊤ c (1 : ℝ) = x := by
  ext d
  simp [Pi.single_apply]

private lemma opNorm_strongDual_cube (ψ : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))) :
    ‖ψ‖ = ∑ c : Fin 3, |ψ (PiLp.single ⊤ c (1 : ℝ))| := by
  let a : Fin 3 → ℝ := fun c ↦ ψ (PiLp.single ⊤ c (1 : ℝ))
  have hψ_apply : ∀ x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ), ψ x = ∑ c : Fin 3, x.ofLp c * a c := by
    intro x
    conv_lhs => rw [← cube_sum_single x]
    simp [map_sum, map_smul, smul_eq_mul, a]
  apply le_antisymm
  · refine ψ.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
    rw [Real.norm_eq_abs, hψ_apply x]
    calc |∑ c : Fin 3, x.ofLp c * a c|
        ≤ ∑ c : Fin 3, |x.ofLp c * a c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c : Fin 3, |x.ofLp c| * |a c| := Finset.sum_congr rfl fun c _ ↦ abs_mul _ _
      _ ≤ ∑ c : Fin 3, ‖x‖ * |a c| :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right
            (abs_ofLp_le_norm_cube x c) (abs_nonneg _)
      _ = (∑ c : Fin 3, |a c|) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
  · let s : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) := cubeVec (fun c ↦ if 0 ≤ a c then 1 else -1)
    have hs_norm : ‖s‖ = 1 := norm_cube_eq_one_of_le_of_eq
      (fun c ↦ by dsimp [s]; split_ifs <;> norm_num)
      (c₀ := 0) (by dsimp [s]; split_ifs <;> norm_num)
    have hψs : ψ s = ∑ c : Fin 3, |a c| := by
      rw [hψ_apply s]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [s]; split_ifs with hc
      · rw [one_mul, abs_of_nonneg hc]
      · push Not at hc; rw [neg_one_mul, abs_of_neg hc]
    calc ∑ c : Fin 3, |a c| = ψ s := hψs.symm
      _ ≤ |ψ s| := le_abs_self _
      _ ≤ ‖ψ‖ * ‖s‖ := ψ.le_opNorm s
      _ = ‖ψ‖ := by rw [hs_norm, mul_one]

private noncomputable def cubeActive (ψ : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))) :
    Finset (Fin 3) :=
  Finset.univ.filter (fun c ↦ ψ (PiLp.single ⊤ c (1 : ℝ)) ≠ 0)

private noncomputable def cubeSign (ψ : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)))
    (c : Fin 3) : ℝ :=
  if 0 < ψ (PiLp.single ⊤ c (1 : ℝ)) then 1 else -1

private lemma abs_cubeSign (ψ : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))) (c : Fin 3) :
    |cubeSign ψ c| = 1 := by
  dsimp [cubeSign]; split_ifs <;> norm_num

private lemma cubeSign_mul_self (ψ : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))) (c : Fin 3) :
    cubeSign ψ c * cubeSign ψ c = 1 := by
  dsimp [cubeSign]; split_ifs <;> norm_num

private lemma cubeActive_nonempty {ψ : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))}
    (hψ : ‖ψ‖ = 1) : (cubeActive ψ).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ c : Fin 3, ψ (PiLp.single ⊤ c (1 : ℝ)) = 0 := by
    intro c
    by_contra hc
    have hmem : c ∈ cubeActive ψ := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty c hmem
  have hnorm := opNorm_strongDual_cube ψ
  simp only [hzero, abs_zero, Finset.sum_const_zero] at hnorm
  rw [hnorm] at hψ
  exact zero_ne_one hψ

private lemma mem_cubeFace_iff {ψ : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))}
    (hψ : ‖ψ‖ = 1) {x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ Metric.sphere (0 : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) 1 ∩ {z | ψ z = 1} ↔
      ‖x‖ = 1 ∧ ∀ c ∈ cubeActive ψ, x.ofLp c = cubeSign ψ c := by
  let a : Fin 3 → ℝ := fun c ↦ ψ (PiLp.single ⊤ c (1 : ℝ))
  have hψ_apply : ψ x = ∑ c : Fin 3, x.ofLp c * a c := by
    conv_lhs => rw [← cube_sum_single x]
    simp [map_sum, map_smul, smul_eq_mul, a]
  have hsum_abs : ∑ c : Fin 3, |a c| = 1 := (opNorm_strongDual_cube ψ).symm.trans hψ
  rw [Set.mem_inter_iff, mem_sphere_zero_iff_norm, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx_norm, hx_ψ⟩ ↦ ⟨hx_norm, fun c hc ↦ ?_⟩, fun ⟨hx_norm, hcoord⟩ ↦ ⟨hx_norm, ?_⟩⟩
  · have hle : ∀ d : Fin 3, x.ofLp d * a d ≤ |a d| := fun d ↦
      calc x.ofLp d * a d ≤ |x.ofLp d * a d| := le_abs_self _
        _ = |x.ofLp d| * |a d| := abs_mul _ _
        _ ≤ ‖x‖ * |a d| :=
            mul_le_mul_of_nonneg_right (abs_ofLp_le_norm_cube x d) (abs_nonneg _)
        _ = |a d| := by rw [hx_norm, one_mul]
    have hsum_eq : ∑ d : Fin 3, x.ofLp d * a d = ∑ d : Fin 3, |a d| := by
      rw [← hψ_apply, hx_ψ, hsum_abs]
    have heq_c := (Finset.sum_eq_sum_iff_of_le fun d _ ↦ hle d).mp hsum_eq c (Finset.mem_univ c)
    have ha_ne : a c ≠ 0 := (Finset.mem_filter.mp hc).2
    dsimp [cubeSign]
    split_ifs with hpos
    · rw [abs_of_pos hpos] at heq_c
      exact mul_right_cancel₀ hpos.ne' (heq_c.trans (one_mul _).symm)
    · have hneg : a c < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha_ne
      rw [abs_of_neg hneg] at heq_c
      exact mul_right_cancel₀ hneg.ne (heq_c.trans (neg_one_mul _).symm)
  · rw [hψ_apply, ← hsum_abs]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases ha0 : a c = 0
    · simp [ha0]
    · have hc_mem : c ∈ cubeActive ψ := Finset.mem_filter.mpr ⟨Finset.mem_univ c, ha0⟩
      rw [hcoord c hc_mem]
      dsimp [cubeSign]; split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · have hneg : a c < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha0
        rw [neg_one_mul, abs_of_neg hneg]

private lemma mem_span_cubeFace_iff {ψ : StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))}
    (hψ : ‖ψ‖ = 1) {x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ Submodule.span ℝ (Metric.sphere (0 : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) 1 ∩ {z | ψ z = 1}) ↔
      ∀ c₁ ∈ cubeActive ψ, ∀ c₂ ∈ cubeActive ψ,
        cubeSign ψ c₁ * x.ofLp c₁ = cubeSign ψ c₂ * x.ofLp c₂ := by
  let G : Set (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) := Metric.sphere 0 1 ∩ {z | ψ z = 1}
  constructor
  · intro hx
    let W : Submodule ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) :=
      { carrier := {y | ∀ c₁ ∈ cubeActive ψ, ∀ c₂ ∈ cubeActive ψ,
          cubeSign ψ c₁ * y.ofLp c₁ = cubeSign ψ c₂ * y.ofLp c₂}
        add_mem' := fun {y z} hy hz c₁ hc₁ c₂ hc₂ ↦ by
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, mul_add] at hy hz ⊢
          rw [hy c₁ hc₁ c₂ hc₂, hz c₁ hc₁ c₂ hc₂]
        zero_mem' := fun c₁ _ c₂ _ ↦ by simp
        smul_mem' := fun r {y} hy c₁ hc₁ c₂ hc₂ ↦ by
          simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hy ⊢
          calc cubeSign ψ c₁ * (r * y.ofLp c₁) = r * (cubeSign ψ c₁ * y.ofLp c₁) := by ring
            _ = r * (cubeSign ψ c₂ * y.ofLp c₂) := by rw [hy c₁ hc₁ c₂ hc₂]
            _ = cubeSign ψ c₂ * (r * y.ofLp c₂) := by ring }
    have hle : Submodule.span ℝ G ≤ W := Submodule.span_le.mpr fun y hy c₁ hc₁ c₂ hc₂ ↦ by
      have hcoord := ((mem_cubeFace_iff hψ).mp hy).2
      rw [hcoord c₁ hc₁, hcoord c₂ hc₂, cubeSign_mul_self, cubeSign_mul_self]
    exact hle hx
  · intro hrel
    obtain ⟨c₀, hc₀⟩ := cubeActive_nonempty hψ
    let t : ℝ := cubeSign ψ c₀ * x.ofLp c₀
    let u : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) :=
      cubeVec (fun c ↦ if c ∈ cubeActive ψ then cubeSign ψ c else 0)
    have hu_G : u ∈ G := (mem_cubeFace_iff hψ).mpr
      ⟨norm_cube_eq_one_of_le_of_eq
          (fun c ↦ by dsimp [u]; split_ifs <;> simp [abs_cubeSign])
          (c₀ := c₀) (by dsimp [u]; simp [hc₀, abs_cubeSign]),
        fun c hc ↦ by dsimp [u]; simp [hc]⟩
    have hsingle_span : ∀ d : Fin 3, d ∉ cubeActive ψ →
        PiLp.single ⊤ d (1 : ℝ) ∈ Submodule.span ℝ G := by
      intro d hd
      have hud_G : u + PiLp.single ⊤ d (1 : ℝ) ∈ G := (mem_cubeFace_iff hψ).mpr
        ⟨norm_cube_eq_one_of_le_of_eq
            (fun c ↦ by
              by_cases hcd : c = d
              · subst hcd; simp [u, hd]
              · simp only [PiLp.add_apply, PiLp.single_apply, hcd, ↓reduceIte, add_zero, u,
                  cubeVec_ofLp]
                split_ifs <;> simp [abs_cubeSign])
            (c₀ := d) (by simp [u, hd]),
          fun c hc ↦ by
            have hcd : c ≠ d := fun h ↦ hd (h ▸ hc)
            simp [u, hc, hcd]⟩
      have heq : PiLp.single ⊤ d (1 : ℝ) = (u + PiLp.single ⊤ d (1 : ℝ)) - u := by abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.subset_span hud_G) (Submodule.subset_span hu_G)
    have hdecomp : x = t • u +
        ∑ d ∈ Finset.univ.filter (fun c ↦ c ∉ cubeActive ψ),
          (x.ofLp d) • PiLp.single ⊤ d (1 : ℝ) := by
      ext c
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hcoord_sum : (∑ d ∈ Finset.univ.filter (fun e ↦ e ∉ cubeActive ψ),
            (x.ofLp d) • PiLp.single ⊤ d (1 : ℝ)).ofLp c =
          ∑ d ∈ Finset.univ.filter (fun e ↦ e ∉ cubeActive ψ),
            x.ofLp d * (PiLp.single ⊤ d (1 : ℝ) : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)).ofLp c := by
        change cubeCoord c (∑ d ∈ Finset.univ.filter (fun e ↦ e ∉ cubeActive ψ),
          (x.ofLp d) • PiLp.single ⊤ d (1 : ℝ)) = _
        simp [map_sum, map_smul, smul_eq_mul]
      rw [hcoord_sum]
      by_cases hc : c ∈ cubeActive ψ
      · have hsum0 : ∑ d ∈ Finset.univ.filter (fun e ↦ e ∉ cubeActive ψ),
            x.ofLp d * (PiLp.single ⊤ d (1 : ℝ) : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)).ofLp c = 0 :=
          Finset.sum_eq_zero fun d hd ↦ by
            have hdc : d ≠ c := fun h ↦ (Finset.mem_filter.mp hd).2 (h ▸ hc)
            simp [hdc]
        rw [hsum0, add_zero]
        have hrel_c : cubeSign ψ c * x.ofLp c = t := hrel c hc c₀ hc₀
        calc x.ofLp c = (cubeSign ψ c * cubeSign ψ c) * x.ofLp c := by
              rw [cubeSign_mul_self, one_mul]
          _ = (cubeSign ψ c * x.ofLp c) * cubeSign ψ c := by ring
          _ = t * u.ofLp c := by rw [hrel_c]; simp [u, hc]
      · have hsum_c : ∑ d ∈ Finset.univ.filter (fun e ↦ e ∉ cubeActive ψ),
            x.ofLp d * (PiLp.single ⊤ d (1 : ℝ) : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)).ofLp c =
              x.ofLp c := by
          rw [Finset.sum_eq_single c]
          · simp
          · intro d _ hdc; simp [hdc]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩) hnot
        rw [hsum_c]
        simp [u, hc]
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ t (Submodule.subset_span hu_G))
      (Submodule.sum_mem _ fun d hd ↦
        Submodule.smul_mem _ _ (hsingle_span d (Finset.mem_filter.mp hd).2))

/-- **Proposition 4.3 (existence part, tuple form)**: in the regular cube norm
`PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)`, there exists an injective 3-tuple whose Fermat--Torricelli locus
is not a subsingleton. -/
theorem exists_injective_not_subsingleton_fermatTorricelli_cube_three :
    ∃ p : Fin 3 → PiLp ⊤ (fun _ : Fin 3 ↦ ℝ),
      Function.Injective p ∧ ¬ (fermatTorricelliSet p).Subsingleton := by
  let p : Fin 3 → PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) :=
    ![cubeVec ![1, 1, 0], cubeVec ![-1, 1, 0], cubeVec ![-1, -1, 0]]
  have hp_inj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hij
      norm_num [p] at h0
    · have h0 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hij
      norm_num [p] at h0
    · have h0 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hij
      norm_num [p] at h0
    · rfl
    · have h1 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hij
      norm_num [p] at h1
    · have h0 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hij
      norm_num [p] at h0
    · have h1 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hij
      norm_num [p] at h1
    · rfl
  let φ : Fin 3 → StrongDual ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) := fun i ↦
    if i = 0 then (1 / 2 : ℝ) • cubeCoord 0 + (1 / 2 : ℝ) • cubeCoord 1
    else if i = 1 then -(1 / 2 : ℝ) • cubeCoord 0 + (1 / 2 : ℝ) • cubeCoord 1
    else -cubeCoord 1
  have hφ_le : ∀ i : Fin 3, ‖φ i‖ ≤ 1 := by
    intro i; fin_cases i
    · refine (φ 0).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [Real.norm_eq_abs, one_mul]
      calc |(1 / 2 : ℝ) * x.ofLp 0 + (1 / 2 : ℝ) * x.ofLp 1|
          ≤ |(1 / 2 : ℝ) * x.ofLp 0| + |(1 / 2 : ℝ) * x.ofLp 1| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |x.ofLp 0| + (1 / 2 : ℝ) * |x.ofLp 1| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖x‖ := by
            linarith [abs_ofLp_le_norm_cube x 0, abs_ofLp_le_norm_cube x 1]
        _ = ‖x‖ := by ring
    · refine (φ 1).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [Real.norm_eq_abs, one_mul]
      calc |-(1 / 2 : ℝ) * x.ofLp 0 + (1 / 2 : ℝ) * x.ofLp 1|
          ≤ |-(1 / 2 : ℝ) * x.ofLp 0| + |(1 / 2 : ℝ) * x.ofLp 1| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |x.ofLp 0| + (1 / 2 : ℝ) * |x.ofLp 1| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖x‖ := by
            linarith [abs_ofLp_le_norm_cube x 0, abs_ofLp_le_norm_cube x 1]
        _ = ‖x‖ := by ring
    · simpa [φ, norm_neg] using norm_cubeCoord_le_one 1
  have hφ_sum : ∑ i : Fin 3, φ i = 0 := by
    ext x
    simp only [Fin.sum_univ_three, add_apply, smul_apply, zero_apply, smul_eq_mul,
      cubeCoord_apply, φ, ↓reduceIte, Fin.isValue, one_ne_zero]
    norm_num
    ring
  let x₀ : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) := cubeVec ![0, 0, 0]
  let x₁ : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) := cubeVec ![0, 0, 1]
  have hx₀_mem : x₀ ∈ fermatTorricelliSet p := by
    refine mem_fermatTorricelliSet_of_norming hφ_le (fun i ↦ ?_) hφ_sum
    have hnorm : ‖p i - x₀‖ = 1 := norm_cube_eq_one_of_le_of_eq
      (fun c ↦ by fin_cases i <;> fin_cases c <;> norm_num [p, x₀])
      (c₀ := 1) (by fin_cases i <;> norm_num [p, x₀])
    rw [hnorm]
    fin_cases i <;> norm_num [φ, p, x₀]
  have hx₁_mem : x₁ ∈ fermatTorricelliSet p := by
    refine mem_fermatTorricelliSet_of_norming hφ_le (fun i ↦ ?_) hφ_sum
    have hnorm : ‖p i - x₁‖ = 1 := norm_cube_eq_one_of_le_of_eq
      (fun c ↦ by fin_cases i <;> fin_cases c <;> norm_num [p, x₁])
      (c₀ := 2) (by fin_cases i <;> norm_num [p, x₁])
    rw [hnorm]
    fin_cases i <;> norm_num [φ, p, x₁]
  refine ⟨p, hp_inj, fun hsub ↦ ?_⟩
  have h2 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 2) (hsub hx₀_mem hx₁_mem)
  norm_num [x₀, x₁] at h2

/-- **Proposition 4.3 (existence part, `Finset` form)**: in the regular cube norm
`PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)`, there exists a 3-element `Finset` whose Fermat--Torricelli locus
is not a subsingleton. -/
theorem exists_not_subsingleton_fermatTorricelli_cube_three :
    ∃ A : Finset (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)),
      A.card = 3 ∧ ¬ (fermatTorricelliFinset A).Subsingleton := by
  obtain ⟨p, hp_inj, hp⟩ := exists_injective_not_subsingleton_fermatTorricelli_cube_three
  let emb : Fin 3 ↪ PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) := ⟨p, hp_inj⟩
  exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hp⟩

private lemma finrank_iInf_span_le_one_of_isConsistentFaceFamily_cube_three
    (F : Fin 3 → Set (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))) (hF : IsConsistentFaceFamily F) :
    Module.finrank ℝ ↥(⨅ i : Fin 3, Submodule.span ℝ (F i)) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hfin2 : 2 ≤ Module.finrank ℝ ↥(⨅ i : Fin 3, Submodule.span ℝ (F i)) := hgt
  obtain ⟨hfaces, φ, hφ, hsum⟩ := isConsistentFaceFamily_iff.mp hF
  let I : Submodule ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)) := ⨅ i : Fin 3, Submodule.span ℝ (F i)
  have hspan_two : ∀ i : Fin 3, 2 ≤ Module.finrank ℝ (Submodule.span ℝ (F i)) := fun i ↦
    hfin2.trans (Submodule.finrank_mono (iInf_le _ i))
  have hcard_le_two : ∀ i : Fin 3, (cubeActive (φ i)).card ≤ 2 := by
    intro i
    have hle3 : (cubeActive (φ i)).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    by_contra hnot2
    have hcard3 : (cubeActive (φ i)).card = 3 := by omega
    have huniv : cubeActive (φ i) = Finset.univ :=
      Finset.eq_univ_of_card _ (hcard3.trans (Fintype.card_fin 3).symm)
    let u : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) := cubeVec (fun c ↦ cubeSign (φ i) c)
    have hle_line : Submodule.span ℝ (F i) ≤ ℝ ∙ u := by
      intro x hx
      rw [(hφ i).2, mem_span_cubeFace_iff (hφ i).1, huniv] at hx
      refine Submodule.mem_span_singleton.mpr ⟨cubeSign (φ i) 0 * x.ofLp 0, ?_⟩
      ext c
      have hrel := hx c (Finset.mem_univ c) 0 (Finset.mem_univ 0)
      simp only [PiLp.smul_apply, smul_eq_mul, u, cubeVec_ofLp]
      calc (cubeSign (φ i) 0 * x.ofLp 0) * cubeSign (φ i) c
          = (cubeSign (φ i) c * x.ofLp c) * cubeSign (φ i) c := by rw [hrel]
        _ = (cubeSign (φ i) c * cubeSign (φ i) c) * x.ofLp c := by ring
        _ = x.ofLp c := by rw [cubeSign_mul_self, one_mul]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h00 := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) h0
      simp only [u, cubeVec_ofLp, PiLp.zero_apply, cubeSign] at h00
      split_ifs at h00 <;> norm_num at h00
    have hfin1 : Module.finrank ℝ (Submodule.span ℝ (F i)) ≤ 1 :=
      (Submodule.finrank_mono hle_line).trans (finrank_span_singleton hu_ne).le
    linarith [hspan_two i]
  by_cases hex2 : ∃ i₀ : Fin 3, (cubeActive (φ i₀)).card = 2
  · obtain ⟨i₀, hi₀_card⟩ := hex2
    have hcompl_card : (Finset.univ \ cubeActive (φ i₀)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hi₀_card]
    obtain ⟨d₀, hd₀_eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hd₀_notMem : d₀ ∉ cubeActive (φ i₀) := by
      have : d₀ ∈ Finset.univ \ cubeActive (φ i₀) := hd₀_eq ▸ Finset.mem_singleton_self d₀
      exact (Finset.mem_sdiff.mp this).2
    let u₀ : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) :=
      cubeVec (fun c ↦ if c ∈ cubeActive (φ i₀) then cubeSign (φ i₀) c else 0)
    obtain ⟨c₀, hc₀⟩ := cubeActive_nonempty (hφ i₀).1
    have hu₀_norm : ‖u₀‖ = 1 := norm_cube_eq_one_of_le_of_eq
      (fun c ↦ by dsimp [u₀]; split_ifs <;> simp [abs_cubeSign])
      (c₀ := c₀) (by dsimp [u₀]; simp [hc₀, abs_cubeSign])
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; exact zero_ne_one hu₀_norm
    let e₀ : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) := PiLp.single ⊤ d₀ (1 : ℝ)
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      have hd := congrArg (fun z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp d₀) h0
      simp [e₀] at hd
    have hspan_i₀_le_two : Module.finrank ℝ (Submodule.span ℝ (F i₀)) ≤ 2 := by
      have hle_sup : Submodule.span ℝ (F i₀) ≤ (ℝ ∙ u₀) ⊔ (ℝ ∙ e₀) := by
        intro x hx
        rw [(hφ i₀).2, mem_span_cubeFace_iff (hφ i₀).1] at hx
        have hx_eq : x = (cubeSign (φ i₀) c₀ * x.ofLp c₀) • u₀ + (x.ofLp d₀) • e₀ := by
          refine PiLp.ext fun c ↦ ?_
          by_cases hc : c ∈ cubeActive (φ i₀)
          · have hcd : c ≠ d₀ := fun h ↦ hd₀_notMem (h ▸ hc)
            have hrel := hx c hc c₀ hc₀
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₀, cubeVec_ofLp, e₀,
              PiLp.single_apply, hc, ↓reduceIte, hcd, mul_zero, add_zero]
            calc x.ofLp c = (cubeSign (φ i₀) c * cubeSign (φ i₀) c) * x.ofLp c := by
                  rw [cubeSign_mul_self, one_mul]
              _ = (cubeSign (φ i₀) c * x.ofLp c) * cubeSign (φ i₀) c := by ring
              _ = (cubeSign (φ i₀) c₀ * x.ofLp c₀) * cubeSign (φ i₀) c := by rw [hrel]
          · have hcd : c = d₀ := by
              have hmem : c ∈ Finset.univ \ cubeActive (φ i₀) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
              rw [hd₀_eq, Finset.mem_singleton] at hmem
              exact hmem
            subst hcd
            simp [u₀, e₀, hd₀_notMem]
        rw [hx_eq]
        exact Submodule.add_mem_sup
          (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
          (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u₀) (ℝ ∙ e₀)
      rw [finrank_span_singleton hu₀_ne, finrank_span_singleton he₀_ne] at hsup_eq
      have hmono := Submodule.finrank_mono hle_sup
      omega
    have hI_eq : I = Submodule.span ℝ (F i₀) :=
      Submodule.eq_of_le_of_finrank_eq (iInf_le _ i₀)
        (le_antisymm (Submodule.finrank_mono (iInf_le _ i₀))
          (hspan_i₀_le_two.trans hfin2))
    have hspan_le : ∀ i : Fin 3, Submodule.span ℝ (F i₀) ≤ Submodule.span ℝ (F i) := fun i ↦
      hI_eq ▸ iInf_le _ i
    have hu₀_span_i₀ : u₀ ∈ Submodule.span ℝ (F i₀) := by
      rw [(hφ i₀).2, mem_span_cubeFace_iff (hφ i₀).1]
      intro c₁ hc₁ c₂ hc₂
      simp [u₀, hc₁, hc₂, cubeSign_mul_self]
    have he₀_span_i₀ : e₀ ∈ Submodule.span ℝ (F i₀) := by
      rw [(hφ i₀).2, mem_span_cubeFace_iff (hφ i₀).1]
      intro c₁ hc₁ c₂ hc₂
      have h1 : c₁ ≠ d₀ := fun h ↦ hd₀_notMem (h ▸ hc₁)
      have h2 : c₂ ≠ d₀ := fun h ↦ hd₀_notMem (h ▸ hc₂)
      simp [e₀, h1, h2]
    have hd₀_not_active : ∀ i : Fin 3, d₀ ∉ cubeActive (φ i) := by
      intro i hd₀_i
      rcases Nat.eq_or_lt_of_le (hcard_le_two i) with h2 | h1
      · obtain ⟨c₂, hc₂_i, hc₂_ne⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (cubeActive (φ i)).card) d₀
        have he₀_i := hspan_le i he₀_span_i₀
        rw [(hφ i).2, mem_span_cubeFace_iff (hφ i).1] at he₀_i
        have hrel := he₀_i d₀ hd₀_i c₂ hc₂_i
        simp only [e₀, PiLp.single_apply, ↓reduceIte, mul_one, hc₂_ne, mul_zero] at hrel
        have habs := congrArg abs hrel
        rw [abs_cubeSign, abs_zero] at habs
        exact one_ne_zero habs
      · have hpos : 1 ≤ (cubeActive (φ i)).card :=
          Finset.card_pos.mpr (cubeActive_nonempty (hφ i).1)
        have hcard1 : (cubeActive (φ i)).card = 1 := by omega
        obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hcard1
        have hd₀_eq_c₁ : d₀ = c₁ := Finset.mem_singleton.mp (hc₁_eq ▸ hd₀_i)
        have hii₀ : i ≠ i₀ := fun h ↦ hd₀_notMem (h ▸ hd₀_i)
        let z : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) :=
          cubeVec (fun c ↦ if c = d₀ then cubeSign (φ i) d₀ else cubeSign (φ i₀) c)
        have hz_norm : ‖z‖ = 1 := norm_cube_eq_one_of_le_of_eq
          (fun c ↦ by dsimp [z]; split_ifs <;> simp [abs_cubeSign])
          (c₀ := d₀) (by dsimp [z]; simp [abs_cubeSign])
        have hz_Fi : z ∈ F i := by
          rw [(hφ i).2, mem_cubeFace_iff (hφ i).1]
          refine ⟨hz_norm, fun c hc ↦ ?_⟩
          have hcd₀ : c = d₀ := (Finset.mem_singleton.mp (hc₁_eq ▸ hc)).trans hd₀_eq_c₁.symm
          subst hcd₀; simp [z]
        have hz_Fi₀ : z ∈ F i₀ := by
          rw [(hφ i₀).2, mem_cubeFace_iff (hφ i₀).1]
          refine ⟨hz_norm, fun c hc ↦ ?_⟩
          have hcd₀ : c ≠ d₀ := fun h ↦ hd₀_notMem (h ▸ hc)
          simp [z, hcd₀]
        exact Set.disjoint_left.mp
          (pairwise_disjoint_of_isConsistentFaceFamily_fin_three hF hii₀) hz_Fi hz_Fi₀
    have hsub_i₀ : ∀ i : Fin 3, cubeActive (φ i) ⊆ cubeActive (φ i₀) := by
      intro i c hc
      have hne : c ≠ d₀ := fun h ↦ hd₀_not_active i (h ▸ hc)
      by_contra hnot
      have hmem : c ∈ Finset.univ \ cubeActive (φ i₀) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hnot⟩
      rw [hd₀_eq, Finset.mem_singleton] at hmem
      exact hne hmem
    have hsign_agree : ∀ i : Fin 3,
        (∀ c ∈ cubeActive (φ i), cubeSign (φ i) c = cubeSign (φ i₀) c) ∨
        (∀ c ∈ cubeActive (φ i), cubeSign (φ i) c = -cubeSign (φ i₀) c) := by
      intro i
      obtain ⟨c₁, hc₁⟩ := cubeActive_nonempty (hφ i).1
      have hu₀_i := hspan_le i hu₀_span_i₀
      rw [(hφ i).2, mem_span_cubeFace_iff (hφ i).1] at hu₀_i
      have hc₁_i₀ : c₁ ∈ cubeActive (φ i₀) := hsub_i₀ i hc₁
      dsimp [cubeSign] at *
      by_cases hpos₁ : 0 < φ i (PiLp.single ⊤ c₁ (1 : ℝ)) <;>
        by_cases hpos₀ : 0 < φ i₀ (PiLp.single ⊤ c₁ (1 : ℝ))
      · left; intro c hc
        have hrel := hu₀_i c hc c₁ hc₁
        simp only [u₀, cubeVec_ofLp, hsub_i₀ i hc, hc₁_i₀, ↓reduceIte, cubeSign, hpos₁, hpos₀]
          at hrel
        split_ifs at hrel ⊢ <;> linarith
      · right; intro c hc
        have hrel := hu₀_i c hc c₁ hc₁
        simp only [u₀, cubeVec_ofLp, hsub_i₀ i hc, hc₁_i₀, ↓reduceIte, cubeSign, hpos₁, hpos₀]
          at hrel
        split_ifs at hrel ⊢ <;> linarith
      · right; intro c hc
        have hrel := hu₀_i c hc c₁ hc₁
        simp only [u₀, cubeVec_ofLp, hsub_i₀ i hc, hc₁_i₀, ↓reduceIte, cubeSign, hpos₁, hpos₀]
          at hrel
        split_ifs at hrel ⊢ <;> linarith
      · left; intro c hc
        have hrel := hu₀_i c hc c₁ hc₁
        simp only [u₀, cubeVec_ofLp, hsub_i₀ i hc, hc₁_i₀, ↓reduceIte, cubeSign, hpos₁, hpos₀]
          at hrel
        split_ifs at hrel ⊢ <;> linarith
    have hpig : ∃ i j : Fin 3, i ≠ j ∧
        ((∀ c ∈ cubeActive (φ i), cubeSign (φ i) c = cubeSign (φ i₀) c) ∧
          (∀ c ∈ cubeActive (φ j), cubeSign (φ j) c = cubeSign (φ i₀) c) ∨
        (∀ c ∈ cubeActive (φ i), cubeSign (φ i) c = -cubeSign (φ i₀) c) ∧
          (∀ c ∈ cubeActive (φ j), cubeSign (φ j) c = -cubeSign (φ i₀) c)) := by
      rcases hsign_agree 0 with h0 | h0 <;> rcases hsign_agree 1 with h1 | h1 <;>
        rcases hsign_agree 2 with h2 | h2
      · exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩
      · exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩
      · exact ⟨0, 2, by decide, Or.inl ⟨h0, h2⟩⟩
      · exact ⟨1, 2, by decide, Or.inr ⟨h1, h2⟩⟩
      · exact ⟨1, 2, by decide, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨0, 2, by decide, Or.inr ⟨h0, h2⟩⟩
      · exact ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩
      · exact ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩
    obtain ⟨i, j, hij, hsame⟩ := hpig
    rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hu₀_Fi : u₀ ∈ F i := by
        rw [(hφ i).2, mem_cubeFace_iff (hφ i).1]
        exact ⟨hu₀_norm, fun c hc ↦ by simp [u₀, hsub_i₀ i hc, hi c hc]⟩
      have hu₀_Fj : u₀ ∈ F j := by
        rw [(hφ j).2, mem_cubeFace_iff (hφ j).1]
        exact ⟨hu₀_norm, fun c hc ↦ by simp [u₀, hsub_i₀ j hc, hj c hc]⟩
      exact Set.disjoint_left.mp
        (pairwise_disjoint_of_isConsistentFaceFamily_fin_three hF hij) hu₀_Fi hu₀_Fj
    · have hnegu₀_Fi : -u₀ ∈ F i := by
        rw [(hφ i).2, mem_cubeFace_iff (hφ i).1]
        exact ⟨by rw [norm_neg, hu₀_norm], fun c hc ↦ by simp [u₀, hsub_i₀ i hc, hi c hc]⟩
      have hnegu₀_Fj : -u₀ ∈ F j := by
        rw [(hφ j).2, mem_cubeFace_iff (hφ j).1]
        exact ⟨by rw [norm_neg, hu₀_norm], fun c hc ↦ by simp [u₀, hsub_i₀ j hc, hj c hc]⟩
      exact Set.disjoint_left.mp
        (pairwise_disjoint_of_isConsistentFaceFamily_fin_three hF hij) hnegu₀_Fi hnegu₀_Fj
  · push Not at hex2
    have hcard1 : ∀ i : Fin 3, (cubeActive (φ i)).card = 1 := fun i ↦ by
      have hpos : 1 ≤ (cubeActive (φ i)).card :=
        Finset.card_pos.mpr (cubeActive_nonempty (hφ i).1)
      have hle2 := hcard_le_two i
      have hne2 := hex2 i
      omega
    choose c hc_eq using fun i ↦ Finset.card_eq_one.mp (hcard1 i)
    have hc_mem : ∀ i : Fin 3, c i ∈ cubeActive (φ i) := fun i ↦
      hc_eq i ▸ Finset.mem_singleton_self (c i)
    have hsingle_val : ∀ i : Fin 3,
        φ i (PiLp.single ⊤ (c i) (1 : ℝ)) = cubeSign (φ i) (c i) := by
      intro i
      have hnorm1 : ∑ d : Fin 3, |φ i (PiLp.single ⊤ d (1 : ℝ))| = 1 :=
        (opNorm_strongDual_cube (φ i)).symm.trans (hφ i).1
      rw [Finset.sum_eq_single (c i)] at hnorm1
      · dsimp [cubeSign]
        split_ifs with hpos
        · rwa [abs_of_pos hpos] at hnorm1
        · have ha_ne : φ i (PiLp.single ⊤ (c i) (1 : ℝ)) ≠ 0 :=
            (Finset.mem_filter.mp (hc_mem i)).2
          have hneg : φ i (PiLp.single ⊤ (c i) (1 : ℝ)) < 0 :=
            lt_of_le_of_ne (not_lt.mp hpos) ha_ne
          rw [abs_of_neg hneg] at hnorm1
          linarith
      · intro d _ hdc
        by_contra hne0
        have hd_mem : d ∈ cubeActive (φ i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ d, abs_ne_zero.mp hne0⟩
        rw [hc_eq i, Finset.mem_singleton] at hd_mem
        exact hdc hd_mem
      · intro hnot; exact absurd (Finset.mem_univ (c i)) hnot
    by_cases hinj : Function.Injective c
    · have hsurj : Function.Surjective c := (Fintype.bijective_iff_injective_and_card c).mpr
        ⟨hinj, rfl⟩ |>.2
      let x : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ) :=
        cubeVec (fun d ↦ ∑ i : Fin 3, if c i = d then cubeSign (φ i) (c i) else 0)
      have hx_coord : ∀ i : Fin 3, x.ofLp (c i) = cubeSign (φ i) (c i) := by
        intro i
        dsimp [x, cubeVec_ofLp]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hinj.ne hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hx_norm : ‖x‖ = 1 := by
        obtain ⟨i₀, hi₀⟩ := hsurj 0
        refine norm_cube_eq_one_of_le_of_eq (fun d ↦ ?_) (c₀ := 0) ?_
        · obtain ⟨i, rfl⟩ := hsurj d
          rw [hx_coord i, abs_cubeSign]
        · rw [← hi₀, hx_coord i₀, abs_cubeSign]
      have hx_mem : ∀ i : Fin 3, x ∈ F i := fun i ↦ by
        rw [(hφ i).2, mem_cubeFace_iff (hφ i).1]
        refine ⟨hx_norm, fun d hd ↦ ?_⟩
        have hdc : d = c i := Finset.mem_singleton.mp (hc_eq i ▸ hd)
        rw [hdc, hx_coord i]
      exact Set.disjoint_left.mp
        (pairwise_disjoint_of_isConsistentFaceFamily_fin_three hF (by decide : (0 : Fin 3) ≠ 1))
        (hx_mem 0) (hx_mem 1)
    · rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, hcij, hij⟩ := hinj
      by_cases hsign_eq : cubeSign (φ i) (c i) = cubeSign (φ j) (c j)
      · obtain ⟨u, hu⟩ := (hfaces i).nonempty
        have hu_Fj : u ∈ F j := by
          rw [(hφ i).2, mem_cubeFace_iff (hφ i).1] at hu
          rw [(hφ j).2, mem_cubeFace_iff (hφ j).1]
          refine ⟨hu.1, fun d hd ↦ ?_⟩
          have hdc : d = c j := Finset.mem_singleton.mp (hc_eq j ▸ hd)
          rw [hdc, ← hcij, hu.2 (c i) (hc_mem i), hsign_eq, hcij]
        exact Set.disjoint_left.mp
          (pairwise_disjoint_of_isConsistentFaceFamily_fin_three hF hij) hu hu_Fj
      · have hsign_neg : cubeSign (φ j) (c j) = -cubeSign (φ i) (c i) := by
          dsimp [cubeSign] at hsign_eq ⊢
          split_ifs at hsign_eq ⊢
          · exact absurd rfl hsign_eq
          · norm_num
          · norm_num
          · exact absurd rfl hsign_eq
        have hφ_neg : φ j = -φ i := by
          ext y
          rw [← cube_sum_single y]
          simp only [map_sum, map_smul, smul_eq_mul, neg_apply]
          rw [Finset.sum_eq_single (c j), Finset.sum_eq_single (c i)]
          · rw [hsingle_val j, hsingle_val i, hsign_neg, hcij]
          · intro d _ hdi
            have hd_not : d ∉ cubeActive (φ i) := by
              rw [hc_eq i, Finset.mem_singleton]; exact hdi
            have h0 : φ i (PiLp.single ⊤ d (1 : ℝ)) = 0 := by
              by_contra hne0
              exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hne0⟩)
            simp [h0]
          · intro hnot; exact absurd (Finset.mem_univ (c i)) hnot
          · intro d _ hdj
            have hd_not : d ∉ cubeActive (φ j) := by
              rw [hc_eq j, Finset.mem_singleton]; exact hdj
            have h0 : φ j (PiLp.single ⊤ d (1 : ℝ)) = 0 := by
              by_contra hne0
              exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hne0⟩)
            simp [h0]
          · intro hnot; exact absurd (Finset.mem_univ (c j)) hnot
        have hk : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ φ k = 0 := by
          fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
          all_goals
            dsimp only at hφ_neg
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hφ_neg
          · refine ⟨2, by decide, by decide, ?_⟩
            ext y; have h := DFunLike.congr_fun hsum y
            simpa [Fin.sum_univ_three, hφ_neg] using h
          · refine ⟨1, by decide, by decide, ?_⟩
            ext y; have h := DFunLike.congr_fun hsum y
            simpa [Fin.sum_univ_three, hφ_neg] using h
          · refine ⟨2, by decide, by decide, ?_⟩
            ext y; have h := DFunLike.congr_fun hsum y
            simpa [Fin.sum_univ_three, hφ_neg] using h
          · refine ⟨0, by decide, by decide, ?_⟩
            ext y; have h := DFunLike.congr_fun hsum y
            simpa [Fin.sum_univ_three, hφ_neg] using h
          · refine ⟨1, by decide, by decide, ?_⟩
            ext y; have h := DFunLike.congr_fun hsum y
            simpa [Fin.sum_univ_three, hφ_neg] using h
          · refine ⟨0, by decide, by decide, ?_⟩
            ext y; have h := DFunLike.congr_fun hsum y
            simpa [Fin.sum_univ_three, hφ_neg] using h
        obtain ⟨k, -, -, hφk0⟩ := hk
        have hnormk := (hφ k).1
        rw [hφk0, norm_zero] at hnormk
        exact zero_ne_one hnormk

/-- **Proposition 4.3 (segment rigidity, tuple form)**: in the regular cube norm
`PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)`, if the Fermat--Torricelli locus of `p : Fin 3 → _ ` is not a
subsingleton, then it is a non-degenerate segment. -/
theorem isNondegenerateSegment_of_not_subsingleton_fermatTorricelli_cube_three
    (p : Fin 3 → PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))
    (hp : ¬ (fermatTorricelliSet p).Subsingleton) :
    IsNondegenerateSegment (fermatTorricelliSet p) :=
  isNondegenerateSegment_of_not_subsingleton_of_finrank_iInf_le_one
    (by decide : 1 ≤ 3) finrank_iInf_span_le_one_of_isConsistentFaceFamily_cube_three hp

/-- **Proposition 4.3 (segment rigidity, `Finset` form)**: in the regular cube norm
`PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)`, if a 3-element `Finset` `A` has non-subsingleton
Fermat--Torricelli locus, then `fermatTorricelliFinset A` is a non-degenerate segment. -/
theorem isNondegenerateSegment_fermatTorricelliFinset_of_not_subsingleton_cube_three
    {A : Finset (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))} (hcard : A.card = 3)
    (hA : ¬ (fermatTorricelliFinset A).Subsingleton) :
    IsNondegenerateSegment (fermatTorricelliFinset A) :=
  isNondegenerateSegment_fermatTorricelliFinset_of_not_subsingleton_of_finrank_iInf_le_one
    (by decide : 1 ≤ 3) finrank_iInf_span_le_one_of_isConsistentFaceFamily_cube_three hcard hA

end RegularCube

/-! ### 2. Regular Octahedron Norm (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`) -/

section RegularOctahedron

private lemma fermatTorricelliObjective_piLp_one {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → PiLp 1 (fun _ : Fin d ↦ ℝ)) (x : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    fermatTorricelliObjective p x =
      ∑ c : Fin d, fermatTorricelliObjective (fun i ↦ (p i).ofLp c) (x.ofLp c) := by
  simp only [fermatTorricelliObjective_apply, PiLp.norm_eq_of_L1, PiLp.sub_apply]
  exact Finset.sum_comm

private lemma mem_fermatTorricelliSet_piLp_one_iff {ι : Type*} [Fintype ι] {d : ℕ}
    {p : ι → PiLp 1 (fun _ : Fin d ↦ ℝ)} {x : PiLp 1 (fun _ : Fin d ↦ ℝ)} :
    x ∈ fermatTorricelliSet p ↔
      ∀ c : Fin d, x.ofLp c ∈ fermatTorricelliSet (fun i ↦ (p i).ofLp c) := by
  simp only [mem_fermatTorricelliSet_iff_objective, fermatTorricelliObjective_piLp_one]
  refine ⟨fun h c₀ r ↦ ?_, fun h y ↦ Finset.sum_le_sum fun c _ ↦ h c (y.ofLp c)⟩
  let y : PiLp 1 (fun _ : Fin d ↦ ℝ) := WithLp.toLp 1 (fun c ↦ if c = c₀ then r else x.ofLp c)
  have hy := h y
  have hsum_eq : ∑ c : Fin d, fermatTorricelliObjective (fun i ↦ (p i).ofLp c) (y.ofLp c) =
      (∑ c ∈ Finset.univ.erase c₀,
        fermatTorricelliObjective (fun i ↦ (p i).ofLp c) (x.ofLp c)) +
      fermatTorricelliObjective (fun i ↦ (p i).ofLp c₀) r := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c hc ↦ ?_) (by simp [y])
    have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
    simp [y, hne]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), add_comm, hsum_eq] at hy
  linarith

private lemma subsingleton_fermatTorricelliSet_real_odd {k : ℕ} (q : Fin (2 * k + 1) → ℝ) :
    (fermatTorricelliSet q).Subsingleton := by
  let σ : Fin (2 * k + 1) ≃ Fin (2 * k + 1) := Tuple.sort q
  have hord : IsOrderedAlongLine (q ∘ σ) :=
    isOrderedAlongLine_iff.mpr ⟨0, 1, q ∘ σ, Tuple.monotone_sort q, fun i ↦ by simp⟩
  have hset : fermatTorricelliSet q = {(q ∘ σ) ⟨k, by omega⟩} := by
    rw [← fermatTorricelliSet_comp_equiv q σ]
    exact fermatTorricelliSet_odd_collinear hord
  rw [hset]
  exact Set.subsingleton_singleton

/-- In `PiLp 1 (fun _ : Fin d ↦ ℝ)`, every odd-cardinality tuple has at most one
Fermat--Torricelli point. -/
theorem subsingleton_fermatTorricelli_piLp_one_odd {k d : ℕ}
    (p : Fin (2 * k + 1) → PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    (fermatTorricelliSet p).Subsingleton := by
  intro x hx y hy
  rw [mem_fermatTorricelliSet_piLp_one_iff] at hx hy
  ext c
  exact subsingleton_fermatTorricelliSet_real_odd (fun i ↦ (p i).ofLp c) (hx c) (hy c)

/-- **Proposition 4.4 (tuple form)**: in the regular octahedron norm
`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`, the Fermat--Torricelli point of any three points is unique. -/
theorem subsingleton_fermatTorricelli_octahedron_three
    (p : Fin 3 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (fermatTorricelliSet p).Subsingleton :=
  subsingleton_fermatTorricelli_piLp_one_odd (k := 1) p

/-- **Proposition 4.4 (`Finset` form)**: in the regular octahedron norm
`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`, the Fermat--Torricelli point of any 3-element `Finset` is unique. -/
theorem subsingleton_fermatTorricelliFinset_octahedron_three
    {A : Finset (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hcard : A.card = 3) :
    (fermatTorricelliFinset A).Subsingleton := by
  let e : Fin 3 ≃ A := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hft : fermatTorricelliSet (fun i ↦ (e i : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) =
      fermatTorricelliFinset A :=
    (fermatTorricelliSet_comp_equiv (fun a : A ↦ (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ))) e).trans
      (fermatTorricelliFinset_def A).symm
  rw [← hft]
  exact subsingleton_fermatTorricelli_octahedron_three _

end RegularOctahedron

/-! ### 3. Three-Dimensional Prism Norm (`Y × ℝ`, `Module.finrank ℝ Y = 2`) -/

section PrismSpace

private lemma exists_linIndep_unit_strongDual_of_finrank_eq_two
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ Y = 2) :
    ∃ ψ₀ ψ₁ : StrongDual ℝ Y, ‖ψ₀‖ = 1 ∧ ‖ψ₁‖ = 1 ∧
      ∀ a b : ℝ, a • ψ₀ + b • ψ₁ = 0 → a = 0 ∧ b = 0 := by
  have hy₀_ne : ∃ y₀ : Y, y₀ ≠ 0 := by
    have hnt : Nontrivial Y := Module.nontrivial_of_finrank_eq_succ (n := 1) hdim
    exact exists_ne 0
  obtain ⟨y₀, hy₀⟩ := hy₀_ne
  obtain ⟨ψ₀, hψ₀⟩ := exists_isNormingFunctional_of_ne_zero hy₀
  have hker_ne : LinearMap.ker ψ₀.toLinearMap ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ₀.toLinearMap
    rw [hbot, finrank_bot, add_zero, hdim] at hrk
    have hle1 : Module.finrank ℝ (LinearMap.range ψ₀.toLinearMap) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range ψ₀.toLinearMap)
    omega
  obtain ⟨y₁, hy₁_mem, hy₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hψ₀_y₁ : ψ₀ y₁ = 0 := LinearMap.mem_ker.mp hy₁_mem
  obtain ⟨ψ₁, hψ₁⟩ := exists_isNormingFunctional_of_ne_zero hy₁_ne
  have hψ₁_y₁_ne : ψ₁ y₁ ≠ 0 := by
    rw [hψ₁.apply_eq]; exact norm_ne_zero_iff.mpr hy₁_ne
  refine ⟨ψ₀, ψ₁, hψ₀.norm_eq, hψ₁.norm_eq, fun a b hab ↦ ?_⟩
  have hb0 : b = 0 := by
    have h1 := congrArg (fun φ : StrongDual ℝ Y ↦ φ y₁) hab
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, hψ₀_y₁, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hψ₁_y₁_ne
  have ha0 : a = 0 := by
    rw [hb0, zero_smul, add_zero, smul_eq_zero] at hab
    refine hab.resolve_right fun hψ0 ↦ ?_
    have hn := hψ₀.norm_eq
    rw [hψ0, norm_zero] at hn
    exact zero_ne_one hn
  exact ⟨ha0, hb0⟩

private lemma exists_consistent_dual_three_of_finrank_eq_two
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ Y = 2) :
    ∃ η₀ η₁ η₂ : StrongDual ℝ Y,
      ‖η₀‖ = 1 ∧ ‖η₁‖ = 1 ∧ ‖η₂‖ = 1 ∧ η₀ + η₁ + η₂ = 0 := by
  obtain ⟨ψ₀, ψ₁, hψ₀, hψ₁, hli⟩ := exists_linIndep_unit_strongDual_of_finrank_eq_two hdim
  let γ : ℝ → StrongDual ℝ Y := fun s ↦
    if s ≤ 1 / 2 then (1 - 2 * s) • ψ₀ + (2 * s) • ψ₁
    else (2 - 2 * s) • ψ₁ + (2 * s - 1) • (-ψ₀)
  have hγ_cont : Continuous γ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun s hs ↦ ?_
    have hs_eq : s = 1 / 2 := hs
    subst hs_eq
    norm_num
  have hγ_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ≠ 0 := by
    intro s hs h0
    dsimp [γ] at h0
    split_ifs at h0 with hhalf
    · obtain ⟨ha, hb⟩ := hli (1 - 2 * s) (2 * s) h0
      linarith
    · have h0' : (1 - 2 * s) • ψ₀ + (2 - 2 * s) • ψ₁ = 0 := by
        calc (1 - 2 * s) • ψ₀ + (2 - 2 * s) • ψ₁
            = (2 - 2 * s) • ψ₁ + (2 * s - 1) • (-ψ₀) := by module
          _ = 0 := h0
      obtain ⟨ha, hb⟩ := hli (1 - 2 * s) (2 - 2 * s) h0'
      linarith
  let u : ℝ → StrongDual ℝ Y := fun s ↦ ‖γ s‖⁻¹ • γ s
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    exact ((hγ_cont.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr (hγ_ne s hs))).smul
      hγ_cont.continuousAt).continuousWithinAt
  have hu_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖u s‖ = 1 := by
    intro s hs
    have hpos : 0 < ‖γ s‖ := norm_pos_iff.mpr (hγ_ne s hs)
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  let f : ℝ → ℝ := fun s ↦ ‖ψ₀ + u s‖
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.add hu_cont).norm
  have hf0 : f 0 = 2 := by
    have hγ0 : γ 0 = ψ₀ := by dsimp [γ]; norm_num
    have hu0 : u 0 = ψ₀ := by dsimp [u]; rw [hγ0, hψ₀, inv_one, one_smul]
    dsimp [f]; rw [hu0, ← two_smul ℝ ψ₀, norm_smul, Real.norm_of_nonneg (by norm_num), hψ₀]
    norm_num
  have hf1 : f 1 = 0 := by
    have hγ1 : γ 1 = -ψ₀ := by dsimp [γ]; split_ifs with h <;> [linarith; norm_num]
    have hu1 : u 1 = -ψ₀ := by dsimp [u]; rw [hγ1, norm_neg, hψ₀, inv_one, one_smul]
    dsimp [f]; rw [hu1, add_neg_cancel, norm_zero]
  obtain ⟨s₀, hs₀, hfs₀⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hf_cont
    (show (1 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨by linarith [hf1], by linarith [hf0]⟩)
  refine ⟨ψ₀, u s₀, -(ψ₀ + u s₀), hψ₀, hu_norm s₀ hs₀, ?_, ?_⟩
  · rw [norm_neg]; exact hfs₀
  · abel

private lemma exists_consistent_dual_of_finrank_eq_two
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ Y = 2) :
    ∀ {n : ℕ}, 2 ≤ n → ∃ η : Fin n → StrongDual ℝ Y, (∀ i, ‖η i‖ = 1) ∧ ∑ i, η i = 0 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt2
    · obtain ⟨ψ₀, -, hψ₀, -, -⟩ := exists_linIndep_unit_strongDual_of_finrank_eq_two hdim
      refine ⟨![ψ₀, -ψ₀], fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩
      fin_cases i <;> simp [hψ₀]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with rfl | hgt3
      · obtain ⟨η₀, η₁, η₂, h0, h1, h2, hsum⟩ :=
          exists_consistent_dual_three_of_finrank_eq_two hdim
        refine ⟨![η₀, η₁, η₂], fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [h0, h1, h2]
        · simpa [Fin.sum_univ_three, add_assoc] using hsum
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        obtain ⟨η, hη_norm, hη_sum⟩ := ih m (by omega) (by omega)
        obtain ⟨ψ₀, -, hψ₀, -, -⟩ := exists_linIndep_unit_strongDual_of_finrank_eq_two hdim
        let η' : Fin (m + 2) → StrongDual ℝ Y := Fin.snoc (Fin.snoc η ψ₀) (-ψ₀)
        refine ⟨η', fun i ↦ ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
          · simp [η', hψ₀]
          · simp [η', hψ₀]
          · simp [η', hη_norm k]
        · simp [η', Fin.sum_univ_castSucc, hη_sum]

/-- **Proposition 4.6 (tuple form)**: for any two-dimensional real normed plane `Y` and any
`n ≥ 2`, there exists an injective `n`-tuple in the prism space `Y × ℝ` whose
Fermat--Torricelli locus is not a subsingleton. -/
theorem exists_injective_not_subsingleton_fermatTorricelli_prism
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ Y = 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : Fin n → Y × ℝ, Function.Injective p ∧ ¬ (fermatTorricelliSet p).Subsingleton := by
  obtain ⟨η, hη_norm, hη_sum⟩ := exists_consistent_dual_of_finrank_eq_two hdim hn
  have hface : ∀ i : Fin n, ∃ u : Y, ‖u‖ = 1 ∧ η i u = 1 := by
    intro i
    obtain ⟨u, hu⟩ := (isUnitSphereFace_of_norm_eq_one (hη_norm i)).nonempty
    rw [Set.mem_inter_iff, mem_sphere_zero_iff_norm, Set.mem_ofPred_eq] at hu
    exact ⟨u, hu.1, hu.2⟩
  choose u hu_norm hu_val using hface
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let t : Fin n → ℝ := fun i ↦ (i.1 : ℝ) / (2 * (n : ℝ))
  have ht_bounds : ∀ i : Fin n, 0 ≤ t i ∧ t i ≤ 1 / 2 := by
    intro i
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
    have hi_le : (i.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr i.2.le
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  let p : Fin n → Y × ℝ := fun i ↦ (u i, t i)
  have hp_inj : Function.Injective p := by
    intro i j hij
    have ht_eq : t i = t j := congrArg Prod.snd hij
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hn_pos.ne').mp ht_eq))
  let φ : Fin n → StrongDual ℝ (Y × ℝ) := fun i ↦
    (η i).comp (ContinuousLinearMap.fst ℝ Y ℝ)
  have hφ_le : ∀ i : Fin n, ‖φ i‖ ≤ 1 := by
    intro i
    refine (φ i).opNorm_le_bound zero_le_one fun z ↦ ?_
    rw [one_mul]
    calc ‖η i z.1‖ ≤ ‖η i‖ * ‖z.1‖ := (η i).le_opNorm z.1
      _ = ‖z.1‖ := by rw [hη_norm i, one_mul]
      _ ≤ max ‖z.1‖ ‖z.2‖ := le_max_left _ _
      _ = ‖z‖ := (Prod.norm_def z).symm
  have hφ_sum : ∑ i : Fin n, φ i = 0 := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    calc (∑ i : Fin n, φ i) z = ∑ i : Fin n, η i z.1 := by simp [sum_apply, φ]
      _ = (∑ i : Fin n, η i) z.1 := by simp [sum_apply]
      _ = 0 := by rw [hη_sum]; rfl
  let x₀ : Y × ℝ := (0, 0)
  let x₁ : Y × ℝ := (0, 1 / 2)
  have hx₀_mem : x₀ ∈ fermatTorricelliSet p := by
    refine mem_fermatTorricelliSet_of_norming hφ_le (fun i ↦ ?_) hφ_sum
    have hsub : p i - x₀ = (u i, t i) := by ext <;> simp [p, x₀]
    have habs : |t i| ≤ 1 := by
      rw [abs_of_nonneg (ht_bounds i).1]
      linarith [(ht_bounds i).2]
    rw [hsub, Prod.norm_def, hu_norm i, Real.norm_eq_abs, max_eq_left habs]
    simp [φ, hu_val i]
  have hx₁_mem : x₁ ∈ fermatTorricelliSet p := by
    refine mem_fermatTorricelliSet_of_norming hφ_le (fun i ↦ ?_) hφ_sum
    have hsub : p i - x₁ = (u i, t i - 1 / 2) := by ext <;> simp [p, x₁]
    have habs : |t i - 1 / 2| ≤ 1 := by
      rw [abs_le]
      refine ⟨by linarith [(ht_bounds i).1], by linarith [(ht_bounds i).2]⟩
    rw [hsub, Prod.norm_def, hu_norm i, Real.norm_eq_abs, max_eq_left habs]
    simp [φ, hu_val i]
  refine ⟨p, hp_inj, fun hsub ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 / 2 := congrArg Prod.snd (hsub hx₀_mem hx₁_mem)
  norm_num at h01

/-- **Proposition 4.6 (`Finset` form)**: for any two-dimensional real normed plane `Y` and any
`n ≥ 2`, there exists an `n`-element `Finset` in the prism space `Y × ℝ` whose
Fermat--Torricelli locus is not a subsingleton. -/
theorem exists_not_subsingleton_fermatTorricelli_prism
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hdim : Module.finrank ℝ Y = 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Finset (Y × ℝ), A.card = n ∧ ¬ (fermatTorricelliFinset A).Subsingleton := by
  obtain ⟨p, hp_inj, hp⟩ := exists_injective_not_subsingleton_fermatTorricelli_prism hdim hn
  let emb : Fin n ↪ Y × ℝ := ⟨p, hp_inj⟩
  exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hp⟩

/-- In any real normed space `X` linearly isometric to a prism `Y × ℝ` with
`Module.finrank ℝ Y = 2`, for every `n ≥ 2` there exists an injective `n`-tuple in `X` whose
Fermat--Torricelli locus is not a subsingleton. -/
theorem exists_injective_not_subsingleton_fermatTorricelli_of_isometric_prism
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y × ℝ) (hdim : Module.finrank ℝ Y = 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : Fin n → X, Function.Injective p ∧ ¬ (fermatTorricelliSet p).Subsingleton := by
  obtain ⟨q, hq_inj, hq⟩ := exists_injective_not_subsingleton_fermatTorricelli_prism hdim hn
  refine ⟨e.symm ∘ q, e.symm.injective.comp hq_inj, fun hsub ↦ hq ?_⟩
  rw [fermatTorricelliSet_comp_linearIsometryEquiv e.symm q] at hsub
  intro y₁ hy₁ y₂ hy₂
  exact e.symm.injective (hsub ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩)

/-- In any real normed space `X` linearly isometric to a prism `Y × ℝ` with
`Module.finrank ℝ Y = 2`, for every `n ≥ 2` there exists an `n`-element `Finset` in `X` whose
Fermat--Torricelli locus is not a subsingleton. -/
theorem exists_not_subsingleton_fermatTorricelliFinset_of_isometric_prism
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y × ℝ) (hdim : Module.finrank ℝ Y = 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Finset X, A.card = n ∧ ¬ (fermatTorricelliFinset A).Subsingleton := by
  obtain ⟨p, hp_inj, hp⟩ :=
    exists_injective_not_subsingleton_fermatTorricelli_of_isometric_prism e hdim hn
  let emb : Fin n ↪ X := ⟨p, hp_inj⟩
  exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hp⟩

end PrismSpace

end Papers.arxiv_2304_00550
