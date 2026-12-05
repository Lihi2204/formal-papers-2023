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

public import Papers.arxiv_2306_06159.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# One-Dimensional Classification, Environment Cardinalities, and `GL_n` Estimates

Formalizes Sections 3 (Footnote 5), 3.1–3.2, 4.1–4.2, 4.4, and Appendix C of Berglund–He–Heyes–
Hirst–Jejjala–Lukas, *New Calabi--Yau Manifolds from Genetic Algorithms* (`arXiv:2306.06159v1`),
under standard Lean axioms:

1. **One-Dimensional Classification (`Footnote 5`, `main.tex:250-252`)**:
   `reflexive1D_unique` proves that `[-1, 1]` (`stdDotEquiv 1 '' crossPolytopePolytope 1`) is the
   unique 1D reflexive polytope; `numLatticePoints_crossPolytope1` and
   `numVertices_crossPolytope1` establish `N_p = 3` and `N_v = 2` (`N_v = N_p - 1`, `main.tex:303`).
2. **Genotype-Phenotype Environment and `GL_n(𝔽_p)` Formula (Appendix C)**:
   `genotypeEquiv`, `instFintypeEnvMatrix`, `card_envMatrix` (`|E| = 2^{n m ν}`),
   `env_bit_lengths_and_sizes`, `targeted_search_env_size`, `env_size_2d_typo_erratum`
   (`main.tex:260` `10^{36}` vs `2^{36}` typo), `card_GL_zmod_prime`, `table3_glCount_2_4`,
   `table3_glCount_checks`, and the Footnote 7 / Step 2 `GL_n(ℤ)` vs `GL_n(𝔽_p)` errata
   (`footnote7_erratum_n1_L2`, `footnote7_erratum_n2_L1`).

## Main declarations

* `reflexive1D_unique`, `numLatticePoints_crossPolytope1`, `numVertices_crossPolytope1`.
* `genotypeEquiv`, `instFintypeEnvMatrix`, `card_envMatrix`, `env_bit_lengths_and_sizes`,
  `targeted_search_env_size`, `env_size_2d_typo_erratum`.
* `card_GL_zmod_prime`, `table3_glCount_2_4`, `table3_glCount_checks`,
  `footnote7_erratum_n1_L2`, `footnote7_erratum_n2_L1`.

## Source correspondence

Formalizes `main.tex` (Section 3, Footnote 5, Sections 3.1–3.2,
4.1–4.2, 4.4; lines 250–369, 380–391) and `appendices.tex`
(Appendix C, `\label{sec:env}`, `\label{sec:GLnZ}`, Table 3, Footnote 7) of `arXiv:2306.06159v1`.

## Formalization notes

See `Papers/arxiv-2306.06159/README.md` (`## Formalization Notes`) for `main.tex:260`
(`10^{36}` vs `2^{36}`, verified by `env_size_2d_typo_erratum`) and Appendix C Footnote 7 /
Step 2 (`|GL_n(ℤ) ∩ [-L, L]^{n×n}|` vs `|GL_n(𝔽_{2L+1})|`, verified by
`footnote7_erratum_n1_L2` and `footnote7_erratum_n2_L1`).
-/

public section

open Set Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding IsLatticeEquivReflexive IsLatticeEquivReflexive.refl
  ReflexivePolytopeClass crossPolytopePolytope crossPolytopeVertices isIntegralLattice_stdIncl
  isPrimalReflexivePolytope_crossPolytope latticePointCount latticePointCount_congr
  latticePointCount_def reflexivePolytopeSetoid stdIncl stdIncl_apply

namespace Papers.arxiv_2306_06159

open scoped Papers.arxiv_2306_06159

/-! ### 1. One-Dimensional Classification (Section 3, Footnote 5) -/

section Classification1D

private lemma convex_abs_le_one : Convex ℝ {x : Fin 1 → ℝ | |x 0| ≤ 1} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb _
  change |a * x₁ 0 + b * x₂ 0| ≤ 1
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [show |x₁ 0| ≤ 1 from hx₁, show |x₂ 0| ≤ 1 from hx₂])

private lemma mem_crossPolytope1_pos :
    stdIncl 1 (Pi.basisFun ℤ (Fin 1) 0) ∈ crossPolytopePolytope 1 :=
  mem_latticePolytope_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))

private lemma mem_crossPolytope1_neg :
    stdIncl 1 (-Pi.basisFun ℤ (Fin 1) 0) ∈ crossPolytopePolytope 1 :=
  mem_latticePolytope_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))

private lemma mem_crossPolytope1_iff (y : Fin 1 → ℝ) :
    y ∈ crossPolytopePolytope 1 ↔ |y 0| ≤ 1 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hsub : stdIncl 1 '' (crossPolytopeVertices 1 : Set (Fin 1 → ℤ)) ⊆
        {x : Fin 1 → ℝ | |x 0| ≤ 1} := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ Finset.univ.image (Pi.basisFun ℤ (Fin 1)) ∪
          Finset.univ.image (fun j ↦ -Pi.basisFun ℤ (Fin 1) j) := hz
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz'
      rcases hz' with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> fin_cases j <;>
        simp [stdIncl_apply, Pi.basisFun_apply]
    have hy' : y ∈ convexHull ℝ (stdIncl 1 '' (crossPolytopeVertices 1 : Set (Fin 1 → ℤ))) := by
      have hy0 : y ∈ latticePolytope (stdIncl 1) (crossPolytopeVertices 1) := hy
      rwa [latticePolytope_def] at hy0
    exact convexHull_min hsub convex_abs_le_one hy'
  · let a := (1 + y 0) / 2; let b := (1 - y 0) / 2; have hba := abs_le.mp hy
    have hy_eq : y = a • stdIncl 1 (Pi.basisFun ℤ (Fin 1) 0) +
        b • stdIncl 1 (-Pi.basisFun ℤ (Fin 1) 0) := by
      ext j; fin_cases j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdIncl_apply, map_neg,
        Pi.neg_apply, Pi.basisFun_apply, Pi.single_apply]
      dsimp [a, b]; ring
    rw [hy_eq]
    exact (convex_latticePolytope _ _) mem_crossPolytope1_pos mem_crossPolytope1_neg
      (by dsimp [a]; linarith) (by dsimp [b]; linarith) (by dsimp [a, b]; ring)

/-- In dimension `n = 1`, the unique reflexive polytope is `[-1, 1]` (`stdDotEquiv 1 ''
crossPolytopePolytope 1`), and there is precisely one unimodular equivalence class (`Footnote 5`).
-/
theorem reflexive1D_unique :
    (∀ Δ : Set (StrongDual ℝ (Fin 1 → ℝ)),
      IsReflexivePolytope (isIntegralLattice_stdIncl 1) Δ ↔
        Δ = stdDotEquiv 1 '' crossPolytopePolytope 1) ∧
    Set.ncard (Set.univ : Set (ReflexivePolytopeClass (isIntegralLattice_stdIncl 1))) = 1 := by
  let hi := isIntegralLattice_stdIncl 1; let e₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hpol_cross : primalPolar (crossPolytopePolytope 1) =
      stdDotEquiv 1 '' crossPolytopePolytope 1 := by
    ext x; obtain ⟨y, rfl⟩ := (stdDotEquiv 1).surjective x
    rw [(stdDotEquiv 1).injective.mem_set_image, mem_crossPolytope1_iff, mem_primalPolar]
    refine ⟨fun h ↦ ?_, fun hy z hz ↦ ?_⟩
    · have h1 := h _ mem_crossPolytope1_pos; have h2 := h _ mem_crossPolytope1_neg
      simp only [stdDotEquiv_apply, Fin.sum_univ_one, stdIncl_apply, Pi.basisFun_apply,
        Pi.single_apply, ↓reduceIte, Pi.neg_apply, Int.cast_neg, Int.cast_one, mul_one,
        mul_neg] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [mem_crossPolytope1_iff] at hz; simp only [stdDotEquiv_apply, Fin.sum_univ_one]
      nlinarith [(abs_le.mp hy).1, (abs_le.mp hy).2, (abs_le.mp hz).1, (abs_le.mp hz).2]
  have hchar : ∀ Δ, IsReflexivePolytope hi Δ ↔ Δ = stdDotEquiv 1 '' crossPolytopePolytope 1 := by
    intro Δ; refine ⟨fun hΔ ↦ ?_, fun hEq ↦ ?_⟩
    · obtain ⟨S, hS⟩ := hΔ.isLatticePolytope_dualPolar; have hP_conv := hΔ.polar.convex
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        (mem_interior_iff_mem_nhds.mp hΔ.zero_mem_interior_dualPolar)
      have hball_pt : ∀ v : ℝ, |v| < r → (fun _ : Fin 1 ↦ v) ∈ dualPolar Δ := fun v hv ↦ hball (by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
        intro j; fin_cases j; simpa using hv)
      have hy_pos := hball_pt (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)
      have hy_neg := hball_pt (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)
      have hsign : ∀ c : ℝ, (∀ s ∈ S, c * (s 0 : ℝ) ≤ 0) →
          ∀ y ∈ dualPolar Δ, c * y 0 ≤ 0 := fun c hc y hy ↦ by
        have hconv : Convex ℝ {y : Fin 1 → ℝ | c * y 0 ≤ 0} := fun a ha b hb u v hu hv _ ↦ by
          rw [mem_ofPred_eq] at ha hb ⊢
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
        rw [hS, latticePolytope_def] at hy
        exact convexHull_min (by
          rintro _ ⟨s, hs, rfl⟩; rw [mem_ofPred_eq, stdIncl_apply]
          exact hc s (Finset.mem_coe.mp hs)) hconv hy
      obtain ⟨s₁, hs₁, hs₁_pos⟩ : ∃ s₁ ∈ S, (0 : ℤ) < s₁ 0 := by
        by_contra h; push Not at h
        linarith [hsign 1 (fun s hs ↦ by
          have := h s hs; rw [one_mul]; exact_mod_cast this) _ hy_pos]
      obtain ⟨s₂, hs₂, hs₂_neg⟩ : ∃ s₂ ∈ S, s₂ 0 < (0 : ℤ) := by
        by_contra h; push Not at h
        linarith [hsign (-1) (fun s hs ↦ by
          have := h s hs; rw [neg_one_mul, neg_nonpos]; exact_mod_cast (show 0 ≤ s 0 by omega))
          _ hy_neg]
      have hunit_mem : ∀ u₀ s₀ : Fin 1 → ℤ, u₀ 0 ^ 2 = 1 → s₀ ∈ S → 0 < s₀ 0 * u₀ 0 →
          stdIncl 1 u₀ ∈ dualPolar Δ := fun u₀ s₀ hu₀ hs₀ hpos ↦ by
        let t : ℝ := (s₀ 0 * u₀ 0 : ℤ)⁻¹
        have ht_pos : 0 < t := inv_pos.mpr (by exact_mod_cast hpos)
        have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
        have heq : stdIncl 1 u₀ = (1 - t) • (0 : Fin 1 → ℝ) + t • stdIncl 1 s₀ := by
          ext j; fin_cases j; simp only [Pi.add_apply, Pi.smul_apply, smul_zero, stdIncl_apply]
          dsimp [t]; have hu1 : (u₀ 0 : ℝ) ^ 2 = 1 := by exact_mod_cast hu₀
          have hu0 : (u₀ 0 : ℝ) ≠ 0 := by intro h0; simp [h0] at hu1
          have hs0 : (s₀ 0 : ℝ) ≠ 0 := by
            exact_mod_cast (show s₀ 0 ≠ 0 from fun h0 ↦ by simp [h0] at hpos)
          push_cast; field_simp [hs0, hu0]; rw [hu1]; ring
        rw [heq]; exact hP_conv hΔ.zero_mem_dualPolar (hS ▸ mem_latticePolytope_of_mem hs₀)
          (by linarith) ht_pos.le (by ring)
      have he₁_mem := hunit_mem e₁ s₁ (by simp [e₁]) hs₁ (by simpa [e₁] using hs₁_pos)
      have hne₁_mem := hunit_mem (-e₁) s₂ (by simp [e₁]) hs₂ (by simp [e₁]; omega)
      have hbound_dir : ∀ u₀ s : Fin 1 → ℤ, u₀ 0 ^ 2 = 1 → stdIncl 1 u₀ ∈ dualPolar Δ →
          stdIncl 1 (-u₀) ∈ dualPolar Δ → s ∈ S → -1 ≤ s 0 * u₀ 0 :=
        fun u₀ s hu₀ hu hnu hs ↦ by
        by_contra hlt; have hs_le : s 0 * u₀ 0 ≤ -2 := by omega
        have hint : stdIncl 1 (-u₀) ∈ interior (dualPolar Δ) := by
          rw [mem_interior]; refine ⟨Metric.ball (stdIncl 1 (-u₀)) (1 / 2), fun y hy ↦ ?_,
            Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
          rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hy
          have hy0 := abs_lt.mp (by simpa [Real.dist_eq, stdIncl_apply] using hy 0)
          let a : ℝ := (1 - y 0 * (u₀ 0 : ℝ)) / (1 - (s 0 * u₀ 0 : ℤ))
          have hden : 0 < 1 - ((s 0 * u₀ 0 : ℤ) : ℝ) := by
            exact_mod_cast (by omega : 0 < 1 - s 0 * u₀ 0)
          have hden' : 1 - (s 0 : ℝ) * (u₀ 0 : ℝ) ≠ 0 := by
            push_cast at hden; exact hden.ne'
          have hu1 : (u₀ 0 : ℝ) ^ 2 = 1 := by exact_mod_cast hu₀
          have ha0 : 0 ≤ a := div_nonneg (by
            rcases (sq_eq_one_iff.mp hu1) with hu | hu <;> rw [hu] at hy0 ⊢ <;> linarith) hden.le
          have ha1 : a ≤ 1 := (div_le_one hden).mpr (by
            have hle2 : ((s 0 * u₀ 0 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast hs_le
            rcases (sq_eq_one_iff.mp hu1) with hu | hu <;> rw [hu] at hy0 ⊢ <;> linarith)
          have hy_eq : y = (1 - a) • stdIncl 1 u₀ + a • stdIncl 1 s := by
            ext j; fin_cases j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdIncl_apply]
            have ha_mul : a * (1 - (s 0 : ℝ) * (u₀ 0 : ℝ)) = 1 - y 0 * (u₀ 0 : ℝ) := by
              dsimp [a]; push_cast; exact div_mul_cancel₀ _ hden'
            apply mul_right_cancel₀ hden'
            calc y 0 * (1 - (s 0 : ℝ) * (u₀ 0 : ℝ))
                = (1 - (s 0 : ℝ) * (u₀ 0 : ℝ) - (1 - y 0 * (u₀ 0 : ℝ))) * (u₀ 0 : ℝ) +
                    (1 - y 0 * (u₀ 0 : ℝ)) * (s 0 : ℝ) := by
                  rcases sq_eq_one_iff.mp hu1 with hu' | hu' <;> rw [hu'] <;> ring
              _ = ((1 - a) * (u₀ 0 : ℝ) + a * (s 0 : ℝ)) *
                    (1 - (s 0 : ℝ) * (u₀ 0 : ℝ)) := by rw [← ha_mul]; ring
          rw [hy_eq]
          exact hP_conv hu (hS ▸ mem_latticePolytope_of_mem hs) (by linarith) ha0 (by ring)
        have h0_eq := hΔ.lattice_mem_interior_dualPolar_iff.mp hint
        have hu1 : u₀ 0 ≠ 0 := fun h ↦ by simp [h] at hu₀
        exact hu1 (by simpa using congrFun h0_eq 0)
      have hP_eq : dualPolar Δ = crossPolytopePolytope 1 := by
        refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
        · rw [hS, latticePolytope_def] at hy; rw [mem_crossPolytope1_iff]
          refine convexHull_min ?_ convex_abs_le_one hy
          rintro _ ⟨s, hs, rfl⟩
          have hb1 := hbound_dir e₁ s (by simp [e₁]) he₁_mem hne₁_mem (Finset.mem_coe.mp hs)
          have hb2 := hbound_dir (-e₁) s (by simp [e₁]) hne₁_mem he₁_mem (Finset.mem_coe.mp hs)
          simp only [e₁, Pi.neg_apply, mul_one, mul_neg] at hb1 hb2
          change |(s 0 : ℝ)| ≤ 1
          exact abs_le.mpr ⟨by exact_mod_cast hb1, by exact_mod_cast (by omega : s 0 ≤ 1)⟩
        · rw [mem_crossPolytope1_iff] at hy; let a := (1 + y 0) / 2
          have hy_eq : y = (1 - a) • stdIncl 1 (-e₁) + a • stdIncl 1 e₁ := by
            ext j; fin_cases j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdIncl_apply,
              Pi.neg_apply, e₁, Int.cast_neg, Int.cast_one]; dsimp [a]; ring
          rw [hy_eq]; exact hP_conv hne₁_mem he₁_mem (by dsimp [a]; linarith [(abs_le.mp hy).2])
            (by dsimp [a]; linarith [(abs_le.mp hy).1]) (by ring)
      rw [← hΔ.primalPolar_dualPolar, hP_eq, hpol_cross]
    · exact hEq ▸ hpol_cross ▸ (isPrimalReflexivePolytope_crossPolytope 1).polar
  refine ⟨hchar, ?_⟩
  have _ : Subsingleton (ReflexivePolytopeClass hi) := ⟨Quotient.ind₂ fun a b ↦ Quotient.sound (by
    change IsLatticeEquivReflexive (stdIncl 1) a.1 (stdIncl 1) b.1
    rw [(hchar a.1).mp a.2, (hchar b.1).mp b.2]; exact IsLatticeEquivReflexive.refl _ _)⟩
  have hne : Nonempty (ReflexivePolytopeClass hi) :=
    ⟨Quotient.mk (reflexivePolytopeSetoid hi)
      ⟨stdDotEquiv 1 '' crossPolytopePolytope 1, (hchar _).mpr rfl⟩⟩
  let _ : Unique (ReflexivePolytopeClass hi) := uniqueOfSubsingleton hne.some
  rw [Set.ncard_univ, Nat.card_unique]

/-- In dimension `n = 1`, `[-1, 1]` contains `3` lattice points `{-1, 0, 1}`
(`main.tex:303` sharpness witness for `N_v = N_p - 1`). -/
theorem numLatticePoints_crossPolytope1 :
    numLatticePoints (stdDotEquiv 1 '' crossPolytopePolytope 1) = 3 := by
  have hcongr :
      numLatticePoints (stdDotEquiv 1 '' crossPolytopePolytope 1) =
        latticePointCount (stdIncl 1) (crossPolytopePolytope 1) := by
    rw [numLatticePoints_def]
    exact latticePointCount_congr (stdDotCharEquiv 1) (stdDotEquiv 1).toLinearEquiv
      (fun w ↦ by rw [stdDotCharEquiv_apply]; exact stdDotEquiv_stdIncl 1 w)
      (crossPolytopePolytope 1)
  rw [hcongr, latticePointCount_def]
  let S3 : Finset (Fin 1 → ℤ) := {![(-1 : ℤ)], ![0], ![1]}
  have hS3 :
      {z : Fin 1 → ℤ | stdIncl 1 z ∈ crossPolytopePolytope 1} = (S3 : Set (Fin 1 → ℤ)) := by
    ext z
    simp only [mem_ofPred_eq, mem_crossPolytope1_iff, stdIncl_apply, Finset.mem_coe, S3,
      Finset.mem_insert, Finset.mem_singleton]
    have hz_vec : ∀ c : ℤ, (z = ![c]) ↔ z 0 = c := fun c ↦
      ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext i; fin_cases i; exact h⟩
    rw [hz_vec (-1), hz_vec 0, hz_vec 1]
    constructor
    · intro h
      have hi : |z 0| ≤ 1 := by
        have : ((|z 0| : ℤ) : ℝ) ≤ (1 : ℤ) := by push_cast; exact h
        exact_mod_cast this
      have hb := abs_le.mp hi; omega
    · rintro (h | h | h) <;> simp [h]
  rw [hS3, Set.ncard_coe_finset]; decide

/-- In dimension `n = 1`, `[-1, 1]` has `2` vertices `{±1}` (`main.tex:303` sharpness witness for
`N_v = N_p - 1`). -/
theorem numVertices_crossPolytope1 :
    numVertices (stdDotEquiv 1 '' crossPolytopePolytope 1) = 2 := by
  rw [numVertices_def]
  change
    Set.ncard (((stdDotEquiv 1).toLinearEquiv '' crossPolytopePolytope 1).extremePoints ℝ) = 2
  rw [← image_extremePoints (stdDotEquiv 1).toLinearEquiv (crossPolytopePolytope 1),
    Set.ncard_image_of_injective _ (stdDotEquiv 1).toLinearEquiv.injective]
  let p1 : Fin 1 → ℝ := fun _ ↦ 1
  let m1 : Fin 1 → ℝ := fun _ ↦ -1
  have hExt : (crossPolytopePolytope 1).extremePoints ℝ = ({p1, m1} : Set (Fin 1 → ℝ)) := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hx
      have hx_hull : x ∈ (convexHull ℝ
          (stdIncl 1 '' (crossPolytopeVertices 1 : Set (Fin 1 → ℤ)))).extremePoints ℝ := by
        have hx0 :
            x ∈ (latticePolytope (stdIncl 1) (crossPolytopeVertices 1)).extremePoints ℝ := hx
        rwa [latticePolytope_def] at hx0
      rcases extremePoints_convexHull_subset hx_hull with ⟨z, hz, rfl⟩
      have hz' : z ∈ Finset.univ.image (Pi.basisFun ℤ (Fin 1)) ∪
          Finset.univ.image (fun j ↦ -Pi.basisFun ℤ (Fin 1) j) := hz
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz'
      rcases hz' with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> fin_cases j
      · exact Or.inl (by ext i; fin_cases i; simp [p1, stdIncl_apply, Pi.basisFun_apply])
      · exact Or.inr (by ext i; fin_cases i; simp [m1, stdIncl_apply, Pi.basisFun_apply])
    · rintro (rfl | rfl)
      · rw [mem_extremePoints]
        refine ⟨(mem_crossPolytope1_iff p1).mpr (by simp [p1]), fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
        rw [mem_crossPolytope1_iff] at hx₁ hx₂
        rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
        have h0 := congrFun hcomb 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p1] at h0
        have hx1_le := (abs_le.mp hx₁).2; have hx2_le := (abs_le.mp hx₂).2
        have h1 : x₁ 0 = 1 := by nlinarith
        have h2 : x₂ 0 = 1 := by nlinarith
        exact ⟨by ext i; fin_cases i; exact h1, by ext i; fin_cases i; exact h2⟩
      · rw [mem_extremePoints]
        refine ⟨(mem_crossPolytope1_iff m1).mpr (by simp [m1]), fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
        rw [mem_crossPolytope1_iff] at hx₁ hx₂
        rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
        have h0 := congrFun hcomb 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1] at h0
        have hx1_ge := (abs_le.mp hx₁).1; have hx2_ge := (abs_le.mp hx₂).1
        have h1 : x₁ 0 = -1 := by nlinarith
        have h2 : x₂ 0 = -1 := by nlinarith
        exact ⟨by ext i; fin_cases i; exact h1, by ext i; fin_cases i; exact h2⟩
  have hne : p1 ≠ m1 := fun h ↦ by have h0 := congrFun h 0; norm_num [p1, m1] at h0
  rw [hExt, Set.ncard_pair hne]

end Classification1D

/-! ### 2. Appendix C Environment Bijection, `GL_n(𝔽_p)`, and Footnote 7 Erratum -/

section EnvironmentAndGLn

private def natLtPowTwoEquivBool : (ν : ℕ) → {k : ℕ // k < 2 ^ ν} ≃ (Fin ν → Bool)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0, invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun k ↦ Subtype.ext (by
        have hk : k.1 < 1 := by simpa using k.2
        change 0 = k.1; omega)
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  | ν + 1 =>
    let ih := natLtPowTwoEquivBool ν
    { toFun := fun k ↦ Fin.cons (decide (k.1 % 2 = 1))
        (ih ⟨k.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (pow_succ' 2 ν))⟩)
      invFun := fun f ↦
        let q := ih.symm (Fin.tail f)
        ⟨2 * q.1 + (if f 0 then 1 else 0), by
          have hq := q.2; rw [pow_succ]; cases f 0 <;> simp <;> omega⟩
      left_inv := fun k ↦ Subtype.ext (by
        dsimp only; rw [Fin.tail_cons, ih.symm_apply_apply, Fin.cons_zero]
        by_cases hk : k.1 % 2 = 1 <;> simp [hk] <;> omega)
      right_inv := fun f ↦ by
        dsimp only; let q := ih.symm (Fin.tail f); have hq := q.2
        have hsub : (⟨(2 * q.1 + (if f 0 then 1 else 0)) / 2,
            Nat.div_lt_of_lt_mul (by cases f 0 <;> simp <;> omega)⟩ :
            {k : ℕ // k < 2 ^ ν}) = q := Subtype.ext (by (cases f 0 <;> simp); omega)
        have hmod : decide ((2 * q.1 + (if f 0 then 1 else 0)) % 2 = 1) = f 0 := by
          cases f 0 <;> simp
        rw [hsub, ih.apply_symm_apply, hmod, Fin.cons_self_tail] }

/-- Explicit genotype-phenotype bijection `EnvMatrix n m ν xMin ≃ Genotype n m ν`
(`appendices.tex:164-170`). -/
def genotypeEquiv (n m ν : ℕ) (xMin : ℤ) : EnvMatrix n m ν xMin ≃ Genotype n m ν :=
  let intRangeEquivNat :
      {z : ℤ // xMin ≤ z ∧ z < xMin + (2 ^ ν : ℤ)} ≃ {k : ℕ // k < 2 ^ ν} :=
    { toFun := fun z ↦ ⟨(z.1 - xMin).toNat, by
        have hz := z.2; have hpow : ((2 ^ ν : ℕ) : ℤ) = (2 ^ ν : ℤ) := by push_cast; rfl
        exact_mod_cast (by omega : ((z.1 - xMin).toNat : ℤ) < ((2 ^ ν : ℕ) : ℤ))⟩
      invFun := fun k ↦ ⟨xMin + (k.1 : ℤ), by
        have hk : (k.1 : ℤ) < (2 ^ ν : ℤ) := by exact_mod_cast k.2
        omega⟩
      left_inv := fun z ↦ Subtype.ext (by have hz := z.2; dsimp only; omega)
      right_inv := fun _ ↦ Subtype.ext (by dsimp only; omega) }
  let matEquiv : EnvMatrix n m ν xMin ≃
      (Fin n → Fin m → {z : ℤ // xMin ≤ z ∧ z < xMin + (2 ^ ν : ℤ)}) :=
    { toFun := fun X i j ↦ ⟨X.1 i j, X.2 i j⟩
      invFun := fun f ↦ ⟨fun i j ↦ (f i j).1, fun i j ↦ (f i j).2⟩
      left_inv := fun _ ↦ Subtype.ext (by ext i j; rfl), right_inv := fun _ ↦ by ext i j; rfl }
  matEquiv.trans (Equiv.piCongrRight fun _ ↦ Equiv.piCongrRight fun _ ↦
    intRangeEquivNat.trans (natLtPowTwoEquivBool ν))

/-- Canonical `Fintype` instance on `EnvMatrix n m ν xMin` induced by `genotypeEquiv`. -/
scoped instance instFintypeEnvMatrix (n m ν : ℕ) (xMin : ℤ) :
    Fintype (EnvMatrix n m ν xMin) :=
  Fintype.ofEquiv (Genotype n m ν) (genotypeEquiv n m ν xMin).symm

/-- Exact environment size `|E| = 2^{n m ν}` (`Eq. (C.1)`). -/
theorem card_envMatrix (n m ν : ℕ) (xMin : ℤ) :
    Fintype.card (EnvMatrix n m ν xMin) = 2 ^ (n * m * ν) := by
  rw [Fintype.card_congr (genotypeEquiv n m ν xMin),
    Fintype.card_congr (Equiv.cast (genotype_def n m ν)), Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, ← pow_mul]
  congr 1; ring

/-- Environment bit-length and size identities from Sections 3–4 and Appendix C (`36, 168, 100,
150, 90`, and `15 * m` for `n = 5, ν = 3`). -/
theorem env_bit_lengths_and_sizes :
    2 * 6 * 3 = 36 ∧ Fintype.card (EnvMatrix 2 6 3 (-3)) = 2 ^ 36 ∧
    3 * 14 * 4 = 168 ∧ Fintype.card (EnvMatrix 3 14 4 (-7)) = 2 ^ 168 ∧
    4 * 5 * 5 = 100 ∧ Fintype.card (EnvMatrix 4 5 5 (-15)) = 2 ^ 100 ∧
    5 * 6 * 5 = 150 ∧ Fintype.card (EnvMatrix 5 6 5 (-15)) = 2 ^ 150 ∧
    5 * 6 * 3 = 90 ∧ Fintype.card (EnvMatrix 5 6 3 (-4)) = 2 ^ 90 ∧
    ∀ m : ℕ, 5 * m * 3 = 15 * m ∧ Fintype.card (EnvMatrix 5 m 3 (-3)) = 2 ^ (15 * m) := by
  refine ⟨by decide, card_envMatrix 2 6 3 (-3), by decide, card_envMatrix 3 14 4 (-7),
    by decide, card_envMatrix 4 5 5 (-15), by decide, card_envMatrix 5 6 5 (-15),
    by decide, card_envMatrix 5 6 3 (-4), fun m ↦ ⟨by ring, ?_⟩⟩
  rw [card_envMatrix, show 5 * m * 3 = 15 * m from by ring]

/-- Targeted search environment size for `n = 5, m = 10, ν = 3` (`main.tex:391`). -/
theorem targeted_search_env_size :
    5 * 10 * 3 = 150 ∧ Fintype.card (EnvMatrix 5 10 3 (-3)) = 2 ^ 150 := by
  refine ⟨by decide, ?_⟩
  rw [card_envMatrix]

/-- Source typo witness (`main.tex:260`): the 2D GA environment (`n = 2, m = 6, ν = 3`) has
cardinality `2 ^ 36` (`< 10 ^ 11`), not `10 ^ 36`. -/
theorem env_size_2d_typo_erratum :
    Fintype.card (EnvMatrix 2 6 3 (-3)) = 2 ^ 36 ∧ 2 ^ 36 ≠ 10 ^ 36 ∧
      2 ^ 36 < 10 ^ 11 ∧ 10 ^ 11 < 10 ^ 36 := by
  rw [card_envMatrix]
  refine ⟨rfl, by norm_num, by norm_num, by norm_num⟩

/-- When `p = 2 * L + 1` is prime, `Nat.card (GL (Fin n) (ZMod p))` equals `glCountFormula n L`
(`Eq. (C.2)`). -/
theorem card_GL_zmod_prime {n p L : ℕ} [Fact p.Prime] (hp : 2 * L + 1 = p) :
    Nat.card (GL (Fin n) (ZMod p)) = glCountFormula n L := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Matrix.card_GL_field n, glCountFormula_def, ZMod.card, ← hp,
    Fin.prod_univ_eq_prod_range (fun k ↦ (2 * L + 1) ^ n - (2 * L + 1) ^ k)]

/-- Table 3 check (`appendices.tex:208`): `N_GL(2, 4) = 5760`. -/
theorem table3_glCount_2_4 : glCountFormula 2 4 = 5760 := by rw [glCountFormula_def]; decide

/-- Exact `N_GL` formula checks for Table 3 (`appendices.tex:208-215`). -/
theorem table3_glCount_checks :
    glCountFormula 2 4 = 5760 ∧
    glCountFormula 3 9 = 304812862560 ∧
    glCountFormula 4 4 = 1624314979123200 ∧
    glCountFormula 4 15 = 703200966636194058240000 := by
  simp only [glCountFormula_def, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num

/-- Appendix C Footnote 7 / Step 2 Erratum (`n = 1, L = 2`):
`|{G ∈ GL_1(ℤ) | Gᵢⱼ ∈ [-2, 2]}| = 2`, whereas `glCountFormula 1 2 = |GL_1(𝔽_5)| = 4`. -/
theorem footnote7_erratum_n1_L2 :
    Nat.card {a : ℤ // -2 ≤ a ∧ a ≤ 2 ∧ IsUnit a} = 2 ∧
      glCountFormula 1 2 = 4 ∧
      Nat.card {a : ℤ // -2 ≤ a ∧ a ≤ 2 ∧ IsUnit a} ≠ glCountFormula 1 2 := by
  let e : {a : ℤ // -2 ≤ a ∧ a ≤ 2 ∧ IsUnit a} ≃ Bool :=
    { toFun := fun a ↦ decide (a.1 = 1)
      invFun := fun b ↦
        if b then ⟨1, by omega, by omega, isUnit_one⟩
        else ⟨-1, by omega, by omega, isUnit_one.neg⟩
      left_inv := fun a ↦ by ext; rcases Int.isUnit_iff.mp a.2.2.2 with h | h <;> simp [h]
      right_inv := fun b ↦ by cases b <;> simp }
  have hc : Nat.card {a : ℤ // -2 ≤ a ∧ a ≤ 2 ∧ IsUnit a} = 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact ⟨hc, by rw [glCountFormula_def]; decide, by rw [hc, glCountFormula_def]; decide⟩

/-- Appendix C Footnote 7 / Step 2 Erratum (`n = 2, L = 1`):
`|{G ∈ GL_2(ℤ) | Gᵢⱼ ∈ [-1, 1]}| = 40`, whereas `glCountFormula 2 1 = |GL_2(𝔽_3)| = 48`. -/
theorem footnote7_erratum_n2_L1 :
    Nat.card {A : Matrix (Fin 2) (Fin 2) ℤ //
      (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧ IsUnit A.det} = 40 ∧
      glCountFormula 2 1 = 48 ∧
      Nat.card {A : Matrix (Fin 2) (Fin 2) ℤ //
        (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧ IsUnit A.det} ≠ glCountFormula 2 1 := by
  let P (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
    let a := (t.1 : ℤ) - 1; let b := (t.2.1 : ℤ) - 1
    let c := (t.2.2.1 : ℤ) - 1; let d := (t.2.2.2 : ℤ) - 1
    decide (a * d - b * c = 1 ∨ a * d - b * c = -1)
  have hcast : ∀ z : ℤ, -1 ≤ z → z ≤ 1 → (((z + 1).toNat : ℤ) - 1) = z :=
    fun _ _ _ ↦ by omega
  let idx (A : {A : Matrix (Fin 2) (Fin 2) ℤ //
      (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧ IsUnit A.det}) (i j : Fin 2) : Fin 3 :=
    ⟨(A.1 i j + 1).toNat, by have := A.2.1 i j; omega⟩
  let e : {A : Matrix (Fin 2) (Fin 2) ℤ // (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧ IsUnit A.det} ≃
      {t : Fin 3 × Fin 3 × Fin 3 × Fin 3 // P t = true} :=
    { toFun := fun A ↦ ⟨(idx A 0 0, idx A 0 1, idx A 1 0, idx A 1 1), by
        dsimp only [P, idx]; have hu := Int.isUnit_iff.mp A.2.2; rw [decide_eq_true_iff]
        simp only [hcast _ (A.2.1 0 0).1 (A.2.1 0 0).2, hcast _ (A.2.1 0 1).1 (A.2.1 0 1).2,
          hcast _ (A.2.1 1 0).1 (A.2.1 1 0).2, hcast _ (A.2.1 1 1).1 (A.2.1 1 1).2]
        rwa [← Matrix.det_fin_two A.1]⟩
      invFun := fun t ↦
        let a := (t.1.1 : ℤ) - 1; let b := (t.1.2.1 : ℤ) - 1
        let c := (t.1.2.2.1 : ℤ) - 1; let d := (t.1.2.2.2 : ℤ) - 1
        ⟨Matrix.of ![![a, b], ![c, d]], fun i j ↦ by
          fin_cases i <;> fin_cases j <;> dsimp [a, b, c, d] <;> omega, by
          have hp := decide_eq_true_iff.mp t.2; rw [Matrix.det_fin_two]
          exact Int.isUnit_iff.mpr (by simpa [a, b, c, d] using hp)⟩
      left_inv := fun A ↦ by
        have h0 := A.2.1 0 0; have h1 := A.2.1 0 1; have h2 := A.2.1 1 0; have h3 := A.2.1 1 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [idx] <;> omega
      right_inv := fun _ ↦ by ext <;> dsimp [idx] <;> omega }
  have hc : Nat.card {A : Matrix (Fin 2) (Fin 2) ℤ //
      (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧ IsUnit A.det} = 40 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]; decide
  exact ⟨hc, by rw [glCountFormula_def]; decide, by rw [hc, glCountFormula_def]; decide⟩

end EnvironmentAndGLn

end Papers.arxiv_2306_06159

end
