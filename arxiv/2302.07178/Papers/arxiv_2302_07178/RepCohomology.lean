module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07178.RepCoboundarySq

/-!
# Compatible Pre-Lie Representation Cohomology

This module formalizes the compatible pre-Lie representation cochain complex `(ℭ^n(g; V), ∂^n)`,
the differential square-zero theorem `compatPreLieRepCoboundary_comp_self`, the cohomology groups
`CompatPreLieRepCohomology`, and the explicit degree-`2` cocycle and coboundary predicates.

## Main declarations

- `Papers.arxiv_2302_07178.compatPreLieRepCoboundary`,
  `Papers.arxiv_2302_07178.compatPreLieRepCoboundary_comp_self`,
  `Papers.arxiv_2302_07178.CompatPreLieRepCohomology`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLieRepTwoCocycle`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLieRepTwoCoboundary`,
  `Papers.arxiv_2302_07178.isCompatiblePreLieRepTwoCocycle_iff_mem_ker`,
  `Papers.arxiv_2302_07178.isCompatiblePreLieRepTwoCoboundary_iff_mem_range`.

## Source correspondence

- `main.tex`, Section 4.1 (`lines 910–934`):
  - Compatible pre-Lie representation coboundary `∂^n` (`n = m + 1`) and cohomology
    `$\mathcal{H}^n(\mathfrak{g}; V)$`: `compatPreLieRepCoboundary`,
    `compatPreLieRepCoboundary_comp_self`, `CompatPreLieRepCohomology`,
    `IsCompatiblePreLieRepTwoCocycle`, `IsCompatiblePreLieRepTwoCoboundary`.
-/

public section

namespace Papers.arxiv_2302_07178

section CoboundaryAndCohomology
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup V] [Module R V]

private lemma preLieRepCoboundary_add_triple (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ₁ μ₁ ρ₂ μ₂ : g →ₗ[R] Module.End R V) (p : ℕ) :
    preLieRepCoboundary (mul₁ + mul₂) (ρ₁ + ρ₂) (μ₁ + μ₂) p =
      preLieRepCoboundary mul₁ ρ₁ μ₁ p + preLieRepCoboundary mul₂ ρ₂ μ₂ p := by
  ext f xs z
  cases p with
  | zero =>
    simp only [LinearMap.add_apply, PreLie.PreLieCochain.add_apply, preLieRepCoboundary_apply,
      PreLie.PreLieCochain.apply_add_right, smul_add, Finset.sum_add_distrib]
    abel
  | succ n =>
    simp only [LinearMap.add_apply, PreLie.PreLieCochain.add_apply, preLieRepCoboundary_apply,
      LinearMap.commBracket_apply, PreLie.PreLieCochain.apply_add_right, smul_add]
    have hsplit :
        ∀ (i j : Fin (n + 2)) (hij : i < j),
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
            f.apply (Fin.cons ((mul₁ (xs i) (xs j) + mul₂ (xs i) (xs j)) -
              (mul₁ (xs j) (xs i) + mul₂ (xs j) (xs i))) (removeTwo xs i j hij)) z =
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
            f.apply (Fin.cons (mul₁ (xs i) (xs j) - mul₁ (xs j) (xs i))
              (removeTwo xs i j hij)) z +
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
            f.apply (Fin.cons (mul₂ (xs i) (xs j) - mul₂ (xs j) (xs i))
              (removeTwo xs i j hij)) z := by
      intro i j hij
      have harg : (mul₁ (xs i) (xs j) + mul₂ (xs i) (xs j)) -
          (mul₁ (xs j) (xs i) + mul₂ (xs j) (xs i)) =
          (mul₁ (xs i) (xs j) - mul₁ (xs j) (xs i)) +
          (mul₂ (xs i) (xs j) - mul₂ (xs j) (xs i)) := by abel
      rw [harg, PreLie.PreLieCochain.apply_cons_add, smul_add]
    have hpair :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          if hij : i < j then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
              f.apply (Fin.cons ((mul₁ (xs i) (xs j) + mul₂ (xs i) (xs j)) -
                (mul₁ (xs j) (xs i) + mul₂ (xs j) (xs i))) (removeTwo xs i j hij)) z
          else 0) =
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          if hij : i < j then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
              f.apply (Fin.cons (mul₁ (xs i) (xs j) - mul₁ (xs j) (xs i))
                (removeTwo xs i j hij)) z
          else 0) +
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          if hij : i < j then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
              f.apply (Fin.cons (mul₂ (xs i) (xs j) - mul₂ (xs j) (xs i))
                (removeTwo xs i j hij)) z
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · exact hsplit i j hij
      · simp
    simp_rw [Finset.sum_add_distrib]
    rw [hpair]
    abel

private lemma preLieRepCoboundary_anticomm {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') (p : ℕ)
    (f : PreLie.PreLieCochain R g V p) :
    preLieRepCoboundary mul₁ ρ μ (p + 1) (preLieRepCoboundary mul₂ ρ' μ' p f) +
      preLieRepCoboundary mul₂ ρ' μ' (p + 1) (preLieRepCoboundary mul₁ ρ μ p f) = 0 := by
  have hcompat_semi := isCompatiblePreLie_preLieSemidirectBilin_iff.mpr ⟨h, hrep⟩
  have hsum_ls := hcompat_semi.isLeftSymmetric_smul_add_smul 1 1
  simp only [one_smul] at hsum_ls
  have hsum_semi : LinearMap.IsLeftSymmetric
      (LinearMap.preLieSemidirectBilin (mul₁ + mul₂) (ρ + ρ') (μ + μ')) := by
    convert hsum_ls using 1; ext p q <;> simp [add_comm]
  obtain ⟨hmul_sum, hrep_sum⟩ :=
    LinearMap.isLeftSymmetric_preLieSemidirectBilin_iff.mp hsum_semi
  have hsq_sum := congrArg (fun φ ↦ φ f) (preLieRepCoboundary_comp_self hmul_sum hrep_sum p)
  have hsq₁ := congrArg (fun φ ↦ φ f)
    (preLieRepCoboundary_comp_self h.isLeftSymmetric_left hrep.isLeftSymmetricRep_left p)
  have hsq₂ := congrArg (fun φ ↦ φ f)
    (preLieRepCoboundary_comp_self h.isLeftSymmetric_right hrep.isLeftSymmetricRep_right p)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, preLieRepCoboundary_add_triple,
    LinearMap.add_apply, map_add] at hsq_sum hsq₁ hsq₂
  have hcomb :
      preLieRepCoboundary mul₁ ρ μ (p + 1) (preLieRepCoboundary mul₂ ρ' μ' p f) +
        preLieRepCoboundary mul₂ ρ' μ' (p + 1) (preLieRepCoboundary mul₁ ρ μ p f) =
      (preLieRepCoboundary mul₁ ρ μ (p + 1) (preLieRepCoboundary mul₁ ρ μ p f) +
        preLieRepCoboundary mul₂ ρ' μ' (p + 1) (preLieRepCoboundary mul₁ ρ μ p f) +
        (preLieRepCoboundary mul₁ ρ μ (p + 1) (preLieRepCoboundary mul₂ ρ' μ' p f) +
          preLieRepCoboundary mul₂ ρ' μ' (p + 1) (preLieRepCoboundary mul₂ ρ' μ' p f))) -
      (preLieRepCoboundary mul₁ ρ μ (p + 1) (preLieRepCoboundary mul₁ ρ μ p f) +
        preLieRepCoboundary mul₂ ρ' μ' (p + 1) (preLieRepCoboundary mul₂ ρ' μ' p f)) := by
    abel
  rw [hcomb, hsq_sum, hsq₁, hsq₂, add_zero, sub_zero]

/-- Coboundary operator `∂^m` (`m : ℕ`, corresponding to degree `n = m + 1 ≥ 1`) of a compatible
pre-Lie algebra `(mul₁, mul₂)` with coefficients in a representation `(ρ, μ, ρ', μ')`
(`main.tex`, Section 4.1). -/
def compatPreLieRepCoboundary (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (m : ℕ) :
    (Fin (m + 1) → PreLie.PreLieCochain R g V m) →ₗ[R]
      (Fin (m + 2) → PreLie.PreLieCochain R g V (m + 1)) where
  toFun f i :=
    (if h0 : (i : ℕ) = 0 then 0
     else preLieRepCoboundary mul₂ ρ' μ' m (f ⟨(i : ℕ) - 1, by omega⟩)) +
    (if hm : (i : ℕ) = m + 1 then 0
     else preLieRepCoboundary mul₁ ρ μ m (f ⟨(i : ℕ), by omega⟩))
  map_add' f₁ f₂ := by
    refine funext fun i ↦ ?_
    simp only [map_add, Pi.add_apply]
    split_ifs <;> abel
  map_smul' r f := by
    refine funext fun i ↦ ?_
    simp only [map_smul, Pi.smul_apply, smul_add, RingHom.id_apply]
    split_ifs <;> simp

private lemma compatPreLieRepCoboundary_apply_zero (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (m : ℕ)
    (f : Fin (m + 1) → PreLie.PreLieCochain R g V m) :
    compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' m f 0 =
      preLieRepCoboundary mul₁ ρ μ m (f 0) := by
  simp [compatPreLieRepCoboundary]

private lemma compatPreLieRepCoboundary_apply_last (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (m : ℕ)
    (f : Fin (m + 1) → PreLie.PreLieCochain R g V m) :
    compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' m f (Fin.last (m + 1)) =
      preLieRepCoboundary mul₂ ρ' μ' m (f (Fin.last m)) := by
  simp [compatPreLieRepCoboundary]; rfl

private lemma compatPreLieRepCoboundary_apply_mid {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {m : ℕ}
    {f : Fin (m + 1) → PreLie.PreLieCochain R g V m} (i : Fin (m + 2))
    (hi0 : (i : ℕ) ≠ 0) (hilast : (i : ℕ) ≠ m + 1) :
    compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' m f i =
      preLieRepCoboundary mul₂ ρ' μ' m (f ⟨(i : ℕ) - 1, by omega⟩) +
        preLieRepCoboundary mul₁ ρ μ m (f ⟨(i : ℕ), by omega⟩) := by
  have hi0' : i ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
  simp [compatPreLieRepCoboundary, hi0', hilast]

/-- **Cohomological differential property for compatible pre-Lie representations**
(`∂^{m+1} ∘ ∂^m = 0`, Theorem in `main.tex`, Section 4.1). -/
theorem compatPreLieRepCoboundary_comp_self {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} (h : IsCompatiblePreLie mul₁ mul₂)
    (hrep : IsCompatiblePreLieRep mul₁ mul₂ ρ μ ρ' μ') (m : ℕ) :
    (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' (m + 1)).comp
      (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' m) = 0 := by
  have h1 := fun p f ↦ congrArg (fun φ ↦ φ f)
    (preLieRepCoboundary_comp_self h.isLeftSymmetric_left hrep.isLeftSymmetricRep_left p)
  have h2 := fun p f ↦ congrArg (fun φ ↦ φ f)
    (preLieRepCoboundary_comp_self h.isLeftSymmetric_right hrep.isLeftSymmetricRep_right p)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
  have h12 := fun p f ↦ preLieRepCoboundary_anticomm h hrep p f
  refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hi0; subst hi
    rw [compatPreLieRepCoboundary_apply_zero, compatPreLieRepCoboundary_apply_zero]
    exact h1 m (f 0)
  · by_cases hilast : (i : ℕ) = m + 2
    · have hi : i = Fin.last (m + 2) := Fin.ext hilast; subst hi
      rw [compatPreLieRepCoboundary_apply_last, compatPreLieRepCoboundary_apply_last]
      exact h2 m (f (Fin.last m))
    · rw [compatPreLieRepCoboundary_apply_mid i hi0 hilast]
      set i₁ : Fin (m + 2) := ⟨(i : ℕ) - 1, by omega⟩
      set i₂ : Fin (m + 2) := ⟨(i : ℕ), by omega⟩
      by_cases hm0 : m = 0
      · subst hm0
        have hi1 : i₁ = 0 := Fin.ext (by dsimp only [i₁]; simp; omega)
        have hi2 : i₂ = Fin.last 1 := Fin.ext (by dsimp only [i₂]; simp; omega)
        rw [hi1, hi2, compatPreLieRepCoboundary_apply_zero, compatPreLieRepCoboundary_apply_last]
        have hfin0 : (Fin.last 0 : Fin (0 + 1)) = 0 := Fin.ext (by simp)
        rw [hfin0]
        calc
          preLieRepCoboundary mul₂ ρ' μ' 1 (preLieRepCoboundary mul₁ ρ μ 0 (f 0)) +
              preLieRepCoboundary mul₁ ρ μ 1 (preLieRepCoboundary mul₂ ρ' μ' 0 (f 0))
            = preLieRepCoboundary mul₁ ρ μ 1 (preLieRepCoboundary mul₂ ρ' μ' 0 (f 0)) +
                preLieRepCoboundary mul₂ ρ' μ' 1 (preLieRepCoboundary mul₁ ρ μ 0 (f 0)) := by
              abel
          _ = 0 := h12 0 (f 0)
      · by_cases hi_one : (i : ℕ) = 1
        · have hi1 : i₁ = 0 := Fin.ext (by dsimp only [i₁]; simp [hi_one])
          have hi2_0 : (i₂ : ℕ) ≠ 0 := by dsimp only [i₂]; omega
          have hi2_last : (i₂ : ℕ) ≠ m + 1 := by dsimp only [i₂]; omega
          rw [hi1, compatPreLieRepCoboundary_apply_zero,
            compatPreLieRepCoboundary_apply_mid i₂ hi2_0 hi2_last, map_add]
          have hf0 : (⟨(i₂ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = 0 :=
            Fin.ext (by dsimp only [i₂]; simp [hi_one])
          rw [hf0]
          calc
            preLieRepCoboundary mul₂ ρ' μ' (m + 1) (preLieRepCoboundary mul₁ ρ μ m (f 0)) +
                (preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₂ ρ' μ' m (f 0)) +
                  preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₁ ρ μ m (f ⟨(i₂ : ℕ), by omega⟩)))
              = (preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₂ ρ' μ' m (f 0)) +
                  preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                    (preLieRepCoboundary mul₁ ρ μ m (f 0))) +
                  preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₁ ρ μ m (f ⟨(i₂ : ℕ), by omega⟩)) := by abel
            _ = 0 + 0 := congrArg₂ (· + ·) (h12 m (f 0)) (h1 m _)
            _ = 0 := add_zero 0
        · by_cases hi_pen : (i : ℕ) = m + 1
          · have hi1_0 : (i₁ : ℕ) ≠ 0 := by dsimp only [i₁]; omega
            have hi1_last : (i₁ : ℕ) ≠ m + 1 := by dsimp only [i₁]; omega
            have hi2 : i₂ = Fin.last (m + 1) := Fin.ext (by dsimp only [i₂]; simp [hi_pen])
            rw [hi2, compatPreLieRepCoboundary_apply_last,
              compatPreLieRepCoboundary_apply_mid i₁ hi1_0 hi1_last, map_add]
            have hfl : (⟨(i₁ : ℕ), by omega⟩ : Fin (m + 1)) = Fin.last m :=
              Fin.ext (by dsimp only [i₁]; simp [hi_pen])
            rw [hfl]
            calc
              preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                    (preLieRepCoboundary mul₂ ρ' μ' m (f ⟨(i₁ : ℕ) - 1, by omega⟩)) +
                  preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                    (preLieRepCoboundary mul₁ ρ μ m (f (Fin.last m))) +
                  preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₂ ρ' μ' m (f (Fin.last m)))
                = preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                      (preLieRepCoboundary mul₂ ρ' μ' m (f ⟨(i₁ : ℕ) - 1, by omega⟩)) +
                    (preLieRepCoboundary mul₁ ρ μ (m + 1)
                      (preLieRepCoboundary mul₂ ρ' μ' m (f (Fin.last m))) +
                     preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                      (preLieRepCoboundary mul₁ ρ μ m (f (Fin.last m)))) := by abel
              _ = 0 + 0 := congrArg₂ (· + ·) (h2 m _) (h12 m (f (Fin.last m)))
              _ = 0 := add_zero 0
          · have hi1_0 : (i₁ : ℕ) ≠ 0 := by dsimp only [i₁]; omega
            have hi1_last : (i₁ : ℕ) ≠ m + 1 := by dsimp only [i₁]; omega
            have hi2_0 : (i₂ : ℕ) ≠ 0 := by dsimp only [i₂]; omega
            have hi2_last : (i₂ : ℕ) ≠ m + 1 := by dsimp only [i₂]; omega
            rw [compatPreLieRepCoboundary_apply_mid i₁ hi1_0 hi1_last,
              compatPreLieRepCoboundary_apply_mid i₂ hi2_0 hi2_last,
              map_add, map_add]
            have hmid : (⟨(i₂ : ℕ) - 1, by omega⟩ : Fin (m + 1)) =
                ⟨(i₁ : ℕ), by omega⟩ := Fin.ext rfl
            rw [hmid]
            have hcomb :
                preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                    (preLieRepCoboundary mul₂ ρ' μ' m (f ⟨(i₁ : ℕ) - 1, by omega⟩)) +
                  preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                    (preLieRepCoboundary mul₁ ρ μ m (f ⟨(i₁ : ℕ), by omega⟩)) +
                  (preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₂ ρ' μ' m (f ⟨(i₁ : ℕ), by omega⟩)) +
                   preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₁ ρ μ m (f ⟨(i₂ : ℕ), by omega⟩))) =
                preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                    (preLieRepCoboundary mul₂ ρ' μ' m (f ⟨(i₁ : ℕ) - 1, by omega⟩)) +
                  (preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₂ ρ' μ' m (f ⟨(i₁ : ℕ), by omega⟩)) +
                   preLieRepCoboundary mul₂ ρ' μ' (m + 1)
                    (preLieRepCoboundary mul₁ ρ μ m (f ⟨(i₁ : ℕ), by omega⟩))) +
                  preLieRepCoboundary mul₁ ρ μ (m + 1)
                    (preLieRepCoboundary mul₁ ρ μ m (f ⟨(i₂ : ℕ), by omega⟩)) := by abel
            rw [hcomb, h2 m _, h12 m _, h1 m _, add_zero, add_zero]

/-- Submodule of `m`-coboundaries (`m = 0` gives `⊥`, `m = k + 1` gives `range ∂^k`). -/
@[expose] def compatPreLieRepCoboundarySubmodule (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (m : ℕ) :
    Submodule R (Fin (m + 1) → PreLie.PreLieCochain R g V m) :=
  match m with
  | 0 => ⊥
  | k + 1 => LinearMap.range (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' k)

@[simp]
theorem compatPreLieRepCoboundarySubmodule_zero (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) :
    compatPreLieRepCoboundarySubmodule mul₁ mul₂ ρ μ ρ' μ' 0 = ⊥ := rfl

@[simp]
theorem compatPreLieRepCoboundarySubmodule_succ (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (k : ℕ) :
    compatPreLieRepCoboundarySubmodule mul₁ mul₂ ρ μ ρ' μ' (k + 1) =
      LinearMap.range (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' k) := rfl

/-- `(m + 1)`-th cohomology group `ℋ^{m+1}(g; V)` of a compatible pre-Lie algebra `(mul₁, mul₂)`
with coefficients in a representation `(ρ, μ, ρ', μ')` (`m = 1` gives `ℋ^2(g; V)`). -/
abbrev CompatPreLieRepCohomology (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (m : ℕ) : Type _ :=
  (LinearMap.ker (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' m)) ⧸
    ((compatPreLieRepCoboundarySubmodule mul₁ mul₂ ρ μ ρ' μ' m).comap
      (LinearMap.ker (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' m)).subtype)

/-- Explicit 2-cocycle predicate for a pair `(θ₁, θ₂)` of bilinear maps `g →ₗ[R] g →ₗ[R] V`
with respect to a representation `(ρ, μ, ρ', μ')` of `(mul₁, mul₂)`. -/
def IsCompatiblePreLieRepTwoCocycle (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V) : Prop :=
  (∀ x y z : g,
    θ₁ (mul₁ x y) z + μ z (θ₁ x y) - θ₁ x (mul₁ y z) - ρ x (θ₁ y z) -
      θ₁ (mul₁ y x) z - μ z (θ₁ y x) + θ₁ y (mul₁ x z) + ρ y (θ₁ x z) = 0) ∧
  (∀ x y z : g,
    θ₂ (mul₂ x y) z + μ' z (θ₂ x y) - θ₂ x (mul₂ y z) - ρ' x (θ₂ y z) -
      θ₂ (mul₂ y x) z - μ' z (θ₂ y x) + θ₂ y (mul₂ x z) + ρ' y (θ₂ x z) = 0) ∧
  (∀ x y z : g,
    θ₁ (mul₂ x y) z + μ z (θ₂ x y) + θ₂ (mul₁ x y) z + μ' z (θ₁ x y) -
      θ₁ x (mul₂ y z) - ρ x (θ₂ y z) - θ₂ x (mul₁ y z) - ρ' x (θ₁ y z) -
      θ₁ (mul₂ y x) z - μ z (θ₂ y x) - θ₂ (mul₁ y x) z - μ' z (θ₁ y x) +
      θ₁ y (mul₂ x z) + ρ y (θ₂ x z) + θ₂ y (mul₁ x z) + ρ' y (θ₁ x z) = 0)

/-- Definitional characterization of `IsCompatiblePreLieRepTwoCocycle`. -/
@[simp, grind =]
theorem isCompatiblePreLieRepTwoCocycle_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V} :
    IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂ ↔
      (∀ x y z : g,
        θ₁ (mul₁ x y) z + μ z (θ₁ x y) - θ₁ x (mul₁ y z) - ρ x (θ₁ y z) -
          θ₁ (mul₁ y x) z - μ z (θ₁ y x) + θ₁ y (mul₁ x z) + ρ y (θ₁ x z) = 0) ∧
      (∀ x y z : g,
        θ₂ (mul₂ x y) z + μ' z (θ₂ x y) - θ₂ x (mul₂ y z) - ρ' x (θ₂ y z) -
          θ₂ (mul₂ y x) z - μ' z (θ₂ y x) + θ₂ y (mul₂ x z) + ρ' y (θ₂ x z) = 0) ∧
      (∀ x y z : g,
        θ₁ (mul₂ x y) z + μ z (θ₂ x y) + θ₂ (mul₁ x y) z + μ' z (θ₁ x y) -
          θ₁ x (mul₂ y z) - ρ x (θ₂ y z) - θ₂ x (mul₁ y z) - ρ' x (θ₁ y z) -
          θ₁ (mul₂ y x) z - μ z (θ₂ y x) - θ₂ (mul₁ y x) z - μ' z (θ₁ y x) +
          θ₁ y (mul₂ x z) + ρ y (θ₂ x z) + θ₂ y (mul₁ x z) + ρ' y (θ₁ x z) = 0) :=
  Iff.rfl

/-- Explicit 2-coboundary predicate for a pair `(θ₁, θ₂)` of bilinear maps `g →ₗ[R] g →ₗ[R] V`
with respect to a representation `(ρ, μ, ρ', μ')` of `(mul₁, mul₂)`. -/
def IsCompatiblePreLieRepTwoCoboundary (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V) : Prop :=
  ∃ φ : g →ₗ[R] V,
    (∀ x y : g, θ₁ x y = ρ x (φ y) + μ y (φ x) - φ (mul₁ x y)) ∧
      (∀ x y : g, θ₂ x y = ρ' x (φ y) + μ' y (φ x) - φ (mul₂ x y))

/-- Definitional characterization of `IsCompatiblePreLieRepTwoCoboundary`. -/
@[simp, grind =]
theorem isCompatiblePreLieRepTwoCoboundary_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ρ μ ρ' μ' : g →ₗ[R] Module.End R V} {θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V} :
    IsCompatiblePreLieRepTwoCoboundary mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂ ↔
      ∃ φ : g →ₗ[R] V,
        (∀ x y : g, θ₁ x y = ρ x (φ y) + μ y (φ x) - φ (mul₁ x y)) ∧
          (∀ x y : g, θ₂ x y = ρ' x (φ y) + μ' y (φ x) - φ (mul₂ x y)) :=
  Iff.rfl

/-- Equivalence between `IsCompatiblePreLieRepTwoCocycle` and membership in
`LinearMap.ker (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 1)`. -/
theorem isCompatiblePreLieRepTwoCocycle_iff_mem_ker (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V) :
    IsCompatiblePreLieRepTwoCocycle mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂ ↔
      ![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂] ∈
        LinearMap.ker (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 1) := by
  rw [LinearMap.mem_ker, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_zero]
  have h0 : compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 1
      ![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂] 0 =
      preLieRepCoboundary mul₁ ρ μ 1 (PreLie.PreLieCochain.ofBilin θ₁) := by
    simp [compatPreLieRepCoboundary]
  have h1 : compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 1
      ![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂] (Fin.succ 0) =
      preLieRepCoboundary mul₂ ρ' μ' 1 (PreLie.PreLieCochain.ofBilin θ₁) +
        preLieRepCoboundary mul₁ ρ μ 1 (PreLie.PreLieCochain.ofBilin θ₂) := by
    simp [compatPreLieRepCoboundary]
  have h2 : compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 1
      ![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂]
      (Fin.succ (Fin.succ 0)) =
      preLieRepCoboundary mul₂ ρ' μ' 1 (PreLie.PreLieCochain.ofBilin θ₂) := by
    simp [compatPreLieRepCoboundary]
  rw [h0, h1, h2]
  simp only [Pi.zero_apply, IsCompatiblePreLieRepTwoCocycle]
  refine ⟨fun ⟨hc1, hc2, hc3⟩ ↦ ⟨?_, ?_, ?_, trivial⟩, fun ⟨hc1, hc3, hc2, _⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · ext xs z
    have h1' := hc1 (xs 0) (xs 1) z
    have heq : xs = ![xs 0, xs 1] := by ext i; fin_cases i <;> rfl
    rw [heq, preLieRepCoboundary_one_apply, PreLie.PreLieCochain.zero_apply, h1', neg_zero]
  · ext xs z
    have h3' := hc3 (xs 0) (xs 1) z
    have heq : xs = ![xs 0, xs 1] := by ext i; fin_cases i <;> rfl
    rw [heq, PreLie.PreLieCochain.add_apply, preLieRepCoboundary_one_apply,
      preLieRepCoboundary_one_apply, PreLie.PreLieCochain.zero_apply]
    have hneg :
        -(θ₁ (mul₂ (xs 0) (xs 1)) z + μ' z (θ₁ (xs 0) (xs 1)) -
            θ₁ (xs 0) (mul₂ (xs 1) z) - ρ' (xs 0) (θ₁ (xs 1) z) -
            θ₁ (mul₂ (xs 1) (xs 0)) z - μ' z (θ₁ (xs 1) (xs 0)) +
            θ₁ (xs 1) (mul₂ (xs 0) z) + ρ' (xs 1) (θ₁ (xs 0) z)) +
          -(θ₂ (mul₁ (xs 0) (xs 1)) z + μ z (θ₂ (xs 0) (xs 1)) -
            θ₂ (xs 0) (mul₁ (xs 1) z) - ρ (xs 0) (θ₂ (xs 1) z) -
            θ₂ (mul₁ (xs 1) (xs 0)) z - μ z (θ₂ (xs 1) (xs 0)) +
            θ₂ (xs 1) (mul₁ (xs 0) z) + ρ (xs 1) (θ₂ (xs 0) z)) =
          -(θ₁ (mul₂ (xs 0) (xs 1)) z + μ z (θ₂ (xs 0) (xs 1)) +
            θ₂ (mul₁ (xs 0) (xs 1)) z + μ' z (θ₁ (xs 0) (xs 1)) -
            θ₁ (xs 0) (mul₂ (xs 1) z) - ρ (xs 0) (θ₂ (xs 1) z) -
            θ₂ (xs 0) (mul₁ (xs 1) z) - ρ' (xs 0) (θ₁ (xs 1) z) -
            θ₁ (mul₂ (xs 1) (xs 0)) z - μ z (θ₂ (xs 1) (xs 0)) -
            θ₂ (mul₁ (xs 1) (xs 0)) z - μ' z (θ₁ (xs 1) (xs 0)) +
            θ₁ (xs 1) (mul₂ (xs 0) z) + ρ (xs 1) (θ₂ (xs 0) z) +
            θ₂ (xs 1) (mul₁ (xs 0) z) + ρ' (xs 1) (θ₁ (xs 0) z)) := by abel
    rw [hneg, h3', neg_zero]
  · ext xs z
    have h2' := hc2 (xs 0) (xs 1) z
    have heq : xs = ![xs 0, xs 1] := by ext i; fin_cases i <;> rfl
    rw [heq, preLieRepCoboundary_one_apply, PreLie.PreLieCochain.zero_apply, h2', neg_zero]
  · intro x y z
    have h1' := congrArg (fun P ↦ P.apply ![x, y] z) hc1
    rw [preLieRepCoboundary_one_apply, PreLie.PreLieCochain.zero_apply, neg_eq_zero] at h1'
    exact h1'
  · intro x y z
    have h2' := congrArg (fun P ↦ P.apply ![x, y] z) hc2
    rw [preLieRepCoboundary_one_apply, PreLie.PreLieCochain.zero_apply, neg_eq_zero] at h2'
    exact h2'
  · intro x y z
    have h3' := congrArg (fun P ↦ P.apply ![x, y] z) hc3
    rw [PreLie.PreLieCochain.add_apply, preLieRepCoboundary_one_apply,
      preLieRepCoboundary_one_apply, PreLie.PreLieCochain.zero_apply] at h3'
    have hpos :
        θ₁ (mul₂ x y) z + μ z (θ₂ x y) + θ₂ (mul₁ x y) z + μ' z (θ₁ x y) -
            θ₁ x (mul₂ y z) - ρ x (θ₂ y z) - θ₂ x (mul₁ y z) - ρ' x (θ₁ y z) -
            θ₁ (mul₂ y x) z - μ z (θ₂ y x) - θ₂ (mul₁ y x) z - μ' z (θ₁ y x) +
            θ₁ y (mul₂ x z) + ρ y (θ₂ x z) + θ₂ y (mul₁ x z) + ρ' y (θ₁ x z) =
          -(-(θ₁ (mul₂ x y) z + μ' z (θ₁ x y) - θ₁ x (mul₂ y z) - ρ' x (θ₁ y z) -
              θ₁ (mul₂ y x) z - μ' z (θ₁ y x) + θ₁ y (mul₂ x z) + ρ' y (θ₁ x z)) +
            -(θ₂ (mul₁ x y) z + μ z (θ₂ x y) - θ₂ x (mul₁ y z) - ρ x (θ₂ y z) -
              θ₂ (mul₁ y x) z - μ z (θ₂ y x) + θ₂ y (mul₁ x z) + ρ y (θ₂ x z))) := by abel
    rw [hpos, h3', neg_zero]

/-- Equivalence between `IsCompatiblePreLieRepTwoCoboundary` and membership in
`LinearMap.range (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 0)`. -/
theorem isCompatiblePreLieRepTwoCoboundary_iff_mem_range (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (ρ μ ρ' μ' : g →ₗ[R] Module.End R V) (θ₁ θ₂ : g →ₗ[R] g →ₗ[R] V) :
    IsCompatiblePreLieRepTwoCoboundary mul₁ mul₂ ρ μ ρ' μ' θ₁ θ₂ ↔
      ![PreLie.PreLieCochain.ofBilin θ₁, PreLie.PreLieCochain.ofBilin θ₂] ∈
        LinearMap.range (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 0) := by
  rw [LinearMap.mem_range]
  refine ⟨fun ⟨φ, h1, h2⟩ ↦ ⟨fun _ ↦ PreLie.PreLieCochain.ofLinearMap φ, ?_⟩,
    fun ⟨f, hf⟩ ↦ ?_⟩
  · refine funext fun i ↦ ?_
    ext xs z
    fin_cases i
    · have heq : xs = ![xs 0] := by ext j; fin_cases j; rfl
      have h0 : compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 0
          (fun _ ↦ PreLie.PreLieCochain.ofLinearMap φ) 0 =
          preLieRepCoboundary mul₁ ρ μ 0 (PreLie.PreLieCochain.ofLinearMap φ) := by
        simp [compatPreLieRepCoboundary]
      change (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 0
        (fun _ ↦ PreLie.PreLieCochain.ofLinearMap φ) 0).apply xs z = θ₁ (xs 0) z
      rw [h0, heq, preLieRepCoboundary_zero_apply, h1]; simp
    · have heq : xs = ![xs 0] := by ext j; fin_cases j; rfl
      have h1' : compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 0
          (fun _ ↦ PreLie.PreLieCochain.ofLinearMap φ) 1 =
          preLieRepCoboundary mul₂ ρ' μ' 0 (PreLie.PreLieCochain.ofLinearMap φ) := by
        simp [compatPreLieRepCoboundary]
      change (compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 0
        (fun _ ↦ PreLie.PreLieCochain.ofLinearMap φ) 1).apply xs z = θ₂ (xs 0) z
      rw [h1', heq, preLieRepCoboundary_zero_apply, h2]; simp
  · refine ⟨(f 0).toAlt Fin.elim0, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hf0 : f 0 = PreLie.PreLieCochain.ofLinearMap ((f 0).toAlt Fin.elim0) := by
        ext ys z; have : ys = Fin.elim0 := Subsingleton.elim _ _; subst this; rfl
      have hc0 : compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 0 f 0 =
          preLieRepCoboundary mul₁ ρ μ 0 (f 0) := by
        simp [compatPreLieRepCoboundary]
      have h0 := congrArg (fun g_c ↦ (g_c 0).apply ![x] y) hf
      rw [hc0, hf0, preLieRepCoboundary_zero_apply] at h0
      exact h0.symm
    · have hf0 : f 0 = PreLie.PreLieCochain.ofLinearMap ((f 0).toAlt Fin.elim0) := by
        ext ys z; have : ys = Fin.elim0 := Subsingleton.elim _ _; subst this; rfl
      have hc1 : compatPreLieRepCoboundary mul₁ mul₂ ρ μ ρ' μ' 0 f 1 =
          preLieRepCoboundary mul₂ ρ' μ' 0 (f 0) := by
        simp [compatPreLieRepCoboundary]
      have h1 := congrArg (fun g_c ↦ (g_c 1).apply ![x] y) hf
      rw [hc1, hf0, preLieRepCoboundary_zero_apply] at h1
      exact h1.symm

end CoboundaryAndCohomology

end Papers.arxiv_2302_07178
