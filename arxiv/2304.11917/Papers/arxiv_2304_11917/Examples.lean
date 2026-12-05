module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Generalized Cartesian Symmetry Classes", arXiv:2304.11917, https://arxiv.org/abs/2304.11917.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11917.InducedOperators
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Generalized Cartesian Symmetry Classes: Examples and Counterexamples

This module provides concrete intended-domain instantiations and counterexamples for
`arXiv:2304.11917`:

1. **Joint intended-domain witness (`stdRepS3`)**: the 2-dimensional irreducible unitary
   standard representation of $S_3$ acting on the orthogonal complement of $(1,1,1)$ in
   $\mathbb{C}^3$, paired with $V = \mathbb{C}^2$, verifying joint satisfiability of all main
   hypotheses ($G \le S_3$ non-abelian, $\dim U = 2$, $V^{\mathfrak{X}}(S_3) \neq \{0\}$) and
   instantiating the dimension, injectivity, positive-definiteness, and determinant theorems.
2. **One-dimensional o.b.-representation witness (`trivRepS3`)**: the 1-dimensional trivial
   unitary representation of $S_3$ on $\mathbb{C}$ with nontrivial symmetry class, instantiating
   `Papers.arxiv_2304_11917.IsOBRepresentation` and
   `Papers.arxiv_2304_11917.symmClassOrthogonalBasisOfFinrankEqOne`.
3. **Counterexamples (`signRepS3`, `shiftOp`)**: the 1-dimensional sign representation of $S_3$ on
   $\mathbb{C}$ satisfies every standing assumption (irreducible, unitary, finite-dimensional) yet
   has $V^{\mathrm{sgn}}(S_3) = \{0\}$, refuting all six unqualified converse implications in
   Theorem 3.2 (`normal`, `unitary`, `Hermitian`, `symmetric`, `skew-Hermitian`, `p.s.d.`, `p.d.`).

## Main declarations

* `Papers.arxiv_2304_11917.stdRepS3Space` and `Papers.arxiv_2304_11917.stdRepS3`: the
  2-dimensional irreducible unitary standard representation of $S_3$.
* `Papers.arxiv_2304_11917.symmClass_stdRepS3_ne_bot` and
  `Papers.arxiv_2304_11917.finrank_symmClass_stdRepS3_eq_two`: non-vanishing and dimension of
  the symmetry class for `stdRepS3` on $\mathbb{C}^2$.
* `Papers.arxiv_2304_11917.trivRepS3` and
  `Papers.arxiv_2304_11917.isOBRepresentation_trivRepS3`:
  nontrivial 1-dimensional o.b.-representation witness.
* `Papers.arxiv_2304_11917.signRepS3`, `Papers.arxiv_2304_11917.symmClass_signRepS3_eq_bot`,
  and `Papers.arxiv_2304_11917.shiftOp`: counterexample witness showing $V^{\mathfrak{X}}(G)
  \neq \{0\}$ is necessary for all parts `(a)–(f)` of Theorem 3.2.

## Source correspondence

* `main.tex` (`arXiv:2304.11917`):
  joint hypothesis verification for Sections 2–3 and counterexamples for Theorem 3.2
  (`README.md#formalization-notes`).
-/

public section

open scoped InnerProductSpace TensorProduct ComplexConjugate BigOperators

namespace Papers.arxiv_2304_11917

/-! ### Shared concrete ambient space $\mathbb{C}^2$ -/

section ConcreteV2

private noncomputable def basisTwo :
    OrthonormalBasis (Fin 2) ℂ (PiLp 2 (fun _ : Fin 2 => ℂ)) :=
  OrthonormalBasis.mk
    (v := fun i : Fin 2 => WithLp.toLp 2 (fun p : Fin 2 => if p = i then (1 : ℂ) else 0))
    (by
      rw [orthonormal_iff_ite]
      intro i j
      rw [PiLp.inner_apply]
      fin_cases i <;> fin_cases j <;> simp)
    (by
      intro x _
      have hx : x =
          x 0 • WithLp.toLp 2 (fun p : Fin 2 => if p = 0 then (1 : ℂ) else 0) +
          x 1 • WithLp.toLp 2 (fun p : Fin 2 => if p = 1 then (1 : ℂ) else 0) := by
        ext p
        fin_cases p <;> simp
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

private lemma basisTwo_apply (i p : Fin 2) :
    basisTwo i p = if p = i then (1 : ℂ) else 0 := by
  simp [basisTwo]

private lemma finrank_piLp_two :
    Module.finrank ℂ (PiLp 2 (fun _ : Fin 2 => ℂ)) = 2 := by
  rw [Module.finrank_eq_card_basis basisTwo.toBasis, Fintype.card_fin]

end ConcreteV2

/-! ### Joint intended-domain witness: 2-dimensional irreducible unitary representation of $S_3$ -/

section StandardRepS3

private noncomputable def onesVec3 : PiLp 2 (fun _ : Fin 3 => ℂ) :=
  WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℂ))

/-- The 2-dimensional standard $S_3$-invariant hyperplane $\{v \in \mathbb{C}^3 \mid v_0 + v_1 +
v_2 = 0\}$. -/
noncomputable def stdRepS3Space : Submodule ℂ (PiLp 2 (fun _ : Fin 3 => ℂ)) :=
  (ℂ ∙ onesVec3)ᗮ

private lemma mem_stdRepS3Space_iff (v : PiLp 2 (fun _ : Fin 3 => ℂ)) :
    v ∈ stdRepS3Space ↔ v 0 + v 1 + v 2 = 0 := by
  rw [stdRepS3Space, Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp [onesVec3, ← map_add, add_assoc]

/-- Dimension of the standard representation space `stdRepS3Space` is $2$. -/
theorem finrank_stdRepS3Space : Module.finrank ℂ stdRepS3Space = 2 := by
  have hones_ne : onesVec3 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : PiLp 2 (fun _ : Fin 3 => ℂ) => x 0) h
    simp [onesVec3] at h0
  have h1 : Module.finrank ℂ (ℂ ∙ onesVec3) = 1 := finrank_span_singleton hones_ne
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ onesVec3)
  have h3 : Module.finrank ℂ (PiLp 2 (fun _ : Fin 3 => ℂ)) = 3 := by
    simp
  change Module.finrank ℂ (ℂ ∙ onesVec3) + Module.finrank ℂ stdRepS3Space =
    Module.finrank ℂ (PiLp 2 (fun _ : Fin 3 => ℂ)) at hsum
  rw [h1, h3] at hsum
  omega

/-- The permutation operator $Q(\sigma)$ preserves the hyperplane `stdRepS3Space`. -/
theorem mapsTo_stdRepS3Space_cartesianPerm (σ : Equiv.Perm (Fin 3)) :
    ∀ v ∈ stdRepS3Space, cartesianPerm ℂ 3 σ v ∈ stdRepS3Space := by
  intro v hv
  rw [stdRepS3Space, Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
  have hones : cartesianPerm ℂ 3 σ⁻¹ onesVec3 = onesVec3 := by
    ext i
    rfl
  calc
    ⟪cartesianPerm ℂ 3 σ v, onesVec3⟫_ℂ
        = ⟪cartesianPerm ℂ 3 σ v,
            cartesianPerm ℂ 3 σ (cartesianPerm ℂ 3 σ⁻¹ onesVec3)⟫_ℂ := by
            have hcomp : cartesianPerm ℂ 3 σ (cartesianPerm ℂ 3 σ⁻¹ onesVec3) = onesVec3 := by
              rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
            rw [hcomp]
    _ = ⟪v, cartesianPerm ℂ 3 σ⁻¹ onesVec3⟫_ℂ :=
          inner_cartesianPerm_map_map ℂ 3 σ v (cartesianPerm ℂ 3 σ⁻¹ onesVec3)
    _ = ⟪v, onesVec3⟫_ℂ := by rw [hones]
    _ = 0 := hv

/-- The 2-dimensional standard irreducible unitary representation of $S_3$ on
`stdRepS3Space`. -/
noncomputable def stdRepS3 :
    Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) stdRepS3Space where
  toFun σ := (cartesianPerm ℂ 3 (σ : Equiv.Perm (Fin 3))).restrict
    (mapsTo_stdRepS3Space_cartesianPerm (σ : Equiv.Perm (Fin 3)))
  map_one' := by
    ext ⟨v, hv⟩ i
    rfl
  map_mul' σ π := by
    ext ⟨v, hv⟩ i
    change v ((σ * π : Equiv.Perm (Fin 3))⁻¹ i) = v ((π : Equiv.Perm (Fin 3))⁻¹
      ((σ : Equiv.Perm (Fin 3))⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- `stdRepS3` is unitary. -/
theorem stdRepS3_unitary (σ : (⊤ : Subgroup (Equiv.Perm (Fin 3))))
    (u v : stdRepS3Space) :
    ⟪stdRepS3 σ u, stdRepS3 σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner]
  exact inner_cartesianPerm_map_map ℂ 3 (σ : Equiv.Perm (Fin 3)) u.1 v.1

private lemma stdRepS3_apply_coe (σ : (⊤ : Subgroup (Equiv.Perm (Fin 3))))
    (v : stdRepS3Space) (i : Fin 3) :
    (stdRepS3 σ v).1 i = v.1 ((σ : Equiv.Perm (Fin 3))⁻¹ i) :=
  rfl

private lemma swap_not_smul_stdRepS3_zero_one (v : stdRepS3Space)
    (hv01 : v.1 0 ≠ v.1 1) (hvsum : v.1 0 + v.1 1 + v.1 2 = 0)
    (h12 : ∃ c : ℂ, stdRepS3 ⟨Equiv.swap (0 : Fin 3) 1, trivial⟩ v = c • v)
    (h02 : ∃ d : ℂ, stdRepS3 ⟨Equiv.swap (0 : Fin 3) 2, trivial⟩ v = d • v) :
    False := by
  rcases h12 with ⟨c, hc⟩
  rcases h02 with ⟨d, hd⟩
  have hc0 : v.1 1 = c * v.1 0 := by
    simpa [stdRepS3_apply_coe, Equiv.swap_apply_left] using
      congrArg (fun x : stdRepS3Space => x.1 0) hc
  have hc1 : v.1 0 = c * v.1 1 := by
    simpa [stdRepS3_apply_coe, Equiv.swap_apply_right] using
      congrArg (fun x : stdRepS3Space => x.1 1) hc
  have hc2 : v.1 2 = c * v.1 2 := by
    have hsw : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simpa [stdRepS3_apply_coe, hsw] using
      congrArg (fun x : stdRepS3Space => x.1 2) hc
  have hcm : (c + 1) * (v.1 0 - v.1 1) = 0 := by
    linear_combination hc1 - hc0
  have hc_eq : c = -1 := by
    rcases mul_eq_zero.mp hcm with hc1' | hdiff
    · exact eq_neg_of_add_eq_zero_left hc1'
    · exact absurd (sub_eq_zero.mp hdiff) hv01
  have hv2 : v.1 2 = 0 := by
    rw [hc_eq] at hc2
    have h2 : 2 * v.1 2 = 0 := by linear_combination hc2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hd0 : v.1 2 = d * v.1 0 := by
    simpa [stdRepS3_apply_coe, Equiv.swap_apply_left] using
      congrArg (fun x : stdRepS3Space => x.1 0) hd
  have hd2 : v.1 0 = d * v.1 2 := by
    simpa [stdRepS3_apply_coe, Equiv.swap_apply_right] using
      congrArg (fun x : stdRepS3Space => x.1 2) hd
  rw [hv2, mul_zero] at hd2
  have hv1 : v.1 1 = 0 := by
    rw [hd2, hv2, zero_add, add_zero] at hvsum
    exact hvsum
  exact hv01 (hd2.trans hv1.symm)

private lemma swap_not_smul_stdRepS3_one_two (v : stdRepS3Space)
    (hv12 : v.1 1 ≠ v.1 2) (hvsum : v.1 0 + v.1 1 + v.1 2 = 0)
    (h12 : ∃ c : ℂ, stdRepS3 ⟨Equiv.swap (1 : Fin 3) 2, trivial⟩ v = c • v)
    (h01 : ∃ d : ℂ, stdRepS3 ⟨Equiv.swap (0 : Fin 3) 1, trivial⟩ v = d • v) :
    False := by
  rcases h12 with ⟨c, hc⟩
  rcases h01 with ⟨d, hd⟩
  have hc1 : v.1 2 = c * v.1 1 := by
    simpa [stdRepS3_apply_coe, Equiv.swap_apply_left] using
      congrArg (fun x : stdRepS3Space => x.1 1) hc
  have hc2 : v.1 1 = c * v.1 2 := by
    simpa [stdRepS3_apply_coe, Equiv.swap_apply_right] using
      congrArg (fun x : stdRepS3Space => x.1 2) hc
  have hc0 : v.1 0 = c * v.1 0 := by
    have hsw : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simpa [stdRepS3_apply_coe, hsw] using
      congrArg (fun x : stdRepS3Space => x.1 0) hc
  have hcm : (c + 1) * (v.1 1 - v.1 2) = 0 := by
    linear_combination hc2 - hc1
  have hc_eq : c = -1 := by
    rcases mul_eq_zero.mp hcm with hc1' | hdiff
    · exact eq_neg_of_add_eq_zero_left hc1'
    · exact absurd (sub_eq_zero.mp hdiff) hv12
  have hv0 : v.1 0 = 0 := by
    rw [hc_eq] at hc0
    have h2 : 2 * v.1 0 = 0 := by linear_combination hc0
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hd1 : v.1 0 = d * v.1 1 := by
    simpa [stdRepS3_apply_coe, Equiv.swap_apply_right] using
      congrArg (fun x : stdRepS3Space => x.1 1) hd
  have hd0 : v.1 1 = d * v.1 0 := by
    simpa [stdRepS3_apply_coe, Equiv.swap_apply_left] using
      congrArg (fun x : stdRepS3Space => x.1 0) hd
  rw [hv0, mul_zero] at hd0
  have hv2 : v.1 2 = 0 := by
    rw [hv0, hd0, zero_add, zero_add] at hvsum
    exact hvsum
  exact hv12 (hd0.trans hv2.symm)

/-- The 2-dimensional standard representation `stdRepS3` of $S_3$ is irreducible. -/
theorem isIrreducible_stdRepS3 : stdRepS3.IsIrreducible := by
  have hntU : Nontrivial stdRepS3Space :=
    Module.nontrivial_of_finrank_eq_succ finrank_stdRepS3Space
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : stdRepS3Space)
  have hntSub : Nontrivial (Subrepresentation stdRepS3) :=
    ⟨⟨⊥, ⊤, fun h => by
      have h1 : u₀ ∈ (⊤ : Subrepresentation stdRepS3) := trivial
      rw [← h] at h1
      exact hu₀ h1⟩⟩
  refine @IsSimpleOrder.mk (Subrepresentation stdRepS3) inferInstance inferInstance hntSub
    fun S => ?_
  let S' : Submodule ℂ stdRepS3Space := S.toSubmodule
  have hle : Module.finrank ℂ S' ≤ 2 := finrank_stdRepS3Space ▸ Submodule.finrank_le S'
  have hcases : Module.finrank ℂ S' = 0 ∨ Module.finrank ℂ S' = 1 ∨ Module.finrank ℂ S' = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · left
    ext x
    change x ∈ S' ↔ x ∈ (⊥ : Submodule ℂ stdRepS3Space)
    rw [Submodule.finrank_eq_zero.mp h0]
  · exfalso
    have hntS : Nontrivial S' := Module.nontrivial_of_finrank_eq_succ h1
    obtain ⟨vS, hvne⟩ := exists_ne (0 : S')
    let v : stdRepS3Space := vS.1
    have hvS : v ∈ S' := vS.2
    have hv0 : v ≠ 0 := fun h => hvne (Subtype.ext h)
    have htopS : (ℂ ∙ vS) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hvne).trans h1.symm)
    have hmul_in : ∀ σ : (⊤ : Subgroup (Equiv.Perm (Fin 3))), ∃ c : ℂ, stdRepS3 σ v = c • v := by
      intro σ
      have hmem : (⟨stdRepS3 σ v, S.apply_mem_toSubmodule σ hvS⟩ : S') ∈ (ℂ ∙ vS) :=
        htopS ▸ trivial
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    have hvsum : v.1 0 + v.1 1 + v.1 2 = 0 := (mem_stdRepS3Space_iff v.1).mp v.2
    by_cases hv01 : v.1 0 = v.1 1
    · by_cases hv12 : v.1 1 = v.1 2
      · have h3 : 3 * v.1 0 = 0 := by linear_combination hvsum + hv01 + (hv01.trans hv12)
        have hz0 : v.1 0 = 0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
        apply hv0
        ext i
        fin_cases i
        · exact hz0
        · exact hv01.symm.trans hz0
        · exact (hv01.trans hv12).symm.trans hz0
      · exact swap_not_smul_stdRepS3_one_two v hv12 hvsum (hmul_in _) (hmul_in _)
    · exact swap_not_smul_stdRepS3_zero_one v hv01 hvsum (hmul_in _) (hmul_in _)
  · right
    ext x
    change x ∈ S' ↔ x ∈ (⊤ : Submodule ℂ stdRepS3Space)
    rw [Submodule.eq_top_of_finrank_eq (h2.trans finrank_stdRepS3Space.symm)]

private noncomputable def stdWitnessVec : stdRepS3Space :=
  ⟨WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then (2 : ℂ) else -1), by
    rw [mem_stdRepS3Space_iff]
    norm_num⟩

private lemma stdWitnessVec_ne_zero : stdWitnessVec ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : stdRepS3Space => x.1 0) h
  norm_num [stdWitnessVec] at h0

private lemma stdRepS3_stabilizer_zero_elements
    (σ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) :
    σ ∈ MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) (0 : Fin 3) ↔
      σ = 1 ∨ σ = ⟨Equiv.swap (1 : Fin 3) 2, trivial⟩ := by
  constructor
  · intro hσ
    have h0 : (σ : Equiv.Perm (Fin 3)) 0 = 0 := hσ
    have h1ne0 : (σ : Equiv.Perm (Fin 3)) 1 ≠ 0 := by
      intro h
      exact absurd ((σ : Equiv.Perm (Fin 3)).injective (h.trans h0.symm)) (by decide)
    obtain ⟨k1, hk1⟩ : ∃ k1 : Fin 3, (σ : Equiv.Perm (Fin 3)) 1 = k1 := ⟨_, rfl⟩
    fin_cases k1
    · exact absurd hk1 h1ne0
    · left
      refine Subtype.ext (Equiv.Perm.ext fun i => ?_)
      fin_cases i
      · exact h0
      · exact hk1
      · have h20 : (σ : Equiv.Perm (Fin 3)) 2 ≠ 0 := fun h =>
          absurd ((σ : Equiv.Perm (Fin 3)).injective (h.trans h0.symm)) (by decide)
        have h21 : (σ : Equiv.Perm (Fin 3)) 2 ≠ 1 := fun h =>
          absurd ((σ : Equiv.Perm (Fin 3)).injective (h.trans hk1.symm)) (by decide)
        obtain ⟨k2, hk2⟩ : ∃ k2 : Fin 3, (σ : Equiv.Perm (Fin 3)) 2 = k2 := ⟨_, rfl⟩
        fin_cases k2
        · exact absurd hk2 h20
        · exact absurd hk2 h21
        · exact hk2
    · right
      refine Subtype.ext (Equiv.Perm.ext fun i => ?_)
      fin_cases i
      · exact h0
      · exact hk1
      · have h20 : (σ : Equiv.Perm (Fin 3)) 2 ≠ 0 := fun h =>
          absurd ((σ : Equiv.Perm (Fin 3)).injective (h.trans h0.symm)) (by decide)
        have h22 : (σ : Equiv.Perm (Fin 3)) 2 ≠ 2 := fun h =>
          absurd ((σ : Equiv.Perm (Fin 3)).injective (h.trans hk1.symm)) (by decide)
        obtain ⟨k2, hk2⟩ : ∃ k2 : Fin 3, (σ : Equiv.Perm (Fin 3)) 2 = k2 := ⟨_, rfl⟩
        fin_cases k2
        · exact absurd hk2 h20
        · exact hk2
        · exact absurd hk2 h22
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · change Equiv.swap (1 : Fin 3) 2 0 = 0
      decide

private lemma stabilizerProj_stdRepS3_zero (w : stdRepS3Space) :
    stabilizerProj stdRepS3 (0 : Fin 3) w = (w.1 0 / 2) • stdWitnessVec := by
  let sw : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨Equiv.swap (1 : Fin 3) 2, trivial⟩
  have hne : (1 : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) ≠ sw := by
    intro h
    have h1 := congrArg (fun σ : (⊤ : Subgroup (Equiv.Perm (Fin 3))) =>
      (σ : Equiv.Perm (Fin 3)) 1) h
    simp [sw] at h1
  have hfin :
      subgroupFinset (MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) (0 : Fin 3)) =
        {1, sw} := by
    ext σ
    rw [mem_subgroupFinset, stdRepS3_stabilizer_zero_elements]
    simp [sw]
  have hcard : Nat.card (MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) (0 : Fin 3)) =
      2 := by
    rw [← card_subgroupFinset, hfin, Finset.card_pair hne]
  have hsw_inv : (sw⁻¹ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))).1 = Equiv.swap (1 : Fin 3) 2 := by
    change (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap (1 : Fin 3) 2
    exact Equiv.swap_inv 1 2
  rw [stabilizerProj_apply, hcard, hfin, Finset.sum_pair hne, map_one, one_apply_eq_self]
  ext i
  have hwsum : w.1 0 + w.1 1 + w.1 2 = 0 := (mem_stdRepS3Space_iff w.1).mp w.2
  rw [SetLike.val_smul, SetLike.val_smul, Submodule.coe_add, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.add_apply, stdRepS3_apply_coe]
  fin_cases i
  · have hsw0 : (sw⁻¹ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))).1 0 = 0 := by
      rw [hsw_inv]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    change ((1 : ℂ) / 2) * (w.1 0 + w.1 ((sw⁻¹ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))).1 0)) =
      (w.1 0 / 2) * stdWitnessVec.1 0
    rw [hsw0]
    have hw0 : stdWitnessVec.1 0 = 2 := by simp [stdWitnessVec]
    rw [hw0]
    ring
  · have hsw1 : (sw⁻¹ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))).1 1 = 2 := by
      rw [hsw_inv]
      exact Equiv.swap_apply_left 1 2
    change ((1 : ℂ) / 2) * (w.1 1 + w.1 ((sw⁻¹ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))).1 1)) =
      (w.1 0 / 2) * stdWitnessVec.1 1
    rw [hsw1]
    have hw1 : stdWitnessVec.1 1 = -1 := by simp [stdWitnessVec]
    rw [hw1]
    linear_combination (1 / 2 : ℂ) * hwsum
  · have hsw2 : (sw⁻¹ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))).1 2 = 1 := by
      rw [hsw_inv]
      exact Equiv.swap_apply_right 1 2
    change ((1 : ℂ) / 2) * (w.1 2 + w.1 ((sw⁻¹ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))).1 2)) =
      (w.1 0 / 2) * stdWitnessVec.1 2
    rw [hsw2]
    have hw2 : stdWitnessVec.1 2 = -1 := by simp [stdWitnessVec]
    rw [hw2]
    linear_combination (1 / 2 : ℂ) * hwsum

private lemma stabilizerProj_stdRepS3_zero_witness :
    stabilizerProj stdRepS3 (0 : Fin 3) stdWitnessVec = stdWitnessVec := by
  rw [stabilizerProj_stdRepS3_zero]
  have h0 : stdWitnessVec.1 0 / 2 = 1 := by
    norm_num [stdWitnessVec]
  rw [h0, one_smul]

/-- Non-vanishing of the generalized Cartesian symmetry class for `stdRepS3` over
$V = \mathbb{C}^2$. -/
theorem symmClass_stdRepS3_ne_bot :
    symmClass stdRepS3 (PiLp 2 (fun _ : Fin 2 => ℂ)) ≠ ⊥ := by
  intro hbot
  have hmem :
      cartesianSymmetrizer stdRepS3 (PiLp 2 (fun _ : Fin 2 => ℂ))
        (stdWitnessVec ⊗ₜ[ℂ] stdCartVec basisTwo 0 0) ∈
        symmClass stdRepS3 (PiLp 2 (fun _ : Fin 2 => ℂ)) :=
    cartesianSymmetrizer_mem_symmClass stdRepS3 _ _
  rw [hbot, Submodule.mem_bot] at hmem
  rw [cartesianSymmetrizer_stdCartVec_eq_zero_iff stdRepS3 stdRepS3_unitary basisTwo,
    stabilizerProj_stdRepS3_zero_witness] at hmem
  exact stdWitnessVec_ne_zero hmem

private lemma isOrbitTransversal_singleton_zero_S3 :
    IsOrbitTransversal (⊤ : Subgroup (Equiv.Perm (Fin 3))) ({0} : Finset (Fin 3)) := by
  constructor
  · intro j
    refine ⟨0, Finset.mem_singleton_self 0, ⟨⟨Equiv.swap 0 j, trivial⟩, ?_⟩⟩
    simp [Subgroup.smul_def, Equiv.Perm.smul_def]
  · intro d₁ hd₁ d₂ hd₂ _
    rw [Finset.mem_singleton] at hd₁ hd₂
    exact hd₁.trans hd₂.symm

/-- Exact dimension $\dim V^{\mathfrak{X}}(S_3) = 2$ for the 2-dimensional irreducible standard
representation `stdRepS3` over $V = \mathbb{C}^2$. -/
theorem finrank_symmClass_stdRepS3_eq_two :
    Module.finrank ℂ (symmClass stdRepS3 (PiLp 2 (fun _ : Fin 2 => ℂ))) = 2 := by
  let _ := isIrreducible_stdRepS3
  let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
  have h0_mem : (0 : Fin 3) ∈ nonvanishingOrbitIndices stdRepS3 := by
    rw [mem_nonvanishingOrbitIndices]
    intro h0
    have h1 := LinearMap.congr_fun h0 stdWitnessVec
    rw [stabilizerProj_stdRepS3_zero_witness, LinearMap.zero_apply] at h1
    exact stdWitnessVec_ne_zero h1
  have hact : activeOrbitTransversal stdRepS3 ({0} : Finset (Fin 3)) = {0} := by
    ext j
    simp only [mem_activeOrbitTransversal, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact h0_mem
  have hrange : LinearMap.range (stabilizerProj stdRepS3 (0 : Fin 3)) = ℂ ∙ stdWitnessVec := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      rw [stabilizerProj_stdRepS3_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨stdWitnessVec, stabilizerProj_stdRepS3_zero_witness⟩
  have hfin_stab :
      Module.finrank ℂ (LinearMap.range (stabilizerProj stdRepS3 (0 : Fin 3))) = 1 := by
    rw [hrange, finrank_span_singleton stdWitnessVec_ne_zero]
  have hchar :
      charInnerSubgroup (MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) (0 : Fin 3))
        stdRepS3.character 1 = 1 := by
    have hr := finrank_range_stabilizerProj_eq stdRepS3 stdRepS3_unitary (0 : Fin 3)
    rw [hfin_stab, Nat.cast_one] at hr
    rw [charInnerSubgroup_one_right]
    exact hr.symm
  have hsum := finrank_symmClass_eq_sum (V := V₂) stdRepS3 stdRepS3_unitary
    isOrbitTransversal_singleton_zero_S3
  rw [hact, Finset.sum_singleton, hchar, mul_one, finrank_piLp_two] at hsum
  exact Nat.cast_injective (by simpa using hsum)

/-- Concrete positive-definite diagonal operator $T(x_0, x_1) = (2x_0, 3x_1)$ on $\mathbb{C}^2$. -/
noncomputable def concreteDiagOp :
    PiLp 2 (fun _ : Fin 2 => ℂ) →ₗ[ℂ] PiLp 2 (fun _ : Fin 2 => ℂ) where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (2 : ℂ) * x 0 else (3 : ℂ) * x 1)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Verification of induced positive-definiteness and determinant $\det K^{\mathfrak{X}}(T) = 6$
for the 2-dimensional standard representation `stdRepS3` on $\mathbb{C}^2$. -/
theorem stdRepS3_inducedOp_witness :
    let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
    IsPositiveDefinite (inducedOp V₂ stdRepS3 concreteDiagOp) ∧
      IsUnit (inducedOp V₂ stdRepS3 concreteDiagOp) ∧
      LinearMap.det (inducedOp V₂ stdRepS3 concreteDiagOp) = 6 := by
  let _ := isIrreducible_stdRepS3
  let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
  have hsym : concreteDiagOp.IsSymmetric := by
    intro x y
    simp only [PiLp.inner_apply, Fin.sum_univ_two, concreteDiagOp, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofNat]
    ring
  have hpos_re : ∀ x : V₂, x ≠ 0 → 0 < Complex.re ⟪concreteDiagOp x, x⟫_ℂ := by
    intro x hx
    have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hx
      ext i
      fin_cases i
      · exact hnone.1
      · exact hnone.2
    have hre : Complex.re ⟪concreteDiagOp x, x⟫_ℂ =
        2 * ‖x 0‖ ^ 2 + 3 * ‖x 1‖ ^ 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, concreteDiagOp, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.isValue, ↓reduceIte, one_ne_zero, RCLike.inner_apply]
      have hsq : ∀ z : ℂ, Complex.re (z * (starRingEnd ℂ) z) = ‖z‖ ^ 2 := by
        intro z
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hre0 : Complex.re (x 0 * (starRingEnd ℂ) ((2 : ℂ) * x 0)) = 2 * ‖x 0‖ ^ 2 := by
        rw [map_mul, Complex.conj_ofNat, ← mul_assoc, mul_comm (x 0) 2, mul_assoc]
        change Complex.re (((2 : ℝ) : ℂ) * (x 0 * (starRingEnd ℂ) (x 0))) = 2 * ‖x 0‖ ^ 2
        rw [Complex.re_ofReal_mul, hsq]
      have hre1 : Complex.re (x 1 * (starRingEnd ℂ) ((3 : ℂ) * x 1)) = 3 * ‖x 1‖ ^ 2 := by
        rw [map_mul, Complex.conj_ofNat, ← mul_assoc, mul_comm (x 1) 3, mul_assoc]
        change Complex.re (((3 : ℝ) : ℂ) * (x 1 * (starRingEnd ℂ) (x 1))) = 3 * ‖x 1‖ ^ 2
        rw [Complex.re_ofReal_mul, hsq]
      rw [Complex.add_re, hre0, hre1]
    rw [hre]
    rcases h01 with hx0 | hx1
    · have h0 : 0 < 2 * ‖x 0‖ ^ 2 := by positivity
      have h1 : 0 ≤ 3 * ‖x 1‖ ^ 2 := by positivity
      linarith
    · have h0 : 0 ≤ 2 * ‖x 0‖ ^ 2 := by positivity
      have h1 : 0 < 3 * ‖x 1‖ ^ 2 := by positivity
      linarith
  have hpd : IsPositiveDefinite concreteDiagOp :=
    ⟨⟨hsym, fun x => by
      by_cases hx : x = 0
      · subst hx; simp
      · exact (hpos_re x hx).le⟩, hpos_re⟩
  have hdetT : LinearMap.det concreteDiagOp = 6 := by
    rw [← LinearMap.det_toMatrix basisTwo.toBasis concreteDiagOp]
    have hmat : LinearMap.toMatrix basisTwo.toBasis basisTwo.toBasis concreteDiagOp =
        Matrix.of fun i j : Fin 2 => if i = j then (if i = 0 then (2 : ℂ) else 3) else 0 := by
      ext i j
      rw [LinearMap.toMatrix_apply, basisTwo.coe_toBasis, basisTwo.coe_toBasis_repr_apply]
      fin_cases i <;> fin_cases j <;>
        simp [concreteDiagOp, OrthonormalBasis.repr_apply_apply, PiLp.inner_apply, basisTwo_apply]
    rw [hmat, Matrix.det_fin_two]
    norm_num
  have hcard1 : (symmClassBasisIndices stdRepS3 stdWitnessVec ({0} : Finset (Fin 3))).card = 1 := by
    have hmul := finrank_symmClass_eq_finrank_mul_card (V := V₂) stdRepS3 stdRepS3_unitary
      stdWitnessVec_ne_zero isOrbitTransversal_singleton_zero_S3
    rw [finrank_symmClass_stdRepS3_eq_two, finrank_piLp_two] at hmul
    omega
  have hinjT : Function.Injective concreteDiagOp := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have h0 := hpos_re x hne
    rw [hx, inner_zero_left, Complex.zero_re] at h0
    exact lt_irrefl 0 h0
  refine ⟨?_, ?_, ?_⟩
  · exact (isPositiveDefinite_inducedOp_iff stdRepS3 stdRepS3_unitary
      symmClass_stdRepS3_ne_bot concreteDiagOp).mpr hpd
  · rw [isUnit_inducedOp_iff stdRepS3 stdRepS3_unitary symmClass_stdRepS3_ne_bot]
    exact (Module.End.isUnit_iff concreteDiagOp).mpr
      ⟨hinjT, LinearMap.injective_iff_surjective.mp hinjT⟩
  · rw [det_inducedOp_eq stdRepS3 stdRepS3_unitary stdWitnessVec_ne_zero
      isOrbitTransversal_singleton_zero_S3 concreteDiagOp, hcard1, pow_one, hdetT]

end StandardRepS3

/-! ### Nontrivial 1-dimensional o.b.-representation witness -/

section TrivialRepS3

/-- The 1-dimensional trivial unitary representation of $S_3$ on $\mathbb{C}$. -/
def trivRepS3 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- `trivRepS3` is unitary. -/
theorem trivRepS3_unitary (σ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) (u v : ℂ) :
    ⟪trivRepS3 σ u, trivRepS3 σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp [trivRepS3]

/-- `trivRepS3` is an o.b.-representation with nontrivial symmetry class over $\mathbb{C}^2$. -/
theorem isOBRepresentation_trivRepS3 :
    IsOBRepresentation.{0, 0} trivRepS3 ∧
      symmClass trivRepS3 (PiLp 2 (fun _ : Fin 2 => ℂ)) ≠ ⊥ := by
  have hU : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  refine ⟨isOBRepresentation_of_finrank_eq_one trivRepS3 trivRepS3_unitary hU, ?_⟩
  intro hbot
  have hmem :
      cartesianSymmetrizer trivRepS3 (PiLp 2 (fun _ : Fin 2 => ℂ))
        ((1 : ℂ) ⊗ₜ[ℂ] stdCartVec basisTwo 0 0) ∈
        symmClass trivRepS3 (PiLp 2 (fun _ : Fin 2 => ℂ)) :=
    cartesianSymmetrizer_mem_symmClass trivRepS3 _ _
  rw [hbot, Submodule.mem_bot] at hmem
  rw [cartesianSymmetrizer_stdCartVec_eq_zero_iff trivRepS3 trivRepS3_unitary basisTwo] at hmem
  have hstab : stabilizerProj trivRepS3 (0 : Fin 3) (1 : ℂ) = 1 := by
    have hcard_ne :
        (Nat.card (MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) (0 : Fin 3)) : ℂ) ≠
          0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [stabilizerProj_apply]
    simp only [trivRepS3, MonoidHom.coe_mk, OneHom.coe_mk, one_apply_eq_self, Finset.sum_const,
      card_subgroupFinset, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact one_div_mul_cancel hcard_ne
  rw [hstab] at hmem
  exact one_ne_zero hmem

end TrivialRepS3

/-! ### Counterexamples when $V^{\mathfrak{X}}(G) = \{0\}$ -/

section ErratumCounterexamples

/-- The 1-dimensional alternating (sign) representation of $S_3$ on $\mathbb{C}$. -/
noncomputable def signRepS3 : Representation ℂ (⊤ : Subgroup (Equiv.Perm (Fin 3))) ℂ where
  toFun σ := (((Equiv.Perm.sign (σ : Equiv.Perm (Fin 3)) : ℤ) : ℂ) • (1 : ℂ →ₗ[ℂ] ℂ))
  map_one' := by
    refine LinearMap.ext fun u => ?_
    simp
  map_mul' σ π := by
    refine LinearMap.ext fun u => ?_
    simp [Subgroup.coe_mul, map_mul]
    ring

/-- `signRepS3` is unitary. -/
theorem signRepS3_unitary (σ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) (u v : ℂ) :
    ⟪signRepS3 σ u, signRepS3 σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hs : Equiv.Perm.sign (σ : Equiv.Perm (Fin 3)) = 1 ∨
      Equiv.Perm.sign (σ : Equiv.Perm (Fin 3)) = -1 :=
    Int.units_eq_one_or _
  simp only [signRepS3, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, one_apply_eq_self,
    smul_eq_mul, RCLike.inner_apply]
  rcases hs with h | h <;> simp [h]

/-- `signRepS3` is irreducible. -/
theorem isIrreducible_signRepS3 : signRepS3.IsIrreducible :=
  isIrreducible_of_finrank_eq_one signRepS3 (Module.finrank_self ℂ)

/-- Every stabilizer projection $T_p$ ($p \in \{0, 1, 2\}$) vanishes for `signRepS3`. -/
theorem stabilizerProj_signRepS3_eq_zero (p : Fin 3) :
    stabilizerProj signRepS3 p = 0 := by
  let a : Fin 3 := p + 1
  let b : Fin 3 := p + 2
  have hab : a ≠ b := by fin_cases p <;> decide
  have hap : a ≠ p := by fin_cases p <;> decide
  have hbp : b ≠ p := by fin_cases p <;> decide
  let τ : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨Equiv.swap a b, trivial⟩
  have hτ_mem : τ ∈ MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) p := by
    change Equiv.swap a b p = p
    exact Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm
  have hτ_sign : (Equiv.Perm.sign (τ : Equiv.Perm (Fin 3)) : ℤ) = -1 := by
    change (Equiv.Perm.sign (Equiv.swap a b) : ℤ) = -1
    rw [Equiv.Perm.sign_swap hab]
    rfl
  refine LinearMap.ext fun u => ?_
  rw [stabilizerProj_apply, LinearMap.zero_apply]
  let S : ℂ := ∑ σ ∈ subgroupFinset
      (MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) p), signRepS3 σ u
  have hS : S = -S := by
    dsimp only [S]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun σ => σ * τ) (fun σ => σ * τ)
      (fun σ hσ => ?_) (fun σ hσ => ?_)
      (fun σ _ => ?_) (fun σ _ => ?_) (fun σ _ => ?_)
    · rw [mem_subgroupFinset] at hσ ⊢
      exact (MulAction.stabilizer _ p).mul_mem hσ hτ_mem
    · rw [mem_subgroupFinset] at hσ ⊢
      exact (MulAction.stabilizer _ p).mul_mem hσ hτ_mem
    · have hsq : τ * τ = 1 := Subtype.ext (Equiv.swap_mul_self a b)
      rw [mul_assoc, hsq, mul_one]
    · have hsq : τ * τ = 1 := Subtype.ext (Equiv.swap_mul_self a b)
      rw [mul_assoc, hsq, mul_one]
    · rw [map_mul, mul_apply_eq_comp]
      simp only [signRepS3, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
        one_apply_eq_self, smul_eq_mul, hτ_sign, Int.cast_neg, Int.cast_one]
      ring
  have h2S : 2 * S = 0 := by linear_combination hS
  have hS0 : S = 0 := (mul_eq_zero.mp h2S).resolve_left (by norm_num)
  change (1 / (Nat.card (MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) p) : ℂ)) • S = 0
  rw [hS0, smul_zero]

/-- For every finite-dimensional unitary space $V$, the generalized Cartesian symmetry class
$V^{\mathrm{sgn}}(S_3)$ collapses to $\{0\}$. -/
theorem symmClass_signRepS3_eq_bot (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] :
    symmClass signRepS3 V = ⊥ := by
  let u := stdOrthonormalBasis ℂ ℂ
  let e := stdOrthonormalBasis ℂ V
  rw [symmClass_eq_span_stdCartVec signRepS3 u e, Submodule.span_eq_bot]
  rintro z ⟨⟨k, i, p⟩, rfl⟩
  rw [cartesianSymmetrizer_stdCartVec_eq_zero_iff signRepS3 signRepS3_unitary e,
    stabilizerProj_signRepS3_eq_zero, LinearMap.zero_apply]

/-- The nilpotent shift operator $(x_0, x_1) \mapsto (x_1, 0)$ on $\mathbb{C}^2$. -/
noncomputable def shiftOp :
    PiLp 2 (fun _ : Fin 2 => ℂ) →ₗ[ℂ] PiLp 2 (fun _ : Fin 2 => ℂ) where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x 1 else 0)
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

private lemma shiftOp_apply (x : PiLp 2 (fun _ : Fin 2 => ℂ)) (i : Fin 2) :
    shiftOp x i = if i = 0 then x 1 else 0 :=
  rfl

private lemma shiftOp_adjoint_eq :
    shiftOp.adjoint =
      { toFun := fun x : PiLp 2 (fun _ : Fin 2 => ℂ) =>
          WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then x 0 else 0)
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun c x => by ext i; fin_cases i <;> simp } := by
  symm
  refine (LinearMap.eq_adjoint_iff _ shiftOp).mpr fun x y => ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two, shiftOp_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  have h0 : (0 : Fin 2) ≠ 1 := by decide
  simp [h0]

private lemma inducedOp_signRepS3_eq_zero (T : PiLp 2 (fun _ : Fin 2 => ℂ) →ₗ[ℂ] _) :
    inducedOp (PiLp 2 (fun _ : Fin 2 => ℂ)) signRepS3 T = 0 := by
  have hsub : Subsingleton (symmClass signRepS3 (PiLp 2 (fun _ : Fin 2 => ℂ))) := by
    rw [symmClass_signRepS3_eq_bot]
    infer_instance
  exact Subsingleton.elim _ _

private lemma shiftOp_not_isSymmetric : ¬ shiftOp.IsSymmetric := by
  intro hsym
  have h01 := hsym (basisTwo 0) (basisTwo 1)
  have hL : ⟪shiftOp (basisTwo 0), basisTwo 1⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, shiftOp_apply, basisTwo_apply]
  have hR : ⟪basisTwo 0, shiftOp (basisTwo 1)⟫_ℂ = 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, shiftOp_apply, basisTwo_apply]
  rw [hL, hR] at h01
  exact zero_ne_one h01

/-- Counterexample showing $K^{\mathrm{sgn}}(T)$ is normal while $T$ is not normal when
$V^{\mathrm{sgn}}(S_3) = \{0\}$. -/
theorem erratum_normal_counterexample :
    let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
    IsStarNormal (inducedOp V₂ signRepS3 shiftOp) ∧ ¬ IsStarNormal shiftOp := by
  let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
  refine ⟨?_, ?_⟩
  · rw [inducedOp_signRepS3_eq_zero]
    simp [isStarNormal_iff]
  · intro hnorm
    have hcomm : shiftOp.adjoint * shiftOp = shiftOp * shiftOp.adjoint :=
      (isStarNormal_iff shiftOp).mp hnorm
    have h0 := LinearMap.congr_fun hcomm (basisTwo 0)
    have hL : (shiftOp.adjoint * shiftOp) (basisTwo 0) 0 = 0 := by
      simp [shiftOp_adjoint_eq, shiftOp_apply, basisTwo_apply]
    have hR : (shiftOp * shiftOp.adjoint) (basisTwo 0) 0 = 1 := by
      simp [shiftOp_adjoint_eq, shiftOp_apply, basisTwo_apply]
    have hval := congrArg (fun x : V₂ => x 0) h0
    rw [hL, hR] at hval
    exact zero_ne_one hval

/-- Counterexample showing $K^{\mathrm{sgn}}(T)$ is unitary while $T$ is not unitary when
$V^{\mathrm{sgn}}(S_3) = \{0\}$. -/
theorem erratum_unitary_counterexample :
    let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
    inducedOp V₂ signRepS3 shiftOp ∈
        unitary (symmClass signRepS3 V₂ →ₗ[ℂ] symmClass signRepS3 V₂) ∧
      shiftOp ∉ unitary (V₂ →ₗ[ℂ] V₂) := by
  let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
  refine ⟨?_, ?_⟩
  · have hsub : Subsingleton (symmClass signRepS3 V₂ →ₗ[ℂ] symmClass signRepS3 V₂) := by
      rw [symmClass_signRepS3_eq_bot]
      infer_instance
    rw [Unitary.mem_iff]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · intro hU
    have hmul : (shiftOp.adjoint * shiftOp) (basisTwo 0) = basisTwo 0 := by
      simpa [LinearMap.star_eq_adjoint] using LinearMap.congr_fun ((Unitary.mem_iff.mp hU).1)
        (basisTwo 0)
    have hL : (shiftOp.adjoint * shiftOp) (basisTwo 0) 0 = 0 := by
      simp [shiftOp_adjoint_eq, shiftOp_apply, basisTwo_apply]
    have hR : basisTwo 0 0 = 1 := by simp [basisTwo_apply]
    have hval := congrArg (fun x : V₂ => x 0) hmul
    rw [hL, hR] at hval
    exact zero_ne_one hval

/-- Counterexample showing $K^{\mathrm{sgn}}(T)$ is Hermitian (self-adjoint and symmetric) while
$T$ is not when $V^{\mathrm{sgn}}(S_3) = \{0\}$. -/
theorem erratum_hermitian_counterexample :
    let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
    IsSelfAdjoint (inducedOp V₂ signRepS3 shiftOp) ∧ ¬ IsSelfAdjoint shiftOp ∧
      (inducedOp V₂ signRepS3 shiftOp).IsSymmetric ∧ ¬ shiftOp.IsSymmetric := by
  let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
  refine ⟨?_, ?_, ?_, shiftOp_not_isSymmetric⟩
  · rw [inducedOp_signRepS3_eq_zero]
    exact IsSelfAdjoint.zero _
  · intro hsa
    rw [← LinearMap.isSymmetric_iff_isSelfAdjoint] at hsa
    exact shiftOp_not_isSymmetric hsa
  · rw [inducedOp_signRepS3_eq_zero]
    intro x y
    simp

/-- Counterexample showing $K^{\mathrm{sgn}}(T)$ is skew-Hermitian while $T$ is not when
$V^{\mathrm{sgn}}(S_3) = \{0\}$. -/
theorem erratum_skewAdjoint_counterexample :
    let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
    (inducedOp V₂ signRepS3 shiftOp).adjoint = -inducedOp V₂ signRepS3 shiftOp ∧
      shiftOp.adjoint ≠ -shiftOp := by
  let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
  refine ⟨?_, ?_⟩
  · rw [inducedOp_signRepS3_eq_zero]
    simp
  · intro hskew
    have h0 := congrArg (fun x : V₂ => x 1) (LinearMap.congr_fun hskew (basisTwo 0))
    have hL : shiftOp.adjoint (basisTwo 0) 1 = 1 := by
      simp [shiftOp_adjoint_eq, basisTwo_apply]
    have hR : (-shiftOp) (basisTwo 0) 1 = 0 := by
      simp [shiftOp_apply]
    rw [hL, hR] at h0
    exact one_ne_zero h0

/-- Counterexample showing $K^{\mathrm{sgn}}(T)$ is positive semidefinite while $T$ is not when
$V^{\mathrm{sgn}}(S_3) = \{0\}$. -/
theorem erratum_isPositive_counterexample :
    let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
    (inducedOp V₂ signRepS3 shiftOp).IsPositive ∧ ¬ shiftOp.IsPositive := by
  let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
  refine ⟨?_, ?_⟩
  · rw [inducedOp_signRepS3_eq_zero]
    exact LinearMap.isPositive_zero
  · intro hpos
    exact shiftOp_not_isSymmetric hpos.isSymmetric

/-- Counterexample showing $K^{\mathrm{sgn}}(T)$ is positive definite while $T$ is not when
$V^{\mathrm{sgn}}(S_3) = \{0\}$. -/
theorem erratum_isPositiveDefinite_counterexample :
    let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
    IsPositiveDefinite (inducedOp V₂ signRepS3 shiftOp) ∧ ¬ IsPositiveDefinite shiftOp := by
  let V₂ := PiLp 2 (fun _ : Fin 2 => ℂ)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [inducedOp_signRepS3_eq_zero]
    exact LinearMap.isPositive_zero
  · intro x hx
    exfalso
    have hsub : Subsingleton (symmClass signRepS3 V₂) := by
      rw [symmClass_signRepS3_eq_bot]
      infer_instance
    exact hx (Subsingleton.elim x 0)
  · intro hpd
    exact shiftOp_not_isSymmetric hpd.1.isSymmetric

end ErratumCounterexamples

end Papers.arxiv_2304_11917
