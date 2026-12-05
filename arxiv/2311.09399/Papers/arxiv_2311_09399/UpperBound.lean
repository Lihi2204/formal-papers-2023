module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import PaperLib.Combinatorics.Additive.SumOfDilates.ContinuousSharpness
public import PaperLib.Combinatorics.Additive.SumOfDilates.Conjectures
public import Papers.arxiv_2311_09399.Preliminary

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Saturated Sublattice Restriction and Upper Bound in Theorem 1

Formalization of the upper bound in Theorem 1 (`thm:main-operator`) of Krachun and Petrov
(`arXiv:2311.09399v1`), together with the saturated integer sublattice restriction theorem used
both here and in Case 1 of the inductive lower bound.

## Main declarations

* `sumDilate_image_of_intertwine`, `card_sumDilate_image_of_intertwine`
* `exists_saturated_sublattice_restriction`
* `exists_large_int_sumDilate_le_dilateExpansion`
* `exists_large_int_sumDilate_le_circDilateExpansion`
* `theorem_main_operator_upper_bound_eps`, `theorem_main_operator_upper_bound`

## Source correspondence

`arXiv:2311.09399v1`: Proof of the upper bound in Theorem 1 (`thm:main-operator`, ll. 250–260) and
restriction to an invariant rational subspace for Case 1 of the inductive lower bound (ll. 605–618).

## Formalization Notes

None.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_09399

open MeasureTheory Set
open scoped Pointwise Polynomial

/-! ### 1. Intertwining pushforward for `Finset.sumDilate` -/

section Intertwine

/-- Pushing forward `Finset.sumDilate` along an additive intertwining map. -/
theorem sumDilate_image_of_intertwine {E F : Type*} [Add E] [Add F] [DecidableEq F]
    {f : E → E} {g : F → F} {ψ : E → F}
    (hadd : ∀ x y, ψ (x + y) = ψ x + ψ y)
    (hcomm : ∀ x, g (ψ x) = ψ (f x)) (B : Finset E) :
    Finset.sumDilate g (B.image ψ) = (Finset.sumDilate f B).image ψ := by
  ext z
  simp only [Finset.mem_sumDilate, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + f b, ⟨a, ha, b, hb, rfl⟩, by rw [hadd, hcomm]⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨ψ a, ⟨a, ha, rfl⟩, ψ b, ⟨b, hb, rfl⟩, by rw [hadd, hcomm]⟩

/-- Cardinality preservation of `Finset.sumDilate` under an injective additive intertwining map. -/
theorem card_sumDilate_image_of_intertwine {E F : Type*} [Add E] [Add F] [DecidableEq F]
    {f : E → E} {g : F → F} {ψ : E → F}
    (hinj : Function.Injective ψ)
    (hadd : ∀ x y, ψ (x + y) = ψ x + ψ y)
    (hcomm : ∀ x, g (ψ x) = ψ (f x)) (B : Finset E) :
    (Finset.sumDilate g (B.image ψ)).card = (Finset.sumDilate f B).card := by
  rw [sumDilate_image_of_intertwine hadd hcomm B, Finset.card_image_of_injective _ hinj]

end Intertwine

/-! ### 2. Saturated integer sublattice restriction -/

section SaturatedSublattice

private lemma mul_den_dvd_intCast' {D : ℕ} (q : ℚ) (hq : q.den ∣ D) :
    (((D : ℚ) * q).num : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, hk⟩ := hq
  rw [show (D : ℚ) * q = ((k : ℤ) * q.num : ℤ) from by
    calc (D : ℚ) * q = (k : ℚ) * ((q.den : ℚ) * q) := by rw [hk]; push_cast; ring
      _ = ((k : ℤ) * q.num : ℤ) := by
        rw [mul_comm (q.den : ℚ), Rat.mul_den_eq_num]; push_cast; rfl,
    Rat.num_intCast]

private def intToRatLinearMap (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℚ) where
  toFun v i := (v i : ℚ)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private lemma intToRatLinearMap_injective (d : ℕ) :
    Function.Injective (intToRatLinearMap d) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

/-- Given an integer lattice endomorphism `T_ℤ` on `ℤ^d` and a `T_ℚ`-invariant rational subspace
`α ≤ ℚ^d` of dimension `r = finrank ℚ α`, the saturated sublattice `α ∩ ℤ^d` is isomorphic to
`ℤ^r` via an injective `ℤ`-linear map `φ : ℤ^r → ℤ^d` intertwining an integer endomorphism `T_α`
of `ℤ^r` with `T_ℤ`. Moreover, `T_α` has the same characteristic polynomial as `T_ℚ|_α`, so
`H(T_α) = H(T_ℚ|_α)` and `H^\circ(T_ℤ) ≤ H^\circ(T_α)`. -/
theorem exists_saturated_sublattice_restriction {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (α : Submodule ℚ (Fin d → ℚ))
    (hα_inv : ∀ v ∈ α, intEndToRat T_ℤ v ∈ α) :
    ∃ (φ : (Fin (Module.finrank ℚ α) → ℤ) →ₗ[ℤ] (Fin d → ℤ))
      (T_α : Module.End ℤ (Fin (Module.finrank ℚ α) → ℤ)),
      Function.Injective φ ∧
      (∀ x, (fun i ↦ (φ x i : ℚ)) ∈ α) ∧
      (∀ v : Fin d → ℤ, (fun i ↦ (v i : ℚ)) ∈ α → ∃ x, φ x = v) ∧
      (∀ x, T_ℤ (φ x) = φ (T_α x)) ∧
      (intEndToRat T_α).charpoly = ((intEndToRat T_ℤ).restrict hα_inv).charpoly ∧
      (intEndToReal T_α).dilateExpansion = ((intEndToRat T_ℤ).restrict hα_inv).ratDilateExpansion ∧
      (intEndToReal T_ℤ).circDilateExpansion ≤ (intEndToReal T_α).circDilateExpansion := by
  let embedQ := intToRatLinearMap d
  have hembed_inj : Function.Injective embedQ := intToRatLinearMap_injective d
  let L : Submodule ℤ (Fin d → ℤ) := (α.restrictScalars ℤ).comap embedQ
  have hmemL : ∀ v : Fin d → ℤ, v ∈ L ↔ (fun i ↦ (v i : ℚ)) ∈ α := fun _ ↦ Iff.rfl
  have hL_fin : Module.Finite ℤ L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
  have _hL_tf : Module.IsTorsionFree ℤ L := inferInstance
  obtain ⟨r', b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := L)
  let vQ : Fin r' → α := fun j ↦ ⟨embedQ (b j : Fin d → ℤ), (b j).2⟩
  have hvQ_li : LinearIndependent ℚ vQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ j : Fin r', (c j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (c j).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let m : Fin r' → ℤ := fun j ↦ ((D : ℚ) * c j).num
    have hm_eq : ∀ j, (m j : ℚ) = (D : ℚ) * c j := fun j ↦
      mul_den_dvd_intCast' (c j)
        (Finset.dvd_prod_of_mem (f := fun j : Fin r' ↦ (c j).den) (Finset.mem_univ j))
    have hsum_Q : embedQ (∑ j : Fin r', m j • (b j : Fin d → ℤ)) = 0 := by
      rw [map_sum]
      calc ∑ j : Fin r', embedQ (m j • (b j : Fin d → ℤ))
          = ∑ j : Fin r', ((D : ℚ) * c j) • (vQ j : Fin d → ℚ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ext i
            simp [embedQ, intToRatLinearMap, vQ, hm_eq j]
        _ = (D : ℚ) • ∑ j : Fin r', c j • (vQ j : Fin d → ℚ) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_smul]
        _ = (D : ℚ) • ((∑ j : Fin r', c j • vQ j : α) : Fin d → ℚ) := by
            simp
        _ = 0 := by rw [hc]; simp
    have hsum_Z : ∑ j : Fin r', m j • (b j : Fin d → ℤ) = 0 :=
      hembed_inj (by simpa using hsum_Q)
    have hsum_L : ∑ j : Fin r', m j • b j = 0 := by
      apply Subtype.ext
      simpa using hsum_Z
    have hm_zero : ∀ j, m j = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent m hsum_L
    intro j
    have hmul : (D : ℚ) * c j = 0 := by rw [← hm_eq j, hm_zero j, Int.cast_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hD_ne
  have hvQ_span : ⊤ ≤ Submodule.span ℚ (Set.range vQ) := by
    intro ⟨w, hw⟩ _
    let D : ℕ := ∏ i : Fin d, (w i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (w i).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let u : Fin d → ℤ := fun i ↦ ((D : ℚ) * w i).num
    have hu_eq : embedQ u = (D : ℚ) • w := funext fun i ↦
      mul_den_dvd_intCast' (w i)
        (Finset.dvd_prod_of_mem (f := fun i : Fin d ↦ (w i).den) (Finset.mem_univ i))
    have huL : u ∈ L := by
      rw [hmemL]
      have : (fun i ↦ (u i : ℚ)) = (D : ℚ) • w := hu_eq
      rw [this]
      exact α.smul_mem (D : ℚ) hw
    let coeffs : Fin r' → ℤ := fun j ↦ b.repr ⟨u, huL⟩ j
    have hu_sum : (⟨u, huL⟩ : L) = ∑ j : Fin r', coeffs j • b j := by
      simp [coeffs]
    have hw_eq : (⟨w, hw⟩ : α) = ∑ j : Fin r', ((coeffs j : ℚ) / (D : ℚ)) • vQ j := by
      apply Subtype.ext
      have hDw : (D : ℚ) • w = ∑ j : Fin r', (coeffs j : ℚ) • (vQ j : Fin d → ℚ) := by
        rw [← hu_eq]
        have hu_val : u = ∑ j : Fin r', coeffs j • (b j : Fin d → ℤ) := by
          simpa using congrArg Subtype.val hu_sum
        rw [hu_val, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext i
        simp [embedQ, intToRatLinearMap, vQ]
      calc w = (D : ℚ)⁻¹ • ((D : ℚ) • w) := by rw [inv_smul_smul₀ hD_ne]
        _ = (D : ℚ)⁻¹ • ∑ j : Fin r', (coeffs j : ℚ) • (vQ j : Fin d → ℚ) := by rw [hDw]
        _ = ∑ j : Fin r', ((coeffs j : ℚ) / (D : ℚ)) • (vQ j : Fin d → ℚ) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul, div_eq_inv_mul]
        _ = ((∑ j : Fin r', ((coeffs j : ℚ) / (D : ℚ)) • vQ j : α) : Fin d → ℚ) := by
            simp
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bα : Module.Basis (Fin r') ℚ α := Module.Basis.mk hvQ_li hvQ_span
  have hr : r' = Module.finrank ℚ α := by
    rw [Module.finrank_eq_card_basis bα, Fintype.card_fin]
  let eFin : Fin r' ≃ Fin (Module.finrank ℚ α) := finCongr hr
  let b' : Module.Basis (Fin (Module.finrank ℚ α)) ℤ L := b.reindex eFin
  let bα' : Module.Basis (Fin (Module.finrank ℚ α)) ℚ α := bα.reindex eFin
  have hbα'_eq : ∀ j, (bα' j : Fin d → ℚ) = embedQ (b' j : Fin d → ℤ) := fun j ↦ by
    simp [bα', b', bα, vQ]
  have hL_inv : ∀ v ∈ L, T_ℤ v ∈ L := fun v hv ↦ by
    rw [hmemL, ← intEndToRat_apply_int T_ℤ v]
    exact hα_inv _ ((hmemL v).mp hv)
  let φ : (Fin (Module.finrank ℚ α) → ℤ) →ₗ[ℤ] (Fin d → ℤ) :=
    L.subtype.comp b'.equivFun.symm.toLinearMap
  let T_α : Module.End ℤ (Fin (Module.finrank ℚ α) → ℤ) :=
    b'.equivFun.conj (T_ℤ.restrict hL_inv)
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp b'.equivFun.symm.injective
  have hφ_mem : ∀ x, (fun i ↦ (φ x i : ℚ)) ∈ α := fun x ↦ (b'.equivFun.symm x).2
  have hφ_surj : ∀ v : Fin d → ℤ, (fun i ↦ (v i : ℚ)) ∈ α → ∃ x, φ x = v := fun v hv ↦
    ⟨b'.equivFun ⟨v, hv⟩, by simp [φ]⟩
  have hφ_comm : ∀ x, T_ℤ (φ x) = φ (T_α x) := fun x ↦ by
    simp only [φ, T_α, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  have hembed_φ : ∀ y : Fin (Module.finrank ℚ α) → ℤ,
      embedQ (φ y) = (bα'.equivFun.symm (fun k ↦ (y k : ℚ)) : Fin d → ℚ) := fun y ↦ by
    have hφ_sum : φ y = ∑ k, y k • (b' k : Fin d → ℤ) := by
      simp [φ, Module.Basis.equivFun_symm_apply]
    have hbα_sum : (bα'.equivFun.symm (fun k ↦ (y k : ℚ)) : Fin d → ℚ) =
        ∑ k, (y k : ℚ) • (bα' k : Fin d → ℚ) := by
      simp [Module.Basis.equivFun_symm_apply]
    rw [hφ_sum, map_sum, hbα_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hbα'_eq k]
    ext i
    simp [embedQ, intToRatLinearMap]
  have hconj_rat :
      bα'.equivFun.conj ((intEndToRat T_ℤ).restrict hα_inv) = intEndToRat T_α := by
    apply LinearMap.pi_ext'
    intro j
    apply LinearMap.ext_ring
    have hsingle : bα'.equivFun.symm (Pi.single j (1 : ℚ)) = bα' j := by
      apply bα'.equivFun.injective
      simp
    have hsingle_Z : (fun k ↦ (((Pi.single j (1 : ℤ) : Fin (Module.finrank ℚ α) → ℤ) k : ℤ) : ℚ)) =
        Pi.single j (1 : ℚ) := by
      ext k
      by_cases hkj : k = j <;> simp [hkj]
    have hφ_single : φ (Pi.single j (1 : ℤ)) = (b' j : Fin d → ℤ) := by
      simp [φ, Module.Basis.equivFun_symm_apply]
    have hval : (((intEndToRat T_ℤ).restrict hα_inv) (bα' j) : Fin d → ℚ) =
        (bα'.equivFun.symm (fun k ↦ (T_α (Pi.single j (1 : ℤ)) k : ℚ)) : Fin d → ℚ) := by
      calc (((intEndToRat T_ℤ).restrict hα_inv) (bα' j) : Fin d → ℚ)
          = intEndToRat T_ℤ (embedQ (b' j : Fin d → ℤ)) := by rw [← hbα'_eq j]; rfl
        _ = embedQ (T_ℤ (b' j : Fin d → ℤ)) := intEndToRat_apply_int T_ℤ _
        _ = embedQ (T_ℤ (φ (Pi.single j (1 : ℤ)))) := by rw [hφ_single]
        _ = embedQ (φ (T_α (Pi.single j (1 : ℤ)))) := by rw [hφ_comm]
        _ = (bα'.equivFun.symm (fun k ↦ (T_α (Pi.single j (1 : ℤ)) k : ℚ)) : Fin d → ℚ) :=
            hembed_φ _
    have hsub : ((intEndToRat T_ℤ).restrict hα_inv) (bα' j) =
        bα'.equivFun.symm (fun k ↦ (T_α (Pi.single j (1 : ℤ)) k : ℚ)) :=
      Subtype.ext hval
    simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_coe,
      LinearMap.coe_single, hsingle, hsub, LinearEquiv.apply_symm_apply]
    rw [← hsingle_Z, intEndToRat_apply_int T_α]
  have hchar : (intEndToRat T_α).charpoly = ((intEndToRat T_ℤ).restrict hα_inv).charpoly := by
    rw [← hconj_rat, bα'.equivFun.charpoly_conj]
  have hdil : (intEndToReal T_α).dilateExpansion =
      ((intEndToRat T_ℤ).restrict hα_inv).ratDilateExpansion := by
    rw [LinearMap.dilateExpansion_eq_ratDilateExpansion T_α (intEndToRat T_α) (intEndToReal T_α)
        (intEndToRat_apply_int T_α) (intEndToReal_apply_int T_α),
      LinearMap.ratDilateExpansion_def, LinearMap.ratDilateExpansion_def, hchar]
  have hcirc : (intEndToReal T_ℤ).circDilateExpansion ≤ (intEndToReal T_α).circDilateExpansion := by
    rw [LinearMap.circDilateExpansion_def, LinearMap.circDilateExpansion_def,
      LinearMap.charpoly_real_eq_map_rat T_ℤ (intEndToRat T_ℤ) (intEndToReal T_ℤ)
        (intEndToRat_apply_int T_ℤ) (intEndToReal_apply_int T_ℤ),
      LinearMap.charpoly_real_eq_map_rat T_α (intEndToRat T_α) (intEndToReal T_α)
        (intEndToRat_apply_int T_α) (intEndToReal_apply_int T_α),
      Polynomial.map_map, Polynomial.map_map,
      show (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ from RingHom.ext_rat _ _,
      hchar]
    have hdvd : ((intEndToRat T_ℤ).restrict hα_inv).charpoly ∣ (intEndToRat T_ℤ).charpoly :=
      ⟨(α.mapQ α (intEndToRat T_ℤ) hα_inv).charpoly,
        LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ α (intEndToRat T_ℤ) hα_inv⟩
    exact Polynomial.dilateFactorMin_le_of_dvd (Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd)
  exact ⟨φ, T_α, hφ_inj, hφ_mem, hφ_surj, hφ_comm, hchar, hdil, hcirc⟩

end SaturatedSublattice

/-! ### 3. Upper bound for `H(T)` and `H^\circ(T)` -/

section Theorem1UpperBound

/-- For `1 ≤ d` and `T_ℤ : End ℤ (ℤ^d)`, there exist arbitrarily large finite subsets `A ⊆ ℤ^d`
with `|A + T_ℤ A| ≤ (H(T_ℤ) + ε) |A|`. -/
theorem exists_large_int_sumDilate_le_dilateExpansion {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) :
    ∀ ε > 0, ∀ N₀ : ℕ, ∃ A : Finset (Fin d → ℤ),
      N₀ ≤ A.card ∧
      ((Finset.sumDilate T_ℤ A).card : ℝ) ≤
        ((intEndToReal T_ℤ).dilateExpansion + ε) * (A.card : ℝ) := by
  intro ε hε N₀
  obtain ⟨K, hconv, hK, h0, _, hvol, _, hvol_real⟩ :=
    LinearMap.exists_convex_isCompact_volume_pi_add_image_le (intEndToReal T_ℤ) (half_pos hε)
  obtain ⟨A, hA_card, hA_le⟩ :=
    exists_large_int_sumDilate_le_of_convex_body hd T_ℤ hconv hK h0 hvol hvol_real
      (ε / 2) (half_pos hε) N₀
  refine ⟨A, hA_card, ?_⟩
  have hsum : (intEndToReal T_ℤ).dilateExpansion + ε / 2 + ε / 2 =
      (intEndToReal T_ℤ).dilateExpansion + ε := by ring
  rwa [hsum] at hA_le

/-- For `1 ≤ d` and `T_ℤ : End ℤ (ℤ^d)` with `H^\circ(T_ℤ) = h_circ`, there exist arbitrarily
large finite subsets `A ⊆ ℤ^d` with `|A + T_ℤ A| ≤ (h_circ + ε) |A|`. -/
theorem exists_large_int_sumDilate_le_circDilateExpansion {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) {h_circ : ℝ}
    (hh : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion) :
    ∀ ε > 0, ∀ N₀ : ℕ, ∃ A : Finset (Fin d → ℤ),
      N₀ ≤ A.card ∧ ((Finset.sumDilate T_ℤ A).card : ℝ) ≤ (h_circ + ε) * (A.card : ℝ) := by
  intro ε hε N₀
  obtain ⟨α, hα_ne, hα_inv, hα_eq, _⟩ := remark_smallest_invariant_subspace hd T_ℤ
  have hr : 1 ≤ Module.finrank ℚ α := by
    have : Nontrivial α := Submodule.nontrivial_iff_ne_bot.mpr hα_ne
    exact Module.finrank_pos
  obtain ⟨φ, T_α, hφ_inj, _, _, hφ_comm, _, hdil_eq, _⟩ :=
    exists_saturated_sublattice_restriction T_ℤ α hα_inv
  have hh_eq : h_circ = (intEndToReal T_α).dilateExpansion := by
    have hcoe : (h_circ : WithTop ℝ) =
        (((intEndToRat T_ℤ).restrict hα_inv).ratDilateExpansion : WithTop ℝ) :=
      hh.trans hα_eq
    rw [WithTop.coe_eq_coe.mp hcoe, hdil_eq]
  obtain ⟨B, hB_card, hB_le⟩ :=
    exists_large_int_sumDilate_le_dilateExpansion hr T_α ε hε N₀
  refine ⟨B.image φ, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective B hφ_inj]
  · rw [card_sumDilate_image_of_intertwine hφ_inj φ.map_add hφ_comm B,
      Finset.card_image_of_injective B hφ_inj, hh_eq]
    exact hB_le

/-- Explicit `(ε, N)` form of the upper bound for the asymptotic dilation ratio over `ℝ^d`: for
every `ε > 0` and `N : ℕ`, there exists `A : Finset (Fin d → ℝ)` of cardinality at least `N` with
`|A + T_ℝ A| ≤ (H^\circ(T_ℝ) + ε) |A|`. -/
theorem theorem_main_operator_upper_bound_eps {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ))
    {h_circ : ℝ} (hh : (h_circ : WithTop ℝ) = T_ℝ.circDilateExpansion) :
    ∀ ε > 0, ∀ N : ℕ, ∃ A : Finset (Fin d → ℝ),
      N ≤ A.card ∧ ((Finset.sumDilate T_ℝ A).card : ℝ) ≤ (h_circ + ε) * (A.card : ℝ) := by
  classical
  intro ε hε N
  have hh' : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion :=
    hh.trans (circDilateExpansion_eq_intEndToReal T_ℤ T_ℝ hℝ)
  obtain ⟨A_ℤ, hA_card, hA_le⟩ :=
    exists_large_int_sumDilate_le_circDilateExpansion hd T_ℤ hh' ε hε N
  let embed : (Fin d → ℤ) → (Fin d → ℝ) := fun x i ↦ (x i : ℝ)
  have hembed_inj : Function.Injective embed := fun _ _ h ↦
    funext fun i ↦ Int.cast_injective (congrFun h i)
  have hembed_add : ∀ x y : Fin d → ℤ, embed (x + y) = embed x + embed y := fun x y ↦ by
    ext i; simp [embed]
  have hembed_comm : ∀ x : Fin d → ℤ, T_ℝ (embed x) = embed (T_ℤ x) := hℝ
  refine ⟨A_ℤ.image embed, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective A_ℤ hembed_inj]
  · rw [card_sumDilate_image_of_intertwine hembed_inj hembed_add hembed_comm A_ℤ,
      Finset.card_image_of_injective A_ℤ hembed_inj]
    exact hA_le

/-- Upper bound for the asymptotic dilation ratio of a lattice endomorphism: for `1 ≤ d` and any
real linear extension `T_ℝ` of an integer endomorphism `T_ℤ` on `ℤ^d`,
`liminf_{|A| → ∞} |A + T_ℝ A| / |A| ≤ H^\circ(T_ℝ)`. -/
theorem theorem_main_operator_upper_bound {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    LinearMap.asympDilateRatio T_ℝ ≤ T_ℝ.circDilateExpansion.toEReal := by
  have hne : T_ℝ.circDilateExpansion ≠ ⊤ :=
    LinearMap.circDilateExpansion_ne_top_of_extends hd T_ℤ T_ℝ hℝ
  obtain ⟨h_circ, hh⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hh, WithTop.toEReal_coe, LinearMap.asympDilateRatio_le_coe_iff]
  exact theorem_main_operator_upper_bound_eps hd T_ℤ T_ℝ hℝ hh

end Theorem1UpperBound

end Papers.arxiv_2311_09399
