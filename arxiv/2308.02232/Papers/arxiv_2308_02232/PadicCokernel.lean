module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2308_02232.PadicFiberMeasure
public import Papers.arxiv_2308_02232.UniformAsymptotics

import PaperLib.NumberTheory.NumberField.CohenLenstra.HallIdentity
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# $p$-adic Matrix Cokernel Distribution and Quantitative Cohen--Lenstra Asymptotics

This module formalizes Cohen--Lenstra submodule counting over $\mathbb{Z}_p^n$, the exact $p$-adic
random matrix cokernel distribution and its connection to finite-field matrix coranks and the
uniform Markov chain $P_m$, and the quantitative Cohen--Lenstra asymptotic expansion with
$O(p^{-2n})$ error term from Section 1.2 and Section 4.1 of Xu and Zhu (*Error term in the
Cohen-Lenstra heuristic via random matrix approach*, `arXiv:2308.02232`), in Lean with standard
axioms.

## Main declarations

* **Cohen--Lenstra submodule counting and exact cokernel distribution**:
  `natCard_surjective_padic_eq_int`, `natCard_padicSubmodule_quotientEquiv_mul_addAut`,
  `natCard_surjective_int_eq`, `finite_padicSubmodule_quotientEquiv`,
  `natCard_padicSubmodule_quotientEquiv`, `measurableSet_padicCoker_addEquiv`,
  `padicCoker_measure_eq_zero_of_not_isAddPGroup`, `padicCoker_measure_eq`,
  `padicCoker_measure_eq_mul_corankProb`.
* **Weights, stationary-distribution domination, and quantitative $O(p^{-2n})$ asymptotics**:
  `uniformWeight`, `uniformSecondaryCoeff`, `uniformWeight_pos`, `uniformWeight_nonneg`,
  `uniformWeight_zero`, `padicCoker_measure_eq_div_piUniform_mul_corankProb`,
  `uniformWeight_le_piUniform`, `corankProb_asymptotic_error_bound_le`,
  `corankProb_asymptotic_error_bound_lt`, `corankProb_asymptotic_error_bound`,
  `main_thm0_le`, `main_thm0_lt`, `main_thm0`, `main_thm0_isBigO`.
* **Benchmark evaluations**: `padicCoker_measure_zmod_two_one_zero`,
  `padicCoker_measure_zmod_two_sq_one`, `main_thm0_zmod_two_sq_benchmark`.

## Source correspondence

* `Error_term.tex`:
  - Section 1.2 (`\label{thm:main_thm0}`, lines 230--241): `uniformWeight`,
    `uniformSecondaryCoeff`, `main_thm0_le`, `main_thm0_lt`, `main_thm0`, `main_thm0_isBigO`.
  - Section 4.1 (proof of `\label{thm:main_thm0}`, lines 862--912):
    `natCard_padicSubmodule_quotientEquiv`, `padicCoker_measure_eq`,
    `padicCoker_measure_eq_mul_corankProb`, `padicCoker_measure_eq_div_piUniform_mul_corankProb`,
    `uniformWeight_le_piUniform`, `corankProb_asymptotic_error_bound_le`,
    `corankProb_asymptotic_error_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

open Filter Function MeasureTheory PaperLib
open scoped BigOperators ENNReal Matrix NNReal Topology

noncomputable section

/-! ### Section 1: Submodule Counting on $\mathbb{Z}_p^n$ and Exact Cokernel Distribution -/

section SubmoduleCounting

private def intToPadicVecHom (p n : ℕ) [Fact p.Prime] : (Fin n → ℤ) →+ (Fin n → ℤ_[p]) where
  toFun z i := (z i : ℤ_[p])
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

private lemma smul_padic_vec_eq_of_kill {p n e : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] (hkill : ∀ g : G, (p ^ e) • g = 0)
    (φ : (Fin n → ℤ_[p]) →+ G) (c : ℤ_[p]) (v : Fin n → ℤ_[p]) :
    φ (c • v) = (c.appr e) • φ v := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec e c)
  have hc : c = ((c.appr e : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ e * b := by linear_combination hb
  nth_rw 1 [hc]
  rw [add_smul, map_add, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, hkill, add_zero]

private lemma padic_hom_eq_appr {p n e : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] (hkill : ∀ g : G, (p ^ e) • g = 0)
    (φ : (Fin n → ℤ_[p]) →+ G) (v : Fin n → ℤ_[p]) :
    φ v = φ (intToPadicVecHom p n fun i ↦ ((v i).appr e : ℤ)) := by
  have hi : ∀ i : Fin n, ∃ wi : ℤ_[p], v i - ((v i).appr e : ℤ_[p]) = (p : ℤ_[p]) ^ e * wi :=
    fun i ↦ Ideal.mem_span_singleton.mp (PadicInt.appr_spec e (v i))
  choose w hw using hi
  have hdiff : v - intToPadicVecHom p n (fun i ↦ ((v i).appr e : ℤ)) = (p ^ e) • w := by
    funext i
    simpa [intToPadicVecHom, nsmul_eq_mul, Nat.cast_pow] using hw i
  have hmap := congrArg φ hdiff
  rwa [map_sub, map_nsmul, hkill, sub_eq_zero] at hmap

private def surjectivePadicEquivInt (p n : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    {φ : (Fin n → ℤ_[p]) →+ G // Function.Surjective φ} ≃
      {ψ : (Fin n → ℤ) →+ G // Function.Surjective ψ} := by
  classical
  have he : ∃ e : ℕ, Nat.card G = p ^ e := IsAddPGroup.iff_card.mp hG
  let e := he.choose
  have hkill : ∀ g : G, (p ^ e) • g = 0 := fun g ↦ by
    rw [← he.choose_spec]; exact card_nsmul_eq_zero'
  let ι := intToPadicVecHom p n
  let toFun : ((Fin n → ℤ_[p]) →+ G) → ((Fin n → ℤ) →+ G) := fun φ ↦ φ.comp ι
  let invFun : ((Fin n → ℤ) →+ G) → ((Fin n → ℤ_[p]) →+ G) := fun ψ ↦
    { toFun := fun v ↦ ψ (fun i ↦ ((PadicInt.toZModPow e (v i)).val : ℤ))
      map_zero' := by convert map_zero ψ; simp
      map_add' := fun u v ↦ by
        rw [← map_add]
        have hdvd : ∀ i : Fin n, (p ^ e : ℤ) ∣
            (((PadicInt.toZModPow e (u i + v i)).val : ℤ) -
              (((PadicInt.toZModPow e (u i)).val : ℤ) +
                ((PadicInt.toZModPow e (v i)).val : ℤ))) := fun i ↦ by
          rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add]
          simp
        choose q hq using hdvd
        have heq : (fun i ↦ ((PadicInt.toZModPow e ((u + v) i)).val : ℤ)) =
            (fun i ↦ ((PadicInt.toZModPow e (u i)).val : ℤ)) +
              (fun i ↦ ((PadicInt.toZModPow e (v i)).val : ℤ)) + ((p ^ e : ℤ) • q) := by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith [hq i]
        rw [heq, map_add, map_zsmul, ← Int.natCast_pow, natCast_zsmul]
        simp [hkill] }
  have hleft : ∀ φ : (Fin n → ℤ_[p]) →+ G, invFun (toFun φ) = φ := fun φ ↦
    AddMonoidHom.ext fun v ↦ by
      change φ (ι fun i ↦ ((PadicInt.toZModPow e (v i)).val : ℤ)) = φ v
      have hdvd : ∀ i : Fin n, ((p : ℤ_[p]) ^ e) ∣
          (((PadicInt.toZModPow e (v i)).val : ℤ_[p]) - v i) := fun i ↦ by
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
          map_natCast, ZMod.natCast_zmod_val, sub_self]
      choose b hb using hdvd
      have hdiff : (ι fun i ↦ ((PadicInt.toZModPow e (v i)).val : ℤ)) - v = (p ^ e) • b := by
        funext i; simpa [ι, intToPadicVecHom, nsmul_eq_mul, Nat.cast_pow] using hb i
      have hmap := congrArg φ hdiff
      rwa [map_sub, map_nsmul, hkill, sub_eq_zero] at hmap
  have hright : ∀ ψ : (Fin n → ℤ) →+ G, toFun (invFun ψ) = ψ := fun ψ ↦
    AddMonoidHom.ext fun z ↦ by
      change ψ (fun i ↦ ((PadicInt.toZModPow e (z i : ℤ_[p])).val : ℤ)) = ψ z
      have hdvd : ∀ i : Fin n, (p ^ e : ℤ) ∣
          (((PadicInt.toZModPow e (z i : ℤ_[p])).val : ℤ) - z i) := fun i ↦ by
        rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          map_intCast, ZMod.natCast_zmod_val, sub_self]
      choose q hq using hdvd
      have heq : (fun i ↦ ((PadicInt.toZModPow e (z i : ℤ_[p])).val : ℤ)) =
          z + ((p ^ e : ℤ) • q) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hq i]
      rw [heq, map_add, map_zsmul, ← Int.natCast_pow, natCast_zsmul]
      simp [hkill]
  have hsurj_iff : ∀ φ : (Fin n → ℤ_[p]) →+ G,
      Function.Surjective φ ↔ Function.Surjective (toFun φ) := fun φ ↦
    ⟨fun h g ↦ let ⟨v, hv⟩ := h g;
        ⟨fun i ↦ ((v i).appr e : ℤ), hv ▸ (padic_hom_eq_appr hkill φ v).symm⟩,
      fun h g ↦ let ⟨z, hz⟩ := h g; ⟨ι z, hz⟩⟩
  exact
    { toFun := fun φ ↦ ⟨toFun φ.1, (hsurj_iff φ.1).mp φ.2⟩
      invFun := fun ψ ↦ ⟨invFun ψ.1, (hsurj_iff (invFun ψ.1)).mpr (by rw [hright]; exact ψ.2)⟩
      left_inv := fun φ ↦ Subtype.ext (hleft φ.1)
      right_inv := fun ψ ↦ Subtype.ext (hright ψ.1) }

/-- For any finite abelian $p$-group $G$, surjective additive homomorphisms $\mathbb{Z}_p^n \to_+ G$
are in canonical bijection with surjective additive homomorphisms $\mathbb{Z}^n \to_+ G$ via
restriction along $\mathbb{Z}^n \hookrightarrow \mathbb{Z}_p^n$. -/
theorem natCard_surjective_padic_eq_int (p n : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    Nat.card {φ : (Fin n → ℤ_[p]) →+ G // Function.Surjective φ} =
      Nat.card {ψ : (Fin n → ℤ) →+ G // Function.Surjective ψ} :=
  Nat.card_congr (surjectivePadicEquivInt p n G hG)

/-- For any finite abelian $p$-group $G$, the number of $\mathbb{Z}_p$-submodules
$L \le \mathbb{Z}_p^n$ with quotient $\mathbb{Z}_p^n / L \simeq_+ G$, multiplied by
$|\mathrm{Aut}(G)|$, equals the number of surjective additive homomorphisms
$\mathbb{Z}_p^n \to_+ G$. -/
theorem natCard_padicSubmodule_quotientEquiv_mul_addAut (p n : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    Nat.card {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) // Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)} *
        Nat.card (G ≃+ G) =
      Nat.card {φ : (Fin n → ℤ_[p]) →+ G // Function.Surjective φ} := by
  classical
  obtain ⟨e, hcard⟩ := IsAddPGroup.iff_card.mp hG
  have hkill : ∀ g : G, (p ^ e) • g = 0 := fun g ↦ by rw [← hcard]; exact card_nsmul_eq_zero'
  let Fiber := {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) // Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)}
  let Surj := {φ : (Fin n → ℤ_[p]) →+ G // Function.Surjective φ}
  let refEquiv (L : Fiber) : ((Fin n → ℤ_[p]) ⧸ L.1) ≃+ G := L.2.some
  let refSurj (L : Fiber) : Surj :=
    ⟨(refEquiv L).toAddMonoidHom.comp L.1.mkQ.toAddMonoidHom,
      (refEquiv L).surjective.comp (Submodule.Quotient.mk_surjective L.1)⟩
  have href_ker (L : Fiber) : (refSurj L).1.ker = L.1.toAddSubgroup := by ext x; simp [refSurj]
  let fwd : Fiber × (G ≃+ G) → Surj := fun ⟨L, α⟩ ↦
    ⟨α.toAddMonoidHom.comp (refSurj L).1, α.surjective.comp (refSurj L).2⟩
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨⟨L₁, hL₁⟩, α₁⟩ ⟨⟨L₂, hL₂⟩, α₂⟩ h
    have hfun : ∀ x, α₁ ((refSurj ⟨L₁, hL₁⟩).1 x) = α₂ ((refSurj ⟨L₂, hL₂⟩).1 x) :=
      fun x ↦ congr_fun (congr_arg (fun ψ : Surj ↦ ⇑ψ.1) h) x
    have hL_eq : L₁ = L₂ := by
      ext x
      change x ∈ L₁.toAddSubgroup ↔ x ∈ L₂.toAddSubgroup
      rw [← href_ker ⟨L₁, hL₁⟩, ← href_ker ⟨L₂, hL₂⟩, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
      exact ⟨fun hx ↦ (map_eq_zero_iff α₂ α₂.injective).mp (by simpa [hx] using (hfun x).symm),
        fun hx ↦ (map_eq_zero_iff α₁ α₁.injective).mp (by simpa [hx] using hfun x)⟩
    subst hL_eq
    refine Prod.ext rfl (AddEquiv.ext fun a ↦ ?_)
    obtain ⟨x, rfl⟩ := (refSurj ⟨L₁, hL₁⟩).2 a
    exact hfun x
  have hfwd_surj : Function.Surjective fwd := fun φ ↦ by
    let L_sub : Submodule ℤ_[p] (Fin n → ℤ_[p]) :=
      { carrier := φ.1.ker
        zero_mem' := by simp
        add_mem' := fun hx hy ↦ φ.1.ker.add_mem hx hy
        smul_mem' := fun c x hx ↦ by
          change φ.1 (c • x) = 0; rw [smul_padic_vec_eq_of_kill hkill φ.1 c x, hx, smul_zero] }
    have hker_eq : φ.1.ker = L_sub.toAddSubgroup := rfl
    let qEqv := (QuotientAddGroup.quotientAddEquivOfEq hker_eq.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ.1 φ.2)
    let L : Fiber := ⟨L_sub, ⟨qEqv⟩⟩
    refine ⟨(L, (refEquiv L).symm.trans qEqv), Subtype.ext (AddMonoidHom.ext fun x ↦ ?_)⟩
    change qEqv ((refEquiv L).symm ((refEquiv L) (Submodule.Quotient.mk x))) = φ.1 x
    rw [(refEquiv L).symm_apply_apply]; rfl
  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩)]

private def freeIntHomEquivLocal (N : ℕ) (A : Type*) [AddCommGroup A] :
    ((Fin N → ℤ) →+ A) ≃ (Fin N → A) where
  toFun φ i := φ (Pi.single i 1)
  invFun v :=
    { toFun := fun x ↦ ∑ i : Fin N, x i • v i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_zsmul, Finset.sum_add_distrib] }
  left_inv φ := AddMonoidHom.ext fun x ↦ by
    have hx : x = ∑ i : Fin N, x i • Pi.single i (1 : ℤ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    change ∑ i : Fin N, x i • φ (Pi.single i 1) = φ (∑ i : Fin N, x i • Pi.single i (1 : ℤ))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_zsmul φ (x i) (Pi.single i (1 : ℤ))).symm
  right_inv v := by funext i; simp [Pi.single_apply]

private lemma zmod_quotient_nsmulSubgroup_iso {p : ℕ} (hp : p.Prime)
    (G : Type*) [AddCommGroup G] [Finite G] :
    Nonempty ((G ⧸ AddCommGroup.nsmulSubgroup G p) ≃+
      (Fin (AddCommGroup.pRank G p) → ZMod p)) := by
  classical
  let V := G ⧸ AddCommGroup.nsmulSubgroup G p
  have hV_kill : ∀ x : V, p • x = 0 := fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddCommGroup.nsmul_mem_nsmulSubgroup p g)
  have hV_card : Nat.card V = p ^ AddCommGroup.pRank G p := by
    have h1 := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy G p
    have h2 := AddSubgroup.card_mul_index (AddCommGroup.nsmulSubgroup G p)
    rw [AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)
  obtain ⟨ι, q, e, hfin, hq, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv V
  let _ := Fintype.ofFinite ι
  have hqe : ∀ i : ι, q i = p ∧ e i = 1 := fun i ↦ by
    have : NeZero (q i ^ e i) := ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
    let ei : ∀ j : ι, ZMod (q j ^ e j) := Pi.single (M := fun j ↦ ZMod (q j ^ e j)) i 1
    have hi_kill : p • ei = 0 := by
      simpa [map_nsmul, map_zero] using congrArg iso (hV_kill (iso.symm ei))
    have h1 : (p : ZMod (q i ^ e i)) = 0 := by simpa [ei, nsmul_eq_mul] using congrFun hi_kill i
    have hdvd : q i ^ e i ∣ p := (ZMod.natCast_eq_zero_iff p (q i ^ e i)).mp h1
    have hqp : q i = p :=
      ((Nat.dvd_prime hp).mp
        ((dvd_pow_self (q i) (he i).ne').trans hdvd)).resolve_left (hq i).ne_one
    rw [hqp] at hdvd
    have hle : p ^ e i ≤ p ^ 1 := by
      simpa only [pow_one] using Nat.le_of_dvd hp.pos hdvd
    have he1 : e i ≤ 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    exact ⟨hqp, le_antisymm he1 (he i)⟩
  have hcard_ι : Fintype.card ι = AddCommGroup.pRank G p := by
    have hc : Nat.card V = p ^ Fintype.card ι := by
      rw [Nat.card_congr iso.toEquiv, Nat.card_pi]
      have hfac : ∀ i : ι, Nat.card (ZMod (q i ^ e i)) = p := fun i ↦ by
        rw [(hqe i).1, (hqe i).2, pow_one, Nat.card_zmod]
      simp [hfac]
    exact Nat.pow_right_injective hp.two_le (hc.symm.trans hV_card)
  let σ : ι ≃ Fin (AddCommGroup.pRank G p) := Fintype.equivFinOfCardEq hcard_ι
  let zmodEqv (i : ι) : ZMod (q i ^ e i) ≃+ ZMod p :=
    (ZMod.ringEquivCongr (show q i ^ e i = p by rw [(hqe i).1, (hqe i).2, pow_one])).toAddEquiv
  exact ⟨iso.trans
    { toFun := fun f j ↦ zmodEqv (σ.symm j) (f (σ.symm j))
      invFun := fun g i ↦ (zmodEqv i).symm (g (σ i))
      left_inv := fun f ↦ funext fun i ↦ by
        dsimp only; rw [σ.symm_apply_apply]; exact (zmodEqv i).symm_apply_apply (f i)
      right_inv := fun g ↦ funext fun j ↦ by
        dsimp only; rw [σ.apply_symm_apply]; exact (zmodEqv (σ.symm j)).apply_symm_apply (g j)
      map_add' := fun f₁ f₂ ↦ funext fun j ↦ map_add (zmodEqv (σ.symm j)) _ _ }⟩

private lemma burnside_surjective_iff {p n : ℕ} (hp : p.Prime)
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G)
    (ψ : (Fin n → ℤ) →+ G) :
    Function.Surjective ψ ↔
      Function.Surjective ((QuotientAddGroup.mk' (AddCommGroup.nsmulSubgroup G p)).comp ψ) := by
  have : Fact p.Prime := ⟨hp⟩
  let π := QuotientAddGroup.mk' (AddCommGroup.nsmulSubgroup G p)
  refine ⟨fun h ↦ (QuotientAddGroup.mk'_surjective _).comp h, fun hsurj g ↦ ?_⟩
  obtain ⟨e, hcard⟩ := IsAddPGroup.iff_card.mp hG
  have hkill : ∀ x : G, (p ^ e) • x = 0 := fun x ↦ by rw [← hcard]; exact card_nsmul_eq_zero'
  have hstep : ∀ x : G, ∃ z : Fin n → ℤ, ∃ y : G, x = ψ z + p • y := fun x ↦ by
    obtain ⟨z, hz⟩ := hsurj (π x)
    have hsub : x - ψ z ∈ AddCommGroup.nsmulSubgroup G p := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change π (x - ψ z) = 0
      rw [map_sub]
      change π x - π (ψ z) = 0
      rw [← AddMonoidHom.comp_apply, hz, sub_self]
    obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hsub
    exact ⟨z, y, by rw [hy]; abel⟩
  have hind : ∀ j : ℕ, ∀ x : G, ∃ z : Fin n → ℤ, ∃ y : G, x = ψ z + (p ^ j) • y := fun j ↦ by
    induction j with
    | zero => intro x; exact ⟨0, x, by simp⟩
    | succ j ih =>
      intro x
      obtain ⟨z₁, y₁, hx⟩ := ih x
      obtain ⟨z₂, y₂, hy⟩ := hstep y₁
      refine ⟨z₁ + (p ^ j : ℤ) • z₂, y₂, ?_⟩
      rw [hx, hy, smul_add, map_add, map_zsmul, ← Int.natCast_pow, natCast_zsmul,
        ← mul_nsmul', pow_succ]
      abel
  obtain ⟨z, y, hg⟩ := hind e g
  rw [hkill y, add_zero] at hg
  exact ⟨z, hg.symm⟩

private lemma etaFin_split_sub_mul (q : ℝ) {n k : ℕ} (hk : k ≤ n) :
    (∏ j ∈ Finset.range k, (1 - q ^ (-((n - j : ℕ) : ℤ)))) * ffEtaFin (n - k) q =
      ffEtaFin n q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep : (1 - q ^ (-((n - k : ℕ) : ℤ))) * ffEtaFin (n - (k + 1)) q =
        ffEtaFin (n - k) q := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, ffEtaFin_succ, mul_comm]; push_cast; rfl
    rw [hstep, ih (Nat.le_of_succ_le hk)]

/-- Exact cardinality of surjective additive homomorphisms $\mathbb{Z}^n \to_+ G$ for a finite
abelian $p$-group $G$ of $p$-rank $r = \mathrm{pRank}\, G\, p$:
$|\mathrm{Surj}(\mathbb{Z}^n, G)| = |G|^n \eta_n(p) / \eta_{n-r}(p)$ if $r \le n$, and $0$ if
$n < r$. -/
theorem natCard_surjective_int_eq (p n : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    (Nat.card {ψ : (Fin n → ℤ) →+ G // Function.Surjective ψ} : ℝ) =
      if AddCommGroup.pRank G p ≤ n then
        (Nat.card G : ℝ) ^ n * (ffEtaFin n p / ffEtaFin (n - AddCommGroup.pRank G p) p)
      else 0 := by
  classical
  have hp : p.Prime := Fact.out
  set r : ℕ := AddCommGroup.pRank G p
  let N := AddCommGroup.nsmulSubgroup G p
  let V := G ⧸ N
  let π : G →+ V := QuotientAddGroup.mk' N
  have hburn : ∀ ψ : (Fin n → ℤ) →+ G, Function.Surjective ψ ↔ Function.Surjective (π.comp ψ) :=
    burnside_surjective_iff hp G hG
  let s : V → G := fun y ↦ (QuotientAddGroup.mk'_surjective N y).choose
  have hs : ∀ y : V, π (s y) = y := fun y ↦ (QuotientAddGroup.mk'_surjective N y).choose_spec
  let proj : {ψ : (Fin n → ℤ) →+ G // Function.Surjective ψ} →
      {χ : (Fin n → ℤ) →+ V // Function.Surjective χ} :=
    fun ψ ↦ ⟨π.comp ψ.1, (hburn ψ.1).mp ψ.2⟩
  let fibEquiv (χ : {χ : (Fin n → ℤ) →+ V // Function.Surjective χ}) :
      {ψ : {ψ : (Fin n → ℤ) →+ G // Function.Surjective ψ} // proj ψ = χ} ≃ (Fin n → N) :=
    let base : Fin n → G := fun i ↦ s (χ.1 (Pi.single i 1))
    { toFun := fun ψ i ↦ ⟨ψ.1.1 (Pi.single i 1) - base i, by
        rw [← QuotientAddGroup.eq_zero_iff]
        change π (ψ.1.1 (Pi.single i 1) - base i) = 0
        have hψχ := congrArg (fun x : {χ : (Fin n → ℤ) →+ V // Function.Surjective χ} ↦
          x.1 (Pi.single i 1)) ψ.2
        change π (ψ.1.1 (Pi.single i 1)) = χ.1 (Pi.single i 1) at hψχ
        rw [map_sub, hψχ, hs, sub_self]⟩
      invFun := fun u ↦
        let ψ₀ : (Fin n → ℤ) →+ G := (freeIntHomEquivLocal n G).symm (fun i ↦ base i + (u i).1)
        have hcomp : π.comp ψ₀ = χ.1 := by
          apply (freeIntHomEquivLocal n V).injective
          funext i
          simp only [freeIntHomEquivLocal, Equiv.coe_fn_mk, AddMonoidHom.comp_apply]
          have h1 : ψ₀ (Pi.single i 1) = base i + (u i).1 :=
            congrFun ((freeIntHomEquivLocal n G).apply_symm_apply _) i
          change π (ψ₀ (Pi.single i 1)) = χ.1 (Pi.single i 1)
          rw [h1, map_add, hs, show π (u i).1 = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (u i).2,
            add_zero]
        ⟨⟨ψ₀, (hburn ψ₀).mpr (hcomp ▸ χ.2)⟩, Subtype.ext hcomp⟩
      left_inv := fun ψ ↦ Subtype.ext <| Subtype.ext <|
        (freeIntHomEquivLocal n G).injective <| funext fun i ↦ by
          have h1 := congrFun ((freeIntHomEquivLocal n G).apply_symm_apply
            (fun j ↦ base j + (ψ.1.1 (Pi.single j 1) - base j))) i
          exact h1.trans (by abel)
      right_inv := fun u ↦ funext fun i ↦ Subtype.ext <| by
        have h1 := congrFun ((freeIntHomEquivLocal n G).apply_symm_apply
          (fun j ↦ base j + (u j).1)) i
        change (freeIntHomEquivLocal n G) ((freeIntHomEquivLocal n G).symm
          fun j ↦ base j + (u j).1) i - base i = (u i).1
        rw [h1]; abel }
  have hfib_card : ∀ χ, Nat.card {ψ // proj ψ = χ} = (Nat.card N) ^ n := fun χ ↦ by
    rw [Nat.card_congr (fibEquiv χ), Nat.card_pi]; simp
  have : Finite ((Fin n → ℤ) →+ G) :=
    Finite.of_equiv (Fin n → G) (freeIntHomEquivLocal n G).symm
  have : Finite {ψ : (Fin n → ℤ) →+ G // Function.Surjective ψ} := inferInstance
  have : Finite ((Fin n → ℤ) →+ V) :=
    Finite.of_equiv (Fin n → V) (freeIntHomEquivLocal n V).symm
  have : Finite {χ : (Fin n → ℤ) →+ V // Function.Surjective χ} := inferInstance
  let _ := Fintype.ofFinite {χ : (Fin n → ℤ) →+ V // Function.Surjective χ}
  have hcard_total : Nat.card {ψ : (Fin n → ℤ) →+ G // Function.Surjective ψ} =
      Nat.card {χ : (Fin n → ℤ) →+ V // Function.Surjective χ} * (Nat.card N) ^ n := by
    have hsig : Nat.card {ψ : (Fin n → ℤ) →+ G // Function.Surjective ψ} =
        ∑ χ, Nat.card {ψ // proj ψ = χ} := by
      rw [← Nat.card_sigma]; exact Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm
    rw [hsig]
    simp [hfib_card, ← Nat.card_eq_fintype_card]
  obtain ⟨eV⟩ := zmod_quotient_nsmulSubgroup_iso hp G
  let homV_eqv : ((Fin n → ℤ) →+ V) ≃ Matrix (Fin r) (Fin n) (ZMod p) :=
    (freeIntHomEquivLocal n V).trans
      ((Equiv.piCongrRight fun _ ↦ eV.toEquiv).trans
        { toFun := fun v ↦ Matrix.of fun i j ↦ v j i
          invFun := fun A j i ↦ A i j
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
  have hhomV_surj : ∀ χ : (Fin n → ℤ) →+ V,
      Function.Surjective χ ↔ (homV_eqv χ).rank = r := fun χ ↦ by
    let A := homV_eqv χ
    have hA : ∀ z : Fin n → ℤ, eV (χ z) = A *ᵥ (fun j ↦ (z j : ZMod p)) := fun z ↦ by
      have hz : χ z = ∑ j : Fin n, z j • χ (Pi.single j 1) := by
        conv_lhs => rw [show z = ∑ j : Fin n, z j • Pi.single j (1 : ℤ) by
          funext k; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul]
      rw [hz, map_sum]
      funext i
      simp only [Finset.sum_apply, map_zsmul, zsmul_eq_mul, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hred_surj : Function.Surjective (fun z : Fin n → ℤ ↦ fun j ↦ (z j : ZMod p)) :=
      fun w ↦ ⟨fun j ↦ ((w j).val : ℤ), by funext j; simp⟩
    have hsurj_iff : Function.Surjective χ ↔ Function.Surjective A.mulVecLin :=
      ⟨fun h w ↦ let ⟨z, hz⟩ := h (eV.symm w);
          ⟨fun j ↦ (z j : ZMod p),
            by rw [Matrix.mulVecLin_apply, ← hA z, hz, eV.apply_symm_apply]⟩,
        fun h y ↦ let ⟨w, hw⟩ := h (eV y); let ⟨z, hz⟩ := hred_surj w;
          ⟨z, eV.injective (by rw [hA z]; exact (congrArg (A *ᵥ ·) hz).trans hw)⟩⟩
    rw [hsurj_iff]
    exact ⟨fun h ↦ by rw [Matrix.rank, LinearMap.range_eq_top.mpr h, finrank_top,
        Module.finrank_pi, Fintype.card_fin],
      fun hr ↦ LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
        rw [← Matrix.rank, hr, Module.finrank_pi, Fintype.card_fin]))⟩
  have hV_card : Nat.card {χ : (Fin n → ℤ) →+ V // Function.Surjective χ} =
      (Matrix.rankFinset (Fin r) (Fin n) (ZMod p) r).card := by
    have heqv : {χ : (Fin n → ℤ) →+ V // Function.Surjective χ} ≃
        {A : Matrix (Fin r) (Fin n) (ZMod p) // A.rank = r} :=
      { toFun := fun χ ↦ ⟨homV_eqv χ.1, (hhomV_surj χ.1).mp χ.2⟩
        invFun := fun A ↦ ⟨homV_eqv.symm A.1,
          (hhomV_surj (homV_eqv.symm A.1)).mpr (by rw [Equiv.apply_symm_apply]; exact A.2)⟩
        left_inv := fun χ ↦ Subtype.ext (homV_eqv.symm_apply_apply χ.1)
        right_inv := fun A ↦ Subtype.ext (homV_eqv.apply_symm_apply A.1) }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← Matrix.rankFinset_def]
  rw [hcard_total, hV_card]
  split_ifs with hrn
  · have hrank_rat := congrArg ((↑) : ℚ → ℝ)
      (Matrix.card_rankFinset_fin_rect_eq_prod_rat (F := ZMod p) r n r)
    simp only [ZMod.card, Rat.cast_prod, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_natCast] at hrank_rat
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
    have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hrank_real :
        ((Matrix.rankFinset (Fin r) (Fin n) (ZMod p) r).card : ℝ) =
          ∏ j ∈ Finset.range r, ((p : ℝ) ^ n - (p : ℝ) ^ j) := by
      rw [hrank_rat]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hden : (p : ℝ) ^ r - (p : ℝ) ^ j ≠ 0 :=
        sub_ne_zero.mpr (pow_lt_pow_right₀ hp1 (Finset.mem_range.mp hj)).ne'
      rw [mul_div_cancel_left₀ _ hden]
    have hprod_eta : ∏ j ∈ Finset.range r, ((p : ℝ) ^ n - (p : ℝ) ^ j) =
        (p : ℝ) ^ (r * n) * (ffEtaFin n p / ffEtaFin (n - r) p) := by
      have hfac : ∀ j ∈ Finset.range r,
          ((p : ℝ) ^ n - (p : ℝ) ^ j) =
            (p : ℝ) ^ n * (1 - (p : ℝ) ^ (-((n - j : ℕ) : ℤ))) := fun j hj ↦ by
        have hj_le : j ≤ n := (Finset.mem_range.mp hj).le.trans hrn
        have hjn : (n : ℤ) + (-((n - j : ℕ) : ℤ)) = (j : ℤ) := by omega
        rw [mul_sub, mul_one, ← zpow_natCast (p : ℝ) n, ← zpow_add₀ hp0, hjn,
          zpow_natCast (p : ℝ) n, zpow_natCast (p : ℝ) j]
      have hsplit := etaFin_split_sub_mul p hrn
      have heta_ne : ffEtaFin (n - r) p ≠ 0 := ffEtaFin_ne_zero hp1 _
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul, mul_comm n r, eq_div_of_mul_eq heta_ne hsplit]
    have hN_card : Nat.card N * p ^ r = Nat.card G := by
      have h1 := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy G p
      rwa [AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp] at h1
    have hN_real : (Nat.card N : ℝ) = (Nat.card G : ℝ) / (p : ℝ) ^ r :=
      eq_div_of_mul_eq (pow_ne_zero r hp0) (by exact_mod_cast hN_card)
    rw [Nat.cast_mul, Nat.cast_pow, hrank_real, hprod_eta, hN_real, div_pow, ← pow_mul]
    field_simp [pow_ne_zero (r * n) hp0]
  · have hempty : Matrix.rankFinset (Fin r) (Fin n) (ZMod p) r = ∅ :=
      Matrix.rankFinset_eq_empty_of_card_width_lt (by simpa using not_le.mp hrn)
    simp [hempty]

/-- Finiteness of the set of $\mathbb{Z}_p$-submodules $L \le \mathbb{Z}_p^n$ with
$\mathbb{Z}_p^n / L \simeq_+ G$. -/
theorem finite_padicSubmodule_quotientEquiv (p n : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    Finite {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) // Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)} := by
  classical
  have : Finite ((Fin n → ℤ) →+ G) :=
    Finite.of_equiv (Fin n → G) (freeIntHomEquivLocal n G).symm
  have : Finite {φ : (Fin n → ℤ_[p]) →+ G // Function.Surjective φ} :=
    Finite.of_equiv _ (surjectivePadicEquivInt p n G hG).symm
  let toSurj : {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) // Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)} →
      {φ : (Fin n → ℤ_[p]) →+ G // Function.Surjective φ} := fun L ↦
    ⟨L.2.some.toAddMonoidHom.comp L.1.mkQ.toAddMonoidHom,
      L.2.some.surjective.comp (Submodule.Quotient.mk_surjective L.1)⟩
  refine Finite.of_injective toSurj fun L₁ L₂ h ↦ Subtype.ext ?_
  have hker : ∀ L : {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) // Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)},
      (toSurj L).1.ker = L.1.toAddSubgroup := fun L ↦ by ext x; simp [toSurj]
  have hkeq := congrArg (fun f : {φ : (Fin n → ℤ_[p]) →+ G // Function.Surjective φ} ↦ f.1.ker) h
  rw [hker L₁, hker L₂] at hkeq
  ext x
  exact SetLike.ext_iff.mp hkeq x

/-- Cohen--Lenstra submodule counting formula on $\mathbb{Z}_p^n$:
the number of $\mathbb{Z}_p$-submodules $L \le \mathbb{Z}_p^n$ with $\mathbb{Z}_p^n / L \simeq_+ G$
equals $|G|^n |\mathrm{Aut}(G)|^{-1} \eta_n(p) / \eta_{n-r}(p)$ if $r \le n$ and $0$ if $n < r$,
where $r = \mathrm{rk}_p(G)$. -/
theorem natCard_padicSubmodule_quotientEquiv (p n : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    (Nat.card {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) //
        Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)} : ℝ) =
      if AddCommGroup.pRank G p ≤ n then
        (Nat.card G : ℝ) ^ n * (Nat.card (G ≃+ G) : ℝ)⁻¹ *
          (ffEtaFin n p / ffEtaFin (n - AddCommGroup.pRank G p) p)
      else 0 := by
  have hmul := congrArg ((↑) : ℕ → ℝ) (natCard_padicSubmodule_quotientEquiv_mul_addAut p n G hG)
  rw [Nat.cast_mul, natCard_surjective_padic_eq_int p n G hG, natCard_surjective_int_eq p n G hG]
    at hmul
  have haut_ne : (Nat.card (G ≃+ G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (AddCommGroup.natCard_addAut_pos G).ne'
  split_ifs with hrn
  · simp only [hrn, ↓reduceIte] at hmul
    apply mul_right_cancel₀ haut_ne
    rw [hmul]
    field_simp [haut_ne]
  · simp only [hrn, ↓reduceIte] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right haut_ne

theorem measurableSet_padicCoker_addEquiv (p n m : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    [BorelSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (G : Type*) [AddCommGroup G] [Finite G] :
    MeasurableSet {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} := by
  by_cases hG : IsAddPGroup p G
  · have : Finite {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) //
        Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)} :=
      finite_padicSubmodule_quotientEquiv p n G hG
    let _ := Fintype.ofFinite {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) //
      Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)}
    have hunion : {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} =
        ⋃ L : {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) // Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)},
          {M | padicColModule M = L.1} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      exact ⟨fun hM ↦ ⟨padicColModule M, hM, rfl⟩,
        fun ⟨L, hL, hML⟩ ↦ by
          change Nonempty (((Fin n → ℤ_[p]) ⧸ padicColModule M) ≃+ G); rwa [hML]⟩
    rw [hunion]
    refine MeasurableSet.iUnion fun L ↦ ?_
    have : Finite ((Fin n → ℤ_[p]) ⧸ L.1) := Finite.of_equiv G L.2.some.symm.toEquiv
    exact measurableSet_padicColModule_eq p n m L.1
  · have hempty : {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro M ⟨e⟩
      exact hG (isAddPGroup_of_padicCoker_addEquiv e)
    rw [hempty]
    exact MeasurableSet.empty

/-- Exact Haar probability measure of `{M | Nonempty (padicCoker M ≃+ G)}` when `G` is not a
$p$-group: it vanishes identically. -/
theorem padicCoker_measure_eq_zero_of_not_isAddPGroup (p n m : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (μ : Measure (Matrix (Fin n) (Fin (n + m)) ℤ_[p]))
    (G : Type*) [AddCommGroup G] [Finite G] (hG : ¬ IsAddPGroup p G) :
    μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} = 0 := by
  have hempty : {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro M ⟨e⟩
    exact hG (isAddPGroup_of_padicCoker_addEquiv e)
  rw [hempty, measureReal_empty]

/-- Exact $p$-adic cokernel probability formula: for any finite abelian $p$-group `G` of $p$-rank
`r = AddCommGroup.pRank G p`,
`μ.real {M | Nonempty (padicCoker M ≃+ G)} = |G|^{-m} |Aut(G)|^{-1} η_{n+m}(p) η_n(p) /
  (η_m(p) η_{n-r}(p))` when `r ≤ n`, and `0` when `n < r`. -/
theorem padicCoker_measure_eq (p n m : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    [BorelSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (μ : Measure (Matrix (Fin n) (Fin (n + m)) ℤ_[p]))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} =
      if AddCommGroup.pRank G p ≤ n then
        (Nat.card G : ℝ) ^ (-(m : ℤ)) * (Nat.card (G ≃+ G) : ℝ)⁻¹ *
          ((ffEtaFin (n + m) p * ffEtaFin n p) /
            (ffEtaFin m p * ffEtaFin (n - AddCommGroup.pRank G p) p))
      else 0 := by
  classical
  have : Finite {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) // Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)} :=
    finite_padicSubmodule_quotientEquiv p n G hG
  let _ := Fintype.ofFinite {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) //
    Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)}
  have hunion : {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} =
      ⋃ L ∈ (Finset.univ : Finset {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) //
        Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)}), {M | padicColModule M = L.1} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      Subtype.exists]
    exact ⟨fun hM ↦ ⟨padicColModule M, hM, rfl⟩,
      fun ⟨L, hL, hML⟩ ↦ by
        change Nonempty (((Fin n → ℤ_[p]) ⧸ padicColModule M) ≃+ G); rwa [hML]⟩
  rw [hunion, measureReal_biUnion_finset]
  · have hterm : ∀ L : {L : Submodule ℤ_[p] (Fin n → ℤ_[p]) //
        Nonempty (((Fin n → ℤ_[p]) ⧸ L) ≃+ G)},
        μ.real {M | padicColModule M = L.1} =
          (Nat.card G : ℝ) ^ (-(n + m : ℤ)) * (ffEtaFin (n + m) p / ffEtaFin m p) :=
      fun L ↦ measureReal_padicColModule_eq p n m μ L.1 G L.2
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, natCard_padicSubmodule_quotientEquiv p n G hG]
    split_ifs with hrn
    · have hG0 : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
      have hm0 : ffEtaFin m p ≠ 0 := ffEtaFin_ne_zero hp1 m
      have hnr0 : ffEtaFin (n - AddCommGroup.pRank G p) p ≠ 0 := ffEtaFin_ne_zero hp1 _
      have hpow : (Nat.card G : ℝ) ^ n * (Nat.card G : ℝ) ^ (-(n + m : ℤ)) =
          (Nat.card G : ℝ) ^ (-(m : ℤ)) := by
        rw [← zpow_natCast (Nat.card G : ℝ) n, ← zpow_add₀ hG0]
        congr 1; omega
      rw [← hpow]
      field_simp [hG0, hm0, hnr0]
    · simp
  · intro L₁ _ L₂ _ hne
    simp only [Function.onFun, Set.disjoint_left]
    intro M h1 h2
    exact hne (Subtype.ext (h1.symm.trans h2))
  · intro L _
    have : Finite ((Fin n → ℤ_[p]) ⧸ L.1) := Finite.of_equiv G L.2.some.symm.toEquiv
    exact measurableSet_padicColModule_eq p n m L.1

/-- Relation between the $p$-adic cokernel measure and the finite-field corank probability
`corankProb n m r (ZMod p)` for `r = AddCommGroup.pRank G p`. -/
theorem padicCoker_measure_eq_mul_corankProb (p n m : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    [BorelSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (μ : Measure (Matrix (Fin n) (Fin (n + m)) ℤ_[p]))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    let r := AddCommGroup.pRank G p
    μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} =
      ((p : ℝ) ^ (r * (r + m)) * ffEtaFin r p * ffEtaFin (r + m) p /
          ((Nat.card G : ℝ) ^ m * (Nat.card (G ≃+ G) : ℝ) * ffEtaFin m p)) *
        corankProb n m r (ZMod p) := by
  intro r
  have hr_def : AddCommGroup.pRank G p = r := rfl
  rw [padicCoker_measure_eq p n m μ G hG, hr_def]
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hG0 : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have haut0 : (Nat.card (G ≃+ G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (AddCommGroup.natCard_addAut_pos G).ne'
  have hm0 : ffEtaFin m p ≠ 0 := ffEtaFin_ne_zero hp1 m
  have hr0 : ffEtaFin r p ≠ 0 := ffEtaFin_ne_zero hp1 r
  have hrm0 : ffEtaFin (r + m) p ≠ 0 := ffEtaFin_ne_zero hp1 _
  split_ifs with hrn
  · have hcor := corankProb_eq_etaFin n m r (ZMod p) hrn
    rw [ZMod.card] at hcor
    have hnr0 : ffEtaFin (n - r) p ≠ 0 := ffEtaFin_ne_zero hp1 _
    rw [hcor, zpow_neg, zpow_natCast,
      show -(r * (r + m) : ℤ) = -((r * (r + m) : ℕ) : ℤ) from by push_cast; rfl,
      zpow_neg, zpow_natCast]
    field_simp [hp0, hG0, haut0, hm0, hr0, hrm0, hnr0]
  · rw [corankProb_eq_zero_of_lt n m r (ZMod p) (not_le.mp hrn), mul_zero]

end SubmoduleCounting

/-! ### Section 2: Quantitative Cohen--Lenstra Asymptotics -/

section MainTheorem

/-- The limiting $m$-shifted Cohen--Lenstra weight
$w_m(G) = (\eta_\infty(p) / \eta_m(p)) / (|G|^m |\mathrm{Aut}(G)|)$. -/
def uniformWeight (p m : ℕ) (G : Type*) [AddCommGroup G] [Finite G] : ℝ :=
  let _ := Fintype.ofFinite G
  (etaInf p / ffEtaFin m p) / ((Fintype.card G : ℝ) ^ m * (Nat.card (G ≃+ G) : ℝ))

theorem uniformWeight_def (p m : ℕ) (G : Type*) [AddCommGroup G] [Finite G] :
    uniformWeight p m G =
      (etaInf p / ffEtaFin m p) / ((Nat.card G : ℝ) ^ m * (Nat.card (G ≃+ G) : ℝ)) := by
  let _ := Fintype.ofFinite G
  simp [uniformWeight, Nat.card_eq_fintype_card]

/-- The secondary $p^{-n}$ coefficient
$\lambda_m(G) = w_m(G) (1 + p^{-m} - p^{\mathrm{rk}_p(G)}) / (p - 1)$. -/
@[expose]
def uniformSecondaryCoeff (p m : ℕ) (G : Type*) [AddCommGroup G] [Finite G] : ℝ :=
  uniformWeight p m G *
    (1 + (p : ℝ) ^ (-(m : ℤ)) - (p : ℝ) ^ AddCommGroup.pRank G p) / ((p : ℝ) - 1)

theorem uniformSecondaryCoeff_def (p m : ℕ) (G : Type*) [AddCommGroup G] [Finite G] :
    uniformSecondaryCoeff p m G =
      uniformWeight p m G *
        (1 + (p : ℝ) ^ (-(m : ℤ)) - (p : ℝ) ^ AddCommGroup.pRank G p) / ((p : ℝ) - 1) := rfl

/-- Strict positivity of `uniformWeight p m G` for every prime `p` and finite abelian group `G`. -/
theorem uniformWeight_pos {p : ℕ} (hp : p.Prime) (m : ℕ)
    (G : Type*) [AddCommGroup G] [Finite G] : 0 < uniformWeight p m G := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have h1 : 0 < etaInf p := etaInf_pos hp1
  have h2 : 0 < ffEtaFin m p := ffEtaFin_pos hp1 m
  have h3 : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have h4 : 0 < (Nat.card (G ≃+ G) : ℝ) :=
    Nat.cast_pos.mpr (AddCommGroup.natCard_addAut_pos G)
  rw [uniformWeight_def]
  positivity

theorem uniformWeight_nonneg {p : ℕ} (hp : p.Prime) (m : ℕ)
    (G : Type*) [AddCommGroup G] [Finite G] : 0 ≤ uniformWeight p m G :=
  (uniformWeight_pos hp m G).le

theorem uniformWeight_zero {p : ℕ} (hp : p.Prime) (G : Type*) [AddCommGroup G] [Finite G] :
    uniformWeight p 0 G = NumberTheory.CohenLenstra.cohenLenstraWeight p G := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have heta_eq : etaInf p = NumberTheory.CohenLenstra.cohenLenstraConst p := by
    have ht1 := (NumberTheory.CohenLenstra.hasProd_cohenLenstraConst hp).tendsto_prod_nat
    have ht2 : Tendsto (fun k ↦ ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (j + 1))⁻¹))
        atTop (nhds (etaInf p)) := by
      refine (tendsto_etaFin hp1).congr fun k ↦ ?_
      rw [etaFin_def]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [zpow_neg, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    exact tendsto_nhds_unique ht2 ht1
  rw [uniformWeight_def, ffEtaFin_zero, pow_zero, one_mul, div_one,
    NumberTheory.CohenLenstra.cohenLenstraWeight_def, heta_eq, div_eq_mul_inv]

/-- Reformulation of the $p$-adic cokernel measure via `piUniform` and `corankProb`. -/
theorem padicCoker_measure_eq_div_piUniform_mul_corankProb (p n m : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    [BorelSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (μ : Measure (Matrix (Fin n) (Fin (n + m)) ℤ_[p]))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    let r := AddCommGroup.pRank G p
    μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} =
      (uniformWeight p m G / piUniform p (m : ℝ) r) * corankProb n m r (ZMod p) := by
  intro r
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hpi := piUniform_natCast hp1 m r
  have heta : etaInf p ≠ 0 := etaInf_ne_zero hp1
  have hm0 : etaFin m p ≠ 0 := etaFin_ne_zero hp1 m
  have hG0 : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have haut0 : (Nat.card (G ≃+ G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (AddCommGroup.natCard_addAut_pos G).ne'
  rw [padicCoker_measure_eq_mul_corankProb p n m μ G hG, uniformWeight_def, hpi]
  change _ * corankProb n m r (ZMod p) = _ * corankProb n m r (ZMod p)
  congr 1
  change ((p : ℝ) ^ (r * (r + m)) * etaFin r p * etaFin (r + m) p /
      ((Nat.card G : ℝ) ^ m * (Nat.card (G ≃+ G) : ℝ) * etaFin m p)) =
    (etaInf p / etaFin m p) / ((Nat.card G : ℝ) ^ m * (Nat.card (G ≃+ G) : ℝ)) /
      (etaInf p / ((p : ℝ) ^ (r * (r + m)) * etaFin r p * etaFin (r + m) p))
  field_simp [heta, hm0, hG0, haut0]

private lemma corank_toZMod_eq_pRank_of_padicCoker {p n m : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p]} {G : Type*} [AddCommGroup G] [Finite G]
    (e : padicCoker M ≃+ G) :
    corank (M.map PadicInt.toZMod) = AddCommGroup.pRank G p := by
  have hp : p.Prime := Fact.out
  let Q := (Fin n → ℤ_[p]) ⧸ padicColModule M
  have eQ : Q ≃+ G := e
  have : Finite Q := Finite.of_equiv G eQ.symm.toEquiv
  have hV_card : Nat.card (Q ⧸ AddCommGroup.nsmulSubgroup Q p) = p ^ AddCommGroup.pRank G p := by
    rw [← AddCommGroup.pRank_congr eQ p]
    have h1 := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy Q p
    have h2 := AddSubgroup.card_mul_index (AddCommGroup.nsmulSubgroup Q p)
    rw [AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)
  let A := M.map PadicInt.toZMod
  let f : (Fin n → ℤ_[p]) →+ ((Fin n → ZMod p) ⧸ LinearMap.range A.mulVecLin) :=
    (LinearMap.range A.mulVecLin).mkQ.toAddMonoidHom.comp
      { toFun := fun v i ↦ PadicInt.toZMod (v i)
        map_zero' := by funext i; simp
        map_add' := fun u v ↦ by funext i; simp }
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨fun i ↦ ((w i).val : ℤ_[p]), ?_⟩
    change Submodule.Quotient.mk (fun i ↦ PadicInt.toZMod ((w i).val : ℤ_[p])) =
      Submodule.Quotient.mk w
    congr 1; funext i; simp
  have hf_ker : f.ker = (padicColModule M).toAddSubgroup ⊔
      AddCommGroup.nsmulSubgroup (Fin n → ℤ_[p]) p := by
    ext v
    simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Matrix.mulVecLin_apply,
      AddSubgroup.mem_sup, Submodule.mem_toAddSubgroup, AddCommGroup.mem_nsmulSubgroup_iff,
      mem_padicColModule_iff]
    constructor
    · rintro ⟨w, hw⟩
      let w' : Fin (n + m) → ℤ_[p] := fun j ↦ ((w j).val : ℤ_[p])
      let r : Fin n → ℤ_[p] := v - M *ᵥ w'
      have hr_dvd : ∀ i : Fin n, (p : ℤ_[p]) ∣ r i := fun i ↦ by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
          ← PadicInt.ker_toZMod, RingHom.mem_ker]
        have hi := congrFun hw i
        simp only [r, Pi.sub_apply, Matrix.mulVec, dotProduct, map_sub, map_sum, map_mul]
        have hMw : (∑ j, PadicInt.toZMod (M i j) * PadicInt.toZMod (w' j)) = (A *ᵥ w) i := by
          simp [Matrix.mulVec, dotProduct, A, w']
        rw [hMw, hi, sub_self]
      choose y hy using hr_dvd
      refine ⟨M *ᵥ w', ⟨w', rfl⟩, r, ⟨y, ?_⟩, by simp [r]⟩
      funext i; simpa [nsmul_eq_mul] using (hy i).symm
    · rintro ⟨_, ⟨w', rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      refine ⟨fun j ↦ PadicInt.toZMod (w' j), ?_⟩
      funext i
      simp [Matrix.mulVec, dotProduct, A, nsmul_eq_mul]
  let g : (Fin n → ℤ_[p]) →+ (Q ⧸ AddCommGroup.nsmulSubgroup Q p) :=
    (QuotientAddGroup.mk' (AddCommGroup.nsmulSubgroup Q p)).comp
      (padicColModule M).mkQ.toAddMonoidHom
  have hg_surj : Function.Surjective g :=
    (QuotientAddGroup.mk'_surjective _).comp (Submodule.Quotient.mk_surjective _)
  have hg_ker : g.ker = (padicColModule M).toAddSubgroup ⊔
      AddCommGroup.nsmulSubgroup (Fin n → ℤ_[p]) p := by
    ext v
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_sup]
    change QuotientAddGroup.mk' (AddCommGroup.nsmulSubgroup Q p)
        ((padicColModule M).mkQ v) = 0 ↔
      ∃ u ∈ padicColModule M, ∃ r ∈ AddCommGroup.nsmulSubgroup (Fin n → ℤ_[p]) p, u + r = v
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddCommGroup.mem_nsmulSubgroup_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y', hy'⟩ := Submodule.Quotient.mk_surjective (padicColModule M) y
      have hsub : p • y' - v ∈ padicColModule M := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (padicColModule M).mkQ (p • y' - v) = 0
        rw [map_sub, map_nsmul]
        change p • Submodule.Quotient.mk y' - (padicColModule M).mkQ v = 0
        rw [hy', hy, sub_self]
      obtain ⟨w, hw⟩ := (mem_padicColModule_iff M _).mp hsub
      exact ⟨-(M *ᵥ w), ⟨-w, map_neg M.mulVecLin w⟩, p • y',
        AddCommGroup.nsmul_mem_nsmulSubgroup p y', by rw [hw]; abel⟩
    · rintro ⟨_, ⟨w, rfl⟩, _, hr, rfl⟩
      obtain ⟨y, rfl⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hr
      refine ⟨Submodule.Quotient.mk y, ?_⟩
      change (padicColModule M).mkQ (p • y) = (padicColModule M).mkQ (M *ᵥ w + p • y)
      rw [map_add, show (padicColModule M).mkQ (M *ᵥ w) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩, zero_add]
  have hQ_iso : (Q ⧸ AddCommGroup.nsmulSubgroup Q p) ≃+
      ((Fin n → ZMod p) ⧸ LinearMap.range A.mulVecLin) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective g hg_surj).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (hg_ker.trans hf_ker.symm)).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj))
  have hcard_coker : Nat.card ((Fin n → ZMod p) ⧸ LinearMap.range A.mulVecLin) =
      p ^ corank A := by
    have hfinrank : Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ LinearMap.range A.mulVecLin) =
        corank A := by
      have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range A.mulVecLin)
      rw [Module.finrank_pi, Fintype.card_fin, ← Matrix.rank] at hadd
      rw [corank_def]; omega
    have hcard_q := Module.card_eq_pow_finrank (K := ZMod p)
      (V := (Fin n → ZMod p) ⧸ LinearMap.range A.mulVecLin)
    rw [ZMod.card, hfinrank] at hcard_q
    simpa [Nat.card_eq_fintype_card] using hcard_q
  have hpow : p ^ corank A = p ^ AddCommGroup.pRank G p := by
    rw [← hcard_coker, ← Nat.card_congr hQ_iso.toEquiv, hV_card]
  exact Nat.pow_right_injective hp.two_le hpow

/-- Universal domination of the limiting Cohen--Lenstra weight by the uniform stationary
distribution: `uniformWeight p m G ≤ piUniform p m (AddCommGroup.pRank G p)`. -/
theorem uniformWeight_le_piUniform {p : ℕ} (hp : p.Prime) (m : ℕ)
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    uniformWeight p m G ≤ piUniform p (m : ℝ) (AddCommGroup.pRank G p) := by
  have : Fact p.Prime := ⟨hp⟩
  set r := AddCommGroup.pRank G p
  let _ := padicMatrixMeasurableSpace p r m
  have _ := padicMatrixBorelSpace p r m
  let μ := haarMatrixMeasure p r m
  have _ : μ.IsAddHaarMeasure := isAddHaarMeasure_haarMatrixMeasure p r m
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_haarMatrixMeasure p r m
  have hsub : {M : Matrix (Fin r) (Fin (r + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} ⊆
      {M : Matrix (Fin r) (Fin (r + m)) ℤ_[p] | corank (M.map PadicInt.toZMod) = r} :=
    fun _ ⟨e⟩ ↦ corank_toZMod_eq_pRank_of_padicCoker e
  have hle := measureReal_mono (μ := μ) hsub
  rw [padicCoker_measure_eq_div_piUniform_mul_corankProb p r m μ G hG,
    measureReal_corank_toZMod_eq p r m r μ] at hle
  have hcor_pos : 0 < corankProb r m r (ZMod p) := by
    rw [corankProb_self r m (ZMod p), ZMod.card]
    exact zpow_pos (Nat.cast_pos.mpr hp.pos) _
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (div_le_one (piUniform_pos hp1 hm r)).mp ((mul_le_iff_le_one_left hcor_pos).mp hle)

/-- Sharp pointwise spectral asymptotic bound for `corankProb n m r (ZMod p)` around its stationary
limit `piUniform p m r` plus the `p^{-n}` correction, with implicit constant
`(η_m(p) / η_∞(p) - 1)^{1/2}`. -/
theorem corankProb_asymptotic_error_bound_le (p m r n : ℕ) [Fact p.Prime] :
    |corankProb n m r (ZMod p) -
        (piUniform p (m : ℝ) r +
          (piUniform p (m : ℝ) r * (1 + (p : ℝ) ^ (-(m : ℤ)) - (p : ℝ) ^ r) /
            ((p : ℝ) - 1)) * (p : ℝ) ^ (-(n : ℤ)))| ≤
      Real.sqrt (ffEtaFin m p / etaInf p - 1) * (p : ℝ) ^ (-(2 * n : ℤ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgerth : corankProb n m r (ZMod p) = markovDist (transUniform (p : ℝ) (m : ℝ)) n r := by
    simpa [ZMod.card] using gerth_uniform_corank n m r (ZMod p)
  have hpm : (p : ℝ) ^ (-(m : ℤ)) = (p : ℝ) ^ (-(m : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  have hp2n : (p : ℝ) ^ (-(2 * n : ℤ)) = (p : ℝ) ^ (-2 * (n : ℤ)) := rfl
  have hpi0 : (piUniform (p : ℝ) (m : ℝ) 0)⁻¹ = ffEtaFin m p / etaInf p := by
    rw [piUniform_zero, thetaM_natCast hp1 m, inv_div, etaFin_def, ffEtaFin_def]
  rw [hgerth, hpm, hp2n, ← hpi0]
  exact abs_markovDist_transUniform_sub_main_le hp1 hm n r

/-- Strict pointwise spectral asymptotic bound for `corankProb n m r (ZMod p)` with the paper's
implicit constant `(η_m(p)^2 / η_∞(p)^2 - 1)^{1/2}`. -/
theorem corankProb_asymptotic_error_bound_lt (p m r n : ℕ) [Fact p.Prime] :
    |corankProb n m r (ZMod p) -
        (piUniform p (m : ℝ) r +
          (piUniform p (m : ℝ) r * (1 + (p : ℝ) ^ (-(m : ℤ)) - (p : ℝ) ^ r) /
            ((p : ℝ) - 1)) * (p : ℝ) ^ (-(n : ℤ)))| <
      Real.sqrt ((ffEtaFin m p) ^ 2 / (etaInf p) ^ 2 - 1) * (p : ℝ) ^ (-(2 * n : ℤ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgerth : corankProb n m r (ZMod p) = markovDist (transUniform (p : ℝ) (m : ℝ)) n r := by
    simpa [ZMod.card] using gerth_uniform_corank n m r (ZMod p)
  have hpm : (p : ℝ) ^ (-(m : ℤ)) = (p : ℝ) ^ (-(m : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  have hp2n : (p : ℝ) ^ (-(2 * n : ℤ)) = (p : ℝ) ^ (-2 * (n : ℤ)) := rfl
  have hpi0 : (piUniform (p : ℝ) (m : ℝ) 0)⁻¹ ^ 2 = (ffEtaFin m p) ^ 2 / (etaInf p) ^ 2 := by
    rw [piUniform_zero, thetaM_natCast hp1 m, inv_div, div_pow, etaFin_def, ffEtaFin_def]
  rw [hgerth, hpm, hp2n, ← hpi0]
  exact abs_markovDist_transUniform_sub_main_lt hp1 hm n r

/-- Pointwise spectral asymptotic bound for `corankProb n m r (ZMod p)` with implicit constant
`(η_m(p)^2 / η_∞(p)^2 - 1)^{1/2}`. -/
theorem corankProb_asymptotic_error_bound (p m r n : ℕ) [Fact p.Prime] :
    |corankProb n m r (ZMod p) -
        (piUniform p (m : ℝ) r +
          (piUniform p (m : ℝ) r * (1 + (p : ℝ) ^ (-(m : ℤ)) - (p : ℝ) ^ r) /
            ((p : ℝ) - 1)) * (p : ℝ) ^ (-(n : ℤ)))| ≤
      Real.sqrt ((ffEtaFin m p) ^ 2 / (etaInf p) ^ 2 - 1) * (p : ℝ) ^ (-(2 * n : ℤ)) :=
  (corankProb_asymptotic_error_bound_lt p m r n).le

private lemma abs_padicCoker_measure_sub_approx_le_corankProb (p m n : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    [BorelSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (μ : Measure (Matrix (Fin n) (Fin (n + m)) ℤ_[p]))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    let r := AddCommGroup.pRank G p
    |μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} -
        (uniformWeight p m G + uniformSecondaryCoeff p m G * (p : ℝ) ^ (-(n : ℤ)))| ≤
      |corankProb n m r (ZMod p) -
        (piUniform p (m : ℝ) r +
          (piUniform p (m : ℝ) r * (1 + (p : ℝ) ^ (-(m : ℤ)) - (p : ℝ) ^ r) /
            ((p : ℝ) - 1)) * (p : ℝ) ^ (-(n : ℤ)))| := by
  intro r
  have hr_def : AddCommGroup.pRank G p = r := rfl
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hm : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpi_pos : 0 < piUniform p (m : ℝ) r := piUniform_pos hp1 hm r
  have hratio_nn : 0 ≤ uniformWeight p m G / piUniform p (m : ℝ) r :=
    div_nonneg (uniformWeight_nonneg hp m G) hpi_pos.le
  have hratio_le : uniformWeight p m G / piUniform p (m : ℝ) r ≤ 1 :=
    (div_le_one hpi_pos).mpr (uniformWeight_le_piUniform hp m G hG)
  have hrew : μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} -
        (uniformWeight p m G + uniformSecondaryCoeff p m G * (p : ℝ) ^ (-(n : ℤ))) =
      (uniformWeight p m G / piUniform p (m : ℝ) r) *
        (corankProb n m r (ZMod p) -
          (piUniform p (m : ℝ) r +
            (piUniform p (m : ℝ) r * (1 + (p : ℝ) ^ (-(m : ℤ)) - (p : ℝ) ^ r) /
              ((p : ℝ) - 1)) * (p : ℝ) ^ (-(n : ℤ)))) := by
    rw [padicCoker_measure_eq_div_piUniform_mul_corankProb p n m μ G hG, uniformSecondaryCoeff_def,
      hr_def]
    field_simp [hpi_pos.ne']
  rw [hrew, abs_mul, abs_of_nonneg hratio_nn]
  exact mul_le_of_le_one_left (abs_nonneg _) hratio_le

/-- Sharp quantitative $p$-adic random matrix cokernel theorem with implicit constant
$(\eta_m(p) / \eta_\infty(p) - 1)^{1/2}$. -/
theorem main_thm0_le (p m n : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    [BorelSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (μ : Measure (Matrix (Fin n) (Fin (n + m)) ℤ_[p]))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    |μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} -
        (uniformWeight p m G + uniformSecondaryCoeff p m G * (p : ℝ) ^ (-(n : ℤ)))| ≤
      Real.sqrt (ffEtaFin m p / etaInf p - 1) * (p : ℝ) ^ (-(2 * n : ℤ)) :=
  (abs_padicCoker_measure_sub_approx_le_corankProb p m n μ G hG).trans
    (corankProb_asymptotic_error_bound_le p m (AddCommGroup.pRank G p) n)

/-- Strict form of `main_thm0` with the paper's stated implicit constant
$(\eta_m(p)^2 / \eta_\infty(p)^2 - 1)^{1/2}$. -/
theorem main_thm0_lt (p m n : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    [BorelSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (μ : Measure (Matrix (Fin n) (Fin (n + m)) ℤ_[p]))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    |μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} -
        (uniformWeight p m G + uniformSecondaryCoeff p m G * (p : ℝ) ^ (-(n : ℤ)))| <
      Real.sqrt ((ffEtaFin m p) ^ 2 / (etaInf p) ^ 2 - 1) * (p : ℝ) ^ (-(2 * n : ℤ)) :=
  (abs_padicCoker_measure_sub_approx_le_corankProb p m n μ G hG).trans_lt
    (corankProb_asymptotic_error_bound_lt p m (AddCommGroup.pRank G p) n)

/-- **Main quantitative $p$-adic random matrix cokernel theorem**: for
any prime $p$, integer $m \ge 0$, normalized additive Haar probability measure $\mu$ on
$\mathrm{Mat}_{n \times (n+m)}(\mathbb{Z}_p)$, and finite abelian $p$-group $G$,
$$|\mu(\{M : \mathrm{coker}\, M \simeq G\}) - (w_m(G) + \lambda_m(G)\, p^{-n})| \le
  (\eta_m(p)^2 / \eta_\infty(p)^2 - 1)^{1/2}\, p^{-2n}$$
for every $n \in \mathbb{N}$. -/
theorem main_thm0 (p m n : ℕ) [Fact p.Prime]
    [MeasurableSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    [BorelSpace (Matrix (Fin n) (Fin (n + m)) ℤ_[p])]
    (μ : Measure (Matrix (Fin n) (Fin (n + m)) ℤ_[p]))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    |μ.real {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} -
        (uniformWeight p m G + uniformSecondaryCoeff p m G * (p : ℝ) ^ (-(n : ℤ)))| ≤
      Real.sqrt ((ffEtaFin m p) ^ 2 / (etaInf p) ^ 2 - 1) * (p : ℝ) ^ (-(2 * n : ℤ)) :=
  (main_thm0_lt p m n μ G hG).le

/-- `Asymptotics.IsBigO` formulation of `main_thm0` as `n → ∞`. -/
theorem main_thm0_isBigO (p m : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G) :
    (fun n : ℕ ↦
      let _ := padicMatrixMeasurableSpace p n m
      (haarMatrixMeasure p n m).real
          {M : Matrix (Fin n) (Fin (n + m)) ℤ_[p] | Nonempty (padicCoker M ≃+ G)} -
        (uniformWeight p m G + uniformSecondaryCoeff p m G * (p : ℝ) ^ (-(n : ℤ)))) =O[atTop]
      (fun n : ℕ ↦ (p : ℝ) ^ (-(2 * n : ℤ))) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt ((ffEtaFin m p) ^ 2 / (etaInf p) ^ 2 - 1))
    (Eventually.of_forall fun n ↦ ?_)
  let _ := padicMatrixMeasurableSpace p n m
  have _ := padicMatrixBorelSpace p n m
  have _ : (haarMatrixMeasure p n m).IsAddHaarMeasure :=
    isAddHaarMeasure_haarMatrixMeasure p n m
  have _ : IsProbabilityMeasure (haarMatrixMeasure p n m) :=
    isProbabilityMeasure_haarMatrixMeasure p n m
  have hp0 : 0 ≤ (p : ℝ) ^ (-(2 * n : ℤ)) := zpow_nonneg (Nat.cast_nonneg p) _
  simpa [Real.norm_eq_abs, abs_of_nonneg hp0] using main_thm0 p m n (haarMatrixMeasure p n m) G hG

end MainTheorem

/-! ### Section 3: Non-Vacuity and Concrete Benchmark Checks -/

section Benchmarks

/-- Concrete non-triviality check: at `p = 2`, `n = 1`, `m = 0`, the matrix `![![2]]` has cokernel
isomorphic to `ZMod 2`, and the Haar measure of `{M | padicCoker M ≃+ ZMod 2}` equals `1 / 4`. -/
theorem padicCoker_measure_zmod_two_one_zero :
    let _ := padicMatrixMeasurableSpace 2 1 0
    (∃ M : Matrix (Fin 1) (Fin (1 + 0)) ℤ_[2], Nonempty (padicCoker M ≃+ ZMod 2)) ∧
      (haarMatrixMeasure 2 1 0).real
        {M : Matrix (Fin 1) (Fin (1 + 0)) ℤ_[2] | Nonempty (padicCoker M ≃+ ZMod 2)} = 1 / 4 := by
  intro _
  have _ := padicMatrixBorelSpace 2 1 0
  have _ : (haarMatrixMeasure 2 1 0).IsAddHaarMeasure := isAddHaarMeasure_haarMatrixMeasure 2 1 0
  have _ : IsProbabilityMeasure (haarMatrixMeasure 2 1 0) :=
    isProbabilityMeasure_haarMatrixMeasure 2 1 0
  constructor
  · let M : Matrix (Fin 1) (Fin (1 + 0)) ℤ_[2] := Matrix.of fun _ _ ↦ (2 : ℤ_[2])
    let f : (Fin 1 → ℤ_[2]) →+ ZMod 2 :=
      { toFun := fun v ↦ PadicInt.toZMod (v 0)
        map_zero' := by simp
        map_add' := fun u v ↦ by simp }
    have hf_surj : Function.Surjective f := fun z ↦ ⟨fun _ ↦ (z.val : ℤ_[2]), by simp [f]⟩
    have hf_ker : f.ker = (padicColModule M).toAddSubgroup := by
      ext v
      simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Submodule.mem_toAddSubgroup, mem_padicColModule_iff]
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun _ ↦ c, funext fun i ↦ by
          fin_cases i; simpa [M, Matrix.mulVec, dotProduct] using hc.symm⟩,
        fun ⟨w, hw⟩ ↦ ⟨w 0, by simpa [M, Matrix.mulVec, dotProduct] using (congrFun hw 0).symm⟩⟩
    exact ⟨M, ⟨(QuotientAddGroup.quotientAddEquivOfEq hf_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj)⟩⟩
  · have hG : IsAddPGroup 2 (ZMod 2) :=
      IsAddPGroup.of_card (show Nat.card (ZMod 2) = 2 ^ 1 from Nat.card_zmod 2)
    have hr : AddCommGroup.pRank (ZMod 2) 2 = 1 := by simp [AddCommGroup.pRank_zmod Nat.prime_two]
    have haut : Nat.card (ZMod 2 ≃+ ZMod 2) = 1 := by
      have : Unique (ZMod 2 ≃+ ZMod 2) :=
        { default := AddEquiv.refl (ZMod 2)
          uniq := fun e ↦ AddEquiv.ext fun x ↦ by
            have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            rcases h01 x with rfl | rfl
            · exact map_zero e
            · rcases h01 (e 1) with h0 | h1
              · exact absurd (e.injective (h0.trans (map_zero e).symm)) one_ne_zero
              · exact h1 }
      exact Nat.card_unique
    rw [padicCoker_measure_eq 2 1 0 (haarMatrixMeasure 2 1 0) (ZMod 2) hG, hr]
    simp only [le_refl, ↓reduceIte, Nat.card_zmod, Nat.cast_ofNat, Nat.cast_zero, neg_zero,
      zpow_zero, haut, Nat.cast_one, inv_one, mul_one, add_zero, Nat.sub_self, ffEtaFin_zero,
      one_mul]
    have heta1 : ffEtaFin 1 (2 : ℝ) = 1 - (2 : ℝ)⁻¹ := by
      rw [ffEtaFin_def, ← etaFin_def, etaFin_one]
    rw [heta1]
    norm_num

/-- At `p = 2`, `n = 1`, `m = 0`, `G = ZMod 2 × ZMod 2` has `pRank = 2 > 1`, so the cokernel
probability measure is `0`. -/
theorem padicCoker_measure_zmod_two_sq_one :
    let _ := padicMatrixMeasurableSpace 2 1 0
    (haarMatrixMeasure 2 1 0).real
      {M : Matrix (Fin 1) (Fin (1 + 0)) ℤ_[2] | Nonempty (padicCoker M ≃+ (ZMod 2 × ZMod 2))} =
        0 := by
  intro _
  have _ := padicMatrixBorelSpace 2 1 0
  have _ : (haarMatrixMeasure 2 1 0).IsAddHaarMeasure := isAddHaarMeasure_haarMatrixMeasure 2 1 0
  have _ : IsProbabilityMeasure (haarMatrixMeasure 2 1 0) :=
    isProbabilityMeasure_haarMatrixMeasure 2 1 0
  have hG : IsAddPGroup 2 (ZMod 2 × ZMod 2) :=
    IsAddPGroup.of_card (show Nat.card (ZMod 2 × ZMod 2) = 2 ^ 2 by
      rw [Nat.card_prod, Nat.card_zmod]; norm_num)
  have hr : AddCommGroup.pRank (ZMod 2 × ZMod 2) 2 = 2 := by
    rw [AddCommGroup.pRank_prod, AddCommGroup.pRank_zmod Nat.prime_two]; simp
  rw [padicCoker_measure_eq 2 1 0 (haarMatrixMeasure 2 1 0) (ZMod 2 × ZMod 2) hG, hr]
  simp

/-- Benchmark instantiation of `main_thm0` at `p = 2`, `m = 1`, `G = ZMod 2 × ZMod 2`. -/
theorem main_thm0_zmod_two_sq_benchmark (n : ℕ) :
    let _ := padicMatrixMeasurableSpace 2 n 1
    |(haarMatrixMeasure 2 n 1).real
        {M : Matrix (Fin n) (Fin (n + 1)) ℤ_[2] | Nonempty (padicCoker M ≃+ (ZMod 2 × ZMod 2))} -
        (uniformWeight 2 1 (ZMod 2 × ZMod 2) +
          uniformSecondaryCoeff 2 1 (ZMod 2 × ZMod 2) * (2 : ℝ) ^ (-(n : ℤ)))| ≤
      Real.sqrt ((ffEtaFin 1 2) ^ 2 / (etaInf 2) ^ 2 - 1) * (2 : ℝ) ^ (-(2 * n : ℤ)) := by
  intro _
  have _ := padicMatrixBorelSpace 2 n 1
  have _ : (haarMatrixMeasure 2 n 1).IsAddHaarMeasure := isAddHaarMeasure_haarMatrixMeasure 2 n 1
  have _ : IsProbabilityMeasure (haarMatrixMeasure 2 n 1) :=
    isProbabilityMeasure_haarMatrixMeasure 2 n 1
  have hG : IsAddPGroup 2 (ZMod 2 × ZMod 2) :=
    IsAddPGroup.of_card (show Nat.card (ZMod 2 × ZMod 2) = 2 ^ 2 by
      rw [Nat.card_prod, Nat.card_zmod]; norm_num)
  simpa using main_thm0 2 1 n (haarMatrixMeasure 2 n 1) (ZMod 2 × ZMod 2) hG

end Benchmarks

end
end Papers.arxiv_2308_02232
