module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import Papers.lipics_itcs_2023_32.Defs
public import Papers.lipics_itcs_2023_32.Duality
public import Papers.lipics_itcs_2023_32.Measures
public import Papers.lipics_itcs_2023_32.UpperBounds
public import Papers.lipics_itcs_2023_32.PrivateAndLowerBounds
public import Papers.lipics_itcs_2023_32.SingleBit

/-!
# Separations: OR, Tribes, and Certificate-Product vs Private Certificate Games

This file formalizes the explicit function separations from Sections 4.1 and 6.1:

- **Definition 15**: `orFn` (`OR_k`) and `tribesFn` (`Tribes_{s,t}`, reusing
  `Cslib.BitString.tribes`).
- **Theorem 16 & Corollary 28**:
  - `orFn_cg_values`: `CG^ns(OR_k) = CG^pub(OR_k) = CG(OR_k) = k`.
  - `tribesFn_publicCG_le`: `CG^pub(Tribes_{k,k}) ≤ e² · k`.
  - `tribesFn_cg_bounds`: `k ≤ CG^ns(Tribes_{k,k}) ≤ CG^pub(Tribes_{k,k}) ≤ e² · k` and
    `CG(Tribes_{k,k}) = k²`, showing that `CG^pub` and `CG^ns` do not compose and separating
    `CG` quadratically from `CG^pub`.
- **Corollary 29**: Using a Gilbert–Varshamov linear binary code `C ⊆ {0,1}^m` composed with
  `OR_m`, constructs for every `m ≥ 20` (`N = m²`) a total Boolean function `f : {0,1}^N → {0,1}`
  with `C⁰(f) = Θ(N)`, `C¹(f) = √N`, `EC(f) = Θ(√N)`, and `C⁰(f) · C¹(f) ≥ c · CG(f)^{3/2}`.
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Cslib.BitString Cslib.QueryComplexity
open scoped BigOperators

/-! ## Section 1: Definition 15 — `OR_k` and `Tribes_{s,t}` -/

/-- The `k`-bit OR Boolean function `OR_k : {0,1}^k → {0,1}`. -/
@[expose] def orFn (k : ℕ) : BooleanFunction k :=
  fun x => decide (∃ i : Fin k, x i = true)

/-- **Definition 15** (Tribes): `Tribes_{s,t} = OR_s ∘ AND_t` on `s * t` bits, reusing
`Cslib.BitString.tribes`. -/
abbrev tribesFn (s t : ℕ) : BooleanFunction (s * t) :=
  Cslib.BitString.tribes t s

theorem orFn_eq_true_iff {k : ℕ} {x : BitString k} :
    orFn k x = true ↔ ∃ i : Fin k, x i = true := by
  simp [orFn]

theorem orFn_eq_false_iff {k : ℕ} {x : BitString k} :
    orFn k x = false ↔ ∀ i : Fin k, x i = false := by
  simp [orFn]

theorem isNonconstant_orFn {k : ℕ} (hk : 1 ≤ k) : IsNonconstant (ofTotal (orFn k)) := by
  refine ⟨⟨fun _ => false, ?_⟩, ⟨fun _ => true, ?_⟩⟩
  · simp [orFn]
  · simp only [ofTotal_apply, Option.some.injEq, orFn_eq_true_iff]
    exact ⟨⟨0, hk⟩, trivial⟩

theorem sensitivity_orFn {k : ℕ} : BitString.sensitivity (orFn k) = k := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ =>
      (Finset.card_le_univ _).trans (by simp)
  · have h0 : BitString.sensitivityAt (orFn k) (fun _ => false) = k := by
      have hset : BitString.sensitiveCoords (orFn k) (fun _ => false) = Finset.univ := by
        ext i
        simp only [BitString.mem_sensitiveCoords, Finset.mem_univ, iff_true]
        change orFn k (Function.update (fun _ : Fin k => false) i (!false)) ≠
          orFn k (fun _ => false)
        have hf0 : orFn k (fun _ => false) = false := by simp [orFn]
        have hf1 : orFn k (Function.update (fun _ : Fin k => false) i true) = true := by
          rw [orFn_eq_true_iff]; exact ⟨i, by simp⟩
        simpa [hf0] using hf1
      change (BitString.sensitiveCoords (orFn k) (fun _ => false)).card = k
      simp [hset]
    have hle : BitString.sensitivityAt (orFn k) (fun _ => false) ≤
        BitString.sensitivity (orFn k) :=
      Finset.le_sup (f := BitString.sensitivityAt (orFn k)) (Finset.mem_univ _)
    omega

theorem certificateComplexityZero_orFn {k : ℕ} :
    certificateComplexityZero (orFn k) = k := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    obtain ⟨S, -, hSc⟩ := exists_isCertificate_card_eq (orFn k) x
    rw [← hSc]; exact (Finset.card_le_univ S).trans (by simp)
  · have hf0 : orFn k (fun _ => false) = false := by simp [orFn]
    have hAt : k ≤ certificateComplexityAt (orFn k) (fun _ => false) := by
      obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq (orFn k) (fun _ => false)
      rw [← hSc]
      have huniv : S = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true]
        by_contra hi
        let y : BitString k := Function.update (fun _ => false) i true
        have hag : ∀ j ∈ S, y j = (fun _ : Fin k => false) j := fun j hj => by
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          simp [y, hne]
        have heq := hS y hag
        have hy1 : orFn k y = true := by rw [orFn_eq_true_iff]; exact ⟨i, by simp [y]⟩
        rw [hy1, hf0] at heq; exact Bool.noConfusion heq
      rw [huniv]; simp
    exact hAt.trans (certificateComplexityAt_le_certificateComplexityFor hf0)

theorem certificateComplexityOne_orFn {k : ℕ} (hk : 1 ≤ k) :
    certificateComplexityOne (orFn k) = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    have hx1 : orFn k x = true := (Finset.mem_filter.1 hx).2
    obtain ⟨i, hi⟩ := orFn_eq_true_iff.1 hx1
    have hcert : IsCertificate (orFn k) x {i} := by
      intro y hy
      have hyi : y i = true := by simpa [hi] using hy i (Finset.mem_singleton_self i)
      rw [hx1, orFn_eq_true_iff]; exact ⟨i, hyi⟩
    exact (certificateComplexityAt_le hcert).trans (by simp)
  · let y : BitString k := fun _ => true
    have hy1 : orFn k y = true := by rw [orFn_eq_true_iff]; exact ⟨⟨0, hk⟩, rfl⟩
    have hAt : 1 ≤ certificateComplexityAt (orFn k) y := by
      obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq (orFn k) y
      rw [← hSc]
      by_contra h0
      have hSe : S = ∅ := Finset.card_eq_zero.1 (by omega)
      have heq := hS (fun _ => false) (by simp [hSe])
      have hf0 : orFn k (fun _ => false) = false := by simp [orFn]
      rw [hf0, hy1] at heq; exact Bool.noConfusion heq
    exact hAt.trans (certificateComplexityAt_le_certificateComplexityFor hy1)

/-- For `OR_k` (`k ≥ 1`), all three certificate-game complexities equal `k`:
`CG^ns(OR_k) = CG^pub(OR_k) = CG(OR_k) = k`. -/
theorem orFn_cg_values {k : ℕ} (hk : 1 ≤ k) :
    nonSignalingCG (ofTotal (orFn k)) = (k : ℝ) ∧
    publicCG (ofTotal (orFn k)) = (k : ℝ) ∧
    privateCG (ofTotal (orFn k)) = (k : ℝ) := by
  have hnc := isNonconstant_orFn hk
  have hne : ∃ x y, orFn k x ≠ orFn k y :=
    ⟨fun _ => false, fun _ => true, by
      have h0 : orFn k (fun _ => false) = false := by simp [orFn]
      have h1 : orFn k (fun _ => true) = true := by
        rw [orFn_eq_true_iff]; exact ⟨⟨0, hk⟩, rfl⟩
      simp [h0, h1]⟩
  have hns_ge : (k : ℝ) ≤ nonSignalingCG (ofTotal (orFn k)) := by
    calc (k : ℝ) = (BitString.sensitivity (orFn k) : ℝ) := by rw [sensitivity_orFn]
      _ ≤ fractionalCertificate (ofTotal (orFn k)) :=
          sensitivity_le_fractionalCertificate (orFn k) hne
      _ ≤ nonSignalingCG (ofTotal (orFn k)) :=
          fractionalCertificate_le_nonSignalingCG hnc
  have hpriv_le : privateCG (ofTotal (orFn k)) ≤ (k : ℝ) := by
    calc privateCG (ofTotal (orFn k))
        ≤ (certificateComplexityZero (orFn k) : ℝ) * (certificateComplexityOne (orFn k) : ℝ) :=
          privateCG_le_certZero_mul_certOne (orFn k) hne
      _ = (k : ℝ) * 1 := by
          rw [certificateComplexityZero_orFn, certificateComplexityOne_orFn hk]; norm_num
      _ = (k : ℝ) := mul_one _
  have h1 := nonSignalingCG_le_publicCG hnc
  have h2 := publicCG_le_privateCG hnc
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 2: Theorem 16 & Corollary 28 — `Tribes_{k,k}` -/

theorem isNonconstant_tribesFn {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    IsNonconstant (ofTotal (tribesFn s t)) := by
  refine ⟨⟨fun _ => false, ?_⟩, ⟨fun _ => true, ?_⟩⟩
  · simp only [ofTotal_apply, Option.some.injEq]
    cases h : tribesFn s t (fun _ => false) with
    | false => rfl
    | true =>
      obtain ⟨j, hj⟩ := (Cslib.BitString.tribes_eq_true_iff (w := t) (s := s)).1 h
      have := hj ⟨0, ht⟩
      simp at this
  · simp only [ofTotal_apply, Option.some.injEq]
    rw [Cslib.BitString.tribes_eq_true_iff]
    exact ⟨⟨0, hs⟩, fun _ => rfl⟩

theorem tribesFn_ne_const {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ x y : BitString (s * t), tribesFn s t x ≠ tribesFn s t y := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := isNonconstant_tribesFn hs ht
  simp only [ofTotal_apply, Option.some.injEq] at hx hy
  exact ⟨x, y, by rw [hx, hy]; decide⟩

theorem sensitivity_tribesFn_ge {k : ℕ} (hk : 1 ≤ k) :
    k ≤ BitString.sensitivity (tribesFn k k) := by
  let x : BitString (k * k) := fun e => decide ((finProdFinEquiv.symm e).1 = ⟨0, hk⟩)
  have hx_apply : ∀ j i : Fin k, x (finProdFinEquiv (j, i)) = decide (j = ⟨0, hk⟩) := fun j i => by
    simp only [x, Equiv.symm_apply_apply]
  have hx1 : tribesFn k k x = true := by
    rw [Cslib.BitString.tribes_eq_true_iff]
    refine ⟨⟨0, hk⟩, fun i => ?_⟩
    rw [hx_apply]; simp
  have hsub : (Finset.univ.image fun i : Fin k => finProdFinEquiv (⟨0, hk⟩, i)) ⊆
      BitString.sensitiveCoords (tribesFn k k) x := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [BitString.mem_sensitiveCoords]
    change tribesFn k k (Function.update x (finProdFinEquiv (⟨0, hk⟩, i))
      (!x (finProdFinEquiv (⟨0, hk⟩, i)))) ≠ tribesFn k k x
    rw [hx1]
    cases h : tribesFn k k
        (Function.update x (finProdFinEquiv (⟨0, hk⟩, i)) (!x (finProdFinEquiv (⟨0, hk⟩, i)))) with
    | false => decide
    | true =>
      obtain ⟨j, hj⟩ := (Cslib.BitString.tribes_eq_true_iff (w := k) (s := k)).1 h
      by_cases hj0 : j = ⟨0, hk⟩
      · subst hj0
        have hi := hj i
        rw [Function.update_self, hx_apply] at hi
        simp at hi
      · have hi := hj ⟨0, hk⟩
        have hne : finProdFinEquiv (j, ⟨0, hk⟩) ≠ finProdFinEquiv (⟨0, hk⟩, i) := by
          intro heq
          have := finProdFinEquiv.injective heq
          exact hj0 (congrArg Prod.fst this)
        rw [Function.update_of_ne hne, hx_apply] at hi
        simp [hj0] at hi
  have hcard : k ≤ (BitString.sensitiveCoords (tribesFn k k) x).card := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.image fun i : Fin k => finProdFinEquiv (⟨0, hk⟩, i)).card :=
          (Finset.card_image_of_injective _ fun a b hab =>
            congrArg Prod.snd (finProdFinEquiv.injective hab)).symm
      _ ≤ (BitString.sensitiveCoords (tribesFn k k) x).card := Finset.card_le_card hsub
  exact hcard.trans
    (Finset.le_sup (f := BitString.sensitivityAt (tribesFn k k)) (Finset.mem_univ x))

theorem certificateComplexityZero_tribesFn_le {s t : ℕ} :
    certificateComplexityZero (tribesFn s t) ≤ s := by
  refine Finset.sup_le fun x hx => ?_
  have hx0 : tribesFn s t x = false := (Finset.mem_filter.1 hx).2
  have hex : ∀ j : Fin s, ∃ i : Fin t, x (finProdFinEquiv (j, i)) = false := by
    intro j
    by_contra hall
    push Not at hall
    have htrue : tribesFn s t x = true := by
      rw [Cslib.BitString.tribes_eq_true_iff]
      exact ⟨j, fun i => Bool.eq_true_of_not_eq_false (hall i)⟩
    rw [htrue] at hx0; exact Bool.noConfusion hx0
  choose idx hidx using hex
  let S : Finset (Fin (s * t)) := Finset.univ.image fun j : Fin s => finProdFinEquiv (j, idx j)
  have hcert : IsCertificate (tribesFn s t) x S := by
    intro y hy
    rw [hx0]
    cases h : tribesFn s t y with
    | false => rfl
    | true =>
      obtain ⟨j, hj⟩ := (Cslib.BitString.tribes_eq_true_iff (w := t) (s := s)).1 h
      have hmem : finProdFinEquiv (j, idx j) ∈ S :=
        Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
      have heq := hy _ hmem
      rw [hj (idx j), hidx j] at heq
      exact Bool.noConfusion heq
  exact (certificateComplexityAt_le hcert).trans
    (Finset.card_image_le.trans (by simp))

theorem certificateComplexityOne_tribesFn_le {s t : ℕ} :
    certificateComplexityOne (tribesFn s t) ≤ t := by
  refine Finset.sup_le fun x hx => ?_
  have hx1 : tribesFn s t x = true := (Finset.mem_filter.1 hx).2
  obtain ⟨j₀, hj₀⟩ := (Cslib.BitString.tribes_eq_true_iff (w := t) (s := s)).1 hx1
  let S : Finset (Fin (s * t)) := Finset.univ.image fun i : Fin t => finProdFinEquiv (j₀, i)
  have hcert : IsCertificate (tribesFn s t) x S := by
    intro y hy
    rw [hx1, Cslib.BitString.tribes_eq_true_iff]
    refine ⟨j₀, fun i => ?_⟩
    have hmem : finProdFinEquiv (j₀, i) ∈ S := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    rw [hy _ hmem, hj₀ i]
  exact (certificateComplexityAt_le hcert).trans
    (Finset.card_image_le.trans (by simp))

theorem certificateComplexity_tribesFn_le {k : ℕ} :
    certificateComplexity (tribesFn k k) ≤ k := by
  refine Finset.sup_le fun x _ => ?_
  cases hx : tribesFn k k x
  · exact (certificateComplexityAt_le_certificateComplexityFor hx).trans
      certificateComplexityZero_tribesFn_le
  · exact (certificateComplexityAt_le_certificateComplexityFor hx).trans
      certificateComplexityOne_tribesFn_le

/-- Spectral sensitivity lower bound `k ≤ λ(Tribes_{k,k})` via the `k`-regular bipartite subgraph
of balanced `0`-inputs (one `0` per block) and balanced `1`-inputs (one all-`1` block and one `0`
in every other block). -/
theorem tribesFn_spectralSensitivity_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ BitString.spectralSensitivity (tribesFn k k) := by
  let isV0 (x : BitString (k * k)) : Prop :=
    ∀ j : Fin k, ∃! i : Fin k, x (finProdFinEquiv (j, i)) = false
  let isV1 (y : BitString (k * k)) : Prop :=
    ∃! j₀ : Fin k, (∀ i : Fin k, y (finProdFinEquiv (j₀, i)) = true) ∧
      ∀ j : Fin k, j ≠ j₀ → ∃! i : Fin k, y (finProdFinEquiv (j, i)) = false
  classical
  let v : BitString (k * k) → ℝ := fun z => if isV0 z ∨ isV1 z then 1 else 0
  have hv_nn : 0 ≤ v := fun z => by dsimp only [v]; split_ifs <;> norm_num
  have hv_ne : v ≠ 0 := by
    let x₀ : BitString (k * k) := fun e => decide ((finProdFinEquiv.symm e).2 ≠ ⟨0, hk⟩)
    have hx₀_apply : ∀ j i : Fin k, x₀ (finProdFinEquiv (j, i)) = decide (i ≠ ⟨0, hk⟩) :=
      fun j i => by simp only [x₀, Equiv.symm_apply_apply]
    have hx₀ : isV0 x₀ := fun j => ⟨⟨0, hk⟩, by dsimp only; rw [hx₀_apply]; simp, fun i hi => by
      dsimp only at hi
      rw [hx₀_apply] at hi
      simp only [decide_eq_false_iff_not, not_not] at hi
      exact hi⟩
    intro h0
    have := congrFun h0 x₀
    simp [v, hx₀] at this
  refine BitString.le_spectralSensitivity_of_le_sum hv_nn hv_ne fun z => ?_
  by_cases hz : isV0 z ∨ isV1 z
  · have hvz : v z = 1 := by simp [v, hz]
    rw [hvz, mul_one]
    rcases hz with h0 | h1
    · -- `z ∈ V₀`: each block `j` has a unique `false` position `idx j`; flipping it lands in `V₁`.
      have hzf : tribesFn k k z = false := by
        cases h : tribesFn k k z with
        | false => rfl
        | true =>
          obtain ⟨j, hj⟩ := (Cslib.BitString.tribes_eq_true_iff (w := k) (s := k)).1 h
          obtain ⟨i, hi, -⟩ := h0 j
          rw [hj i] at hi; exact Bool.noConfusion hi
      have hex : ∀ j : Fin k, ∃ i : Fin k, z (finProdFinEquiv (j, i)) = false :=
        fun j => let ⟨i, hi, _⟩ := h0 j; ⟨i, hi⟩
      choose idx hidx using hex
      let S : Finset (Fin (k * k)) := Finset.univ.image fun j : Fin k => finProdFinEquiv (j, idx j)
      have hS_card : S.card = k := by
        rw [Finset.card_image_of_injective _ fun a b hab =>
          congrArg Prod.fst (finProdFinEquiv.injective hab)]
        simp
      have hS_sub : S ⊆ BitString.sensitiveCoords (tribesFn k k) z := by
        intro e he
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
        rw [BitString.mem_sensitiveCoords]
        change tribesFn k k (Function.update z (finProdFinEquiv (j, idx j))
          (!z (finProdFinEquiv (j, idx j)))) ≠ tribesFn k k z
        rw [hzf]
        rw [ne_eq, Bool.not_eq_false, Cslib.BitString.tribes_eq_true_iff]
        refine ⟨j, fun i => ?_⟩
        by_cases hi : i = idx j
        · subst hi; simp [hidx j]
        · have hne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j, idx j) :=
            fun heq => hi (congrArg Prod.snd (finProdFinEquiv.injective heq))
          rw [Function.update_of_ne hne]
          by_contra hnt
          have hfalse : z (finProdFinEquiv (j, i)) = false := Bool.eq_false_iff.2 hnt
          obtain ⟨i', -, huniq⟩ := h0 j
          exact hi ((huniq i hfalse).trans (huniq (idx j) (hidx j)).symm)
      have hS_val : ∀ e ∈ S, v (Function.update z e (!z e)) = 1 := by
        intro e he
        obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 he
        have hv1 : isV1 (Function.update z (finProdFinEquiv (j₀, idx j₀))
            (!z (finProdFinEquiv (j₀, idx j₀)))) := by
          refine ⟨j₀, ⟨fun i => ?_, fun j hj => ?_⟩, fun j' ⟨hj'all, _⟩ => ?_⟩
          · by_cases hi : i = idx j₀
            · subst hi; simp [hidx j₀]
            · have hne : finProdFinEquiv (j₀, i) ≠ finProdFinEquiv (j₀, idx j₀) :=
                fun heq => hi (congrArg Prod.snd (finProdFinEquiv.injective heq))
              rw [Function.update_of_ne hne]
              by_contra hnt
              have hfalse : z (finProdFinEquiv (j₀, i)) = false := Bool.eq_false_iff.2 hnt
              obtain ⟨i', -, huniq⟩ := h0 j₀
              exact hi ((huniq i hfalse).trans (huniq (idx j₀) (hidx j₀)).symm)
          · obtain ⟨i₀, hi₀, huniq⟩ := h0 j
            refine ⟨i₀, ?_, fun i hi => ?_⟩
            · dsimp only
              have hne : finProdFinEquiv (j, i₀) ≠ finProdFinEquiv (j₀, idx j₀) :=
                fun heq => hj (congrArg Prod.fst (finProdFinEquiv.injective heq))
              rw [Function.update_of_ne hne]; exact hi₀
            · dsimp only at hi
              have hne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j₀, idx j₀) :=
                fun heq => hj (congrArg Prod.fst (finProdFinEquiv.injective heq))
              rw [Function.update_of_ne hne] at hi
              exact huniq i hi
          · by_contra hne
            have hne' : finProdFinEquiv (j', idx j') ≠ finProdFinEquiv (j₀, idx j₀) :=
              fun heq => hne (congrArg Prod.fst (finProdFinEquiv.injective heq))
            have htrue := hj'all (idx j')
            rw [Function.update_of_ne hne', hidx j'] at htrue
            exact Bool.noConfusion htrue
        simp [v, hv1]
      calc (k : ℝ) = (S.card : ℝ) := by rw [hS_card]
        _ = ∑ e ∈ S, (1 : ℝ) := by simp
        _ = ∑ e ∈ S, v (Function.update z e (!z e)) :=
            Finset.sum_congr rfl fun e he => (hS_val e he).symm
        _ ≤ ∑ e ∈ BitString.sensitiveCoords (tribesFn k k) z, v (Function.update z e (!z e)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun e _ _ => hv_nn _
    · -- `z ∈ V₁`: flipping any bit in the unique all-`1` block `j₀` lands in `V₀`.
      obtain ⟨j₀, ⟨hj₀_all, hj₀_rest⟩, -⟩ := h1
      have hzt : tribesFn k k z = true := by
        rw [Cslib.BitString.tribes_eq_true_iff]; exact ⟨j₀, hj₀_all⟩
      let S : Finset (Fin (k * k)) := Finset.univ.image fun i : Fin k => finProdFinEquiv (j₀, i)
      have hS_card : S.card = k := by
        rw [Finset.card_image_of_injective _ fun a b hab =>
          congrArg Prod.snd (finProdFinEquiv.injective hab)]
        simp
      have hS_sub : S ⊆ BitString.sensitiveCoords (tribesFn k k) z := by
        intro e he
        obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 he
        rw [BitString.mem_sensitiveCoords]
        change tribesFn k k (Function.update z (finProdFinEquiv (j₀, i₀))
          (!z (finProdFinEquiv (j₀, i₀)))) ≠ tribesFn k k z
        rw [hzt]
        cases h : tribesFn k k (Function.update z (finProdFinEquiv (j₀, i₀))
            (!z (finProdFinEquiv (j₀, i₀)))) with
        | false => decide
        | true =>
          obtain ⟨j, hj⟩ := (Cslib.BitString.tribes_eq_true_iff (w := k) (s := k)).1 h
          by_cases hjj : j = j₀
          · subst hjj
            have hi := hj i₀
            simp [hj₀_all i₀] at hi
          · obtain ⟨i', hi', -⟩ := hj₀_rest j hjj
            have hne : finProdFinEquiv (j, i') ≠ finProdFinEquiv (j₀, i₀) :=
              fun heq => hjj (congrArg Prod.fst (finProdFinEquiv.injective heq))
            have ht := hj i'
            rw [Function.update_of_ne hne, hi'] at ht
            exact Bool.noConfusion ht
      have hS_val : ∀ e ∈ S, v (Function.update z e (!z e)) = 1 := by
        intro e he
        obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 he
        have hv0 : isV0 (Function.update z (finProdFinEquiv (j₀, i₀))
            (!z (finProdFinEquiv (j₀, i₀)))) := by
          intro j
          by_cases hjj : j = j₀
          · subst hjj
            refine ⟨i₀, by simp [hj₀_all i₀], fun i hi => ?_⟩
            dsimp only at hi
            by_contra hne
            have hne' : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j, i₀) :=
              fun heq => hne (congrArg Prod.snd (finProdFinEquiv.injective heq))
            rw [Function.update_of_ne hne', hj₀_all i] at hi
            exact Bool.noConfusion hi
          · obtain ⟨i', hi', huniq⟩ := hj₀_rest j hjj
            refine ⟨i', ?_, fun i hi => ?_⟩
            · dsimp only
              have hne : finProdFinEquiv (j, i') ≠ finProdFinEquiv (j₀, i₀) :=
                fun heq => hjj (congrArg Prod.fst (finProdFinEquiv.injective heq))
              rw [Function.update_of_ne hne]; exact hi'
            · dsimp only at hi
              have hne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j₀, i₀) :=
                fun heq => hjj (congrArg Prod.fst (finProdFinEquiv.injective heq))
              rw [Function.update_of_ne hne] at hi
              exact huniq i hi
        simp [v, hv0]
      calc (k : ℝ) = (S.card : ℝ) := by rw [hS_card]
        _ = ∑ e ∈ S, (1 : ℝ) := by simp
        _ = ∑ e ∈ S, v (Function.update z e (!z e)) :=
            Finset.sum_congr rfl fun e he => (hS_val e he).symm
        _ ≤ ∑ e ∈ BitString.sensitiveCoords (tribesFn k k) z, v (Function.update z e (!z e)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun e _ _ => hv_nn _
  · have hvz : v z = 0 := by simp [v, hz]
    rw [hvz, mul_zero]
    exact Finset.sum_nonneg fun e _ => hv_nn _

/-- **Theorem 16**: `CG^pub(Tribes_{k,k}) ≤ e² · k` (`O(√n)` for `n = k²`). -/
theorem tribesFn_publicCG_le {k : ℕ} (hk : 1 ≤ k) :
    publicCG (ofTotal (tribesFn k k)) ≤ Real.exp 2 * (k : ℝ) := by
  calc publicCG (ofTotal (tribesFn k k))
      ≤ Real.exp 2 * (certificateComplexity (tribesFn k k) : ℝ) :=
        publicCG_le_exp_sq_mul_certificateComplexity (tribesFn k k) (tribesFn_ne_const hk hk)
    _ ≤ Real.exp 2 * (k : ℝ) := by
        gcongr
        exact_mod_cast certificateComplexity_tribesFn_le

/-- **Corollary 28**: While `CG^ns(OR_k) = CG^pub(OR_k) = CG(OR_k) = k`, for
`Tribes_{k,k} = OR_k ∘ AND_k` we have `k ≤ CG^ns(Tribes_{k,k}) ≤ CG^pub(Tribes_{k,k}) ≤ e² · k`
and `CG(Tribes_{k,k}) = k²`. -/
theorem tribesFn_cg_bounds {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ nonSignalingCG (ofTotal (tribesFn k k)) ∧
    nonSignalingCG (ofTotal (tribesFn k k)) ≤ publicCG (ofTotal (tribesFn k k)) ∧
    publicCG (ofTotal (tribesFn k k)) ≤ Real.exp 2 * (k : ℝ) ∧
    privateCG (ofTotal (tribesFn k k)) = (k : ℝ) ^ 2 := by
  have hnc := isNonconstant_tribesFn hk hk
  have hne := tribesFn_ne_const hk hk
  have hns_ge : (k : ℝ) ≤ nonSignalingCG (ofTotal (tribesFn k k)) := by
    calc (k : ℝ) ≤ (BitString.sensitivity (tribesFn k k) : ℝ) :=
          Nat.cast_le.2 (sensitivity_tribesFn_ge hk)
      _ ≤ fractionalCertificate (ofTotal (tribesFn k k)) :=
          sensitivity_le_fractionalCertificate (tribesFn k k) hne
      _ ≤ nonSignalingCG (ofTotal (tribesFn k k)) :=
          fractionalCertificate_le_nonSignalingCG hnc
  have hpriv_le : privateCG (ofTotal (tribesFn k k)) ≤ (k : ℝ) ^ 2 := by
    calc privateCG (ofTotal (tribesFn k k))
        ≤ (certificateComplexityZero (tribesFn k k) : ℝ) *
          (certificateComplexityOne (tribesFn k k) : ℝ) :=
          privateCG_le_certZero_mul_certOne (tribesFn k k) hne
      _ ≤ (k : ℝ) * (k : ℝ) := by
          gcongr
          · exact_mod_cast certificateComplexityZero_tribesFn_le
          · exact_mod_cast certificateComplexityOne_tribesFn_le
      _ = (k : ℝ) ^ 2 := (sq _).symm
  have hpriv_ge : (k : ℝ) ^ 2 ≤ privateCG (ofTotal (tribesFn k k)) := by
    have hsp : HasSensitivePair (ofTotal (tribesFn k k)) := by
      rw [hasSensitivePair_iff_partialSensitivity_pos, partialSensitivity_ofTotal]
      have := sensitivity_tribesFn_ge hk
      omega
    have hlam : (k : ℝ) ≤ partialSpectralSensitivity (ofTotal (tribesFn k k)) := by
      rw [partialSpectralSensitivity_ofTotal]
      exact tribesFn_spectralSensitivity_ge hk
    calc (k : ℝ) ^ 2
        ≤ (partialSpectralSensitivity (ofTotal (tribesFn k k))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hlam 2
      _ = singleBitPrivateCG (ofTotal (tribesFn k k)) :=
          (singleBitPrivateCG_eq_spectralSensitivity_sq hsp).symm
      _ ≤ privateCG (ofTotal (tribesFn k k)) :=
          singleBitPrivateCG_le_privateCG hsp
  exact ⟨hns_ge, nonSignalingCG_le_publicCG hnc, tribesFn_publicCG_le hk,
    le_antisymm hpriv_le hpriv_ge⟩

/-! ## Section 3: Corollary 29 — Gilbert–Varshamov Code and `C⁰ · C¹ = Ω(CG^{3/2})` -/

private def xorVec {m : ℕ} (u v : BitString m) : BitString m :=
  fun i => xor (u i) (v i)


private def hammingWeight {m : ℕ} (u : BitString m) : ℕ :=
  (Finset.univ.filter fun i : Fin m => u i = true).card

private def hammingDistBit {m : ℕ} (u v : BitString m) : ℕ :=
  (Finset.univ.filter fun i : Fin m => u i ≠ v i).card

private theorem xorVec_comm {m : ℕ} (u v : BitString m) : xorVec u v = xorVec v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

private theorem xorVec_assoc {m : ℕ} (u v w : BitString m) :
    xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

private theorem xorVec_self {m : ℕ} (u : BitString m) : xorVec u u = (fun _ => false) := by
  funext i; simp [xorVec]

private theorem xorVec_zero {m : ℕ} (u : BitString m) : xorVec u (fun _ => false) = u := by
  funext i; simp [xorVec]

private theorem xorVec_injective {m : ℕ} (v : BitString m) :
    Function.Injective (xorVec v) := fun a b h => by
  have := congrArg (xorVec v) h
  simpa [← xorVec_assoc, xorVec_self, xorVec_comm (fun _ => false), xorVec_zero] using this

private theorem hammingDistBit_eq_weight_xor {m : ℕ} (u v : BitString m) :
    hammingDistBit u v = hammingWeight (xorVec u v) := by
  unfold hammingDistBit hammingWeight xorVec
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases u i <;> cases v i <;> simp

private theorem hammingDistBit_triangle {m : ℕ} (u v w : BitString m) :
    hammingDistBit u w ≤ hammingDistBit u v + hammingDistBit v w := by
  unfold hammingDistBit
  have hsub : (Finset.univ.filter fun i : Fin m => u i ≠ w i) ⊆
      (Finset.univ.filter fun i : Fin m => u i ≠ v i) ∪
      (Finset.univ.filter fun i : Fin m => v i ≠ w i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases h : u i = v i
    · right; intro hvw; exact hi (h.trans hvw)
    · left; exact h
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem card_hammingBall_lt {m d : ℕ} (c : BitString m) :
    (Finset.univ.filter fun z : BitString m => hammingDistBit c z < d).card =
      ∑ r ∈ Finset.range d, Nat.choose m r := by
  let e : BitString m ≃ Finset (Fin m) :=
    { toFun := fun z => Finset.univ.filter fun i => c i ≠ z i
      invFun := fun S i => if i ∈ S then !c i else c i
      left_inv := fun z => by
        funext i
        by_cases h : c i = z i
        · simp [h]
        · have hz : z i = !c i := by cases hc : c i <;> cases hzi : z i <;> simp_all
          simp [hz]
      right_inv := fun S => by
        ext i
        by_cases h : i ∈ S <;> simp [h] }
  have hcard1 : (Finset.univ.filter fun z : BitString m => hammingDistBit c z < d).card =
      (Finset.univ.filter fun S : Finset (Fin m) => S.card < d).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro S hS
      refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      simpa [hammingDistBit, e] using hS
  rw [hcard1]
  have hpart : (Finset.univ.filter fun S : Finset (Fin m) => S.card < d) =
      (Finset.range d).biUnion (fun r => Finset.powersetCard r (Finset.univ : Finset (Fin m))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨r, hr, hcard⟩ => hcard ▸ hr⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.1 h1).2
    have c2 := (Finset.mem_powersetCard.1 h2).2
    exact hne (c1.symm.trans c2)

private theorem sum_choose_lt_le {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    (∑ r ∈ Finset.range d, (Nat.choose m r : ℝ)) ≤
      (9 : ℝ) ^ (d - 1) * ((10 : ℝ) / 9) ^ m := by
  have hmul : (1 / 9 : ℝ) ^ (d - 1) * ∑ r ∈ Finset.range d, (Nat.choose m r : ℝ) ≤
      ((10 : ℝ) / 9) ^ m := by
    rw [Finset.mul_sum]
    have hbinom : ((10 : ℝ) / 9) ^ m =
        ∑ r ∈ Finset.range (m + 1), (1 / 9 : ℝ) ^ r * (Nat.choose m r : ℝ) := by
      have h10 : ((10 : ℝ) / 9) = 1 / 9 + 1 := by norm_num
      rw [h10, add_pow]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hbinom]
    calc ∑ r ∈ Finset.range d, (1 / 9 : ℝ) ^ (d - 1) * (Nat.choose m r : ℝ)
        ≤ ∑ r ∈ Finset.range d, (1 / 9 : ℝ) ^ r * (Nat.choose m r : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : r ≤ d - 1 := by
            have := Finset.mem_range.1 hr; omega
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr') (Nat.cast_nonneg _)
      _ ≤ ∑ r ∈ Finset.range (m + 1), (1 / 9 : ℝ) ^ r * (Nat.choose m r : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => by positivity
          exact Finset.range_mono (by omega)
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ (d - 1) := by positivity
  calc ∑ r ∈ Finset.range d, (Nat.choose m r : ℝ)
      = (9 : ℝ) ^ (d - 1) *
          ((1 / 9 : ℝ) ^ (d - 1) * ∑ r ∈ Finset.range d, (Nat.choose m r : ℝ)) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (9 : ℝ) ^ (d - 1) * ((10 : ℝ) / 9) ^ m :=
        mul_le_mul_of_nonneg_left hmul h9pos.le

/-- Gilbert–Varshamov linear binary code: for every `m ≥ 10` with `k = m / 10`, there exists a
linear subspace `C ⊆ {0,1}^m` (closed under bitwise XOR) of size `2^k` whose nonzero codewords all
have Hamming weight at least `k`. -/
private theorem exists_gilbert_varshamov_code {m : ℕ} (hm : 10 ≤ m) :
    ∃ C : Finset (BitString m),
      (fun _ => false) ∈ C ∧
      (∀ u ∈ C, ∀ v ∈ C, xorVec u v ∈ C) ∧
      C.card = 2 ^ (m / 10) ∧
      ∀ u ∈ C, u ≠ (fun _ => false) → m / 10 ≤ hammingWeight u := by
  set k := m / 10 with hk_def
  have hk_pos : 1 ≤ k := by omega
  have h10k : 10 * k ≤ m := by omega
  have hkm : k ≤ m := by omega
  -- Key volume inequality: `2^(k-1) * ∑_{r < k} C(m, r) < 2^m`.
  have hvol : 2 ^ (k - 1) * ∑ r ∈ Finset.range k, Nat.choose m r < 2 ^ m := by
    have hnat : (18 : ℕ) ^ k * 10 ^ m < 18 * 18 ^ m := by
      have h10 : ((18 : ℕ) ^ k * 10 ^ m) ^ 10 < (18 * 18 ^ m) ^ 10 := by
        have hstep1 : ((18 : ℕ) ^ k * 10 ^ m) ^ 10 ≤ (18 * 10 ^ 10) ^ m := by
          calc ((18 : ℕ) ^ k * 10 ^ m) ^ 10
              = 18 ^ (10 * k) * (10 ^ 10) ^ m := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 10, mul_comm m 10, pow_mul 10 10 m]
            _ ≤ 18 ^ m * (10 ^ 10) ^ m :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h10k)
            _ = (18 * 10 ^ 10) ^ m := (Nat.mul_pow _ _ _).symm
        have hbase : (18 : ℕ) * 10 ^ 10 < 18 ^ 10 := by norm_num
        have hstep2 : (18 * 10 ^ 10) ^ m < (18 ^ 10) ^ m :=
          Nat.pow_lt_pow_left hbase (by omega)
        have hstep3 : (18 ^ 10) ^ m ≤ (18 * 18 ^ m) ^ 10 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 10]
          exact Nat.le_mul_of_pos_left _ (by positivity)
        exact lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstep2 hstep3)
      exact lt_of_pow_lt_pow_left₀ 10 (Nat.zero_le _) h10
    have hreal : ((2 ^ (k - 1) * ∑ r ∈ Finset.range k, Nat.choose m r : ℕ) : ℝ) <
        ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      have hsum := sum_choose_lt_le hk_pos hkm
      have hnatR : ((18 : ℝ) ^ k * (10 : ℝ) ^ m) < 18 * (18 : ℝ) ^ m := by exact_mod_cast hnat
      have h18eq : (2 : ℝ) ^ (k - 1) * (9 : ℝ) ^ (k - 1) * ((10 : ℝ) / 9) ^ m =
          (18 : ℝ) ^ k * (10 : ℝ) ^ m / (18 * (9 : ℝ) ^ m) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk1, pow_succ]
        rw [div_pow]
        have h18p : (18 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1) * (9 : ℝ) ^ (k - 1) := by
          rw [← mul_pow]; norm_num
        rw [h18p]
        have h9ne : (9 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h9ne]
      calc (2 : ℝ) ^ (k - 1) * ∑ r ∈ Finset.range k, (Nat.choose m r : ℝ)
          ≤ (2 : ℝ) ^ (k - 1) * ((9 : ℝ) ^ (k - 1) * ((10 : ℝ) / 9) ^ m) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (18 : ℝ) ^ k * (10 : ℝ) ^ m / (18 * (9 : ℝ) ^ m) := by
            rw [← mul_assoc]; exact h18eq
        _ < (18 * (18 : ℝ) ^ m) / (18 * (9 : ℝ) ^ m) :=
            div_lt_div_of_pos_right hnatR (by positivity)
        _ = (2 : ℝ) ^ m := by
            have h18m : (18 : ℝ) ^ m = (2 : ℝ) ^ m * (9 : ℝ) ^ m := by
              rw [← mul_pow]; norm_num
            rw [h18m]
            have h9ne : (9 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [h9ne]
    exact_mod_cast hreal
  -- Greedy induction up to `r ≤ k`.
  have hbuild : ∀ r ≤ k, ∃ C : Finset (BitString m),
      (fun _ => false) ∈ C ∧
      (∀ u ∈ C, ∀ v ∈ C, xorVec u v ∈ C) ∧
      C.card = 2 ^ r ∧
      ∀ u ∈ C, u ≠ (fun _ => false) → k ≤ hammingWeight u := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨{(fun _ => false)}, Finset.mem_singleton_self _, ?_, by simp, ?_⟩
      · intro u hu v hv
        rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv, xorVec_self]
        exact Finset.mem_singleton_self _
      · intro u hu hne
        exact absurd (Finset.mem_singleton.1 hu) hne
    | succ r ih =>
      intro hrk
      obtain ⟨C, h0C, hxorC, hcardC, hwtC⟩ := ih (by omega)
      let B : Finset (BitString m) :=
        C.biUnion fun c => Finset.univ.filter fun z => hammingDistBit c z < k
      have hB_card : B.card < (Finset.univ : Finset (BitString m)).card := by
        have hB_le : B.card ≤ C.card * ∑ j ∈ Finset.range k, Nat.choose m j := by
          calc B.card
              ≤ ∑ c ∈ C, (Finset.univ.filter fun z : BitString m => hammingDistBit c z < k).card :=
                Finset.card_biUnion_le
            _ = ∑ _c ∈ C, ∑ j ∈ Finset.range k, Nat.choose m j :=
                Finset.sum_congr rfl fun c _ => card_hammingBall_lt c
            _ = C.card * ∑ j ∈ Finset.range k, Nat.choose m j := by
                rw [Finset.sum_const, smul_eq_mul]
        have hpow_le : 2 ^ r ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have huniv_card : (Finset.univ : Finset (BitString m)).card = 2 ^ m := by
          simp [BitString]
        rw [huniv_card]
        calc B.card ≤ 2 ^ r * ∑ j ∈ Finset.range k, Nat.choose m j := by
              rw [hcardC] at hB_le; exact hB_le
          _ ≤ 2 ^ (k - 1) * ∑ j ∈ Finset.range k, Nat.choose m j :=
              Nat.mul_le_mul_right _ hpow_le
          _ < 2 ^ m := hvol
      have hex_v : ∃ v : BitString m, v ∉ B := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (BitString m)) ⊆ B := fun v _ => hall v
        exact (Finset.card_le_card hsub).not_gt hB_card
      obtain ⟨v, hvB⟩ := hex_v
      have hv_far : ∀ c ∈ C, k ≤ hammingDistBit c v := fun c hc => by
        by_contra hlt
        push Not at hlt
        exact hvB (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨Finset.mem_univ v, hlt⟩⟩)
      let C' : Finset (BitString m) := C ∪ C.image (xorVec v)
      have hdisj : Disjoint C (C.image (xorVec v)) := by
        rw [Finset.disjoint_left]
        intro u huC huImg
        obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.1 huImg
        have hvC : v ∈ C := by
          have := hxorC (xorVec v c) huC c hcC
          simpa [xorVec_assoc, xorVec_self, xorVec_zero] using this
        have hdist0 : hammingDistBit v v = 0 := by simp [hammingDistBit]
        have := hv_far v hvC
        omega
      refine ⟨C', Finset.mem_union_left _ h0C, ?_, ?_, ?_⟩
      · intro u hu w hw
        rcases Finset.mem_union.1 hu with huC | huI <;>
        rcases Finset.mem_union.1 hw with hwC | hwI
        · exact Finset.mem_union_left _ (hxorC u huC w hwC)
        · obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.1 hwI
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨xorVec u c, hxorC u huC c hcC, ?_⟩)
          rw [xorVec_comm v (xorVec u c), xorVec_assoc, xorVec_comm c v, ← xorVec_assoc]
        · obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.1 huI
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨xorVec c w, hxorC c hcC w hwC, ?_⟩)
          exact (xorVec_assoc v c w).symm
        · obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.1 huI
          obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.1 hwI
          refine Finset.mem_union_left _ ?_
          have heq : xorVec (xorVec v c₁) (xorVec v c₂) = xorVec c₁ c₂ := by
            rw [xorVec_assoc, ← xorVec_assoc c₁ v c₂, xorVec_comm c₁ v, xorVec_assoc v c₁ c₂,
              ← xorVec_assoc v v, xorVec_self, xorVec_comm (fun _ => false), xorVec_zero]
          rw [heq]; exact hxorC c₁ hc₁ c₂ hc₂
      · rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (xorVec_injective v), hcardC, pow_succ]
        ring
      · intro u hu hne
        rcases Finset.mem_union.1 hu with huC | huI
        · exact hwtC u huC hne
        · obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.1 huI
          rw [xorVec_comm v c, ← hammingDistBit_eq_weight_xor]
          exact hv_far c hcC
  exact hbuild k le_rfl

/-- **Corollary 29** ([24, 21]): For every `m ≥ 20` (`N = m²`), there exists a total nonconstant
Boolean function `f : {0,1}^N → {0,1}` satisfying `N / 15 ≤ C⁰(f) ≤ N`, `C¹(f) = m`,
`m ≤ EC(f) ≤ 31 * m`, and `(1 / (15 * 31³)) · CG(f)^{3/2} ≤ C⁰(f) · C¹(f)`. -/
theorem exists_cert_product_vs_privateCG_gap {m : ℕ} (hm : 20 ≤ m) :
    ∃ f : BooleanFunction (m * m),
      IsNonconstant (ofTotal f) ∧
      ((m * m : ℕ) : ℝ) / 15 ≤ (certificateComplexityZero f : ℝ) ∧
      certificateComplexityZero f ≤ m * m ∧
      certificateComplexityOne f = m ∧
      (m : ℝ) ≤ expectationalCertificate (ofTotal f) ∧
      expectationalCertificate (ofTotal f) ≤ 31 * (m : ℝ) ∧
      (1 / (15 * (31 : ℝ) ^ 3)) * (privateCG (ofTotal f)) ^ ((3 : ℝ) / 2) ≤
        (certificateComplexityZero f : ℝ) * (certificateComplexityOne f : ℝ) := by
  obtain ⟨C, h0C, hxorC, hcardC, hwtC⟩ := exists_gilbert_varshamov_code (by omega : 10 ≤ m)
  set k := m / 10 with hk_def
  have hk2 : 2 ≤ k := by omega
  have h15k : m ≤ 15 * k := by omega
  have hex_c₀ : ∃ c₀ ∈ C, c₀ ≠ (fun _ => false) := by
    by_contra hall
    push Not at hall
    have hsub : C ⊆ {(fun _ => false)} := fun u hu => Finset.mem_singleton.2 (hall u hu)
    have hle := Finset.card_le_card hsub
    rw [hcardC, Finset.card_singleton] at hle
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    omega
  obtain ⟨c₀, hc₀C, hc₀_ne⟩ := hex_c₀
  -- Inner function `g(z) = 1 ↔ z ∈ C ∧ z ≠ 0`, and outer `f = OR_m ∘ g`.
  let g : BooleanFunction m := fun z => decide (z ∈ C ∧ z ≠ (fun _ => false))
  let block (x : BitString (m * m)) (j : Fin m) : BitString m :=
    fun i => x (finProdFinEquiv (j, i))
  let f : BooleanFunction (m * m) := fun x => decide (∃ j : Fin m, g (block x j) = true)
  have hg_iff : ∀ z, g z = true ↔ z ∈ C ∧ z ≠ (fun _ => false) := fun z => by simp [g]
  have hf_iff : ∀ x, f x = true ↔ ∃ j : Fin m, g (block x j) = true := fun x => by simp [f]
  have hg0 : g (fun _ => false) = false := by simp [g]
  have hf0 : f (fun _ => false) = false := by
    cases h : f (fun _ => false) with
    | false => rfl
    | true =>
      obtain ⟨j, hj⟩ := (hf_iff (fun _ => false)).1 h
      have hb : block (fun _ => false) j = (fun _ => false) := rfl
      rw [hb, hg0] at hj; exact Bool.noConfusion hj
  let y₀ : BitString (m * m) := fun e =>
    if (finProdFinEquiv.symm e).1 = ⟨0, by omega⟩ then c₀ (finProdFinEquiv.symm e).2 else false
  have hy₀_apply : ∀ j i : Fin m,
      y₀ (finProdFinEquiv (j, i)) = if j = ⟨0, by omega⟩ then c₀ i else false := fun j i => by
    simp only [y₀, Equiv.symm_apply_apply]
  have hy₀_block0 : block y₀ ⟨0, by omega⟩ = c₀ := by
    funext i; dsimp only [block]; rw [hy₀_apply]; simp
  have hy₀_block_ne : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → block y₀ j = (fun _ => false) := by
    intro j hj; funext i; dsimp only [block]; rw [hy₀_apply]; simp [hj]
  have hf1 : f y₀ = true := by
    rw [hf_iff]
    exact ⟨⟨0, by omega⟩, by rw [hy₀_block0, hg_iff]; exact ⟨hc₀C, hc₀_ne⟩⟩
  have hnc : IsNonconstant (ofTotal f) :=
    ⟨⟨fun _ => false, by simp [hf0]⟩, ⟨y₀, by simp [hf1]⟩⟩
  have hne : ∃ x y, f x ≠ f y := ⟨fun _ => false, y₀, by rw [hf0, hf1]; decide⟩
  -- 1. Lower bound on `C⁰(g; 0)`: every 0-certificate of `g` at `0` has size `≥ k`.
  have hg_cert0 : ∀ S : Finset (Fin m), IsCertificate g (fun _ => false) S → k ≤ S.card := by
    intro S hS
    by_contra hlt
    push Not at hlt
    let proj : BitString m → (S → Bool) := fun z i => z i.1
    have hcard_lt : (Finset.univ : Finset (S → Bool)).card < C.card := by
      rw [hcardC]
      have : (Finset.univ : Finset (S → Bool)).card = 2 ^ S.card := by
        simp [Fintype.card_pi]
      rw [this]
      exact Nat.pow_lt_pow_right (by norm_num) hlt
    obtain ⟨u, huC, v, hvC, huv, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun z _ => Finset.mem_univ (proj z))
    let w := xorVec u v
    have hwC : w ∈ C := hxorC u huC v hvC
    have hw_ne : w ≠ (fun _ => false) := by
      intro h0
      apply huv
      funext i
      have hi := congrFun h0 i
      dsimp only [w, xorVec] at hi
      cases hui : u i <;> cases hvi : v i <;> simp_all
    have hw_ag : ∀ i ∈ S, w i = (fun _ => false) i := fun i hi => by
      have hpi : u i = v i := congrFun heq ⟨i, hi⟩
      simp [w, xorVec, hpi]
    have hgw := hS w hw_ag
    have hgw1 : g w = true := (hg_iff w).2 ⟨hwC, hw_ne⟩
    rw [hgw1, hg0] at hgw; exact Bool.noConfusion hgw
  -- 2. `m * k ≤ C⁰(f)` and `C⁰(f) ≤ m * m`.
  have hC0_ge : m * k ≤ certificateComplexityZero f := by
    have hAt : m * k ≤ certificateComplexityAt f (fun _ => false) := by
      obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq f (fun _ => false)
      rw [← hSc]
      let Sj (j : Fin m) : Finset (Fin m) :=
        Finset.univ.filter fun i => finProdFinEquiv (j, i) ∈ S
      have hSj_cert : ∀ j : Fin m, IsCertificate g (fun _ => false) (Sj j) := by
        intro j z hz
        let x' : BitString (m * m) := fun e =>
          if (finProdFinEquiv.symm e).1 = j then z (finProdFinEquiv.symm e).2 else false
        have hx'_apply : ∀ j' i' : Fin m,
            x' (finProdFinEquiv (j', i')) = if j' = j then z i' else false := fun j' i' => by
          simp only [x', Equiv.symm_apply_apply]
        have hx'_ag : ∀ e ∈ S, x' e = (fun _ : Fin (m * m) => false) e := by
          intro e he
          obtain ⟨⟨j', i'⟩, rfl⟩ : ∃ p, finProdFinEquiv p = e :=
            ⟨finProdFinEquiv.symm e, finProdFinEquiv.apply_symm_apply e⟩
          rw [hx'_apply]
          by_cases hjj : j' = j
          · subst hjj
            have hi' : i' ∈ Sj j' := Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
            simpa using hz i' hi'
          · simp [hjj]
        have hfx' : f x' = false := (hS x' hx'_ag).trans hf0
        rw [hg0]
        cases hgz : g z with
        | false => rfl
        | true =>
          have hft : f x' = true := by
            rw [hf_iff]
            refine ⟨j, ?_⟩
            have : block x' j = z := by
              funext i; dsimp only [block]; rw [hx'_apply]; simp
            rwa [this]
          rw [hft] at hfx'; exact Bool.noConfusion hfx'
      have hcard_sum : ∑ j : Fin m, (Sj j).card = S.card := by
        have hbi : S = Finset.univ.biUnion fun j : Fin m =>
            (Sj j).image fun i => finProdFinEquiv (j, i) := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Sj,
            Finset.mem_filter]
          constructor
          · intro he
            refine ⟨(finProdFinEquiv.symm e).1, (finProdFinEquiv.symm e).2, ?_,
              finProdFinEquiv.apply_symm_apply e⟩
            rwa [finProdFinEquiv.apply_symm_apply e]
          · rintro ⟨j, i, hi, rfl⟩; exact hi
        conv_rhs => rw [hbi]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          exact (Finset.card_image_of_injective _ fun a b hab =>
            congrArg Prod.snd (finProdFinEquiv.injective hab)).symm
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e h1 h2
          obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨i₂, -, heq⟩ := Finset.mem_image.1 h2
          exact hne (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
      calc m * k = ∑ _j : Fin m, k := by simp
        _ ≤ ∑ j : Fin m, (Sj j).card := Finset.sum_le_sum fun j _ => hg_cert0 (Sj j) (hSj_cert j)
        _ = S.card := hcard_sum
    exact hAt.trans (certificateComplexityAt_le_certificateComplexityFor hf0)
  have hC0_le : certificateComplexityZero f ≤ m * m := by
    refine Finset.sup_le fun x _ => ?_
    obtain ⟨S, -, hSc⟩ := exists_isCertificate_card_eq f x
    rw [← hSc]; exact (Finset.card_le_univ S).trans (by simp)
  -- 3. `sensitivity f ≥ m` (at `y₀`, all `m` coordinates in block 0 are sensitive) and `C¹(f) = m`.
  have hsens_y₀ : ∀ i : Fin m,
      BitString.IsSensitiveCoord f y₀ (finProdFinEquiv (⟨0, by omega⟩, i)) := by
    intro i
    change f (Function.update y₀ (finProdFinEquiv (⟨0, by omega⟩, i))
      (!y₀ (finProdFinEquiv (⟨0, by omega⟩, i)))) ≠ f y₀
    rw [hf1]
    let y' := Function.update y₀ (finProdFinEquiv (⟨0, by omega⟩, i))
      (!y₀ (finProdFinEquiv (⟨0, by omega⟩, i)))
    cases h : f y' with
    | false => decide
    | true =>
      obtain ⟨j, hj⟩ := (hf_iff y').1 h
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0
        have hbC : block y' ⟨0, by omega⟩ ∈ C := ((hg_iff _).1 hj).1
        have hne_c₀ : block y' ⟨0, by omega⟩ ≠ c₀ := by
          intro heq
          have hi := congrFun heq i
          dsimp only [block, y'] at hi
          rw [Function.update_self, hy₀_apply] at hi
          simp only [↓reduceIte] at hi
          cases hc : c₀ i <;> simp [hc] at hi
        have hxor_ne : xorVec (block y' ⟨0, by omega⟩) c₀ ≠ (fun _ => false) := by
          intro h0; apply hne_c₀; funext i'
          have := congrFun h0 i'
          cases ha : block y' ⟨0, by omega⟩ i' <;> cases hb : c₀ i' <;>
            simp_all [xorVec]
        have hdist_ge : k ≤ hammingDistBit (block y' ⟨0, by omega⟩) c₀ := by
          rw [hammingDistBit_eq_weight_xor]
          exact hwtC _ (hxorC _ hbC c₀ hc₀C) hxor_ne
        have hdist_le : hammingDistBit (block y' ⟨0, by omega⟩) c₀ ≤ 1 := by
          have hsub : (Finset.univ.filter fun i' : Fin m =>
              block y' ⟨0, by omega⟩ i' ≠ c₀ i') ⊆ {i} := by
            intro i' hi'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi' ⊢
            by_contra hnei
            have hne' : finProdFinEquiv ((⟨0, by omega⟩ : Fin m), i') ≠
                finProdFinEquiv ((⟨0, by omega⟩ : Fin m), i) :=
              fun heq => hnei (congrArg Prod.snd (finProdFinEquiv.injective heq))
            apply hi'
            dsimp only [block, y']
            rw [Function.update_of_ne hne', hy₀_apply]
            simp
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      · have hb : block y' j = (fun _ => false) := by
          funext i'
          have hne' : finProdFinEquiv (j, i') ≠ finProdFinEquiv (⟨0, by omega⟩, i) :=
            fun heq => hj0 (congrArg Prod.fst (finProdFinEquiv.injective heq))
          dsimp only [block, y']
          rw [Function.update_of_ne hne', hy₀_apply]
          simp [hj0]
        rw [hb, hg0] at hj; exact Bool.noConfusion hj
  have hsens_ge : m ≤ BitString.sensitivity f := by
    have hsub : (Finset.univ.image fun i : Fin m => finProdFinEquiv (⟨0, by omega⟩, i)) ⊆
        BitString.sensitiveCoords f y₀ := by
      intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsens_y₀ i⟩
    have hcard : m ≤ (BitString.sensitiveCoords f y₀).card := by
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ = (Finset.univ.image fun i : Fin m => finProdFinEquiv (⟨0, by omega⟩, i)).card :=
            (Finset.card_image_of_injective _ fun a b hab =>
              congrArg Prod.snd (finProdFinEquiv.injective hab)).symm
        _ ≤ (BitString.sensitiveCoords f y₀).card := Finset.card_le_card hsub
    exact hcard.trans (Finset.le_sup (f := BitString.sensitivityAt f) (Finset.mem_univ y₀))
  have hC1_eq : certificateComplexityOne f = m := by
    apply le_antisymm
    · refine Finset.sup_le fun y hy => ?_
      have hy1 : f y = true := (Finset.mem_filter.1 hy).2
      obtain ⟨j₀, hj₀⟩ := (hf_iff y).1 hy1
      let S : Finset (Fin (m * m)) := Finset.univ.image fun i : Fin m => finProdFinEquiv (j₀, i)
      have hcert : IsCertificate f y S := by
        intro z hz
        rw [hy1, hf_iff]
        refine ⟨j₀, ?_⟩
        have hb : block z j₀ = block y j₀ := by
          funext i; exact hz _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
        rwa [hb]
      exact (certificateComplexityAt_le hcert).trans (Finset.card_image_le.trans (by simp))
    · have hAt : m ≤ certificateComplexityAt f y₀ := by
        obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq f y₀
        rw [← hSc]
        have hsub : (Finset.univ.image fun i : Fin m =>
            finProdFinEquiv (⟨0, by omega⟩, i)) ⊆ S := by
          intro e he
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
          by_contra hnot
          let y' := Function.update y₀ (finProdFinEquiv (⟨0, by omega⟩, i))
            (!y₀ (finProdFinEquiv (⟨0, by omega⟩, i)))
          have hag : ∀ e' ∈ S, y' e' = y₀ e' := fun e' he' =>
            Function.update_of_ne (by rintro rfl; exact hnot he') _ _
          exact hsens_y₀ i (hS y' hag)
        calc m = (Finset.univ.image fun i : Fin m => finProdFinEquiv (⟨0, by omega⟩, i)).card := by
              rw [Finset.card_image_of_injective _ fun a b hab =>
                congrArg Prod.snd (finProdFinEquiv.injective hab)]; simp
          _ ≤ S.card := Finset.card_le_card hsub
      exact hAt.trans (certificateComplexityAt_le_certificateComplexityFor hf1)
  -- 4. Fractional 0-certificate of `g`: `≤ 31` for every 0-input of `g`, hence `FC⁰(f) ≤ 31 * m`.
  have hfc0_g : ∀ x : BitString m, g x = false →
      ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : Fin m, w i ≤ 31) ∧
        ∀ y : BitString m, g y = true → 1 ≤ ∑ i : Fin m, if x i ≠ y i then w i else 0 := by
    intro x hx0
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h2mk : 2 * (m : ℝ) / (k : ℝ) ≤ 30 := by
      rw [div_le_iff₀ hk_pos]
      have : (m : ℝ) ≤ 15 * (k : ℝ) := by exact_mod_cast h15k
      linarith
    by_cases hclose : ∃ y₀ : BitString m, g y₀ = true ∧ 2 * hammingDistBit x y₀ < k
    · obtain ⟨y₀, hy₀1, hy₀_close⟩ := hclose
      have hne_xy : x ≠ y₀ := fun h => by rw [h, hy₀1] at hx0; exact Bool.noConfusion hx0
      have hex_i : ∃ i₀ : Fin m, x i₀ ≠ y₀ i₀ := by
        by_contra hall; push Not at hall; exact hne_xy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      let w : Fin m → ℝ := fun i => (if i = i₀ then (1 : ℝ) else 0) + 2 / (k : ℝ)
      have hw_nn : ∀ i, 0 ≤ w i := fun i => by dsimp only [w]; split_ifs <;> positivity
      refine ⟨w, hw_nn, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀ (fun _ => (1 : ℝ))]
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have : (m : ℝ) * (2 / (k : ℝ)) = 2 * (m : ℝ) / (k : ℝ) := by ring
        linarith
      · intro y hy1
        by_cases hyy : y = y₀
        · subst hyy
          have hle : w i₀ ≤ ∑ i : Fin m, if x i ≠ y i then w i else 0 := by
            have h1 := Finset.single_le_sum (f := fun i : Fin m => if x i ≠ y i then w i else 0)
              (fun i _ => by split_ifs <;> [exact hw_nn i; exact le_rfl])
              (Finset.mem_univ i₀)
            rwa [ite_eq_left hi₀] at h1
          have hw1 : 1 ≤ w i₀ := by
            dsimp only [w]; rw [ite_eq_left rfl]
            linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk_pos.le]
          linarith
        · have hdist_ge : k ≤ 2 * hammingDistBit x y := by
            have hyC : y ∈ C := ((hg_iff y).1 hy1).1
            have hy₀C : y₀ ∈ C := ((hg_iff y₀).1 hy₀1).1
            have hxor_ne : xorVec y y₀ ≠ (fun _ => false) := by
              intro h0; apply hyy; funext i
              have hi := congrFun h0 i
              dsimp only [xorVec] at hi
              cases ha : y i <;> cases hb : y₀ i <;> simp_all
            have hd_yy₀ : k ≤ hammingDistBit y y₀ := by
              rw [hammingDistBit_eq_weight_xor]
              exact hwtC _ (hxorC y hyC y₀ hy₀C) hxor_ne
            have htri := hammingDistBit_triangle y x y₀
            have hsym : hammingDistBit y x = hammingDistBit x y := by
              unfold hammingDistBit; congr 1; ext i; simp [ne_comm]
            omega
          calc (1 : ℝ) ≤ (hammingDistBit x y : ℝ) * (2 / (k : ℝ)) := by
                rw [mul_div_assoc', one_le_div hk_pos]
                have : (k : ℝ) ≤ 2 * (hammingDistBit x y : ℝ) := by exact_mod_cast hdist_ge
                linarith
            _ = ∑ i : Fin m, if x i ≠ y i then (2 / (k : ℝ)) else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
            _ ≤ ∑ i : Fin m, if x i ≠ y i then w i else 0 := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs with h
                · dsimp only [w]; split_ifs <;> linarith
                · exact le_rfl
    · push Not at hclose
      let w : Fin m → ℝ := fun _ => 2 / (k : ℝ)
      refine ⟨w, fun _ => by positivity, ?_, ?_⟩
      · simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : (m : ℝ) * (2 / (k : ℝ)) = 2 * (m : ℝ) / (k : ℝ) := by ring
        linarith
      · intro y hy1
        have hdist_ge : k ≤ 2 * hammingDistBit x y := hclose y hy1
        calc (1 : ℝ) ≤ (hammingDistBit x y : ℝ) * (2 / (k : ℝ)) := by
              rw [mul_div_assoc', one_le_div hk_pos]
              have : (k : ℝ) ≤ 2 * (hammingDistBit x y : ℝ) := by exact_mod_cast hdist_ge
              linarith
          _ = ∑ i : Fin m, if x i ≠ y i then w i else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have hfc0_f : fractionalCertificateZero (ofTotal f) ≤ 31 * (m : ℝ) := by
    rw [fractionalCertificateZero_eq_sInf]
    have hbdd : BddBelow {M : ℝ | ∃ v : ZeroInputs (ofTotal f) → Fin (m * m) → ℝ,
        (∀ x : ZeroInputs (ofTotal f), IsFractionalCertAt (ofTotal f) (zeroToDefined x) (v x)) ∧
        ∀ x : ZeroInputs (ofTotal f), ∑ i : Fin (m * m), v x i ≤ M} := by
      refine ⟨0, ?_⟩
      rintro M ⟨v, hv, hM⟩
      have hx₀ : ZeroInputs (ofTotal f) := ⟨fun _ => false, by simp [hf0]⟩
      exact (Finset.sum_nonneg fun i _ => (hv hx₀).1 i).trans (hM hx₀)
    refine csInf_le hbdd ?_
    have hex_w : ∀ x : ZeroInputs (ofTotal f),
        ∃ W : Fin (m * m) → ℝ, IsFractionalCertAt (ofTotal f) (zeroToDefined x) W ∧
          ∑ e : Fin (m * m), W e ≤ 31 * (m : ℝ) := by
      intro x
      have hx0 : f x.1 = false := Option.some.inj x.2
      have hblock0 : ∀ j : Fin m, g (block x.1 j) = false := fun j => by
        cases h : g (block x.1 j) with
        | false => rfl
        | true =>
          have hft : f x.1 = true := (hf_iff x.1).2 ⟨j, h⟩
          rw [hft] at hx0; exact Bool.noConfusion hx0
      choose w hw_nn hw_sum hw_cov using fun j => hfc0_g (block x.1 j) (hblock0 j)
      let W : Fin (m * m) → ℝ := fun e =>
        w (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2
      refine ⟨W, ⟨fun e => hw_nn _ _, fun z' hz' => ?_⟩, ?_⟩
      · have hz'1 : f z'.1 = true := by
          cases hfz : f z'.1 with
          | true => rfl
          | false =>
            exfalso; apply hz'
            change (ofTotal f) x.1 = (ofTotal f) z'.1
            simp [hx0, hfz]
        obtain ⟨j₀, hj₀⟩ := (hf_iff z'.1).1 hz'1
        have hsum_eq : ∑ e : Fin (m * m), (if x.1 e ≠ z'.1 e then W e else 0) =
            ∑ j : Fin m, ∑ i : Fin m,
              if block x.1 j i ≠ block z'.1 j i then w j i else 0 := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          simp only [W, Equiv.symm_apply_apply, block]
        change 1 ≤ ∑ e : Fin (m * m), if x.1 e ≠ z'.1 e then W e else 0
        rw [hsum_eq]
        calc (1 : ℝ)
            ≤ ∑ i : Fin m, if block x.1 j₀ i ≠ block z'.1 j₀ i then w j₀ i else 0 :=
              hw_cov j₀ (block z'.1 j₀) hj₀
          _ ≤ ∑ j : Fin m, ∑ i : Fin m,
              if block x.1 j i ≠ block z'.1 j i then w j i else 0 :=
              Finset.single_le_sum
                (f := fun j : Fin m =>
                  ∑ i : Fin m, if block x.1 j i ≠ block z'.1 j i then w j i else 0)
                (fun j _ => Finset.sum_nonneg fun i _ => by
                  split_ifs <;> [exact hw_nn j i; exact le_rfl]) (Finset.mem_univ j₀)
      · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        calc ∑ j : Fin m, ∑ i : Fin m, W (finProdFinEquiv (j, i))
            = ∑ j : Fin m, ∑ i : Fin m, w j i := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              simp only [W, Equiv.symm_apply_apply]
          _ ≤ ∑ _j : Fin m, (31 : ℝ) := Finset.sum_le_sum fun j _ => hw_sum j
          _ = 31 * (m : ℝ) := by simp [mul_comm]
    choose v hv_cert hv_sum using hex_w
    exact ⟨v, hv_cert, hv_sum⟩
  -- 5. Combine bounds on `EC(f)` and `CG(f)`.
  have hEC_ge : (m : ℝ) ≤ expectationalCertificate (ofTotal f) := by
    calc (m : ℝ) ≤ (BitString.sensitivity f : ℝ) := Nat.cast_le.2 hsens_ge
      _ ≤ fractionalCertificate (ofTotal f) := sensitivity_le_fractionalCertificate f hne
      _ ≤ expectationalCertificate (ofTotal f) :=
          fractionalCertificate_le_expectationalCertificate hnc
  have hEC_le : expectationalCertificate (ofTotal f) ≤ 31 * (m : ℝ) := by
    calc expectationalCertificate (ofTotal f)
        ≤ max (fractionalCertificateZero (ofTotal f)) (certificateComplexityOne f : ℝ) :=
          expectationalCertificate_le_max_fcZero_certOne f hne
      _ ≤ max (31 * (m : ℝ)) (m : ℝ) := by
          gcongr; rw [hC1_eq]
      _ = 31 * (m : ℝ) := max_eq_left (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hCG_le : privateCG (ofTotal f) ≤ (31 * (m : ℝ)) ^ 2 := by
    calc privateCG (ofTotal f)
        ≤ (expectationalCertificate (ofTotal f)) ^ 2 :=
          privateCG_le_expectationalCertificate_sq hnc
      _ ≤ (31 * (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hEC_le 2
  have hCG_nn : 0 ≤ privateCG (ofTotal f) :=
    (le_trans zero_le_one (one_le_nonSignalingCG hnc)).trans
      ((nonSignalingCG_le_publicCG hnc).trans (publicCG_le_privateCG hnc))
  have hCG_rpow : (privateCG (ofTotal f)) ^ ((3 : ℝ) / 2) ≤ (31 * (m : ℝ)) ^ 3 := by
    calc (privateCG (ofTotal f)) ^ ((3 : ℝ) / 2)
        ≤ ((31 * (m : ℝ)) ^ 2) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hCG_nn hCG_le (by norm_num)
      _ = ((31 * (m : ℝ)) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by rw [Real.rpow_two]
      _ = (31 * (m : ℝ)) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) :=
          (Real.rpow_mul (by positivity) _ _).symm
      _ = (31 * (m : ℝ)) ^ (3 : ℝ) := by norm_num
      _ = (31 * (m : ℝ)) ^ 3 := Real.rpow_natCast _ 3
  have hC0_real : ((m * m : ℕ) : ℝ) / 15 ≤ (certificateComplexityZero f : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 15)]
    have h1 : m * m ≤ (m * k) * 15 := by
      calc m * m ≤ m * (15 * k) := Nat.mul_le_mul_left m h15k
        _ = (m * k) * 15 := by ring
    have h2 : m * m ≤ certificateComplexityZero f * 15 :=
      h1.trans (Nat.mul_le_mul_right 15 hC0_ge)
    exact_mod_cast h2
  have hgap : (1 / (15 * (31 : ℝ) ^ 3)) * (privateCG (ofTotal f)) ^ ((3 : ℝ) / 2) ≤
      (certificateComplexityZero f : ℝ) * (certificateComplexityOne f : ℝ) := by
    have h1 : (1 / (15 * (31 : ℝ) ^ 3)) * (privateCG (ofTotal f)) ^ ((3 : ℝ) / 2) ≤
        ((m : ℝ) ^ 3) / 15 := by
      calc (1 / (15 * (31 : ℝ) ^ 3)) * (privateCG (ofTotal f)) ^ ((3 : ℝ) / 2)
          ≤ (1 / (15 * (31 : ℝ) ^ 3)) * (31 * (m : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left hCG_rpow (by positivity)
        _ = (m : ℝ) ^ 3 / 15 := by ring
    have h2 : (m : ℝ) ^ 3 / 15 ≤
        (certificateComplexityZero f : ℝ) * (certificateComplexityOne f : ℝ) := by
      rw [hC1_eq]
      calc (m : ℝ) ^ 3 / 15
          = (((m * m : ℕ) : ℝ) / 15) * (m : ℝ) := by push_cast; ring
        _ ≤ (certificateComplexityZero f : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hC0_real (Nat.cast_nonneg m)
    exact h1.trans h2
  exact ⟨f, hnc, hC0_real, hC0_le, hC1_eq, hEC_ge, hEC_le, hgap⟩

end Papers.lipics_itcs_2023_32

end
