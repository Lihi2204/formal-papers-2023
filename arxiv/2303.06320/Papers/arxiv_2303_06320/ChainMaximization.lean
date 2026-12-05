module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.Bisubmodular

import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Jump-System Support Function and Simultaneous Chain Maximization

Formalization of the signed support function `jumpSupportFun` and simultaneous chain maximization
on finite jump systems used for Proposition 2 (`\label{prop:jump system}`, forward direction) in
Yuni Iwamasa, *Characterizations of the set of integer points in an integral bisubmodular
polyhedron* (`arXiv:2303.06320v1`, Section 2):

1. **Support function `jumpSupportFun J`**: `x ↦ sSup {k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt x = k}`
   (or `⊤` when unbounded above), with finite/top attainment API lemmas.
2. **Simultaneous chain maximization**: `exists_simultaneous_max_on_chain_of_isJumpSystem` proving
   that on any finite nonempty jump system `J` and chain `x₀ ⪯ x₁ ⪯ ... ⪯ xₘ`, some `p ∈ J`
   simultaneously maximizes `p ⬝ᵥ signVecInt (x i)` for all `i`.

## Main declarations

- `Papers.arxiv_2303_06320.jumpSupportFun`, `Papers.arxiv_2303_06320.jumpSupportFun_def`,
  `Papers.arxiv_2303_06320.jumpSupportFun_zero`,
  `Papers.arxiv_2303_06320.dotProduct_le_jumpSupportFun`,
  `Papers.arxiv_2303_06320.jumpSupportFun_ne_top_of_finite`,
  `Papers.arxiv_2303_06320.exists_dotProduct_eq_jumpSupportFun_of_eq_coe`,
  `Papers.arxiv_2303_06320.exists_dotProduct_eq_jumpSupportFun_of_ne_top`,
  `Papers.arxiv_2303_06320.exists_dotProduct_ge_of_jumpSupportFun_eq_top`,
  `Papers.arxiv_2303_06320.image_subset_intBisubmodularPolyhedron_jumpSupportFun`.
- `Papers.arxiv_2303_06320.exists_simultaneous_max_on_chain_of_isJumpSystem`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 2 (`\label{prop:jump system}`, forward direction):
  `Papers.arxiv_2303_06320.jumpSupportFun`,
  `Papers.arxiv_2303_06320.exists_simultaneous_max_on_chain_of_isJumpSystem`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open Combinatorics

section SupportFunction

variable {V : Type*} [Fintype V]

/-- Support function of `J ⊆ V → ℤ` over ternary sign vectors `x : V → SignType`, taking values
in `WithTop ℤ`. -/
noncomputable def jumpSupportFun (J : Set (V → ℤ)) (x : V → SignType) : WithTop ℤ := by
  classical
  exact if BddAbove ({k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt x = k} : Set ℤ) then
    ((sSup ({k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt x = k} : Set ℤ) : ℤ) : WithTop ℤ)
  else ⊤

/-- Definitional unfolding lemma for `jumpSupportFun`. -/
theorem jumpSupportFun_def (J : Set (V → ℤ)) (x : V → SignType) :
    jumpSupportFun J x = (by
      classical
      exact if BddAbove ({k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt x = k} : Set ℤ) then
        ((sSup ({k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt x = k} : Set ℤ) : ℤ) : WithTop ℤ)
      else ⊤) := rfl

@[simp] theorem jumpSupportFun_zero {J : Set (V → ℤ)} (hJ : J.Nonempty) :
    jumpSupportFun J 0 = 0 := by
  classical
  obtain ⟨p₀, hp₀⟩ := hJ
  have hS : ({k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt (0 : V → SignType) = k} : Set ℤ) = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, signVecInt_zero, dotProduct_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hk⟩ ↦ hk.symm, fun hk ↦ ⟨p₀, hp₀, hk.symm⟩⟩
  rw [jumpSupportFun_def, hS]
  have hbdd : BddAbove ({0} : Set ℤ) := ⟨0, fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]⟩
  simp [hbdd]

/-- For every `p ∈ J` and `x : V → SignType`, `p ⬝ᵥ signVecInt x ≤ jumpSupportFun J x`. -/
theorem dotProduct_le_jumpSupportFun {J : Set (V → ℤ)} {p : V → ℤ} (hp : p ∈ J)
    (x : V → SignType) :
    ((p ⬝ᵥ signVecInt x : ℤ) : WithTop ℤ) ≤ jumpSupportFun J x := by
  classical
  rw [jumpSupportFun_def]
  split_ifs with hbdd
  · exact WithTop.coe_le_coe.mpr (le_csSup hbdd ⟨p, hp, rfl⟩)
  · exact le_top

/-- When `J` is finite, `jumpSupportFun J x` is finite (`≠ ⊤`). -/
theorem jumpSupportFun_ne_top_of_finite {J : Set (V → ℤ)} (hfin : J.Finite) (x : V → SignType) :
    jumpSupportFun J x ≠ ⊤ := by
  classical
  have hbdd : BddAbove ({k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt x = k} : Set ℤ) :=
    ((hfin.image (fun p : V → ℤ ↦ p ⬝ᵥ signVecInt x)).subset
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)).bddAbove
  rw [jumpSupportFun_def]
  simp [hbdd]

/-- If `J` is nonempty and `jumpSupportFun J x = (c : WithTop ℤ)`, then some `p ∈ J` attains
`p ⬝ᵥ signVecInt x = c`. -/
theorem exists_dotProduct_eq_jumpSupportFun_of_eq_coe {J : Set (V → ℤ)} (hJ : J.Nonempty)
    {x : V → SignType} {c : ℤ} (hfc : jumpSupportFun J x = (c : WithTop ℤ)) :
    ∃ p ∈ J, p ⬝ᵥ signVecInt x = c := by
  classical
  let S : Set ℤ := {k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt x = k}
  have hSne : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hJ
    exact ⟨p₀ ⬝ᵥ signVecInt x, p₀, hp₀, rfl⟩
  rw [jumpSupportFun_def] at hfc
  by_cases hbdd : BddAbove S
  · simp only [S] at hbdd
    simp only [hbdd, ↓reduceIte, WithTop.coe_eq_coe] at hfc
    have hmem : sSup S ∈ S := Int.csSup_mem hSne hbdd
    rwa [hfc] at hmem
  · simp only [S] at hbdd
    simp only [hbdd, ↓reduceIte] at hfc
    exact absurd hfc (WithTop.top_ne_coe)

/-- If `J` is nonempty and `jumpSupportFun J x ≠ ⊤`, then some `p ∈ J` attains the finite value
of `jumpSupportFun J x`. -/
theorem exists_dotProduct_eq_jumpSupportFun_of_ne_top {J : Set (V → ℤ)} (hJ : J.Nonempty)
    {x : V → SignType} (hne : jumpSupportFun J x ≠ ⊤) :
    ∃ p ∈ J, ((p ⬝ᵥ signVecInt x : ℤ) : WithTop ℤ) = jumpSupportFun J x := by
  lift jumpSupportFun J x to ℤ using hne with c hc
  obtain ⟨p, hp, hpeq⟩ := exists_dotProduct_eq_jumpSupportFun_of_eq_coe hJ hc.symm
  exact ⟨p, hp, by simp [hpeq]⟩

/-- If `jumpSupportFun J x = ⊤`, then for every integer bound `b : ℤ` there is `p ∈ J` with
`b ≤ p ⬝ᵥ signVecInt x`. -/
theorem exists_dotProduct_ge_of_jumpSupportFun_eq_top {J : Set (V → ℤ)} {x : V → SignType}
    (htop : jumpSupportFun J x = ⊤) (b : ℤ) :
    ∃ p ∈ J, b ≤ p ⬝ᵥ signVecInt x := by
  classical
  let S : Set ℤ := {k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt x = k}
  rw [jumpSupportFun_def] at htop
  have hnot : ¬ BddAbove S := by
    intro hbdd
    simp only [S] at hbdd
    simp only [hbdd, ↓reduceIte] at htop
    exact WithTop.coe_ne_top htop
  rw [not_bddAbove_iff] at hnot
  obtain ⟨k, ⟨p, hp, rfl⟩, hk⟩ := hnot b
  exact ⟨p, hp, hk.le⟩

/-- For every `J ⊆ V → ℤ`, `Pi.intCastAddMonoidHom V '' J` is contained in
`intBisubmodularPolyhedron (jumpSupportFun J)`. -/
theorem image_subset_intBisubmodularPolyhedron_jumpSupportFun (J : Set (V → ℤ)) :
    Pi.intCastAddMonoidHom V '' J ⊆ intBisubmodularPolyhedron (jumpSupportFun J) := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_intBisubmodularPolyhedron_intCast_iff]
  exact dotProduct_le_jumpSupportFun hp

end SupportFunction

/-! ### Simultaneous Chain Maximization on Finite Jump Systems -/

section ChainMaximization

variable {V : Type*} [Fintype V]

private lemma single_mem_stepSet_sign_of_lt [DecidableEq V] {p q : V → ℤ} {x : V → SignType}
    (hlt : p ⬝ᵥ signVecInt x < q ⬝ᵥ signVecInt x) :
    ∃ u : V, x u ≠ 0 ∧ Pi.single u (x u : ℤ) ∈ stepSet p q := by
  have hsum : (0 : ℤ) < ∑ u : V, (q u - p u) * (x u : ℤ) := by
    simpa [dotProduct, signVecInt_apply, sub_mul, Finset.sum_sub_distrib, mul_comm] using
      sub_pos.mpr hlt
  have hex : ∃ u : V, 0 < (q u - p u) * (x u : ℤ) := by
    by_contra hnone
    push Not at hnone
    exact hsum.not_ge (Finset.sum_nonpos fun u _ ↦ hnone u)
  obtain ⟨u, hu⟩ := hex
  cases hxu : x u with
  | zero => simp [hxu] at hu
  | pos =>
    have hpu : p u < q u := by simp only [hxu] at hu; change 0 < (q u - p u) * 1 at hu; omega
    exact ⟨u, by simp [hxu], by simpa [hxu] using piSingle_one_mem_stepSet_iff.mpr hpu⟩
  | neg =>
    have hqu : q u < p u := by simp only [hxu] at hu; change 0 < (q u - p u) * (-1) at hu; omega
    exact ⟨u, by simp [hxu], by simpa [hxu] using piSingle_neg_one_mem_stepSet_iff.mpr hqu⟩

private lemma dotProduct_step_signVecInt_bounds {p q τ : V → ℤ} (hτ : τ ∈ stepSet p q)
    (y : V → SignType) : -1 ≤ τ ⬝ᵥ signVecInt y ∧ τ ⬝ᵥ signVecInt y ≤ 1 := by
  classical
  rcases mem_stepSet_iff_exists_single.mp hτ with ⟨u, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
  · simp only [dotProduct, signVecInt_apply]
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [Pi.single_eq_of_ne hvu])
      (fun hu ↦ absurd (Finset.mem_univ u) hu), Pi.single_eq_same]
    cases y u <;> decide

private lemma dotProduct_step_signVecInt_eq_neg_one_imp_signVecLe
    {p q τ : V → ℤ} (hτ : τ ∈ stepSet p q) {y z : V → SignType}
    (hle : SignVecLe y z) (hy : τ ⬝ᵥ signVecInt y = -1) :
    τ ⬝ᵥ signVecInt z = -1 := by
  classical
  rcases mem_stepSet_iff_exists_single.mp hτ with ⟨v, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · have hdot : ∀ w : V → SignType,
        (Pi.single v (1 : ℤ) : V → ℤ) ⬝ᵥ signVecInt w = (w v : ℤ) := fun w ↦ by
      simp only [dotProduct, signVecInt_apply]
      rw [Finset.sum_eq_single v (fun w' _ hwv ↦ by simp [Pi.single_eq_of_ne hwv])
        (fun hv ↦ absurd (Finset.mem_univ v) hv), Pi.single_eq_same, one_mul]
    rw [hdot y] at hy
    rw [hdot z]
    have hyv : y v = -1 := by cases hy_eq : y v <;> simp_all
    have hzv : z v = -1 := (signVecLe_iff_forall.mp hle v (by simp [hyv])).symm.trans hyv
    simp [hzv]
  · have hdot : ∀ w : V → SignType,
        (Pi.single v (-1 : ℤ) : V → ℤ) ⬝ᵥ signVecInt w = -(w v : ℤ) := fun w ↦ by
      simp only [dotProduct, signVecInt_apply]
      rw [Finset.sum_eq_single v (fun w' _ hwv ↦ by simp [Pi.single_eq_of_ne hwv])
        (fun hv ↦ absurd (Finset.mem_univ v) hv), Pi.single_eq_same]
      ring
    rw [hdot y] at hy
    rw [hdot z]
    have hyv : y v = 1 := by cases hy_eq : y v <;> simp_all
    have hzv : z v = 1 := (signVecLe_iff_forall.mp hle v (by simp [hyv])).symm.trans hyv
    simp [hzv]

private lemma neg_mem_stepSet_of_mem_stepSet_of_step {p q σ τ : V → ℤ}
    (hσ : σ ∈ stepSet p q) (hτ : τ ∈ stepSet (p + σ) q) :
    τ ∈ stepSet p q ∧ -τ ∈ stepSet q p := by
  classical
  have h1 : τ ∈ stepSet p q := by
    rcases mem_stepSet_iff_exists_single.mp hσ with ⟨u, ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩ <;>
      rcases mem_stepSet_iff_exists_single.mp hτ with ⟨v, ⟨hv, rfl⟩ | ⟨hv, rfl⟩⟩ <;>
      by_cases hvu : v = u
    · subst hvu; simp only [Pi.add_apply, Pi.single_eq_same] at hv
      exact piSingle_one_mem_stepSet_iff.mpr (by omega)
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hvu, add_zero] at hv
      exact piSingle_one_mem_stepSet_iff.mpr hv
    · subst hvu; simp only [Pi.add_apply, Pi.single_eq_same] at hv; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hvu, add_zero] at hv
      exact piSingle_neg_one_mem_stepSet_iff.mpr hv
    · subst hvu; simp only [Pi.add_apply, Pi.single_eq_same] at hv; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hvu, add_zero] at hv
      exact piSingle_one_mem_stepSet_iff.mpr hv
    · subst hvu; simp only [Pi.add_apply, Pi.single_eq_same] at hv
      exact piSingle_neg_one_mem_stepSet_iff.mpr (by omega)
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hvu, add_zero] at hv
      exact piSingle_neg_one_mem_stepSet_iff.mpr hv
  refine ⟨h1, ?_⟩
  rcases mem_stepSet_iff_exists_single.mp h1 with ⟨v, ⟨hv, rfl⟩ | ⟨hv, rfl⟩⟩
  · simpa [Pi.single_neg] using piSingle_neg_one_mem_stepSet_iff.mpr hv
  · simpa [Pi.single_neg] using piSingle_one_mem_stepSet_iff.mpr hv

private lemma l1DistInt_sub_two_step {p q α β : V → ℤ}
    (hα : α ∈ stepSet q p) (hβ : β ∈ stepSet (q + α) p) :
    l1DistInt p (q + α + β) + 2 = l1DistInt p q := by
  have h1 := (mem_stepSet_iff.mp hα).2
  have h2 := (mem_stepSet_iff.mp hβ).2
  rw [l1DistInt_comm q p, l1DistInt_comm (q + α) p] at h1
  rw [l1DistInt_comm (q + α) p, l1DistInt_comm (q + α + β) p] at h2
  omega

/-- Simultaneous chain maximization on finite nonempty jump systems: for any chain
`x₀ ⪯ x₁ ⪯ ... ⪯ xₘ` in `V → SignType`, there is `p ∈ J` simultaneously maximizing
`p ⬝ᵥ signVecInt (x k)` over `J` for all `k`. -/
theorem exists_simultaneous_max_on_chain_of_isJumpSystem {J : Set (V → ℤ)}
    (hJ : IsJumpSystem J) (hfin : J.Finite) (hne : J.Nonempty) :
    ∀ (m : ℕ) (x : Fin (m + 1) → (V → SignType)),
      (∀ {i j : Fin (m + 1)}, i ≤ j → SignVecLe (x i) (x j)) →
      ∃ p ∈ J, ∀ i : Fin (m + 1), ∀ r ∈ J, r ⬝ᵥ signVecInt (x i) ≤ p ⬝ᵥ signVecInt (x i)
  | 0, x, _ => by
    obtain ⟨p, hp, hpeq⟩ := exists_dotProduct_eq_jumpSupportFun_of_ne_top hne
      (jumpSupportFun_ne_top_of_finite hfin (x 0))
    refine ⟨p, hp, fun i r hr ↦ ?_⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hle := dotProduct_le_jumpSupportFun hr (x 0)
    rw [← hpeq, WithTop.coe_le_coe] at hle
    exact hle
  | m + 1, x, hchain => by
    classical
    let x' : Fin (m + 1) → (V → SignType) := fun i ↦ x i.castSucc
    have hchain' : ∀ {i j : Fin (m + 1)}, i ≤ j → SignVecLe (x' i) (x' j) :=
      fun hij ↦ hchain (Fin.castSucc_le_castSucc_iff.mpr hij)
    obtain ⟨p₀, hp₀, hp₀_max⟩ :=
      exists_simultaneous_max_on_chain_of_isJumpSystem hJ hfin hne m x' hchain'
    let xm : V → SignType := x (Fin.last (m + 1))
    let maxm : ℤ := (jumpSupportFun J xm).untop (jumpSupportFun_ne_top_of_finite hfin xm)
    have hmaxm_spec : ((maxm : ℤ) : WithTop ℤ) = jumpSupportFun J xm :=
      WithTop.coe_untop _ (jumpSupportFun_ne_top_of_finite hfin xm)
    have hmax_all : ∀ r ∈ J, r ⬝ᵥ signVecInt xm ≤ maxm := fun r hr ↦ by
      have hle := dotProduct_le_jumpSupportFun hr xm
      rwa [← hmaxm_spec, WithTop.coe_le_coe] at hle
    let Pset : Set (V → ℤ) :=
      {p ∈ J | ∀ i : Fin (m + 1), ∀ r ∈ J, r ⬝ᵥ signVecInt (x' i) ≤ p ⬝ᵥ signVecInt (x' i)}
    have hPne : Pset.Nonempty := ⟨p₀, hp₀, hp₀_max⟩
    have hPfin : Pset.Finite := hfin.subset fun _ h ↦ h.1
    let Qset : Set (V → ℤ) := {q ∈ J | q ⬝ᵥ signVecInt xm = maxm}
    have hQne : Qset.Nonempty := by
      obtain ⟨q₀, hq₀, hq₀_eq⟩ := exists_dotProduct_eq_jumpSupportFun_of_ne_top hne
        (jumpSupportFun_ne_top_of_finite hfin xm)
      rw [← hmaxm_spec, WithTop.coe_eq_coe] at hq₀_eq
      exact ⟨q₀, hq₀, hq₀_eq⟩
    have hQfin : Qset.Finite := hfin.subset fun _ h ↦ h.1
    let PQ : Finset ((V → ℤ) × (V → ℤ)) := hPfin.toFinset ×ˢ hQfin.toFinset
    have hPQ_ne : PQ.Nonempty := by
      obtain ⟨p, hp⟩ := hPne
      obtain ⟨q, hq⟩ := hQne
      exact ⟨(p, q), Finset.mem_product.mpr
        ⟨hPfin.mem_toFinset.mpr hp, hQfin.mem_toFinset.mpr hq⟩⟩
    obtain ⟨⟨p, q⟩, hpq_mem, hpq_min⟩ :=
      PQ.exists_min_image (fun pq ↦ l1DistInt pq.1 pq.2) hPQ_ne
    have hp_mem : p ∈ Pset := hPfin.mem_toFinset.mp (Finset.mem_product.mp hpq_mem).1
    have hq_mem : q ∈ Qset := hQfin.mem_toFinset.mp (Finset.mem_product.mp hpq_mem).2
    have hpJ : p ∈ J := hp_mem.1
    have hp_max : ∀ i : Fin (m + 1), ∀ r ∈ J,
        r ⬝ᵥ signVecInt (x' i) ≤ p ⬝ᵥ signVecInt (x' i) := hp_mem.2
    have hqJ : q ∈ J := hq_mem.1
    have hq_eq : q ⬝ᵥ signVecInt xm = maxm := hq_mem.2
    have hpq_le : ∀ p' ∈ Pset, ∀ q' ∈ Qset, l1DistInt p q ≤ l1DistInt p' q' := by
      intro p' hp' q' hq'
      exact hpq_min (p', q') (Finset.mem_product.mpr
        ⟨hPfin.mem_toFinset.mpr hp', hQfin.mem_toFinset.mpr hq'⟩)
    by_cases hpm : p ⬝ᵥ signVecInt xm = maxm
    · refine ⟨p, hpJ, fun i r hr ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [show x (Fin.last (m + 1)) = xm from rfl, hpm]; exact hmax_all r hr
      · exact hp_max j r hr
    · exfalso
      have hlt : p ⬝ᵥ signVecInt xm < q ⬝ᵥ signVecInt xm :=
        lt_of_le_of_ne (hq_eq ▸ hmax_all p hpJ) (hq_eq ▸ hpm)
      obtain ⟨u, _, hσ_step⟩ := single_mem_stepSet_sign_of_lt hlt
      let σ : V → ℤ := Pi.single u (xm u : ℤ)
      have hσ_step' : σ ∈ stepSet p q := hσ_step
      have hσ_min1 : ∀ y : V → SignType, -1 ≤ σ ⬝ᵥ signVecInt y ∧ σ ⬝ᵥ signVecInt y ≤ 1 :=
        dotProduct_step_signVecInt_bounds hσ_step'
      have hσ_nonneg_of_le : ∀ i : Fin (m + 1), 0 ≤ σ ⬝ᵥ signVecInt (x' i) := fun i ↦ by
        have hdot : σ ⬝ᵥ signVecInt (x' i) = (xm u : ℤ) * (x' i u : ℤ) := by
          simp only [σ, dotProduct, signVecInt_apply]
          rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [Pi.single_eq_of_ne hvu])
            (fun hu ↦ absurd (Finset.mem_univ u) hu), Pi.single_eq_same]
        rw [hdot]
        by_cases hxi0 : x' i u = 0
        · simp [hxi0]
        · have hle_xm : SignVecLe (x' i) xm := hchain (Fin.le_last i.castSucc)
          have heq : x' i u = xm u := (signVecLe_iff_forall.mp hle_xm) u hxi0
          rw [heq]
          cases xm u <;> simp
      rcases hJ.two_step hpJ hqJ hσ_step' with hpσJ | ⟨τ, hτ_step, hpστJ⟩
      · have hpσ_P : p + σ ∈ Pset := by
          refine ⟨hpσJ, fun i r hr ↦ ?_⟩
          have h1 := hp_max i r hr
          rw [add_dotProduct]
          linarith [hσ_nonneg_of_le i]
        have hmin := hpq_le (p + σ) hpσ_P q hq_mem
        have hd1 := (mem_stepSet_iff.mp hσ_step').2
        omega
      · by_cases hpστ_P : p + σ + τ ∈ Pset
        · have hmin := hpq_le (p + σ + τ) hpστ_P q hq_mem
          have hd1 := (mem_stepSet_iff.mp hσ_step').2
          have hd2 := (mem_stepSet_iff.mp hτ_step).2
          omega
        · have hτ_bounds : ∀ y : V → SignType,
              -1 ≤ τ ⬝ᵥ signVecInt y ∧ τ ⬝ᵥ signVecInt y ≤ 1 :=
            dotProduct_step_signVecInt_bounds hτ_step
          have hex_drop : ∃ i₀ : Fin (m + 1),
              (p + σ + τ) ⬝ᵥ signVecInt (x' i₀) < p ⬝ᵥ signVecInt (x' i₀) := by
            by_contra hnone
            push Not at hnone
            apply hpστ_P
            refine ⟨hpστJ, fun i r hr ↦ (hp_max i r hr).trans (hnone i)⟩
          obtain ⟨i₀, hi₀⟩ := hex_drop
          have hle_max : (p + σ + τ) ⬝ᵥ signVecInt (x' i₀) ≤ p ⬝ᵥ signVecInt (x' i₀) :=
            hp_max i₀ (p + σ + τ) hpστJ
          rw [add_dotProduct, add_dotProduct] at hi₀ hle_max
          have hσ0 := hσ_nonneg_of_le i₀
          have hσ1 := (hσ_min1 (x' i₀)).2
          have hτ_neg1 : τ ⬝ᵥ signVecInt (x' i₀) = -1 := by
            have := (hτ_bounds (x' i₀)).1
            omega
          have hnegτ_step : -τ ∈ stepSet q p :=
            (neg_mem_stepSet_of_mem_stepSet_of_step hσ_step' hτ_step).2
          have hτm : τ ⬝ᵥ signVecInt xm = -1 :=
            dotProduct_step_signVecInt_eq_neg_one_imp_signVecLe hτ_step
              (hchain (Fin.le_last i₀.castSucc)) hτ_neg1
          have hnegτm : (-τ) ⬝ᵥ signVecInt xm = 1 := by
            rw [neg_dotProduct, hτm]; ring
          rcases hJ.two_step hqJ hpJ hnegτ_step with hq1J | ⟨ρ, hρ_step, hq2J⟩
          · have hq1_val : (q + -τ) ⬝ᵥ signVecInt xm = maxm + 1 := by
              rw [add_dotProduct, hq_eq, hnegτm]
            have hle := hmax_all (q + -τ) hq1J
            omega
          · have hρm : (-1 : ℤ) ≤ ρ ⬝ᵥ signVecInt xm :=
              (dotProduct_step_signVecInt_bounds hρ_step xm).1
            have hq2_le : (q + -τ + ρ) ⬝ᵥ signVecInt xm ≤ maxm := hmax_all (q + -τ + ρ) hq2J
            rw [add_dotProduct, add_dotProduct, hq_eq, hnegτm] at hq2_le
            have hq2_eq : (q + -τ + ρ) ⬝ᵥ signVecInt xm = maxm := by
              rw [add_dotProduct, add_dotProduct, hq_eq, hnegτm]; omega
            have hq2_Q : q + -τ + ρ ∈ Qset := ⟨hq2J, hq2_eq⟩
            have hmin := hpq_le p hp_mem (q + -τ + ρ) hq2_Q
            have hdist := l1DistInt_sub_two_step hnegτ_step hρ_step
            omega

end ChainMaximization

end Papers.arxiv_2303_06320
