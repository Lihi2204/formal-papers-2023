module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, F. Akrami, "Classifying weak
   phase retrieval", arXiv:2301.03520, https://arxiv.org/abs/2301.03520. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03520.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weak Phase Retrieval Basics and Frames Containing Canonical Basis Vectors

Formalizes the remaining Section 3 results and all of Section 4 of Casazza and Akrami
(*Classifying weak phase retrieval*, `arXiv:2301.03520`):
- The pairwise product-sign characterization of weak same/opposite signs (including the explicit
  counterexample to the unguarded `(2) ⇒ (1)` implication when coordinates vanish and the sharp
  nonzero-coordinate equivalence).
- The lower cardinality bound `2n - 2 ≤ m` for any family of `m` vectors in `ℝ^n` doing weak
  phase retrieval.
- Full sparkness of every `(2n - 2)`-element family doing weak phase retrieval in `ℝ^n`.
- The failure of unitary invariance for weak phase retrieval in `ℝ^2`.
- The Section 4 main theorem: no `(2n - 2)`-element family containing a canonical basis vector
  in `ℝ^n` can do weak phase retrieval.
- Sharpness witnesses: `{e₀, e₁, e₀ + e₁}` in `ℝ^2`, the 4-element full-spark frame in `ℝ^3`
  containing `(0, 1, 0)` whose coordinate projections do weak phase retrieval in `ℝ^2` while the
  whole frame fails weak phase retrieval, and the `2n - 2 = 0` empty-family boundary at `n = 1`.

## Main declarations

- Section 3 equivalences, bounds, and operator invariance (`Papers.arxiv_2301_03520`):
  `weaklySameSign_or_weaklyOppositeSign_iff_realSgn_mul_eq`,
  `erratum_prop_pp_zero_counterexample`,
  `card_ge_two_mul_sub_two_of_doesWeakPhaseRetrieval`,
  `isFullSparkFamily_of_doesWeakPhaseRetrieval_of_eq`,
  `exists_fullSpark_not_doesWeakPhaseRetrieval_finTwo`,
  `doesPhaseRetrieval_continuousLinearEquiv`,
  `doesPhaseRetrieval_continuousLinearEquiv_iff`,
  `exists_unitary_not_preserving_doesWeakPhaseRetrieval`.
- Section 4 main theorem and witnesses (`Papers.arxiv_2301_03520`):
  `not_doesWeakPhaseRetrieval_of_mem_canonicalBasis`,
  `stdTwoFrame_contains_canonicalBasis_and_doesWeakPhaseRetrieval`,
  `sec4ExampleFrame`, `isFullSparkFamily_sec4ExampleFrame`,
  `doesWeakPhaseRetrieval_sec4ExampleFrame_proj`,
  `not_doesWeakPhaseRetrieval_sec4ExampleFrame`,
  `exists_empty_doesWeakPhaseRetrieval_finOne`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{D:pp}` (lines 223–227): `weaklySameSign_or_weaklyOppositeSign_iff_realSgn_mul_eq`,
  `erratum_prop_pp_zero_counterexample`.
- Lower bound `m ≥ 2n - 2` (lines 234–236): `card_ge_two_mul_sub_two_of_doesWeakPhaseRetrieval`.
- `\label{D:fa66}` (lines 238–240): `isFullSparkFamily_of_doesWeakPhaseRetrieval_of_eq`.
- Full-spark converse failure & operator invariance vs. unitary non-invariance (lines 241, 243–248):
  `exists_fullSpark_not_doesWeakPhaseRetrieval_finTwo`,
  `doesPhaseRetrieval_continuousLinearEquiv`,
  `doesPhaseRetrieval_continuousLinearEquiv_iff`,
  `exists_unitary_not_preserving_doesWeakPhaseRetrieval`.
- `\label{A1}` (lines 252–269): `not_doesWeakPhaseRetrieval_of_mem_canonicalBasis`.
- Section 4 Remark & Example (lines 272–284):
  `stdTwoFrame_contains_canonicalBasis_and_doesWeakPhaseRetrieval`,
  `sec4ExampleFrame`, `isFullSparkFamily_sec4ExampleFrame`,
  `doesWeakPhaseRetrieval_sec4ExampleFrame_proj`,
  `not_doesWeakPhaseRetrieval_sec4ExampleFrame`.

## Formalization Notes

- In Proposition, condition `(1)` (`sgn(a_i a_j) = sgn(b_i b_j)` for all
  `1 ≤ i ≠ j ≤ n`) is stated as equivalent to condition `(2)` (`x` and `y` weakly have the same
  sign or weakly have opposite signs). Without restricting `(1)` to indices where all four
  coordinates `a_i, a_j, b_i, b_j` are nonzero, `(2) ⇒ (1)` fails (for example `x = (1, 1)` and
  `y = (1, 0)` in `ℝ²` weakly have the same sign, yet `sgn(a₀ a₁) = 1 ≠ 0 = sgn(b₀ b₁)`).
  Formalized via `erratum_prop_pp_zero_counterexample` and the repaired equivalence
  `weaklySameSign_or_weaklyOppositeSign_iff_realSgn_mul_eq`.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_03520

/-! ### Pairwise Product-Sign Characterization (Section 3) -/

section ProductSign

/-- Repaired pairwise product-sign characterization: two vectors `x, y : EuclideanSpace ℝ (Fin n)`
weakly have the same sign or weakly have the opposite sign if and only if
`realSgn (x i * x j) = realSgn (y i * y j)` for all distinct indices `i ≠ j` at which `x i`,
`x j`, `y i`, and `y j` are all nonzero. -/
theorem weaklySameSign_or_weaklyOppositeSign_iff_realSgn_mul_eq {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} :
    (WeaklySameSign x y ∨ WeaklyOppositeSign x y) ↔
      ∀ i j : Fin n, i ≠ j → x i ≠ 0 → x j ≠ 0 → y i ≠ 0 → y j ≠ 0 →
        realSgn (x i * x j) = realSgn (y i * y j) := by
  constructor
  · rintro (hsame | hopp) i j _ hxi hxj hyi hyj
    · rw [realSgn_mul, realSgn_mul, hsame i hxi hyi, hsame j hxj hyj]
    · rw [realSgn_mul, realSgn_mul, hopp i hxi hyi, hopp j hxj hyj, neg_mul_neg]
  · intro hpair
    by_cases hex : ∃ i₀ : Fin n, x i₀ ≠ 0 ∧ y i₀ ≠ 0
    · obtain ⟨i₀, hxi₀, hyi₀⟩ := hex
      have hsi₀ : realSgn (x i₀) = realSgn (y i₀) ∨ realSgn (x i₀) = - realSgn (y i₀) := by
        rcases lt_trichotomy (x i₀) 0 with hx0 | hx0 | hx0 <;>
          rcases lt_trichotomy (y i₀) 0 with hy0 | hy0 | hy0
        · left; rw [realSgn_neg hx0, realSgn_neg hy0]
        · exact False.elim (hyi₀ hy0)
        · right; rw [realSgn_neg hx0, realSgn_pos hy0]
        · exact False.elim (hxi₀ hx0)
        · exact False.elim (hxi₀ hx0)
        · exact False.elim (hxi₀ hx0)
        · right; rw [realSgn_pos hx0, realSgn_neg hy0, neg_neg]
        · exact False.elim (hyi₀ hy0)
        · left; rw [realSgn_pos hx0, realSgn_pos hy0]
      have hsq : realSgn (y i₀) * realSgn (y i₀) = 1 := by
        rw [← sq, realSgn_sq_of_ne_zero hyi₀]
      rcases hsi₀ with hsame0 | hopp0
      · left
        intro i hxi hyi
        by_cases hi : i = i₀
        · subst hi; exact hsame0
        · have hmul := hpair i₀ i (Ne.symm hi) hxi₀ hxi hyi₀ hyi
          rw [realSgn_mul, realSgn_mul, hsame0] at hmul
          have hmul2 := congrArg (realSgn (y i₀) * ·) hmul
          simpa [← mul_assoc, hsq] using hmul2
      · right
        intro i hxi hyi
        by_cases hi : i = i₀
        · subst hi; exact hopp0
        · have hmul := hpair i₀ i (Ne.symm hi) hxi₀ hxi hyi₀ hyi
          rw [realSgn_mul, realSgn_mul, hopp0, neg_mul] at hmul
          have hmul2 := congrArg (-realSgn (y i₀) * ·) hmul
          have hl : (-realSgn (y i₀)) * -(realSgn (y i₀) * realSgn (x i)) = realSgn (x i) := by
            calc (-realSgn (y i₀)) * -(realSgn (y i₀) * realSgn (x i))
                = (realSgn (y i₀) * realSgn (y i₀)) * realSgn (x i) := by ring
              _ = 1 * realSgn (x i) := by rw [hsq]
              _ = realSgn (x i) := one_mul _
          have hr : (-realSgn (y i₀)) * (realSgn (y i₀) * realSgn (y i)) = -realSgn (y i) := by
            calc (-realSgn (y i₀)) * (realSgn (y i₀) * realSgn (y i))
                = -((realSgn (y i₀) * realSgn (y i₀)) * realSgn (y i)) := by ring
              _ = -(1 * realSgn (y i)) := by rw [hsq]
              _ = -realSgn (y i) := by rw [one_mul]
          rw [hl, hr] at hmul2
          exact hmul2
    · push Not at hex
      left
      intro i hxi hyi
      exact False.elim (hyi (hex i hxi))

/-- Counterexample to the unguarded `(2) ⇒ (1)` implication in Proposition `\label{D:pp}`:
`x = (1, 1)` and `y = (1, 0)` weakly have the same sign, yet
`realSgn (x 0 * x 1) ≠ realSgn (y 0 * y 1)`. -/
theorem erratum_prop_pp_zero_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (WeaklySameSign x y ∨ WeaklyOppositeSign x y) ∧
      ∃ i j : Fin 2, i ≠ j ∧ realSgn (x i * x j) ≠ realSgn (y i * y j) := by
  intro x y
  refine ⟨Or.inl ?_, 0, 1, by decide, ?_⟩
  · intro i _ hyi
    fin_cases i
    · norm_num [x, y]
    · exact False.elim (hyi (by norm_num [y]))
  · norm_num [x, y]

end ProductSign

/-! ### Lower Bound `m ≥ 2n - 2` and Full Sparkness (Section 3) -/

section LowerBoundAndFullSpark

private lemma exists_nonzero_perp_of_span_lt_top {n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hS : S ≠ ⊤) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ∀ w ∈ S, ⟪u, w⟫_ℝ = 0 := by
  have hbot : Sᗮ ≠ ⊥ := fun hbot ↦ by
    apply hS
    have hcl : S.topologicalClosure = S :=
      (Submodule.isClosed_of_finiteDimensional S).submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, hbot,
      Submodule.bot_orthogonal_eq_top]
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv_ne, fun w hw ↦ ?_⟩
  rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]
  rw [hv_mem w hw, mul_zero]

private lemma exists_unit_perp_of_span_lt_top {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin m)) (hV : Submodule.span ℝ (x '' (S : Set (Fin m))) ≠ ⊤) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ∀ i ∈ S, ⟪u, x i⟫_ℝ = 0 := by
  obtain ⟨u, hu_norm, hu_orth⟩ := exists_nonzero_perp_of_span_lt_top hV
  exact ⟨u, hu_norm, fun i hi ↦ hu_orth (x i) (Submodule.subset_span ⟨i, hi, rfl⟩)⟩

private lemma span_image_ne_top_of_card_lt {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin m)) (hS : S.card < n) :
    Submodule.span ℝ (x '' (S : Set (Fin m))) ≠ ⊤ := fun htop ↦ by
  have hrng : Set.range (fun i : S ↦ x i) = x '' (S : Set (Fin m)) := by ext; simp
  have hfin := finrank_range_le_card (R := ℝ) (fun i : S ↦ x i)
  rw [hrng, Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_coe] at hfin
  omega

private lemma exists_add_sub_not_weaklySamePhase_of_two_le_finrank_orth {n m : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (I : Finset (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ i ∈ I, ⟪u, x i⟫_ℝ = 0)
    (hVperp_fin : 2 ≤ Module.finrank ℝ
      (Submodule.span ℝ (x '' ((Iᶜ : Finset (Fin m)) : Set (Fin m))))ᗮ) :
    ¬ DoesWeakPhaseRetrieval x := by
  intro hwpr
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (x '' ((Iᶜ : Finset (Fin m)) : Set (Fin m)))
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, u k₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hu_ne (PiLp.ext h0)
  let ev : Vᗮ →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (v : EuclideanSpace ℝ (Fin n)) k₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_not_inj : ¬ Function.Injective ev := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at hle
    exact absurd (hVperp_fin.trans hle) (by decide)
  rw [injective_iff_map_eq_zero] at hev_not_inj
  push Not at hev_not_inj
  obtain ⟨⟨v₀, hv₀_mem⟩, hv₀_ev, hv₀_ne⟩ := hev_not_inj
  have hv₀_val_ne : v₀ ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
  let v : EuclideanSpace ℝ (Fin n) := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀_val_ne
  have hv_k0 : v k₀ = 0 := by
    change ‖v₀‖⁻¹ * v₀ k₀ = 0
    have hk : v₀ k₀ = 0 := hv₀_ev
    rw [hk, mul_zero]
  have hu_orth' : ∀ i ∈ (I : Set (Fin m)), ⟪u, x i⟫_ℝ = 0 := fun i hi ↦ hu_orth i hi
  have hv_orth' : ∀ i ∉ (I : Set (Fin m)), ⟪v, x i⟫_ℝ = 0 := fun i hi ↦ by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]
    have hi_compl : i ∈ Iᶜ := Finset.mem_compl.mpr hi
    rw [hv₀_mem (x i) (Submodule.subset_span ⟨i, hi_compl, rfl⟩), mul_zero]
  have hdisj := disjointSupport_add_sub_of_doesWeakPhaseRetrieval hwpr (I : Set (Fin m))
    hu_norm hv_norm hu_orth' hv_orth'
  rcases hdisj k₀ with hadd | hsub
  · have hsum0 : u k₀ + v k₀ = 0 := hadd
    rw [hv_k0, add_zero] at hsum0
    exact hk₀ hsum0
  · have hsub0 : u k₀ - v k₀ = 0 := hsub
    rw [hv_k0, sub_zero] at hsub0
    exact hk₀ hsub0

private lemma exists_add_sub_not_weaklySamePhase_of_card_le {n : ℕ} (hn : 2 ≤ n) :
    ∀ {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)),
      m ≤ 2 * n - 3 → ¬ DoesWeakPhaseRetrieval x := by
  intro m x hm
  let I : Finset (Fin m) := Finset.univ.filter (fun i ↦ i.1 < n - 1)
  have hI_le : I.card ≤ n - 1 := by
    have himg : I.image Fin.val ⊆ Finset.range (n - 1) := fun k hk ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc I.card = (I.image Fin.val).card :=
        (Finset.card_image_of_injective I Fin.val_injective).symm
      _ ≤ (Finset.range (n - 1)).card := Finset.card_le_card himg
      _ = n - 1 := Finset.card_range (n - 1)
  have hIc_le : Iᶜ.card ≤ n - 2 := by
    have hsum := Finset.card_compl_add_card I
    rw [Fintype.card_fin] at hsum
    by_cases hmn : m ≤ n - 1
    · have hIc0 : Iᶜ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_compl, Finset.mem_filter] at hi
        exact hi ⟨Finset.mem_univ _, i.2.trans_le hmn⟩
      rw [hIc0, Finset.card_empty]
      omega
    · have hnm : n - 1 ≤ m := Nat.le_of_not_ge hmn
      have hI_eq : I.card = n - 1 := by
        refine le_antisymm hI_le ?_
        have himg : Finset.range (n - 1) ⊆ I.image Fin.val := fun k hk ↦ by
          have hk' : k < n - 1 := Finset.mem_range.mp hk
          exact Finset.mem_image.mpr ⟨⟨k, hk'.trans_le hnm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
        calc n - 1 = (Finset.range (n - 1)).card := (Finset.card_range (n - 1)).symm
          _ ≤ (I.image Fin.val).card := Finset.card_le_card himg
          _ = I.card := Finset.card_image_of_injective I Fin.val_injective
      omega
  obtain ⟨u, hu_norm, hu_orth⟩ :=
    exists_unit_perp_of_span_lt_top x I (span_image_ne_top_of_card_lt x I (by omega))
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (x '' ((Iᶜ : Finset (Fin m)) : Set (Fin m)))
  have hV_fin : Module.finrank ℝ V ≤ Iᶜ.card := by
    have hrng : Set.range (fun i : (Iᶜ : Finset (Fin m)) ↦ x i) =
        x '' ((Iᶜ : Finset (Fin m)) : Set (Fin m)) := by ext; simp
    have hfin := finrank_range_le_card (R := ℝ) (fun i : (Iᶜ : Finset (Fin m)) ↦ x i)
    rw [hrng, Set.finrank] at hfin
    change Module.finrank ℝ V ≤ Fintype.card (Iᶜ : Finset (Fin m)) at hfin
    rwa [Fintype.card_coe] at hfin
  have hVperp_fin : 2 ≤ Module.finrank ℝ Vᗮ := by
    have hsum_dim := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at hsum_dim
    omega
  exact exists_add_sub_not_weaklySamePhase_of_two_le_finrank_orth I u hu_norm hu_orth hVperp_fin

/-- **Cardinality Lower Bound for Weak Phase Retrieval**: if `x : Fin m → EuclideanSpace ℝ (Fin n)`
does weak phase retrieval (`1 ≤ n`), then `2 * n - 2 ≤ m`. -/
theorem card_ge_two_mul_sub_two_of_doesWeakPhaseRetrieval {n m : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n) (hwpr : DoesWeakPhaseRetrieval x) :
    2 * n - 2 ≤ m := by
  by_cases hn2 : n = 1
  · subst hn2; omega
  · have hn_ge2 : 2 ≤ n := by omega
    by_contra hm
    exact exists_add_sub_not_weaklySamePhase_of_card_le hn_ge2 x (by omega) hwpr

/-- **Full Sparkness of Minimal Weak Phase Retrieval Families**: if
`x : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n)` does weak phase retrieval (`1 ≤ n`), then `x`
is full spark. -/
theorem isFullSparkFamily_of_doesWeakPhaseRetrieval_of_eq {n : ℕ}
    {x : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n)
    (hwpr : DoesWeakPhaseRetrieval x) : IsFullSparkFamily x := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    intro I hI
    have hle := Finset.card_le_univ I
    rw [Fintype.card_fin] at hle
    omega
  · have hn_ge2 : 2 ≤ n := by omega
    intro I hI
    by_contra hnot_li
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (x '' (I : Set (Fin (2 * n - 2))))
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (x '' ((Iᶜ : Finset (Fin (2 * n - 2))) : Set (Fin (2 * n - 2))))
    have hrngI : Set.range (fun i : I ↦ x i) = x '' (I : Set (Fin (2 * n - 2))) := by ext; simp
    have hfinI_lt : Module.finrank ℝ V < n := by
      have hle : Module.finrank ℝ V ≤ I.card := by
        have hfin := finrank_range_le_card (R := ℝ) (fun i : I ↦ x i)
        rw [hrngI, Set.finrank] at hfin
        simpa [V] using hfin
      have hne : Module.finrank ℝ V ≠ I.card := fun heq ↦ by
        apply hnot_li
        refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
        rw [Set.finrank, hrngI, Fintype.card_coe]
        exact heq.symm
      omega
    have hV_ne_top : V ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfinI_lt
      omega
    have hIc_card : Iᶜ.card = n - 2 := by
      have hsum := Finset.card_compl_add_card I
      rw [Fintype.card_fin, hI] at hsum
      omega
    have hW_fin : Module.finrank ℝ W ≤ n - 2 := by
      have hrngIc : Set.range (fun i : (Iᶜ : Finset (Fin (2 * n - 2))) ↦ x i) =
          x '' ((Iᶜ : Finset (Fin (2 * n - 2))) : Set (Fin (2 * n - 2))) := by ext; simp
      have hfin := finrank_range_le_card (R := ℝ)
        (fun i : (Iᶜ : Finset (Fin (2 * n - 2))) ↦ x i)
      rw [hrngIc, Set.finrank] at hfin
      change Module.finrank ℝ W ≤ Fintype.card (Iᶜ : Finset (Fin (2 * n - 2))) at hfin
      rw [Fintype.card_coe] at hfin
      omega
    have hWperp_fin : 2 ≤ Module.finrank ℝ Wᗮ := by
      have hsum_dim := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin] at hsum_dim
      omega
    obtain ⟨u, hu_norm, hu_orth⟩ := exists_unit_perp_of_span_lt_top x I hV_ne_top
    exact exists_add_sub_not_weaklySamePhase_of_two_le_finrank_orth I u hu_norm hu_orth hWperp_fin
      hwpr

/-- The converse fails: the standard orthonormal basis `{e₀, e₁}` in `ℝ²` is full spark yet
fails weak phase retrieval (witnessed by `(1, 1)` and `(1, -1)`). -/
theorem exists_fullSpark_not_doesWeakPhaseRetrieval_finTwo :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
      IsFullSparkFamily x ∧ FiniteFrame.IsFrame ℝ x ∧ ¬ DoesWeakPhaseRetrieval x := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![0, 1]
  have hfs : IsFullSparkFamily x := by
    rw [isFullSparkFamily_iff_inGeneralLinearPosition (by decide : 2 ≤ Fintype.card (Fin 2)),
      Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (by decide)]
    intro cols
    have hne : cols 0 ≠ cols 1 := cols.injective.ne (by decide)
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, vecMatrix_apply]
    revert hne
    generalize cols 0 = a
    generalize cols 1 = b
    fin_cases a <;> fin_cases b <;> simp [x]
  have hfr : FiniteFrame.IsFrame ℝ x := hfs.isFrame_of_le (by decide)
  have hnot : ¬ DoesWeakPhaseRetrieval x := by
    intro hwpr
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have heq : ∀ i : Fin 2, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ| := fun i ↦ by
      fin_cases i
      · simp [PiLp.inner_apply, Fin.sum_univ_two, u, v, x]
      · simp [PiLp.inner_apply, Fin.sum_univ_two, u, v, x]
    rcases weaklySamePhase_iff_exists_mul_pos.mp (hwpr u v heq) with ⟨θ, hθ, hpos⟩
    have h0 : 0 < θ * (u 0 * v 0) := hpos 0 (by norm_num [u]) (by norm_num [v])
    have h1 : 0 < θ * (u 1 * v 1) := hpos 1 (by norm_num [u]) (by norm_num [v])
    have hu0v0 : u 0 * v 0 = 1 := by norm_num [u, v]
    have hu1v1 : u 1 * v 1 = -1 := by norm_num [u, v]
    rw [hu0v0, mul_one] at h0
    rw [hu1v1, mul_neg_one, neg_pos] at h1
    rcases hθ with rfl | rfl <;> linarith
  exact ⟨x, hfs, hfr, hnot⟩

/-- Phase retrieval is preserved under any continuous linear equivalence `R : H ≃L[ℝ] H` on a real
Hilbert space (via the adjoint `R^*`). -/
theorem doesPhaseRetrieval_continuousLinearEquiv {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R : H ≃L[ℝ] H) {x : ι → H} (hx : DoesPhaseRetrieval x) :
    DoesPhaseRetrieval (fun i ↦ R (x i)) := by
  intro u v huv
  let Rs : H →L[ℝ] H := (R : H →L[ℝ] H).adjoint
  let Rsi : H →L[ℝ] H := (R.symm : H →L[ℝ] H).adjoint
  have huv' : ∀ i, |⟪Rs u, x i⟫_ℝ| = |⟪Rs v, x i⟫_ℝ| := fun i ↦ by
    have h := huv i
    change |⟪u, (R : H →L[ℝ] H) (x i)⟫_ℝ| = |⟪v, (R : H →L[ℝ] H) (x i)⟫_ℝ| at h
    simpa [Rs, ContinuousLinearMap.adjoint_inner_left] using h
  have hcomp : Rsi.comp Rs = ContinuousLinearMap.id ℝ H := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have h1 : (R : H →L[ℝ] H).comp (R.symm : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H := by
      ext z; simp
    rw [h1, ContinuousLinearMap.adjoint_id]
  have hinv (z : H) : Rsi (Rs z) = z := by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcomp z
  rcases hx (Rs u) (Rs v) huv' with h | h
  · left
    calc u = Rsi (Rs u) := (hinv u).symm
      _ = Rsi (Rs v) := by rw [h]
      _ = v := hinv v
  · right
    calc u = Rsi (Rs u) := (hinv u).symm
      _ = Rsi (-Rs v) := by rw [h]
      _ = -Rsi (Rs v) := map_neg Rsi _
      _ = -v := by rw [hinv v]

/-- Phase retrieval is both preserved and reflected by any continuous linear equivalence
`R : H ≃L[ℝ] H` on a real Hilbert space. -/
theorem doesPhaseRetrieval_continuousLinearEquiv_iff {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R : H ≃L[ℝ] H) {x : ι → H} :
    DoesPhaseRetrieval (fun i ↦ R (x i)) ↔ DoesPhaseRetrieval x :=
  ⟨fun h ↦ by
    have h' := doesPhaseRetrieval_continuousLinearEquiv R.symm h
    simpa using h',
   doesPhaseRetrieval_continuousLinearEquiv R⟩

/-- Weak phase retrieval is not preserved by unitary operators: in `ℝ²`, the standard basis
`{e₀, e₁}` fails weak phase retrieval while its image `{ (1/√2, 1/√2), (1/√2, -1/√2) }` under an
orthogonal (linear isometric) equivalence does weak phase retrieval. -/
theorem exists_unitary_not_preserving_doesWeakPhaseRetrieval :
    ∃ (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (e : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ e ∧
      ¬ DoesWeakPhaseRetrieval e ∧
      DoesWeakPhaseRetrieval (fun i ↦ U (e i)) := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_sq : s * s = 2⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt zero_le_two]
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => s
      | 0, 1 => s
      | 1, 0 => s
      | 1, 1 => -s
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [Q] <;> nlinarith [hs_sq]
  let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Q, hQ_orth⟩
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have hon : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have hnot : ¬ DoesWeakPhaseRetrieval e := by
    intro hwpr
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have heq : ∀ i : Fin 2, |⟪u, e i⟫_ℝ| = |⟪v, e i⟫_ℝ| := fun i ↦ by
      fin_cases i <;>
        simp [e, EuclideanSpace.basisFun_apply, PiLp.inner_apply, u, v]
    rcases weaklySamePhase_iff_exists_mul_pos.mp (hwpr u v heq) with ⟨θ, hθ, hpos⟩
    have h0 := hpos 0 (by norm_num [u]) (by norm_num [v])
    have h1 := hpos 1 (by norm_num [u]) (by norm_num [v])
    norm_num [u, v] at h0 h1
    rcases hθ with rfl | rfl <;> linarith
  have hUe (i : Fin 2) : U (e i) = WithLp.toLp 2 (Q.col i) := by
    change Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Q, hQ_orth⟩
      (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
    rw [EuclideanSpace.basisFun_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_single]
  have hdoes : DoesWeakPhaseRetrieval (fun i ↦ U (e i)) := by
    intro u v huv
    have hsq (i : Fin 2) : ⟪u, U (e i)⟫_ℝ ^ 2 = ⟪v, U (e i)⟫_ℝ ^ 2 := by
      rw [← sq_abs, huv i, sq_abs]
    have inner_eq (w : EuclideanSpace ℝ (Fin 2)) :
        ⟪w, U (e 0)⟫_ℝ = s * (w 0 + w 1) ∧ ⟪w, U (e 1)⟫_ℝ = s * (w 0 - w 1) := by
      rw [hUe 0, hUe 1]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, starRingEnd_apply,
        star_trivial]
      refine ⟨?_, ?_⟩
      · change s * w 0 + s * w 1 = _; ring
      · change s * w 0 + (-s) * w 1 = _; ring
    obtain ⟨hu0, hu1⟩ := inner_eq u
    obtain ⟨hv0, hv1⟩ := inner_eq v
    have e0 := hsq 0; rw [hu0, hv0] at e0
    have e1 := hsq 1; rw [hu1, hv1] at e1
    have hs2_pos : 0 < s ^ 2 := by rw [sq, hs_sq]; norm_num
    have hprod : u 0 * u 1 = v 0 * v 1 := by
      have hdiff : s ^ 2 * (4 * (u 0 * u 1)) = s ^ 2 * (4 * (v 0 * v 1)) := by
        calc s ^ 2 * (4 * (u 0 * u 1)) = (s * (u 0 + u 1)) ^ 2 - (s * (u 0 - u 1)) ^ 2 := by ring
          _ = (s * (v 0 + v 1)) ^ 2 - (s * (v 0 - v 1)) ^ 2 := by rw [e0, e1]
          _ = s ^ 2 * (4 * (v 0 * v 1)) := by ring
      linarith [mul_left_cancel₀ hs2_pos.ne' hdiff]
    rw [weaklySamePhase_iff_exists_mul_pos]
    by_cases hex : ∃ i₀ : Fin 2, u i₀ ≠ 0 ∧ v i₀ ≠ 0
    · obtain ⟨i₀, hui₀, hvi₀⟩ := hex
      have hprod' (i j : Fin 2) : u i * u j = v i * v j ∨ i = j := by
        fin_cases i <;> fin_cases j
        · exact Or.inr rfl
        · exact Or.inl hprod
        · change u 1 * u 0 = v 1 * v 0 ∨ _; exact Or.inl (by rw [mul_comm, hprod, mul_comm])
        · exact Or.inr rfl
      let θ := realSgn (u i₀ * v i₀)
      have hθ_ne : u i₀ * v i₀ ≠ 0 := mul_ne_zero hui₀ hvi₀
      have hθ : θ = 1 ∨ θ = -1 := by
        rcases lt_trichotomy (u i₀ * v i₀) 0 with hlt | heq | hlt
        · right; simp [θ, hlt]
        · exact False.elim (hθ_ne heq)
        · left; simp [θ, hlt]
      refine ⟨θ, hθ, fun i hui hvi ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi
        rcases lt_trichotomy (u i * v i) 0 with hlt | heq | hlt
        · have : θ = -1 := by simp [θ, hlt]
          rw [this]; linarith
        · exact False.elim (hθ_ne heq)
        · have : θ = 1 := by simp [θ, hlt]
          rw [this]; linarith
      · have hpair : u i₀ * u i = v i₀ * v i := (hprod' i₀ i).resolve_right (Ne.symm hi)
        have hmul_pos : 0 < (u i₀ * v i₀) * (u i * v i) := by
          have heq : (u i₀ * v i₀) * (u i * v i) = (u i₀ * u i) ^ 2 := by
            calc (u i₀ * v i₀) * (u i * v i) = (u i₀ * u i) * (v i₀ * v i) := by ring
              _ = (u i₀ * u i) * (u i₀ * u i) := by rw [hpair]
              _ = (u i₀ * u i) ^ 2 := by ring
          rw [heq]
          exact sq_pos_of_ne_zero (mul_ne_zero hui₀ hui)
        rcases hθ with h1 | hm1
        · have hpos0 : 0 < u i₀ * v i₀ := by
            by_contra hle
            have hlt : u i₀ * v i₀ < 0 := lt_of_le_of_ne (not_lt.mp hle) hθ_ne
            have : θ = -1 := by simp [θ, hlt]
            linarith
          rw [h1, one_mul]
          exact pos_of_mul_pos_right hmul_pos hpos0.le
        · have hneg0 : u i₀ * v i₀ < 0 := by
            by_contra hle
            have hpos : 0 < u i₀ * v i₀ := lt_of_le_of_ne (not_lt.mp hle) hθ_ne.symm
            have : θ = 1 := by simp [θ, hpos]
            linarith
          rw [hm1, neg_one_mul, neg_pos]
          exact neg_of_mul_pos_right hmul_pos hneg0.le
    · push Not at hex
      exact ⟨1, Or.inl rfl, fun i hui hvi ↦ False.elim (hvi (hex i hui))⟩
  exact ⟨U, e, hon, hnot, hdoes⟩

end LowerBoundAndFullSpark

/-! ### Frames Containing Canonical Basis Vectors (Section 4) -/

section CanonicalBasisVectors

/-- **Main Theorem of Section 4**: Any family of `2 * n - 2` vectors in `EuclideanSpace ℝ (Fin n)`
containing one or more canonical basis vectors `EuclideanSpace.basisFun (Fin n) ℝ j₀` cannot do
weak phase retrieval. -/
theorem not_doesWeakPhaseRetrieval_of_mem_canonicalBasis {n : ℕ}
    {x : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n)} {i₀ : Fin (2 * n - 2)} {j₀ : Fin n}
    (hx : x i₀ = EuclideanSpace.basisFun (Fin n) ℝ j₀) :
    ¬ DoesWeakPhaseRetrieval x := by
  classical
  intro hwpr
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have h0 : 2 * n - 2 = 0 := by omega
    have hi := i₀.2
    omega
  have hfs : IsFullSparkFamily x :=
    isFullSparkFamily_of_doesWeakPhaseRetrieval_of_eq (by omega) hwpr
  let others : Finset (Fin (2 * n - 2)) := Finset.univ.erase i₀
  have hothers_card : others.card = 2 * n - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    omega
  obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq (s := others) (n := n - 2)
    (by omega)
  let I : Finset (Fin (2 * n - 2)) := insert i₀ I₀
  have hi₀_not_I₀ : i₀ ∉ I₀ := fun hmem ↦ (Finset.mem_erase.mp (hI₀_sub hmem)).1 rfl
  have hi₀_mem_I : i₀ ∈ I := Finset.mem_insert_self i₀ I₀
  have hI_card : I.card = n - 1 := by
    rw [Finset.card_insert_of_notMem hi₀_not_I₀, hI₀_card]; omega
  have hIc_card : Iᶜ.card = n - 1 := by
    have hsum := Finset.card_compl_add_card I
    rw [Fintype.card_fin, hI_card] at hsum
    omega
  obtain ⟨u, hu_norm, hu_orth⟩ :=
    exists_unit_perp_of_span_lt_top x I (span_image_ne_top_of_card_lt x I (by omega))
  obtain ⟨v, hv_norm, hv_orth⟩ :=
    exists_unit_perp_of_span_lt_top x Iᶜ (span_image_ne_top_of_card_lt x Iᶜ (by omega))
  have hv_orth' : ∀ i ∉ (I : Set (Fin (2 * n - 2))), ⟪v, x i⟫_ℝ = 0 := fun i hi ↦
    hv_orth i (Finset.mem_compl.mpr hi)
  have hdisj := disjointSupport_add_sub_of_doesWeakPhaseRetrieval hwpr (I : Set (Fin (2 * n - 2)))
    hu_norm hv_norm hu_orth hv_orth'
  have hu_j0 : u j₀ = 0 := by
    have h := hu_orth i₀ hi₀_mem_I
    rw [hx, real_inner_comm, EuclideanSpace.basisFun_inner] at h
    exact h
  have hv_j0 : v j₀ = 0 := by
    rcases hdisj j₀ with hadd | hsub
    · have : u j₀ + v j₀ = 0 := hadd
      rwa [hu_j0, zero_add] at this
    · have : u j₀ - v j₀ = 0 := hsub
      rw [hu_j0, zero_sub, neg_eq_zero] at this
      exact this
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (Submodule.span ℝ {EuclideanSpace.basisFun (Fin n) ℝ j₀})ᗮ
  have hv_mem_K : v ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [EuclideanSpace.basisFun_inner]
    exact hv_j0
  let Psub : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap
  have hPsub_orth (i : (Iᶜ : Finset (Fin (2 * n - 2)))) :
      ⟪(⟨v, hv_mem_K⟩ : K), Psub (x i)⟫_ℝ = 0 := by
    change ⟪(⟨v, hv_mem_K⟩ : K), K.orthogonalProjectionOnto (x i)⟫_ℝ = 0
    rw [real_inner_comm, K.inner_orthogonalProjectionOnto_eq_of_mem_right, real_inner_comm]
    exact hv_orth i i.2
  have hK_fin : Module.finrank ℝ K = n - 1 := by
    have hne0 : EuclideanSpace.basisFun (Fin n) ℝ j₀ ≠ 0 :=
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.ne_zero j₀
    have hspan_dim :
        Module.finrank ℝ (Submodule.span ℝ {EuclideanSpace.basisFun (Fin n) ℝ j₀}) = 1 :=
      finrank_span_singleton hne0
    have hsum :=
      (Submodule.span ℝ {EuclideanSpace.basisFun (Fin n) ℝ j₀}).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hspan_dim] at hsum
    change 1 + Module.finrank ℝ K = n at hsum
    omega
  let S_K : Submodule ℝ K :=
    Submodule.span ℝ (Set.range fun i : (Iᶜ : Finset (Fin (2 * n - 2))) ↦ Psub (x i))
  have hSK_ne_top : S_K ≠ ⊤ := fun htop ↦ by
    have hmem_top : (⟨v, hv_mem_K⟩ : K) ∈ S_K := htop ▸ Submodule.mem_top
    have horth_self : ⟪(⟨v, hv_mem_K⟩ : K), (⟨v, hv_mem_K⟩ : K)⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ ⟪(⟨v, hv_mem_K⟩ : K), y⟫_ℝ = 0)
        ?_ (inner_zero_right _) (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hmem_top
      rintro _ ⟨i, rfl⟩
      exact hPsub_orth i
    have hv0 : v = 0 := by
      have : ⟪v, v⟫_ℝ = 0 := horth_self
      exact inner_self_eq_zero.mp this
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  have hSK_fin_lt : Module.finrank ℝ S_K < n - 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hSK_ne_top)
    rwa [finrank_top, hK_fin] at hlt
  have hnot_li_P : ¬ LinearIndependent ℝ
      (fun i : (Iᶜ : Finset (Fin (2 * n - 2))) ↦ Psub (x i)) := fun hli ↦ by
    have hcard := finrank_span_eq_card hli
    rw [Fintype.card_coe, hIc_card] at hcard
    change Module.finrank ℝ S_K = n - 1 at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li_P
  push Not at hnot_li_P
  obtain ⟨c, hcsum, j_nz, hcj⟩ := hnot_li_P
  have hsum_mem_orth : (∑ i : (Iᶜ : Finset (Fin (2 * n - 2))), c i • x i) ∈ Kᗮ := by
    have hP_sum : Psub (∑ i : (Iᶜ : Finset (Fin (2 * n - 2))), c i • x i) = 0 := by
      rw [map_sum]
      simp_rw [map_smul]
      exact hcsum
    have hker : (∑ i : (Iᶜ : Finset (Fin (2 * n - 2))), c i • x i) ∈
        K.orthogonalProjectionOnto.ker := hP_sum
    rwa [K.ker_orthogonalProjectionOnto] at hker
  have hK_orth : Kᗮ = Submodule.span ℝ {x i₀} := by
    rw [hx]
    exact Submodule.orthogonal_orthogonal _
  rw [hK_orth, Submodule.mem_span_singleton] at hsum_mem_orth
  obtain ⟨d, hd⟩ := hsum_mem_orth
  let J : Finset (Fin (2 * n - 2)) := insert i₀ Iᶜ
  have hi₀_not_Ic : i₀ ∉ Iᶜ := fun hmem ↦ (Finset.mem_compl.mp hmem) hi₀_mem_I
  have hJ_card : J.card = n := by
    rw [Finset.card_insert_of_notMem hi₀_not_Ic, hIc_card]
    omega
  have hJ_li : LinearIndependent ℝ (fun j : J ↦ x j) := hfs J hJ_card
  let g : J → ℝ := fun j ↦ if hj : j.1 = i₀ then -d else c ⟨j.1, by
    rcases Finset.mem_insert.mp j.2 with h1 | h2
    · exact False.elim (hj h1)
    · exact h2⟩
  have hg_sum : ∑ j : J, g j • x j = 0 := by
    let g' : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n) := fun k ↦
      if hk : k = i₀ then (-d) • x k else if hk' : k ∈ Iᶜ then c ⟨k, hk'⟩ • x k else 0
    have hg_eq : ∑ j : J, g j • x j = ∑ j ∈ J, g' j := by
      rw [← Finset.sum_coe_sort J (fun j ↦ g' j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (if hj : j.1 = i₀ then -d else _) • x j.1 =
        (if hk : j.1 = i₀ then (-d) • x j.1 else if hk' : j.1 ∈ Iᶜ then c ⟨j.1, hk'⟩ • x j.1 else 0)
      by_cases h1 : j.1 = i₀
      · split_ifs; rfl
      · have h2 : j.1 ∈ Iᶜ := (Finset.mem_insert.mp j.2).resolve_left h1
        split_ifs; rfl
    have hg'_sum : ∑ j ∈ J, g' j =
        (-d) • x i₀ + ∑ i : (Iᶜ : Finset (Fin (2 * n - 2))), c i • x i := by
      rw [Finset.sum_insert hi₀_not_Ic]
      have hhead : g' i₀ = (-d) • x i₀ := by simp [g']
      have htail : ∑ j ∈ Iᶜ, g' j =
          ∑ i : (Iᶜ : Finset (Fin (2 * n - 2))), c i • x i := by
        rw [← Finset.sum_coe_sort Iᶜ (fun j ↦ g' j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : (i : Fin (2 * n - 2)) ≠ i₀ := fun heq ↦ hi₀_not_Ic (heq ▸ i.2)
        change (if hk : (i : Fin (2 * n - 2)) = i₀ then (-d) • x i.1 else
          if hk' : (i : Fin (2 * n - 2)) ∈ Iᶜ then c ⟨i.1, hk'⟩ • x i.1 else 0) = c i • x i.1
        have hi2 : (i : Fin (2 * n - 2)) ∈ Iᶜ := i.2
        split_ifs
        · exact False.elim (hne (by assumption))
        · rfl
      rw [hhead, htail]
    rw [hg_eq, hg'_sum, ← hd, neg_smul, neg_add_cancel]
  have hg_zero := Fintype.linearIndependent_iff.mp hJ_li g hg_sum
  have hj_mem : j_nz.1 ∈ J := Finset.mem_insert_of_mem j_nz.2
  have hj_ne : j_nz.1 ≠ i₀ := fun heq ↦ hi₀_not_Ic (heq ▸ j_nz.2)
  have hcj_zero := hg_zero ⟨j_nz.1, hj_mem⟩
  rw [show g ⟨j_nz.1, hj_mem⟩ = c j_nz by simp [g, hj_ne]] at hcj_zero
  exact hcj hcj_zero

/-- Sharpness remark for Section 4: `stdTwoFrame = {e₀, e₁, e₀ + e₁}` has `3 = 2 * 2 - 1`
vectors, contains both canonical basis vectors of `ℝ²`, and still does weak phase retrieval. -/
theorem stdTwoFrame_contains_canonicalBasis_and_doesWeakPhaseRetrieval :
    stdTwoFrame 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
    stdTwoFrame 1 = EuclideanSpace.basisFun (Fin 2) ℝ 1 ∧
    DoesWeakPhaseRetrieval stdTwoFrame := by
  refine ⟨PiLp.ext fun i ↦ by fin_cases i <;> simp [EuclideanSpace.basisFun_apply],
    PiLp.ext fun i ↦ by fin_cases i <;> simp [EuclideanSpace.basisFun_apply],
    doesPhaseRetrieval_stdTwoFrame.doesWeakPhaseRetrieval⟩

/-- The 4-element full-spark frame in `ℝ³` from Section 4 Example:
`(1, 2, 3), (0, 1, 0), (0, -2, 3), (1, -2, -3)`. -/
def sec4ExampleFrame : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 2, 3]
  | 1 => WithLp.toLp 2 ![0, 1, 0]
  | 2 => WithLp.toLp 2 ![0, -2, 3]
  | 3 => WithLp.toLp 2 ![1, -2, -3]

@[simp, grind =]
theorem sec4ExampleFrame_apply_zero : sec4ExampleFrame 0 = WithLp.toLp 2 ![1, 2, 3] := rfl
@[simp, grind =]
theorem sec4ExampleFrame_apply_one : sec4ExampleFrame 1 = WithLp.toLp 2 ![0, 1, 0] := rfl
@[simp, grind =]
theorem sec4ExampleFrame_apply_two : sec4ExampleFrame 2 = WithLp.toLp 2 ![0, -2, 3] := rfl
@[simp, grind =]
theorem sec4ExampleFrame_apply_three : sec4ExampleFrame 3 = WithLp.toLp 2 ![1, -2, -3] := rfl

/-- `sec4ExampleFrame` is full spark in `ℝ³`. -/
theorem isFullSparkFamily_sec4ExampleFrame : IsFullSparkFamily sec4ExampleFrame := by
  rw [isFullSparkFamily_iff_isFullSpark (by decide : 3 < Fintype.card (Fin 4)),
    Matrix.isFullSpark_iff_forall_det_submatrix_ne_zero (by decide)]
  intro cols
  have h01 : cols 0 ≠ cols 1 := cols.injective.ne (by decide)
  have h02 : cols 0 ≠ cols 2 := cols.injective.ne (by decide)
  have h12 : cols 1 ≠ cols 2 := cols.injective.ne (by decide)
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq, vecMatrix_apply]
  revert h01 h02 h12
  generalize cols 0 = a
  generalize cols 1 = b
  generalize cols 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> norm_num

/-- `sec4ExampleFrame` is a finite frame in `ℝ³`. -/
theorem isFrame_sec4ExampleFrame : FiniteFrame.IsFrame ℝ sec4ExampleFrame :=
  isFullSparkFamily_sec4ExampleFrame.isFrame_of_le (by decide)

/-- `sec4ExampleFrame` contains the canonical basis vector `e₁` and therefore cannot do weak
phase retrieval in `ℝ³`. -/
theorem not_doesWeakPhaseRetrieval_sec4ExampleFrame :
    ¬ DoesWeakPhaseRetrieval sec4ExampleFrame := by
  refine not_doesWeakPhaseRetrieval_of_mem_canonicalBasis (i₀ := 1) (j₀ := 1) ?_
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- First coordinatewise 2D projection of `sec4ExampleFrame` (coordinates `0` and `1`). -/
def sec4Proj01 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 2]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![0, -2]
  | 3 => WithLp.toLp 2 ![1, -2]

/-- Second coordinatewise 2D projection of `sec4ExampleFrame` (coordinates `0` and `2`). -/
def sec4Proj02 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 3]
  | 1 => WithLp.toLp 2 ![0, 0]
  | 2 => WithLp.toLp 2 ![0, 3]
  | 3 => WithLp.toLp 2 ![1, -3]

/-- Third coordinatewise 2D projection of `sec4ExampleFrame` (coordinates `1` and `2`). -/
def sec4Proj12 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 3]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![-2, 3]
  | 3 => WithLp.toLp 2 ![-2, -3]

private lemma inner_sec4Proj01_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, sec4Proj01 0⟫_ℝ = u 0 + 2 * u 1 ∧
    ⟪u, sec4Proj01 1⟫_ℝ = u 1 ∧
    ⟪u, sec4Proj01 2⟫_ℝ = -2 * u 1 ∧
    ⟪u, sec4Proj01 3⟫_ℝ = u 0 - 2 * u 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  have h : ∀ i : Fin 4, ∀ a b : ℝ,
      sec4Proj01 i 0 = a → sec4Proj01 i 1 = b →
      sec4Proj01 i 0 * u 0 + sec4Proj01 i 1 * u 1 = a * u 0 + b * u 1 := by
    rintro i a b rfl rfl; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h 0 1 2 rfl rfl]; ring
  · rw [h 1 0 1 rfl rfl]; ring
  · rw [h 2 0 (-2) rfl rfl]; ring
  · rw [h 3 1 (-2) rfl rfl]; ring

private lemma inner_sec4Proj02_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, sec4Proj02 0⟫_ℝ = u 0 + 3 * u 1 ∧
    ⟪u, sec4Proj02 2⟫_ℝ = 3 * u 1 ∧
    ⟪u, sec4Proj02 3⟫_ℝ = u 0 - 3 * u 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  have h : ∀ i : Fin 4, ∀ a b : ℝ,
      sec4Proj02 i 0 = a → sec4Proj02 i 1 = b →
      sec4Proj02 i 0 * u 0 + sec4Proj02 i 1 * u 1 = a * u 0 + b * u 1 := by
    rintro i a b rfl rfl; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h 0 1 3 rfl rfl]; ring
  · rw [h 2 0 3 rfl rfl]; ring
  · rw [h 3 1 (-3) rfl rfl]; ring

private lemma inner_sec4Proj12_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, sec4Proj12 0⟫_ℝ = 2 * u 0 + 3 * u 1 ∧
    ⟪u, sec4Proj12 1⟫_ℝ = u 0 ∧
    ⟪u, sec4Proj12 2⟫_ℝ = -2 * u 0 + 3 * u 1 ∧
    ⟪u, sec4Proj12 3⟫_ℝ = -2 * u 0 - 3 * u 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  have h : ∀ i : Fin 4, ∀ a b : ℝ,
      sec4Proj12 i 0 = a → sec4Proj12 i 1 = b →
      sec4Proj12 i 0 * u 0 + sec4Proj12 i 1 * u 1 = a * u 0 + b * u 1 := by
    rintro i a b rfl rfl; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h 0 2 3 rfl rfl]
  · rw [h 1 1 0 rfl rfl]; ring
  · rw [h 2 (-2) 3 rfl rfl]
  · rw [h 3 (-2) (-3) rfl rfl]; ring

private lemma weaklySamePhase_finTwo_of_mul_eq {u v : EuclideanSpace ℝ (Fin 2)}
    (hprod : u 0 * u 1 = v 0 * v 1) : WeaklySamePhase u v := by
  rw [weaklySamePhase_iff_exists_mul_pos]
  by_cases hex : ∃ i₀ : Fin 2, u i₀ ≠ 0 ∧ v i₀ ≠ 0
  · obtain ⟨i₀, hui₀, hvi₀⟩ := hex
    have hprod' (i j : Fin 2) : u i * u j = v i * v j ∨ i = j := by
      fin_cases i <;> fin_cases j
      · exact Or.inr rfl
      · exact Or.inl hprod
      · change u 1 * u 0 = v 1 * v 0 ∨ _; exact Or.inl (by rw [mul_comm, hprod, mul_comm])
      · exact Or.inr rfl
    let θ := realSgn (u i₀ * v i₀)
    have hθ_ne : u i₀ * v i₀ ≠ 0 := mul_ne_zero hui₀ hvi₀
    have hθ : θ = 1 ∨ θ = -1 := by
      rcases lt_trichotomy (u i₀ * v i₀) 0 with hlt | heq | hlt
      · right; simp [θ, hlt]
      · exact False.elim (hθ_ne heq)
      · left; simp [θ, hlt]
    refine ⟨θ, hθ, fun i hui hvi ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      rcases lt_trichotomy (u i * v i) 0 with hlt | heq | hlt
      · have : θ = -1 := by simp [θ, hlt]
        rw [this]; linarith
      · exact False.elim (hθ_ne heq)
      · have : θ = 1 := by simp [θ, hlt]
        rw [this]; linarith
    · have hpair : u i₀ * u i = v i₀ * v i := (hprod' i₀ i).resolve_right (Ne.symm hi)
      have hmul_pos : 0 < (u i₀ * v i₀) * (u i * v i) := by
        have heq : (u i₀ * v i₀) * (u i * v i) = (u i₀ * u i) ^ 2 := by
          calc (u i₀ * v i₀) * (u i * v i) = (u i₀ * u i) * (v i₀ * v i) := by ring
            _ = (u i₀ * u i) * (u i₀ * u i) := by rw [hpair]
            _ = (u i₀ * u i) ^ 2 := by ring
        rw [heq]
        exact sq_pos_of_ne_zero (mul_ne_zero hui₀ hui)
      rcases hθ with h1 | hm1
      · have hpos0 : 0 < u i₀ * v i₀ := by
          by_contra hle
          have hlt : u i₀ * v i₀ < 0 := lt_of_le_of_ne (not_lt.mp hle) hθ_ne
          have : θ = -1 := by simp [θ, hlt]
          linarith
        rw [h1, one_mul]
        exact pos_of_mul_pos_right hmul_pos hpos0.le
      · have hneg0 : u i₀ * v i₀ < 0 := by
          by_contra hle
          have hpos : 0 < u i₀ * v i₀ := lt_of_le_of_ne (not_lt.mp hle) hθ_ne.symm
          have : θ = 1 := by simp [θ, hpos]
          linarith
        rw [hm1, neg_one_mul, neg_pos]
        exact neg_of_mul_pos_right hmul_pos hneg0.le
  · push Not at hex
    exact ⟨1, Or.inl rfl, fun i hui hvi ↦ False.elim (hvi (hex i hui))⟩

/-- Each of the three 2-coordinate projections `sec4Proj01`, `sec4Proj02`, `sec4Proj12` of
`sec4ExampleFrame` does weak phase retrieval in `ℝ²`. -/
theorem doesWeakPhaseRetrieval_sec4ExampleFrame_proj :
    DoesWeakPhaseRetrieval sec4Proj01 ∧
    DoesWeakPhaseRetrieval sec4Proj02 ∧
    DoesWeakPhaseRetrieval sec4Proj12 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    have hsq (i : Fin 4) : ⟪u, sec4Proj01 i⟫_ℝ ^ 2 = ⟪v, sec4Proj01 i⟫_ℝ ^ 2 := by
      rw [← sq_abs, huv i, sq_abs]
    obtain ⟨hu0, _, _, hu3⟩ := inner_sec4Proj01_eq u
    obtain ⟨hv0, _, _, hv3⟩ := inner_sec4Proj01_eq v
    have e0 := hsq 0; rw [hu0, hv0] at e0
    have e3 := hsq 3; rw [hu3, hv3] at e3
    exact weaklySamePhase_finTwo_of_mul_eq (by linarith)
  · intro u v huv
    have hsq (i : Fin 4) : ⟪u, sec4Proj02 i⟫_ℝ ^ 2 = ⟪v, sec4Proj02 i⟫_ℝ ^ 2 := by
      rw [← sq_abs, huv i, sq_abs]
    obtain ⟨hu0, _, hu3⟩ := inner_sec4Proj02_eq u
    obtain ⟨hv0, _, hv3⟩ := inner_sec4Proj02_eq v
    have e0 := hsq 0; rw [hu0, hv0] at e0
    have e3 := hsq 3; rw [hu3, hv3] at e3
    exact weaklySamePhase_finTwo_of_mul_eq (by linarith)
  · intro u v huv
    have hsq (i : Fin 4) : ⟪u, sec4Proj12 i⟫_ℝ ^ 2 = ⟪v, sec4Proj12 i⟫_ℝ ^ 2 := by
      rw [← sq_abs, huv i, sq_abs]
    obtain ⟨hu0, _, hu2, _⟩ := inner_sec4Proj12_eq u
    obtain ⟨hv0, _, hv2, _⟩ := inner_sec4Proj12_eq v
    have e0 := hsq 0; rw [hu0, hv0] at e0
    have e2 := hsq 2; rw [hu2, hv2] at e2
    exact weaklySamePhase_finTwo_of_mul_eq (by linarith)

/-- Boundary witness at `n = 1`: when `n = 1`, `2 * n - 2 = 0`, and the empty family in `ℝ¹`
does weak phase retrieval (while containing no canonical basis vector). -/
theorem exists_empty_doesWeakPhaseRetrieval_finOne :
    ∃ x : Fin (2 * 1 - 2) → EuclideanSpace ℝ (Fin 1), DoesWeakPhaseRetrieval x := by
  refine ⟨Fin.elim0, fun u v _ ↦ ?_⟩
  rw [weaklySamePhase_iff_exists_mul_pos]
  by_cases hu0 : u 0 = 0
  · exact ⟨1, Or.inl rfl, fun i hui _ ↦ False.elim (hui (by rw [Subsingleton.elim i 0, hu0]))⟩
  · by_cases hv0 : v 0 = 0
    · exact ⟨1, Or.inl rfl, fun i _ hvi ↦ False.elim (hvi (by rw [Subsingleton.elim i 0, hv0]))⟩
    · rcases lt_trichotomy (u 0 * v 0) 0 with hlt | heq | hlt
      · exact ⟨-1, Or.inr rfl, fun i _ _ ↦ by rw [Subsingleton.elim i 0]; linarith⟩
      · exact False.elim (mul_ne_zero hu0 hv0 heq)
      · exact ⟨1, Or.inl rfl, fun i _ _ ↦ by rw [Subsingleton.elim i 0]; linarith⟩

end CanonicalBasisVectors

end Papers.arxiv_2301_03520
