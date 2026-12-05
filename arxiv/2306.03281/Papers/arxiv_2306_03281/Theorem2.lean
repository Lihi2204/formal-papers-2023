module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, Jean Lelis, Diego Marques,
   Pavel Trojovský, "On the Exceptional Set of Transcendental Entire Functions in Several
   Variables", arXiv:2306.03281 (v1), https://arxiv.org/abs/2306.03281v1, DOI:
   https://doi.org/10.1017/S0004972723001041. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import Papers.arxiv_2306_03281.Defs

import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2306_03281.AlgebraicEntire
import Papers.arxiv_2306_03281.Theorem2Poly

/-!
# Multivariate Interpolation by Transcendental Entire Functions (`arXiv:2306.03281v1`)

Main multivariate interpolation theorem (`teo2_exists_uncountable_transcendentalEntire`) of
Alves--Lelis--Marques--Trojovský (`main.tex`), its univariate
specialization (`lemma1_exists_uncountable_transcendentalEntire`), the missing-origin counterexample
for the unguarded univariate statement (`erratum_lemma1_missing_zero_inter`), and joint
intended-domain non-vacuity witnesses (`teo2_nonvacuity_witness` and `lemma1_nonvacuity_witness`).

## Main declarations

* `Papers.arxiv_2306_03281.erratum_lemma1_missing_zero_inter`: counterexample showing that the
  univariate lemma fails without the origin intersection hypothesis `0 ∈ A → (E 0 ∩ K).Nonempty`.
* `Papers.arxiv_2306_03281.teo2_exists_uncountable_transcendentalEntire`: multivariate
  interpolation theorem for all `0 < m` (with no `0 ∈ K` assumption).
* `Papers.arxiv_2306_03281.lemma1_exists_uncountable_transcendentalEntire`: repaired univariate
  specialization obtained from the `m = 1` case.
* `Papers.arxiv_2306_03281.teo2_nonvacuity_witness`: joint intended-domain non-vacuity witness at
  `m = 2` with `0 ∉ K` and `0 ∈ X`.
* `Papers.arxiv_2306_03281.lemma1_nonvacuity_witness`: joint intended-domain non-vacuity witness
  for the univariate specialization with `0 ∉ K` and `0 ∈ A`.

## Source correspondence

In `main.tex`:

* Lines 153--155: refuted by
  `Papers.arxiv_2306_03281.erratum_lemma1_missing_zero_inter` and repaired in
  `Papers.arxiv_2306_03281.lemma1_exists_uncountable_transcendentalEntire`, with joint
  non-vacuity confirmed by `Papers.arxiv_2306_03281.lemma1_nonvacuity_witness`.
* Lines 201--203: formalized (with the tacit positive-dimension hypothesis
  `0 < m` from line 243) in
  `Papers.arxiv_2306_03281.teo2_exists_uncountable_transcendentalEntire`, with joint
  non-vacuity confirmed by `Papers.arxiv_2306_03281.teo2_nonvacuity_witness`.

## Formalization notes

* `main.tex:153-155` (`\label{lemma1}`, `arXiv:2306.03281v1`):
  the stated univariate lemma omits the origin compatibility hypothesis
  `0 ∈ A → (E 0 ∩ K).Nonempty` (which is explicitly included in `\label{teo2}` on line 202).
  Since every power series `f ∈ K[[z]]` satisfies `f 0 = c 0 ∈ K`, taking `A = {0}`,
  `K = ℚ + iℚ`, and `E _ = (ℚ + √2) + iℚ` yields an empty solution set
  (`Papers.arxiv_2306_03281.erratum_lemma1_missing_zero_inter`), repaired with the exact sharp
  hypothesis in `Papers.arxiv_2306_03281.lemma1_exists_uncountable_transcendentalEntire`.
-/

public section

namespace Papers.arxiv_2306_03281

private lemma dense_homeomorph_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (φ : α ≃ₜ β) {s : Set α} (hs : Dense s) : Dense (φ '' s) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hyU⟩
  obtain ⟨x, hxU, hxs⟩ :=
    dense_iff_inter_open.mp hs (φ ⁻¹' U) (hU.preimage φ.continuous) ⟨φ.symm y, by simpa using hyU⟩
  exact ⟨φ x, hxU, ⟨x, hxs, rfl⟩⟩

private lemma dense_affine_image {E : Set ℂ} (hE : Dense E) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Dense ((fun ζ ↦ a⁻¹ * (ζ - b)) '' E) := by
  let φ : ℂ ≃ₜ ℂ := (Homeomorph.subRight b).trans (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha))
  change Dense (φ '' E)
  exact dense_homeomorph_image φ hE

/-- Counterexample showing that the univariate interpolation lemma fails without the origin
intersection hypothesis `0 ∈ A → (E 0 ∩ K).Nonempty`: taking `A = {0}`, `K = ℚ + iℚ`, and
`E _ = (ℚ + √2) + iℚ`, no power series in `K[[z]]` can satisfy `f(0) ∈ E 0`. -/
theorem erratum_lemma1_missing_zero_inter :
    ∃ (A : Set ℂ) (K : Set ℂ) (E : ℂ → Set ℂ),
      A.Countable ∧ Dense K ∧ (∀ α ∈ A, Dense (E α)) ∧
        (¬ ∃ f : ℂ → ℂ,
          (∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) ∧
            Complex.IsTranscendentalEntire f ∧ ∀ α ∈ A, f α ∈ E α) ∧
        ({f : ℂ → ℂ |
          (∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) ∧
            Complex.IsTranscendentalEntire f ∧ ∀ α ∈ A, f α ∈ E α}).Countable := by
  let A : Set ℂ := {0}
  let K : Set ℂ := {z : ℂ | (∃ q : ℚ, (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im}
  let E : ℂ → Set ℂ :=
    fun _ ↦ {z : ℂ | (∃ q : ℚ, (q : ℝ) = z.re - Real.sqrt 2) ∧ ∃ r : ℚ, (r : ℝ) = z.im}
  have hnot : ¬ ∃ f : ℂ → ℂ,
      (∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) ∧
        Complex.IsTranscendentalEntire f ∧ ∀ α ∈ A, f α ∈ E α := by
    rintro ⟨f, hc, -, hfE⟩
    have hF : HasPowerSeriesCoeffIn (m := 1) K (fun z : Fin 1 → ℂ ↦ f (z 0)) :=
      hasPowerSeriesCoeffIn_one_comp_iff.mpr hc
    have hf0K : f 0 ∈ K := hF.apply_zero_mem
    have hf0E : f 0 ∈ E 0 := hfE 0 rfl
    obtain ⟨⟨q₁, hq₁⟩, -⟩ := hf0K
    obtain ⟨⟨q₂, hq₂⟩, -⟩ := hf0E
    have hsqrt : ((q₁ - q₂ : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      linarith
    exact irrational_sqrt_two ⟨q₁ - q₂, hsqrt⟩
  have hE : ∀ α ∈ A, Dense (E α) := by
    intro α _
    let φ : ℂ ≃ₜ ℂ := Homeomorph.addLeft ((Real.sqrt 2 : ℝ) : ℂ)
    have himg : φ '' K = E α := by
      ext z
      constructor
      · rintro ⟨w, ⟨⟨q, hq⟩, ⟨r, hr⟩⟩, rfl⟩
        exact ⟨⟨q, by simp [φ, hq]⟩, ⟨r, by simp [φ, hr]⟩⟩
      · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
        refine ⟨z - (Real.sqrt 2 : ℝ), ⟨⟨q, by simp [hq]⟩, ⟨r, by simp [hr]⟩⟩, ?_⟩
        simp [φ]
    rw [← himg]
    exact dense_homeomorph_image φ dense_rat_complex
  have hcard : ({f : ℂ → ℂ |
      (∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) ∧
        Complex.IsTranscendentalEntire f ∧ ∀ α ∈ A, f α ∈ E α}).Countable := by
    have hempty : {f : ℂ → ℂ |
        (∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) ∧
          Complex.IsTranscendentalEntire f ∧ ∀ α ∈ A, f α ∈ E α} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ hnot ⟨f, hf⟩
    rw [hempty]
    exact Set.countable_empty
  exact ⟨A, K, E, Set.countable_singleton 0, dense_rat_complex, hE, hnot, hcard⟩

private def suppVars {m : ℕ} (k : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ k i ≠ 0

private def properNonemptyFinsets (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S : Finset (Fin m) ↦ S.Nonempty ∧ S ≠ Finset.univ

private def proj {m : ℕ} (S : Finset (Fin m)) (z : Fin m → ℂ) : Fin S.card → ℂ :=
  fun j ↦ z (S.orderEmbOfFin rfl j)

private def extendZero {m : ℕ} (S : Finset (Fin m)) (w : Fin S.card → ℂ) : Fin m → ℂ :=
  fun i ↦ if hi : i ∈ S then w ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

private def liftExp {m : ℕ} (S : Finset (Fin m)) (β : Fin S.card → ℕ) : Fin m → ℕ :=
  fun i ↦ if hi : i ∈ S then β ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) + 1 else 0

private def dropExp {m : ℕ} (S : Finset (Fin m)) (k : Fin m → ℕ) : Fin S.card → ℕ :=
  fun j ↦ k (S.orderEmbOfFin rfl j) - 1

private def pivotFun (m n : ℕ) : Fin m → ℕ :=
  fun i ↦ if i.1 = 0 then n + 1 else 1

private lemma univ_ne_empty_of_pos {m : ℕ} (hm : 0 < m) :
    (Finset.univ : Finset (Fin m)) ≠ ∅ := by
  rw [← Finset.nonempty_iff_ne_empty]
  exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩

private lemma suppVars_pivotFun {m : ℕ} (n : ℕ) :
    suppVars (pivotFun m n) = Finset.univ := by
  ext i
  rw [suppVars, Finset.mem_filter]
  by_cases hi : i.1 = 0 <;> simp [pivotFun, hi]

private lemma orderIsoOfFin_symm_orderEmbOfFin {m : ℕ} (S : Finset (Fin m)) (j : Fin S.card)
    (hj : S.orderEmbOfFin rfl j ∈ S) :
    (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl j, hj⟩ = j := by
  have h1 : (⟨S.orderEmbOfFin rfl j, hj⟩ : S) = S.orderIsoOfFin rfl j := by
    apply Subtype.ext
    exact (Finset.coe_orderIsoOfFin_apply S rfl j).symm
  rw [h1, (S.orderIsoOfFin rfl).symm_apply_apply]

private lemma extendZero_proj {m : ℕ} (S : Finset (Fin m)) {u : Fin m → ℂ}
    (hu : ∀ i ∉ S, u i = 0) : extendZero S (proj S u) = u := by
  ext i
  by_cases hi : i ∈ S
  · simp only [extendZero, hi, ↓reduceDIte, proj]
    congr 1
    rw [← Finset.coe_orderIsoOfFin_apply S rfl]
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
  · simp only [extendZero, hi, ↓reduceDIte]
    exact (hu i hi).symm

private lemma suppVars_liftExp {m : ℕ} (S : Finset (Fin m)) (β : Fin S.card → ℕ) :
    suppVars (liftExp S β) = S := by
  ext i
  rw [suppVars, Finset.mem_filter]
  by_cases hi : i ∈ S <;> simp [liftExp, hi]

private lemma liftExp_dropExp {m : ℕ} (S : Finset (Fin m)) {k : Fin m → ℕ}
    (hk : suppVars k = S) : liftExp S (dropExp S k) = k := by
  ext i
  by_cases hi : i ∈ S
  · have hki : k i ≠ 0 := by
      have hi' : i ∈ suppVars k := hk ▸ hi
      exact (Finset.mem_filter.mp hi').2
    have heq : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
      rw [← Finset.coe_orderIsoOfFin_apply S rfl]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
    simp only [liftExp, hi, ↓reduceDIte, dropExp, heq]
    omega
  · have hki : k i = 0 := by
      have hi' : i ∉ suppVars k := hk ▸ hi
      simpa [suppVars] using hi'
    simp only [liftExp, hi, ↓reduceDIte, hki]

private lemma dropExp_liftExp {m : ℕ} (S : Finset (Fin m)) (β : Fin S.card → ℕ) :
    dropExp S (liftExp S β) = β := by
  ext j
  have hj : S.orderEmbOfFin rfl j ∈ S := Finset.orderEmbOfFin_mem S rfl j
  simp only [dropExp, liftExp, hj, ↓reduceDIte, orderIsoOfFin_symm_orderEmbOfFin]
  omega

private lemma prod_pow_liftExp {m : ℕ} (S : Finset (Fin m)) (β : Fin S.card → ℕ)
    (z : Fin m → ℂ) :
    (∏ i ∈ S, z i) * ∏ j : Fin S.card, proj S z j ^ β j =
      ∏ i : Fin m, z i ^ liftExp S β i := by
  have hsplit : ∏ i : Fin m, z i ^ liftExp S β i =
      (∏ i ∈ S, z i ^ liftExp S β i) * ∏ i ∈ Finset.univ \ S, z i ^ liftExp S β i := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  have hout : ∏ i ∈ Finset.univ \ S, z i ^ liftExp S β i = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp [liftExp, hnot]
  rw [hsplit, hout, mul_one]
  have hbij : (∏ i ∈ S, if hi : i ∈ S then z i ^ β ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 1) =
      ∏ j : Fin S.card, proj S z j ^ β j := by
    refine Finset.prod_bij (fun i hi ↦ (S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j _ ↦ ⟨S.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem S rfl j, ?_⟩)
      fun i hi ↦ ?_
    · have h' := congrArg (S.orderIsoOfFin rfl) h
      simpa using h'
    · exact orderIsoOfFin_symm_orderEmbOfFin S j (Finset.orderEmbOfFin_mem S rfl j)
    · have heq : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
        rw [← Finset.coe_orderIsoOfFin_apply S rfl]
        exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
      simp only [hi, ↓reduceDIte, proj, heq]
  rw [← hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [hi, ↓reduceDIte, liftExp, pow_succ']

private lemma exists_origin_coeff {m : ℕ} {X : Set (Fin m → ℂ)} {K : Set ℂ} (hK : Dense K)
    {E : (Fin m → ℂ) → Set ℂ} (h0 : (0 : Fin m → ℂ) ∈ X → (E 0 ∩ K).Nonempty) :
    ∃ a₀ ∈ K, (0 : Fin m → ℂ) ∈ X → a₀ ∈ E 0 := by
  by_cases hx0 : (0 : Fin m → ℂ) ∈ X
  · obtain ⟨a₀, haE, haK⟩ := h0 hx0
    exact ⟨a₀, haK, fun _ ↦ haE⟩
  · obtain ⟨a₀, haK, -⟩ := hK.exists_mem_open isOpen_univ Set.univ_nonempty
    exact ⟨a₀, haK, fun h ↦ absurd h hx0⟩

private lemma exists_subset_branch {m : ℕ} {X : Set (Fin m → ℂ)} (hX : X.Countable)
    {K : Set ℂ} {E : (Fin m → ℂ) → Set ℂ} (hE : ∀ u ∈ X, Dense (E u)) (a₀ : ℂ)
    (ih : ∀ k < m, 0 < k → ∀ (X' : Set (Fin k → ℂ)), X'.Countable →
      ∀ (E' : (Fin k → ℂ) → Set ℂ), (∀ w ∈ X', Dense (E' w)) →
      ((0 : Fin k → ℂ) ∈ X' → (E' 0 ∩ K).Nonempty) →
      ¬ ({f : (Fin k → ℂ) → ℂ |
          HasPowerSeriesCoeffIn K f ∧ IsTranscendentalEntire f ∧ ∀ w ∈ X', f w ∈ E' w}).Countable)
    (fPrev : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ)
    (S : Finset (Fin m)) (hSQ : S ∈ properNonemptyFinsets m) :
    ∃ p : ((Fin S.card → ℕ) → ℂ) × ((Fin S.card → ℂ) → ℂ),
      (∀ β, p.1 β ∈ K) ∧
      (∀ w, HasSum (fun β ↦ p.1 β * ∏ j, w j ^ β j) (p.2 w)) ∧
      (∀ u ∈ X, (∀ i, u i ≠ 0 ↔ i ∈ S) →
        a₀ + (∑ T ∈ S.ssubsets.filter Finset.Nonempty, (∏ i ∈ T, u i) * fPrev T (proj T u)) +
          (∏ i ∈ S, u i) * p.2 (proj S u) ∈ E u) := by
  obtain ⟨-, hSne, hSnu⟩ := Finset.mem_filter.mp hSQ
  have hk_pos : 0 < S.card := hSne.card_pos
  have hk_lt : S.card < m := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hSnu
    simpa using Finset.card_lt_card hss
  let XS : Set (Fin m → ℂ) := {u ∈ X | ∀ i, u i ≠ 0 ↔ i ∈ S}
  let X' : Set (Fin S.card → ℂ) := proj S '' XS
  have hX' : X'.Countable := (hX.mono fun u hu ↦ (Set.mem_sep_iff.mp hu).1).image (proj S)
  let Θ : (Fin m → ℂ) → ℂ := fun z ↦
    a₀ + ∑ T ∈ S.ssubsets.filter Finset.Nonempty, (∏ i ∈ T, z i) * fPrev T (proj T z)
  let E' : (Fin S.card → ℂ) → Set ℂ := fun w ↦
    (fun ζ ↦ (∏ i ∈ S, extendZero S w i)⁻¹ * (ζ - Θ (extendZero S w))) '' E (extendZero S w)
  have hE' : ∀ w ∈ X', Dense (E' w) := by
    rintro w hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨huX, huS⟩ := Set.mem_sep_iff.mp hu
    have hu_ext : extendZero S (proj S u) = u :=
      extendZero_proj S fun i hi ↦ not_not.mp ((huS i).not.mpr hi)
    have hprod_ne : ∏ i ∈ S, u i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ (huS i).mpr hi
    simpa [E', hu_ext] using dense_affine_image (hE u huX) hprod_ne (Θ u)
  have h0' : (0 : Fin S.card → ℂ) ∈ X' → (E' 0 ∩ K).Nonempty := by
    rintro ⟨u, hu, hu0⟩
    exfalso
    obtain ⟨-, huS⟩ := Set.mem_sep_iff.mp hu
    obtain ⟨i₀, hi₀⟩ := hSne
    have hval : u i₀ = 0 := by
      let j₀ : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨i₀, hi₀⟩
      have hj₀ : proj S u j₀ = 0 := congrFun hu0 j₀
      have heq : S.orderEmbOfFin rfl j₀ = i₀ := by
        rw [← Finset.coe_orderIsoOfFin_apply S rfl]
        exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i₀, hi₀⟩)
      simpa [proj, heq] using hj₀
    exact ((huS i₀).mpr hi₀) hval
  have hunct := ih S.card hk_lt hk_pos X' hX' E' hE' h0'
  have hne_set : ({f : (Fin S.card → ℂ) → ℂ |
      HasPowerSeriesCoeffIn K f ∧ IsTranscendentalEntire f ∧ ∀ w ∈ X', f w ∈ E' w}).Nonempty := by
    by_contra hmt
    exact hunct (Set.not_nonempty_iff_eq_empty.mp hmt ▸ Set.countable_empty)
  obtain ⟨fS, hfSK, -, hfSE⟩ := hne_set
  obtain ⟨cS, hcSK, hcSsum⟩ := hasPowerSeriesCoeffIn_iff.mp hfSK
  refine ⟨(cS, fS), hcSK, hcSsum, fun u huX huS ↦ ?_⟩
  have hwX' : proj S u ∈ X' := ⟨u, ⟨huX, huS⟩, rfl⟩
  obtain ⟨ζ, hζE, hζeq⟩ := hfSE (proj S u) hwX'
  have hu_ext : extendZero S (proj S u) = u :=
    extendZero_proj S fun i hi ↦ not_not.mp ((huS i).not.mpr hi)
  have hprod_ne : ∏ i ∈ S, u i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ (huS i).mpr hi
  rw [hu_ext] at hζE hζeq
  have hcalc : Θ u + (∏ i ∈ S, u i) * fS (proj S u) = ζ := by
    rw [← hζeq, mul_inv_cancel_left₀ hprod_ne]
    ring
  dsimp only [Θ] at hcalc
  rw [add_assoc, ← add_assoc, hcalc]
  exact hζE

private lemma subset_family_step {m : ℕ} {X : Set (Fin m → ℂ)} (hX : X.Countable)
    {K : Set ℂ} {E : (Fin m → ℂ) → Set ℂ} (hE : ∀ u ∈ X, Dense (E u)) (a₀ : ℂ)
    (ih : ∀ k < m, 0 < k → ∀ (X' : Set (Fin k → ℂ)), X'.Countable →
      ∀ (E' : (Fin k → ℂ) → Set ℂ), (∀ w ∈ X', Dense (E' w)) →
      ((0 : Fin k → ℂ) ∈ X' → (E' 0 ∩ K).Nonempty) →
      ¬ ({f : (Fin k → ℂ) → ℂ |
          HasPowerSeriesCoeffIn K f ∧ IsTranscendentalEntire f ∧ ∀ w ∈ X', f w ∈ E' w}).Countable)
    (d : ℕ)
    (cPrev : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ)
    (fPrev : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ)
    (hPrev : ∀ S ∈ properNonemptyFinsets m, S.card ≤ d →
      (∀ β, cPrev S β ∈ K) ∧
      (∀ w, HasSum (fun β ↦ cPrev S β * ∏ j, w j ^ β j) (fPrev S w)) ∧
      (∀ u ∈ X, (∀ i, u i ≠ 0 ↔ i ∈ S) →
        a₀ + ∑ T ∈ properNonemptyFinsets m, (∏ i ∈ T, u i) * fPrev T (proj T u) ∈ E u)) :
    ∃ (cNew : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ)
      (fNew : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ),
      ∀ S ∈ properNonemptyFinsets m, S.card ≤ d + 1 →
        (∀ β, cNew S β ∈ K) ∧
        (∀ w, HasSum (fun β ↦ cNew S β * ∏ j, w j ^ β j) (fNew S w)) ∧
        (∀ u ∈ X, (∀ i, u i ≠ 0 ↔ i ∈ S) →
          a₀ + ∑ T ∈ properNonemptyFinsets m, (∏ i ∈ T, u i) * fNew T (proj T u) ∈ E u) := by
  classical
  have hbranch : ∀ S : Finset (Fin m),
      ∃ p : ((Fin S.card → ℕ) → ℂ) × ((Fin S.card → ℂ) → ℂ),
        (S ∈ properNonemptyFinsets m → S.card = d + 1 →
          (∀ β, p.1 β ∈ K) ∧
          (∀ w, HasSum (fun β ↦ p.1 β * ∏ j, w j ^ β j) (p.2 w)) ∧
          (∀ u ∈ X, (∀ i, u i ≠ 0 ↔ i ∈ S) →
            a₀ + (∑ T ∈ S.ssubsets.filter Finset.Nonempty,
              (∏ i ∈ T, u i) * fPrev T (proj T u)) + (∏ i ∈ S, u i) * p.2 (proj S u) ∈ E u)) := by
    intro S
    by_cases hS : S ∈ properNonemptyFinsets m
    · obtain ⟨p, hp⟩ := exists_subset_branch hX hE a₀ ih fPrev S hS
      exact ⟨p, fun _ _ ↦ hp⟩
    · exact ⟨(fun _ ↦ 0, fun _ ↦ 0), fun hSQ _ ↦ absurd hSQ hS⟩
  let cNew : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ := fun S ↦
    if S ∈ properNonemptyFinsets m ∧ S.card = d + 1 then (Classical.choose (hbranch S)).1
    else cPrev S
  let fNew : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ := fun S ↦
    if S ∈ properNonemptyFinsets m ∧ S.card = d + 1 then (Classical.choose (hbranch S)).2
    else fPrev S
  refine ⟨cNew, fNew, fun S hSQ hSle ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hSle) with hlt | heq
  · have hne : S.card ≠ d + 1 := Nat.ne_of_lt hlt
    have hc_eq : cNew S = cPrev S := by simp [cNew, hne]
    have hf_eq : fNew S = fPrev S := by simp [fNew, hne]
    obtain ⟨hcP, hfP, hEP⟩ := hPrev S hSQ (Nat.le_of_lt_succ hlt)
    refine ⟨fun β ↦ by rw [hc_eq]; exact hcP β, fun w ↦ by rw [hc_eq, hf_eq]; exact hfP w,
      fun u huX huS ↦ ?_⟩
    have hsum_eq : ∑ T ∈ properNonemptyFinsets m, (∏ i ∈ T, u i) * fNew T (proj T u) =
        ∑ T ∈ properNonemptyFinsets m, (∏ i ∈ T, u i) * fPrev T (proj T u) := by
      refine Finset.sum_congr rfl fun T hTQ ↦ ?_
      by_cases hTd : T.card = d + 1
      · have hTS : T ≠ S := fun h ↦ hne (h ▸ hTd)
        have hnot_sub : ¬ (T ⊆ S) := fun hsub ↦ by
          have hcard : T.card ≤ S.card := Finset.card_le_card hsub
          exact hTS (Finset.eq_of_subset_of_card_le hsub (by omega))
        obtain ⟨i₀, hi₀T, hi₀S⟩ := Finset.not_subset.mp hnot_sub
        have hprod0 : ∏ i ∈ T, u i = 0 :=
          Finset.prod_eq_zero hi₀T (not_not.mp ((huS i₀).not.mpr hi₀S))
        simp [hprod0]
      · simp [fNew, hTd]
    rw [hsum_eq]
    exact hEP u huX huS
  · have hcond : S ∈ properNonemptyFinsets m ∧ S.card = d + 1 := ⟨hSQ, heq⟩
    have hc_eq : cNew S = (Classical.choose (hbranch S)).1 := by simp [cNew, hcond]
    have hf_eq : fNew S = (Classical.choose (hbranch S)).2 := by simp [fNew, hcond]
    obtain ⟨hcS, hfS, hES⟩ := Classical.choose_spec (hbranch S) hSQ heq
    refine ⟨fun β ↦ by rw [hc_eq]; exact hcS β, fun w ↦ by rw [hc_eq, hf_eq]; exact hfS w,
      fun u huX huS ↦ ?_⟩
    have hsum_eq :
        ∑ T ∈ properNonemptyFinsets m, (∏ i ∈ T, u i) * fNew T (proj T u) =
          (∑ T ∈ S.ssubsets.filter Finset.Nonempty, (∏ i ∈ T, u i) * fPrev T (proj T u)) +
            (∏ i ∈ S, u i) * (Classical.choose (hbranch S)).2 (proj S u) := by
      have hsplit := Finset.add_sum_erase (properNonemptyFinsets m)
        (fun T ↦ (∏ i ∈ T, u i) * fNew T (proj T u)) hSQ
      rw [← hsplit, hf_eq, add_comm]
      congr 1
      have hsub_ss : S.ssubsets.filter Finset.Nonempty ⊆ (properNonemptyFinsets m).erase S := by
        intro T hT
        obtain ⟨hTss, hTne⟩ := Finset.mem_filter.mp hT
        have hTsub : T ⊆ S := (Finset.mem_ssubsets.mp hTss).1
        have hTneS : T ≠ S := (Finset.ssubset_iff_subset_ne.mp (Finset.mem_ssubsets.mp hTss)).2
        have hTnu : T ≠ Finset.univ := fun h ↦ by
          have hle : (Finset.univ : Finset (Fin m)).card ≤ S.card :=
            h ▸ Finset.card_le_card hTsub
          have heq_card : S.card = (Finset.univ : Finset (Fin m)).card :=
            le_antisymm (Finset.card_le_univ S) hle
          exact (Finset.mem_filter.mp hSQ).2.2 (Finset.eq_univ_of_card S heq_card)
        exact Finset.mem_erase.mpr
          ⟨hTneS, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne, hTnu⟩⟩
      rw [← Finset.sum_subset hsub_ss]
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hTss : T ⊂ S := Finset.mem_ssubsets.mp (Finset.mem_filter.mp hT).1
        have hTlt : T.card < d + 1 := heq ▸ Finset.card_lt_card hTss
        simp [fNew, Nat.ne_of_lt hTlt]
      · intro T hTer hTnot
        obtain ⟨hTneS, hTQ⟩ := Finset.mem_erase.mp hTer
        have hTne : T.Nonempty := (Finset.mem_filter.mp hTQ).2.1
        have hnot_sub : ¬ (T ⊆ S) := fun hsub ↦
          hTnot (Finset.mem_filter.mpr
            ⟨Finset.mem_ssubsets.mpr (lt_of_le_of_ne hsub hTneS), hTne⟩)
        obtain ⟨i₀, hi₀T, hi₀S⟩ := Finset.not_subset.mp hnot_sub
        have hui₀ : u i₀ = 0 := not_not.mp ((huS i₀).not.mpr hi₀S)
        simp [Finset.prod_eq_zero hi₀T hui₀]
    rw [hsum_eq, ← add_assoc]
    exact hES u huX huS

private lemma exists_subset_family {m : ℕ} {X : Set (Fin m → ℂ)} (hX : X.Countable)
    {K : Set ℂ} {E : (Fin m → ℂ) → Set ℂ} (hE : ∀ u ∈ X, Dense (E u)) (a₀ : ℂ)
    (ih : ∀ k < m, 0 < k → ∀ (X' : Set (Fin k → ℂ)), X'.Countable →
      ∀ (E' : (Fin k → ℂ) → Set ℂ), (∀ w ∈ X', Dense (E' w)) →
      ((0 : Fin k → ℂ) ∈ X' → (E' 0 ∩ K).Nonempty) →
      ¬ ({f : (Fin k → ℂ) → ℂ |
          HasPowerSeriesCoeffIn K f ∧ IsTranscendentalEntire f ∧ ∀ w ∈ X', f w ∈ E' w}).Countable) :
    ∃ (cFam : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ)
      (fFam : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ),
      ∀ S ∈ properNonemptyFinsets m,
        (∀ β, cFam S β ∈ K) ∧
        (∀ w, HasSum (fun β ↦ cFam S β * ∏ j, w j ^ β j) (fFam S w)) ∧
        (∀ u ∈ X, (∀ i, u i ≠ 0 ↔ i ∈ S) →
          a₀ + ∑ T ∈ properNonemptyFinsets m, (∏ i ∈ T, u i) * fFam T (proj T u) ∈ E u) := by
  have hstep : ∀ d : ℕ, ∃ (cFam : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ)
      (fFam : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ),
      ∀ S ∈ properNonemptyFinsets m, S.card ≤ d →
        (∀ β, cFam S β ∈ K) ∧
        (∀ w, HasSum (fun β ↦ cFam S β * ∏ j, w j ^ β j) (fFam S w)) ∧
        (∀ u ∈ X, (∀ i, u i ≠ 0 ↔ i ∈ S) →
          a₀ + ∑ T ∈ properNonemptyFinsets m, (∏ i ∈ T, u i) * fFam T (proj T u) ∈ E u) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun S hS hle ↦ ?_⟩
      have hpos : 0 < S.card := (Finset.mem_filter.mp hS).2.1.card_pos
      omega
    | succ d ih_d =>
      obtain ⟨cPrev, fPrev, hPrev⟩ := ih_d
      exact subset_family_step hX hE a₀ ih d cPrev fPrev hPrev
  obtain ⟨cFam, fFam, hFam⟩ := hstep m
  exact ⟨cFam, fFam, fun S hS ↦ hFam S hS (by simpa using Finset.card_le_univ S)⟩

private lemma exists_seq_enum {m : ℕ} (hm : 0 < m) {X : Set (Fin m → ℂ)} (hX : X.Countable) :
    ∃ (u : ℕ → Fin m → ℂ), (∀ n i, u n i ≠ 0) ∧ u.Injective ∧
      ∀ v ∈ X, (∀ i, v i ≠ 0) → ∃ n : ℕ, u n = v := by
  let Xtop : Set (Fin m → ℂ) := {v ∈ X | ∀ i, v i ≠ 0}
  let Rnat : Set (Fin m → ℂ) := Set.range fun n : ℕ ↦ fun _ : Fin m ↦ ((n + 1 : ℕ) : ℂ)
  let Y : Set (Fin m → ℂ) := Xtop ∪ Rnat
  have hY : Y.Countable :=
    (hX.mono fun _ hv ↦ (Set.mem_sep_iff.mp hv).1).union (Set.countable_range _)
  have hY_cnt : Countable ↑Y := hY.to_subtype
  obtain ⟨g, hg⟩ := @exists_injective_nat ↑Y hY_cnt
  let φ : ℕ → ↑Y := fun n ↦ ⟨fun _ ↦ ((n + 1 : ℕ) : ℂ), Or.inr ⟨n, rfl⟩⟩
  have hφ : Function.Injective φ := by
    intro n₁ n₂ h
    have h0 : ((n₁ + 1 : ℕ) : ℂ) = ((n₂ + 1 : ℕ) : ℂ) :=
      congrArg (fun y : ↑Y ↦ y.1 ⟨0, hm⟩) h
    exact Nat.succ_injective (Nat.cast_injective h0)
  obtain ⟨f, hf_bij⟩ := Function.Embedding.schroeder_bernstein hφ hg
  refine ⟨fun n ↦ (f n).1, fun n i ↦ ?_, fun n₁ n₂ h ↦ hf_bij.1 (Subtype.ext h),
      fun v hv hvnz ↦ ?_⟩
  · have hmem : (f n).1 ∈ Xtop ∪ Rnat := (f n).2
    rcases hmem with hv | ⟨k, hk⟩
    · exact (Set.mem_sep_iff.mp hv).2 i
    · have hval : (f n).1 i = ((k + 1 : ℕ) : ℂ) := by rw [← hk]
      dsimp only
      rw [hval]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  · obtain ⟨n, hn⟩ := hf_bij.2 ⟨v, Or.inl ⟨hv, hvnz⟩⟩
    exact ⟨n, congrArg Subtype.val hn⟩

private noncomputable def totalCoeff {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E_seq : ℕ → Set ℂ) (hE_seq : ∀ n, Dense (E_seq n))
    (Θ_seq : ℕ → ℂ) (a₀ : ℂ)
    (cFam : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ)
    (σ : ℕ → Bool) (k : Fin m → ℕ) : ℂ :=
  if suppVars k = ∅ then a₀
  else if suppVars k = Finset.univ then
    limitCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ k
  else cFam (suppVars k) (dropExp (suppVars k) k)

private noncomputable def totalFun {m : ℕ} (hm : 0 < m) (u : ℕ → Fin m → ℂ)
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (K : Set ℂ) (hK : Dense K) (E_seq : ℕ → Set ℂ) (hE_seq : ∀ n, Dense (E_seq n))
    (Θ_seq : ℕ → ℂ) (a₀ : ℂ)
    (fFam : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ)
    (σ : ℕ → Bool) (z : Fin m → ℂ) : ℂ :=
  a₀ + (∑ S ∈ properNonemptyFinsets m, (∏ i ∈ S, z i) * fFam S (proj S z)) +
    limitFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ z

private lemma totalCoeff_mem_K {m : ℕ} (hm : 0 < m) {u : ℕ → Fin m → ℂ}
    {hu_nz : ∀ n i, u n i ≠ 0} {hu_inj : u.Injective}
    {K : Set ℂ} {hK : Dense K} {E_seq : ℕ → Set ℂ} {hE_seq : ∀ n, Dense (E_seq n)}
    {Θ_seq : ℕ → ℂ} {a₀ : ℂ} (ha₀K : a₀ ∈ K)
    {cFam : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ}
    (hcK : ∀ S ∈ properNonemptyFinsets m, ∀ β, cFam S β ∈ K)
    (σ : ℕ → Bool) (k : Fin m → ℕ) :
    totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ k ∈ K := by
  dsimp only [totalCoeff]
  split_ifs with h1 h2
  · exact ha₀K
  · refine limitCoeff_mem_K (hm := hm) (u := u) (hu_nz := hu_nz) (hu_inj := hu_inj)
      (hK := hK) (hE := hE_seq) (Θ := Θ_seq) σ k fun i ↦ ?_
    have hi : i ∈ suppVars k := h2 ▸ Finset.mem_univ i
    have hki : k i ≠ 0 := (Finset.mem_filter.mp hi).2
    omega
  · exact hcK (suppVars k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr h1, h2⟩) _

private lemma hasSum_totalFun {m : ℕ} (hm : 0 < m) {u : ℕ → Fin m → ℂ}
    {hu_nz : ∀ n i, u n i ≠ 0} {hu_inj : u.Injective}
    {K : Set ℂ} {hK : Dense K} {E_seq : ℕ → Set ℂ} {hE_seq : ∀ n, Dense (E_seq n)}
    {Θ_seq : ℕ → ℂ} {a₀ : ℂ}
    {cFam : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ}
    {fFam : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ}
    (hSsum : ∀ S ∈ properNonemptyFinsets m,
      ∀ w, HasSum (fun β ↦ cFam S β * ∏ j, w j ^ β j) (fFam S w))
    (σ : ℕ → Bool) (z : Fin m → ℂ) :
    HasSum (fun k : Fin m → ℕ ↦
        totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ k * ∏ i, z i ^ k i)
      (totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam σ z) := by
  let coeff := totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ
  let piece : Finset (Fin m) → (Fin m → ℕ) → ℂ := fun T k ↦
    if suppVars k = T then coeff k * ∏ i, z i ^ k i else 0
  let val : Finset (Fin m) → ℂ := fun T ↦
    if T = ∅ then a₀
    else if T = Finset.univ then limitFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ z
    else (∏ i ∈ T, z i) * fFam T (proj T z)
  have hpiece : ∀ T : Finset (Fin m), HasSum (piece T) (val T) := by
    intro T
    by_cases hT0 : T = ∅
    · subst hT0
      have hfun : piece ∅ = fun k ↦ if k = 0 then a₀ else 0 := by
        ext k
        have hk0 : suppVars k = ∅ ↔ k = 0 := by
          simp only [suppVars, Finset.filter_eq_empty_iff, Finset.mem_univ, not_not,
            forall_true_left, funext_iff, Pi.zero_apply]
        by_cases hk : k = 0
        · subst hk
          have hs0 : suppVars (0 : Fin m → ℕ) = ∅ := hk0.mpr rfl
          simp [piece, coeff, totalCoeff, hs0]
        · have hs0 : suppVars k ≠ ∅ := mt hk0.mp hk
          simp [piece, hs0, hk]
      simpa [val, hfun] using hasSum_ite_eq (0 : Fin m → ℕ) a₀
    · by_cases hTU : T = Finset.univ
      · subst hTU
        have hTU0 : (Finset.univ : Finset (Fin m)) ≠ ∅ := univ_ne_empty_of_pos hm
        have hfun : piece Finset.univ = fun k ↦
            limitCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ k * ∏ i, z i ^ k i := by
          ext k
          dsimp only [piece]
          split_ifs with hs
          · simp [coeff, totalCoeff, hs, hTU0]
          · have hex : ∃ i, k i = 0 := by
              by_contra! hne
              apply hs
              ext i
              simp [suppVars, hne i]
            rw [limitCoeff_eq_zero_of_exists_zero (hm := hm) (u := u) (hu_nz := hu_nz)
              (hu_inj := hu_inj) (hK := hK) (hE := hE_seq) (Θ := Θ_seq) σ k hex, zero_mul]
        rw [hfun]
        simpa [val, hTU0] using hasSum_limitFun (hm := hm) (u := u) (hu_nz := hu_nz)
          (hu_inj := hu_inj) (hK := hK) (hE := hE_seq) (Θ := Θ_seq) σ z
      · have hTQ : T ∈ properNonemptyFinsets m :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ T, Finset.nonempty_iff_ne_empty.mpr hT0, hTU⟩
        have hmul := (hSsum T hTQ (proj T z)).mul_left (∏ i ∈ T, z i)
        have hβ : (fun β : Fin T.card → ℕ ↦
            (∏ i ∈ T, z i) * (cFam T β * ∏ j, proj T z j ^ β j)) =
            fun β ↦ cFam T β * ∏ i, z i ^ liftExp T β i := by
          ext β
          rw [mul_left_comm, prod_pow_liftExp]
        rw [hβ] at hmul
        have hinj : Function.Injective (liftExp T) := fun β₁ β₂ h ↦ by
          have := congrArg (dropExp T) h
          simpa [dropExp_liftExp] using this
        have hcomp : piece T ∘ liftExp T = fun β ↦ cFam T β * ∏ i, z i ^ liftExp T β i := by
          ext β
          have hs : suppVars (liftExp T β) = T := suppVars_liftExp T β
          have hc_eq : cFam (suppVars (liftExp T β))
              (dropExp (suppVars (liftExp T β)) (liftExp T β)) = cFam T β := by
            have hcast : ∀ {S₁ S₂ : Finset (Fin m)}, S₁ = S₂ →
                cFam S₁ (dropExp S₁ (liftExp T β)) = cFam S₂ (dropExp S₂ (liftExp T β)) := by
              intro S₁ S₂ h
              subst h
              rfl
            rw [hcast hs, dropExp_liftExp]
          dsimp only [Function.comp_apply, piece, coeff, totalCoeff]
          simp only [hs, ↓reduceIte, hT0, hTU, hc_eq]
        have hpiece_inj : HasSum (piece T) ((∏ i ∈ T, z i) * fFam T (proj T z)) := by
          refine (hinj.hasSum_iff (f := piece T) ?_).mp (by rwa [hcomp])
          intro k hk
          have hne : suppVars k ≠ T := fun h ↦ hk ⟨dropExp T k, liftExp_dropExp T h⟩
          simp [piece, hne]
        simpa [val, hT0, hTU] using hpiece_inj
  have hsum_all := hasSum_sum fun T (_ : T ∈ (Finset.univ : Finset (Finset (Fin m)))) ↦ hpiece T
  have hlhs : (fun k : Fin m → ℕ ↦ ∑ T : Finset (Fin m), piece T k) =
      fun k ↦ coeff k * ∏ i, z i ^ k i := by
    ext k
    simp only [piece, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrhs : ∑ T : Finset (Fin m), val T =
      totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam σ z := by
    have hU0 : (Finset.univ : Finset (Fin m)) ≠ ∅ := univ_ne_empty_of_pos hm
    have hsplit0 := (Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin m))) val
      (Finset.mem_univ ∅)).symm
    have hsplitU := (Finset.add_sum_erase
      ((Finset.univ : Finset (Finset (Fin m))).erase ∅) val
      (Finset.mem_erase.mpr ⟨hU0, Finset.mem_univ _⟩)).symm
    have hrest : ((Finset.univ : Finset (Finset (Fin m))).erase ∅).erase Finset.univ =
        properNonemptyFinsets m := by
      ext T
      simp [properNonemptyFinsets, Finset.nonempty_iff_ne_empty, and_comm]
    rw [hsplit0, hsplitU, hrest]
    have hv0 : val ∅ = a₀ := by simp [val]
    have hvU : val Finset.univ = limitFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ z := by
      simp [val, hU0]
    have hvQ : ∑ T ∈ properNonemptyFinsets m, val T =
        ∑ S ∈ properNonemptyFinsets m, (∏ i ∈ S, z i) * fFam S (proj S z) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      obtain ⟨-, hSne, hSnu⟩ := Finset.mem_filter.mp hS
      simp [val, hSne.ne_empty, hSnu]
    rw [hv0, hvU, hvQ]
    dsimp only [totalFun]
    ring
  rwa [hlhs, hrhs] at hsum_all

private lemma isTranscendentalEntire_totalFun {m : ℕ} (hm : 0 < m) {u : ℕ → Fin m → ℂ}
    {hu_nz : ∀ n i, u n i ≠ 0} {hu_inj : u.Injective}
    {K : Set ℂ} {hK : Dense K} {E_seq : ℕ → Set ℂ} {hE_seq : ∀ n, Dense (E_seq n)}
    {Θ_seq : ℕ → ℂ} {a₀ : ℂ}
    {cFam : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ}
    {fFam : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ}
    (hsum : ∀ σ z, HasSum (fun k : Fin m → ℕ ↦
        totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ k * ∏ i, z i ^ k i)
      (totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam σ z))
    (σ : ℕ → Bool) :
    IsTranscendentalEntire (totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam σ) := by
  refine isTranscendentalEntire_of_hasSum_infinite_support (hsum σ) ?_
  have hkn_inj : Function.Injective (pivotFun m) := fun n₁ n₂ h ↦ by
    simpa [pivotFun] using congrFun h ⟨0, hm⟩
  refine Set.infinite_of_injective_forall_mem hkn_inj fun n ↦ ?_
  change totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ (pivotFun m n) ≠ 0
  simp only [totalCoeff, suppVars_pivotFun, univ_ne_empty_of_pos hm, ↓reduceIte]
  exact limitCoeff_ne_zero (hm := hm) (u := u) (hu_nz := hu_nz) (hu_inj := hu_inj)
    (hK := hK) (hE := hE_seq) (Θ := Θ_seq) σ (pivotFun m n) fun i ↦ by
    dsimp only [pivotFun]; split_ifs <;> omega

private lemma eval_totalFun_mem {m : ℕ} (hm : 0 < m) {X : Set (Fin m → ℂ)}
    {E : (Fin m → ℂ) → Set ℂ} {u : ℕ → Fin m → ℂ}
    (hu_nz : ∀ n i, u n i ≠ 0) (hu_inj : u.Injective)
    (hu_surj : ∀ v ∈ X, (∀ i, v i ≠ 0) → ∃ n : ℕ, u n = v)
    {K : Set ℂ} (hK : Dense K) {E_seq : ℕ → Set ℂ} (hE_seq : ∀ n, Dense (E_seq n))
    (hE_eq : ∀ n, u n ∈ X → E_seq n = E (u n))
    {a₀ : ℂ} (ha₀E : (0 : Fin m → ℂ) ∈ X → a₀ ∈ E 0)
    {fFam : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ}
    (hFamE : ∀ S ∈ properNonemptyFinsets m, ∀ v ∈ X, (∀ i, v i ≠ 0 ↔ i ∈ S) →
      a₀ + ∑ T ∈ properNonemptyFinsets m, (∏ i ∈ T, v i) * fFam T (proj T v) ∈ E v)
    (σ : ℕ → Bool) {v : Fin m → ℂ} (hvX : v ∈ X) :
    totalFun hm u hu_nz hu_inj K hK E_seq hE_seq
      (fun n ↦ a₀ + ∑ S ∈ properNonemptyFinsets m, (∏ i ∈ S, u n i) * fFam S (proj S (u n)))
      a₀ fFam σ v ∈ E v := by
  classical
  let Θ_seq : ℕ → ℂ := fun n ↦
    a₀ + ∑ S ∈ properNonemptyFinsets m, (∏ i ∈ S, u n i) * fFam S (proj S (u n))
  let Sv : Finset (Fin m) := Finset.univ.filter fun i ↦ v i ≠ 0
  by_cases hS0 : Sv = ∅
  · have hv0 : v = 0 := by
      ext i
      have := Finset.filter_eq_empty_iff.mp hS0 (Finset.mem_univ i)
      simpa using this
    have hsum0 : ∑ S ∈ properNonemptyFinsets m, (∏ i ∈ S, v i) * fFam S (proj S v) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hS).2.1
      have hprod0 : ∏ i ∈ S, v i = 0 := Finset.prod_eq_zero hi₀ (by rw [hv0]; rfl)
      simp [hprod0]
    have hlim0 : limitFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ v = 0 :=
      limitFun_eq_zero_of_exists_zero σ ⟨⟨0, hm⟩, by rw [hv0]; rfl⟩
    have hfeq : totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam σ v = a₀ := by
      simp [totalFun, hsum0, hlim0]
    rw [hfeq, hv0]
    exact ha₀E (hv0 ▸ hvX)
  · by_cases hSU : Sv = Finset.univ
    · have hvnz : ∀ i, v i ≠ 0 := fun i ↦ by
        have hiSv : i ∈ Sv := hSU.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hiSv).2
      obtain ⟨n, hn⟩ := hu_surj v hvX hvnz
      have heval := limitFun_eval_eq (hm := hm) (u := u) (hu_nz := hu_nz) (hu_inj := hu_inj)
        (hK := hK) (hE := hE_seq) (Θ := Θ_seq) σ n
      have hEn : E_seq n = E v := by rw [hE_eq n (hn ▸ hvX), hn]
      rw [hEn, hn] at heval
      simpa [totalFun, Θ_seq, hn, add_assoc] using heval
    · have hSQ : Sv ∈ properNonemptyFinsets m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hS0, hSU⟩
      have hex : ∃ i, v i = 0 := by
        by_contra! hne
        apply hSU
        ext i
        simp [Sv, hne i]
      have hlim0 : limitFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ v = 0 :=
        limitFun_eq_zero_of_exists_zero σ hex
      have hvS : ∀ i, v i ≠ 0 ↔ i ∈ Sv := fun i ↦ by simp [Sv]
      dsimp only [Θ_seq] at hlim0
      rw [totalFun, hlim0, add_zero]
      exact hFamE Sv hSQ v hvX hvS

private lemma injective_totalFun {m : ℕ} (hm : 0 < m) {u : ℕ → Fin m → ℂ}
    {hu_nz : ∀ n i, u n i ≠ 0} {hu_inj : u.Injective}
    {K : Set ℂ} {hK : Dense K} {E_seq : ℕ → Set ℂ} {hE_seq : ∀ n, Dense (E_seq n)}
    {Θ_seq : ℕ → ℂ} {a₀ : ℂ}
    {cFam : ∀ S : Finset (Fin m), (Fin S.card → ℕ) → ℂ}
    {fFam : ∀ S : Finset (Fin m), (Fin S.card → ℂ) → ℂ}
    (hpow : ∀ σ, HasPowerSeriesCoeffIn K
      (totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam σ))
    (hsum : ∀ σ z, HasSum (fun k : Fin m → ℕ ↦
        totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ k * ∏ i, z i ^ k i)
      (totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam σ z)) :
    Function.Injective (totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam) := by
  intro σ₁ σ₂ hfeq
  by_contra hne
  obtain ⟨n, -, -, hdiff⟩ := limitCoeff_injective_on_pivot (hm := hm) (u := u) (hu_nz := hu_nz)
    (hu_inj := hu_inj) (hK := hK) (hE := hE_seq) (Θ := Θ_seq) hne
  have hc1 := (hpow σ₁).coeff_eq_holomorphicTaylorCoeff (hsum σ₁)
  have hc2 := (hpow σ₂).coeff_eq_holomorphicTaylorCoeff (hsum σ₂)
  have hceq : totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ₁ =
      totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ₂ := by
    rw [hc1, hc2, hfeq]
  have h1 : totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ₁ (pivotFun m n) =
      limitCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ₁ (pivotFun m n) := by
    simp [totalCoeff, suppVars_pivotFun, univ_ne_empty_of_pos hm]
  have h2 : totalCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ cFam σ₂ (pivotFun m n) =
      limitCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ₂ (pivotFun m n) := by
    simp [totalCoeff, suppVars_pivotFun, univ_ne_empty_of_pos hm]
  have hdiff' : limitCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ₁ (pivotFun m n) ≠
      limitCoeff hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq σ₂ (pivotFun m n) := hdiff
  exact hdiff' (by rw [← h1, ← h2, hceq])

/-- Multivariate interpolation theorem: for `0 < m`, any countable `X ⊆ ℂ^m`, dense `K ⊆ ℂ`,
and dense targets `E u ⊆ ℂ` for `u ∈ X` satisfying `0 ∈ X → (E 0 ∩ K).Nonempty`, there exist
uncountably many transcendental entire functions `f ∈ K[[z₁, …, z_m]]` with `f u ∈ E u` for
all `u ∈ X`. -/
theorem teo2_exists_uncountable_transcendentalEntire {m : ℕ} (hm : 0 < m)
    (X : Set (Fin m → ℂ)) (hX : X.Countable)
    (K : Set ℂ) (hK : Dense K)
    (E : (Fin m → ℂ) → Set ℂ) (hE : ∀ u ∈ X, Dense (E u))
    (h0 : (0 : Fin m → ℂ) ∈ X → (E 0 ∩ K).Nonempty) :
    ¬ ({f : (Fin m → ℂ) → ℂ |
        HasPowerSeriesCoeffIn K f ∧ IsTranscendentalEntire f ∧ ∀ u ∈ X, f u ∈ E u}).Countable := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    classical
    obtain ⟨a₀, ha₀K, ha₀E⟩ := exists_origin_coeff hK h0
    obtain ⟨cFam, fFam, hFam⟩ := exists_subset_family hX hE a₀ ih
    obtain ⟨u, hu_nz, hu_inj, hu_surj⟩ := exists_seq_enum hm hX
    let E_seq : ℕ → Set ℂ := fun n ↦ if u n ∈ X then E (u n) else Set.univ
    have hE_seq : ∀ n, Dense (E_seq n) := fun n ↦ by
      by_cases h : u n ∈ X
      · simp only [E_seq, h, ↓reduceIte]; exact hE (u n) h
      · simp only [E_seq, h, ↓reduceIte]; exact dense_univ
    let Θ_seq : ℕ → ℂ := fun n ↦
      a₀ + ∑ S ∈ properNonemptyFinsets m, (∏ i ∈ S, u n i) * fFam S (proj S (u n))
    let f := totalFun hm u hu_nz hu_inj K hK E_seq hE_seq Θ_seq a₀ fFam
    have hsum := hasSum_totalFun (hm := hm) (u := u) (hu_nz := hu_nz) (hu_inj := hu_inj)
      (hK := hK) (hE_seq := hE_seq) (Θ_seq := Θ_seq) (a₀ := a₀) (fun S hS ↦ (hFam S hS).2.1)
    have hpow : ∀ σ, HasPowerSeriesCoeffIn K (f σ) := fun σ ↦
      hasPowerSeriesCoeffIn_iff.mpr ⟨_, totalCoeff_mem_K hm ha₀K (fun S hS ↦ (hFam S hS).1) σ,
        hsum σ⟩
    have hmem : ∀ σ, f σ ∈ {g : (Fin m → ℂ) → ℂ |
        HasPowerSeriesCoeffIn K g ∧ IsTranscendentalEntire g ∧ ∀ v ∈ X, g v ∈ E v} := fun σ ↦
      ⟨hpow σ, isTranscendentalEntire_totalFun hm hsum σ, fun _ hvX ↦
        eval_totalFun_mem hm hu_nz hu_inj hu_surj hK hE_seq
          (fun n hn ↦ by simp [E_seq, hn]) ha₀E (fun S hS ↦ (hFam S hS).2.2) σ hvX⟩
    have hinj : Function.Injective f := injective_totalFun hm hpow hsum
    exact uncountable_of_injective_boolSeq hinj fun _ ⟨σ, hσ⟩ ↦ hσ ▸ hmem σ

/-- Repaired univariate interpolation theorem: given a countable set `A ⊆ ℂ`, dense `K ⊆ ℂ`,
and dense targets `E α ⊆ ℂ` for `α ∈ A` with `0 ∈ A → (E 0 ∩ K).Nonempty`, there exist
uncountably many transcendental entire functions `f ∈ K[[z]]` with `f α ∈ E α` for all
`α ∈ A`. -/
theorem lemma1_exists_uncountable_transcendentalEntire
    (A : Set ℂ) (hA : A.Countable)
    (K : Set ℂ) (hK : Dense K)
    (E : ℂ → Set ℂ) (hE : ∀ α ∈ A, Dense (E α))
    (h0 : (0 : ℂ) ∈ A → (E 0 ∩ K).Nonempty) :
    ¬ ({f : ℂ → ℂ |
        (∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) ∧
          Complex.IsTranscendentalEntire f ∧ ∀ α ∈ A, f α ∈ E α}).Countable := by
  let X : Set (Fin 1 → ℂ) := (fun z : ℂ ↦ fun _ : Fin 1 ↦ z) '' A
  let E₁ : (Fin 1 → ℂ) → Set ℂ := fun u ↦ E (u 0)
  have hX : X.Countable := hA.image _
  have hE₁ : ∀ u ∈ X, Dense (E₁ u) := by
    rintro u ⟨α, hα, rfl⟩
    exact hE α hα
  have h0₁ : (0 : Fin 1 → ℂ) ∈ X → (E₁ 0 ∩ K).Nonempty := by
    rintro ⟨α, hα, hα0⟩
    have h0eq : α = 0 := congrFun hα0 0
    rw [h0eq] at hα
    exact h0 hα
  have hunct := teo2_exists_uncountable_transcendentalEntire (m := 1) Nat.one_pos X hX K hK E₁
    hE₁ h0₁
  let slice : ((Fin 1 → ℂ) → ℂ) → (ℂ → ℂ) := fun F t ↦ F fun _ ↦ t
  have hslice_inj : Function.Injective slice := by
    intro F₁ F₂ h
    ext z
    have hz : z = fun _ : Fin 1 ↦ z 0 :=
      funext fun i ↦ congrArg z (Fin.fin_one_eq_zero i)
    rw [hz]
    exact congrFun h (z 0)
  have hsub : slice '' {F : (Fin 1 → ℂ) → ℂ |
      HasPowerSeriesCoeffIn K F ∧ IsTranscendentalEntire F ∧ ∀ u ∈ X, F u ∈ E₁ u} ⊆
      {f : ℂ → ℂ |
        (∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) ∧
          Complex.IsTranscendentalEntire f ∧ ∀ α ∈ A, f α ∈ E α} := by
    rintro f ⟨F, ⟨hpow, htrans, hF⟩, rfl⟩
    have hc : ∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧
        ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (slice F z) :=
      hasPowerSeriesCoeffIn_one_iff.mp hpow
    exact ⟨hc, isTranscendentalEntire_finOne_iff.mp htrans,
      fun α hα ↦ hF (fun _ ↦ α) ⟨α, hα, rfl⟩⟩
  intro hcnt
  have himg_cnt : (slice '' {F : (Fin 1 → ℂ) → ℂ |
      HasPowerSeriesCoeffIn K F ∧ IsTranscendentalEntire F ∧ ∀ u ∈ X, F u ∈ E₁ u}).Countable :=
    hcnt.mono hsub
  exact hunct ((himg_cnt.preimage hslice_inj).mono (Set.subset_preimage_image _ _))

/-- Joint intended-domain non-vacuity witness for `teo2_exists_uncountable_transcendentalEntire` at
`m = 2`: `X` contains `(0, 0)`, `(1, 0)`, `(0, 1)`, and all `(n + 1, n + 1)`, `K = ℚ* + iℚ` avoids
`0`, and `E _ = ℚ̄` gives an uncountable family of transcendental entire functions. -/
theorem teo2_nonvacuity_witness :
    let X : Set (Fin 2 → ℂ) :=
      {![0, 0], ![1, 0], ![0, 1]} ∪ Set.range (fun n : ℕ ↦ ![(n + 1 : ℂ), (n + 1 : ℂ)])
    let K : Set ℂ := {z : ℂ | (∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im}
    let E : (Fin 2 → ℂ) → Set ℂ := fun _ ↦ {z : ℂ | IsAlgebraic ℚ z}
    (0 : ℂ) ∉ K ∧ (0 : Fin 2 → ℂ) ∈ X ∧ X.Countable ∧ Dense K ∧ (∀ u ∈ X, Dense (E u)) ∧
      ((0 : Fin 2 → ℂ) ∈ X → (E 0 ∩ K).Nonempty) ∧
      ¬ ({f : (Fin 2 → ℂ) → ℂ |
          HasPowerSeriesCoeffIn K f ∧ IsTranscendentalEntire f ∧
            ∀ u ∈ X, f u ∈ E u}).Countable := by
  intro X K E
  have h0K : (0 : ℂ) ∉ K := by
    rintro ⟨⟨q, hq0, hq⟩, -⟩
    have hq0' : (q : ℝ) = 0 := by simpa using hq
    exact hq0 (Rat.cast_eq_zero.mp hq0')
  have h0X : (0 : Fin 2 → ℂ) ∈ X := by
    refine Or.inl ?_
    have heq : (0 : Fin 2 → ℂ) = ![0, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact Set.mem_insert _ _
  have hX : X.Countable :=
    (Set.to_countable ({![0, 0], ![1, 0], ![0, 1]} : Set (Fin 2 → ℂ))).union
      (Set.countable_range _)
  have hK : Dense K := dense_ratMul_add_I_mul_rat
  have hE : ∀ u ∈ X, Dense (E u) := fun _ _ ↦ dense_isAlgebraic_complex
  have h0 : (0 : Fin 2 → ℂ) ∈ X → (E 0 ∩ K).Nonempty := fun _ ↦
    ⟨1, isAlgebraic_one, ⟨1, one_ne_zero, by simp⟩, ⟨0, by simp⟩⟩
  exact ⟨h0K, h0X, hX, hK, hE, h0,
    teo2_exists_uncountable_transcendentalEntire (m := 2) (by norm_num) X hX K hK E hE h0⟩

/-- Joint intended-domain non-vacuity witness for `lemma1_exists_uncountable_transcendentalEntire`:
`A = ℕ` contains `0`, `K = ℚ* + iℚ` avoids `0`, and `E _ = ℚ̄` gives an uncountable family of
univariate transcendental entire functions. -/
theorem lemma1_nonvacuity_witness :
    let A : Set ℂ := Set.range ((↑) : ℕ → ℂ)
    let K : Set ℂ := {z : ℂ | (∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im}
    let E : ℂ → Set ℂ := fun _ ↦ {z : ℂ | IsAlgebraic ℚ z}
    (0 : ℂ) ∉ K ∧ (0 : ℂ) ∈ A ∧ A.Countable ∧ Dense K ∧ (∀ α ∈ A, Dense (E α)) ∧
      ((0 : ℂ) ∈ A → (E 0 ∩ K).Nonempty) ∧
      ¬ ({f : ℂ → ℂ |
          (∃ c : ℕ → ℂ, (∀ n, c n ∈ K) ∧ ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (f z)) ∧
            Complex.IsTranscendentalEntire f ∧ ∀ α ∈ A, f α ∈ E α}).Countable := by
  intro A K E
  have h0K : (0 : ℂ) ∉ K := by
    rintro ⟨⟨q, hq0, hq⟩, -⟩
    have hq0' : (q : ℝ) = 0 := by simpa using hq
    exact hq0 (Rat.cast_eq_zero.mp hq0')
  have h0A : (0 : ℂ) ∈ A := ⟨0, Nat.cast_zero⟩
  have hA : A.Countable := Set.countable_range _
  have hK : Dense K := dense_ratMul_add_I_mul_rat
  have hE : ∀ α ∈ A, Dense (E α) := fun _ _ ↦ dense_isAlgebraic_complex
  have h0 : (0 : ℂ) ∈ A → (E 0 ∩ K).Nonempty := fun _ ↦
    ⟨1, isAlgebraic_one, ⟨1, one_ne_zero, by simp⟩, ⟨0, by simp⟩⟩
  exact ⟨h0K, h0A, hA, hK, hE, h0,
    lemma1_exists_uncountable_transcendentalEntire A hA K hK E hE h0⟩

end Papers.arxiv_2306_03281
