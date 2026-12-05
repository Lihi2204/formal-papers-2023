module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04604.OperationalConverse

/-!
# Typicality Covering and Deterministic Uniform Shift Extraction

Building blocks for deterministic achievability in Section II (Theorem 1) of Giuseppe Serra,
Photios A. Stavrou, and Marios Kountouris, *Computation of Rate-Distortion-Perception Function
under $f$-Divergence Perception Constraints* (`arXiv:2305.04604v1`), proved under standard Lean
axioms:

1. **Positive source entropy** (`HasPositiveEntropy`, `hasPositiveEntropy_iff_exists_max_lt_one`):
   characterizing non-Dirac discrete sources by $\max_x p(x) < 1$.
2. **Deterministic cumulative-sum uniform shift extractor** (`exists_uniform_extractor`):
   partitioning i.i.d. source sequences into $L$ bins whose probabilities are within $p_{\max}^k$
   of $1 / L$.
3. **Typical-codeword rate-distortion covering** (`exists_typical_seq`, `iid_chebyshev`,
   `exists_typical_rd_code`): first-moment random coding yielding a deterministic codebook whose
   every codeword has empirical type within $\eta$ of the target output marginal $q_0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Filter InformationTheory MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Positive source entropy -/

section PositiveEntropy

/-- Positive-entropy condition $H(p_x) > 0$ on a discrete source distribution: `p` is not a
Dirac point mass (its support has at least two distinct symbols). -/
def HasPositiveEntropy {X : Type*} (p : PMF X) : Prop :=
  ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ 0 < p x₁ ∧ 0 < p x₂

theorem hasPositiveEntropy_def {X : Type*} (p : PMF X) :
    HasPositiveEntropy p = ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ 0 < p x₁ ∧ 0 < p x₂ := by rfl

@[simp]
theorem hasPositiveEntropy_iff {X : Type*} (p : PMF X) :
    HasPositiveEntropy p ↔ ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ 0 < p x₁ ∧ 0 < p x₂ := by rfl

/-- On a finite alphabet, `HasPositiveEntropy p` is equivalent to the maximum symbol probability
being strictly less than `1`. -/
theorem hasPositiveEntropy_iff_exists_max_lt_one {X : Type*} [Finite X] (p : PMF X) :
    HasPositiveEntropy p ↔ ∃ pMax < (1 : ℝ), ∀ x : X, (p x).toReal ≤ pMax := by
  have : Fintype X := Fintype.ofFinite X
  classical
  constructor
  · rintro ⟨x₁, x₂, hne, h1, h2⟩
    have hp1 : 0 < (p x₁).toReal := ENNReal.toReal_pos h1.ne' (p.apply_ne_top x₁)
    have hp2 : 0 < (p x₂).toReal := ENNReal.toReal_pos h2.ne' (p.apply_ne_top x₂)
    refine ⟨1 - min (p x₁).toReal (p x₂).toReal, by linarith [lt_min hp1 hp2], fun x ↦ ?_⟩
    by_cases hx : x = x₁
    · subst hx
      have hsum : (p x).toReal + (p x₂).toReal ≤ 1 := by
        rw [← PMF.sum_toReal_eq_one p]
        have hsub : ({x, x₂} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u ↦ (p u).toReal) hsub
          fun _ _ _ ↦ ENNReal.toReal_nonneg
        simpa [Finset.sum_pair hne] using hle
      linarith [min_le_right (p x).toReal (p x₂).toReal]
    · have hsum : (p x).toReal + (p x₁).toReal ≤ 1 := by
        rw [← PMF.sum_toReal_eq_one p]
        have hsub : ({x, x₁} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u ↦ (p u).toReal) hsub
          fun _ _ _ ↦ ENNReal.toReal_nonneg
        simpa [Finset.sum_pair hx] using hle
      linarith [min_le_left (p x₁).toReal (p x₂).toReal]
  · rintro ⟨pMax, hpMax, hle⟩
    obtain ⟨x₁, hx₁⟩ := p.support_nonempty
    have h1_pos : 0 < p x₁ := pos_iff_ne_zero.mpr hx₁
    have hp1_lt : (p x₁).toReal < 1 := (hle x₁).trans_lt hpMax
    have hrest : 0 < ∑ x ∈ Finset.univ.erase x₁, (p x).toReal := by
      have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ (p x).toReal) (Finset.mem_univ x₁)
      rw [PMF.sum_toReal_eq_one p] at hadd; linarith
    obtain ⟨x₂, hx₂_mem, hx₂_pos⟩ : ∃ x₂ ∈ Finset.univ.erase x₁, 0 < (p x₂).toReal := by
      by_contra hall; push Not at hall
      have h0 : ∑ x ∈ Finset.univ.erase x₁, (p x).toReal ≤ 0 :=
        Finset.sum_nonpos fun x hx ↦ hall x hx
      linarith
    have hne : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂_mem).1.symm
    have h2_pos : 0 < p x₂ := by
      by_contra h0; push Not at h0
      have : p x₂ = 0 := le_antisymm h0 bot_le
      simp [this] at hx₂_pos
    exact ⟨x₁, x₂, hne, h1_pos, h2_pos⟩

end PositiveEntropy

/-! ### Section 2: Deterministic cumulative-sum uniform shift extractor -/

section UniformExtractor

/-- Deterministic cumulative-sum bin extractor: for an i.i.d. source `p` with maximum symbol mass
at most `pMax`, there exists a map `s : (Fin k → X) → Fin L` whose pushforward probabilities lie
within `pMax ^ k` of the uniform distribution `1 / L`. -/
theorem exists_uniform_extractor {X : Type*} [Fintype X] (p : PMF X) {pMax : ℝ}
    (hpMax0 : 0 ≤ pMax) (hle : ∀ x : X, (p x).toReal ≤ pMax) {k L : ℕ} (hL : 0 < L) :
    ∃ s : (Fin k → X) → Fin L, ∀ r : Fin L,
      |(∑ ω : Fin k → X, if s ω = r then ((PMF.pi fun _ : Fin k ↦ p) ω).toReal else 0) -
        1 / (L : ℝ)| ≤ pMax ^ k := by
  classical
  let μ := PMF.pi fun _ : Fin k ↦ p
  let N := Fintype.card (Fin k → X)
  let e : (Fin k → X) ≃ Fin N := Fintype.equivFin (Fin k → X)
  have hXne : Nonempty X := ⟨p.support_nonempty.choose⟩
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨fun _ ↦ Classical.arbitrary X⟩
  let cum : ℕ → ℝ := fun j ↦ ∑ t : Fin N, if t.1 < j then (μ (e.symm t)).toReal else 0
  have hcum0 : cum 0 = 0 := by simp [cum]
  have hcumN : cum N = 1 := by
    simp only [cum]
    have hall : ∀ t : Fin N, t.1 < N := fun t ↦ t.2
    simp only [hall, ↓reduceIte]
    rw [Equiv.sum_comp e.symm (fun ω ↦ (μ ω).toReal), PMF.sum_toReal_eq_one]
  have hcum_nonneg : ∀ j, 0 ≤ cum j := fun j ↦
    Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hcum_mono : Monotone cum := fun j₁ j₂ h12 ↦
    Finset.sum_le_sum fun t _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have hstep_le : ∀ j < N, cum (j + 1) - cum j ≤ pMax ^ k := fun j hj ↦ by
    have hdiff : cum (j + 1) - cum j = (μ (e.symm ⟨j, hj⟩)).toReal := by
      simp only [cum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro t _ ht
        have hne : t.1 ≠ j := fun h ↦ ht (Fin.ext h)
        by_cases hlt : t.1 < j
        · have hlt' : t.1 < j + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ t.1 < j + 1 := by omega
          simp [hlt, hlt']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiff, toReal_pi_apply]
    have hprod_le : ∀ s : Finset (Fin k),
        ∏ i ∈ s, (p (e.symm ⟨j, hj⟩ i)).toReal ≤ pMax ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
        exact mul_le_mul (hle _) ih (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hpMax0
    simpa only [Finset.card_univ, Fintype.card_fin] using hprod_le Finset.univ
  have hcut : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ∃ b ≤ N, (∀ t : Fin N, cum t.1 < τ ↔ t.1 < b) ∧ τ ≤ cum b ∧ cum b ≤ τ + pMax ^ k := by
    intro τ hτ0 hτ1
    let S : Finset (Fin N) := Finset.univ.filter fun t ↦ cum t.1 < τ
    have hcard_lt_fin : ∀ m ≤ N, (Finset.univ.filter fun u : Fin N ↦ u.1 < m).card = m := by
      intro m hm
      conv_rhs => rw [← Finset.card_range m]
      refine Finset.card_bij (fun u _ ↦ u.1)
        (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_range.mp hj⟩, rfl⟩)
    have hdown : ∀ t₁ t₂ : Fin N, t₁.1 ≤ t₂.1 → t₂ ∈ S → t₁ ∈ S := fun t₁ t₂ hle ht2 ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht2 ⊢
      exact (hcum_mono hle).trans_lt ht2
    have hiff : ∀ t : Fin N, cum t.1 < τ ↔ t.1 < S.card := fun t ↦ by
      have hmem_iff : t ∈ S ↔ cum t.1 < τ := by simp [S]
      rw [← hmem_iff]
      constructor
      · intro ht
        have hsub : (Finset.univ.filter fun u : Fin N ↦ u.1 < t.1 + 1) ⊆ S := fun u hu ↦
          hdown u t (by have := (Finset.mem_filter.mp hu).2; omega) ht
        have := Finset.card_le_card hsub
        rw [hcard_lt_fin (t.1 + 1) t.2] at this; omega
      · intro hlt
        by_contra hnot
        have hsub : S ⊆ Finset.univ.filter fun u : Fin N ↦ u.1 < t.1 := fun u hu ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; exact hnot (hdown t u (by omega) hu)
        have := Finset.card_le_card hsub
        rw [hcard_lt_fin t.1 t.2.le] at this; omega
    refine ⟨S.card, (Finset.card_le_univ S).trans_eq (Fintype.card_fin N), hiff, ?_, ?_⟩
    · by_cases hN : S.card = N
      · rw [hN, hcumN]; exact hτ1
      · have hlt : S.card < N := lt_of_le_of_ne
          ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N)) hN
        exact not_lt.mp ((hiff ⟨S.card, hlt⟩).not.mpr (lt_irrefl _))
    · by_cases h0 : S.card = 0
      · rw [h0, hcum0]; linarith [pow_nonneg hpMax0 k]
      · have hprev_lt : S.card - 1 < N := by
          have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N); omega
        have hprev : cum (S.card - 1) < τ := (hiff ⟨S.card - 1, hprev_lt⟩).mpr (by dsimp; omega)
        have hstep := hstep_le (S.card - 1) hprev_lt
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hstep
        linarith
  let s : (Fin k → X) → Fin L := fun ω ↦
    ⟨min (L - 1) ⌊(L : ℝ) * cum (e ω).1⌋₊, by omega⟩
  refine ⟨s, fun r ↦ ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hlt_iff : ∀ (c : ℕ), c < L → ∀ (t : Fin N),
      (s (e.symm t)).1 < c ↔ cum t.1 < (c : ℝ) / (L : ℝ) := fun c hc t ↦ by
    simp only [s, Equiv.apply_symm_apply]
    have hmin : min (L - 1) ⌊(L : ℝ) * cum t.1⌋₊ < c ↔ ⌊(L : ℝ) * cum t.1⌋₊ < c := by omega
    rw [hmin, Nat.floor_lt (mul_nonneg hLpos.le (hcum_nonneg t.1)), lt_div_iff₀' hLpos]
  obtain ⟨b_lo, hb_lo_le, hb_lo_iff, hlo_ge, hlo_le⟩ :=
    hcut ((r.1 : ℝ) / (L : ℝ)) (div_nonneg (Nat.cast_nonneg _) hLpos.le)
      (by rw [div_le_one hLpos]; exact_mod_cast r.2.le)
  have hhi_exists : ∃ b_hi ≤ N, (∀ t : Fin N, (s (e.symm t)).1 = r.1 ↔ b_lo ≤ t.1 ∧ t.1 < b_hi) ∧
      ((r.1 + 1 : ℕ) : ℝ) / (L : ℝ) ≤ cum b_hi ∧
      cum b_hi ≤ ((r.1 + 1 : ℕ) : ℝ) / (L : ℝ) + pMax ^ k := by
    by_cases hlast : r.1 + 1 < L
    · obtain ⟨b_hi, hb_hi_le, hb_hi_iff, hhi_ge, hhi_le⟩ :=
        hcut (((r.1 + 1 : ℕ) : ℝ) / (L : ℝ)) (div_nonneg (Nat.cast_nonneg _) hLpos.le)
          (by rw [div_le_one hLpos]; exact_mod_cast hlast.le)
      refine ⟨b_hi, hb_hi_le, fun t ↦ ?_, hhi_ge, hhi_le⟩
      have h1 := hlt_iff r.1 r.2 t
      have h2 := hlt_iff (r.1 + 1) hlast t
      rw [hb_lo_iff t] at h1; rw [hb_hi_iff t] at h2
      omega
    · have hr_eq : r.1 + 1 = L := by omega
      refine ⟨N, le_rfl, fun t ↦ ?_, ?_, ?_⟩
      · have h1 := hlt_iff r.1 r.2 t
        rw [hb_lo_iff t] at h1
        have hltL : (s (e.symm t)).1 < L := (s (e.symm t)).2
        have htN : t.1 < N := t.2
        omega
      · rw [hr_eq, hcumN, div_self hLpos.ne']
      · rw [hr_eq, hcumN, div_self hLpos.ne']; linarith [pow_nonneg hpMax0 k]
  obtain ⟨b_hi, _, hmem_iff, hhi_ge, hhi_le⟩ := hhi_exists
  have hprob : (∑ ω : Fin k → X, if s ω = r then (μ ω).toReal else 0) = cum b_hi - cum b_lo := by
    rw [← e.symm.sum_comp]
    have hsum_eq : ∑ t : Fin N, (if s (e.symm t) = r then (μ (e.symm t)).toReal else 0) =
        ∑ t : Fin N, (if b_lo ≤ t.1 ∧ t.1 < b_hi then (μ (e.symm t)).toReal else 0) :=
      Finset.sum_congr rfl fun t _ ↦ by
        have hiff : s (e.symm t) = r ↔ b_lo ≤ t.1 ∧ t.1 < b_hi := by
          rw [← hmem_iff t]; exact Fin.ext_iff
        simp [hiff]
    rw [hsum_eq]
    have hle_b : b_lo ≤ b_hi := by
      by_contra hgt
      have hsub : b_hi < b_lo := by omega
      have : (⟨b_hi, by omega⟩ : Fin N).1 < b_lo := hsub
      have hcum_lt := (hb_lo_iff ⟨b_hi, by omega⟩).2 this
      have hstep_r : (r.1 : ℝ) / (L : ℝ) ≤ ((r.1 + 1 : ℕ) : ℝ) / (L : ℝ) := by
        gcongr; exact_mod_cast Nat.le_succ r.1
      linarith
    simp only [cum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h1 : t.1 < b_lo <;> by_cases h2 : t.1 < b_hi
    · simp [h1, h2]
    · omega
    · have : b_lo ≤ t.1 ∧ t.1 < b_hi := by omega
      simp [h1, h2, this]
    · simp [h1, h2]
  rw [hprob]
  have hdiff_eq : ((r.1 + 1 : ℕ) : ℝ) / (L : ℝ) - (r.1 : ℝ) / (L : ℝ) = 1 / (L : ℝ) := by
    push_cast; ring
  rw [abs_le]; constructor <;> linarith

end UniformExtractor

/-! ### Section 3: Typical-codeword rate-distortion covering via the first-moment method -/

section TypicalityCovering

/-- Existence of a deterministic length-`L` sequence whose empirical distribution approximates a
target PMF `q` within `1 / L` in $\ell_\infty$ norm. -/
theorem exists_typical_seq {X : Type*} [Finite X] [DecidableEq X] (q : PMF X) {L : ℕ}
    (hL : 0 < L) :
    ∃ y : Fin L → X, ∀ a : X,
      |((Finset.univ.filter fun i : Fin L ↦ y i = a).card : ℝ) / (L : ℝ) - (q a).toReal| ≤
        1 / (L : ℝ) := by
  have : Fintype X := Fintype.ofFinite X
  classical
  let K := Fintype.card X
  let e : X ≃ Fin K := Fintype.equivFin X
  have hXne : Nonempty X := ⟨q.support_nonempty.choose⟩
  have hKpos : 0 < K := Fintype.card_pos
  let F : ℕ → ℝ := fun j ↦ ∑ t : Fin K, if t.1 < j then (q (e.symm t)).toReal else 0
  have hF0 : F 0 = 0 := by simp [F]
  have hFK : F K = 1 := by
    simp only [F]
    have hall : ∀ t : Fin K, t.1 < K := fun t ↦ t.2
    simp only [hall, ↓reduceIte]
    rw [Equiv.sum_comp e.symm (fun x ↦ (q x).toReal), PMF.sum_toReal_eq_one]
  have hF_nonneg : ∀ j, 0 ≤ F j := fun j ↦
    Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hF_mono : Monotone F := fun j₁ j₂ h12 ↦
    Finset.sum_le_sum fun t _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have hF_step : ∀ s : Fin K, F (s.1 + 1) - F s.1 = (q (e.symm s)).toReal := fun s ↦ by
    simp only [F, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      have hne : t.1 ≠ s.1 := fun h ↦ ht (Fin.ext h)
      by_cases hlt : t.1 < s.1
      · have hlt' : t.1 < s.1 + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ t.1 < s.1 + 1 := by omega
        simp [hlt, hlt']
    · intro h; exact absurd (Finset.mem_univ _) h
  let c : ℕ → ℕ := fun j ↦ ⌊(L : ℝ) * F j⌋₊
  have hc0 : c 0 = 0 := by simp [c, hF0]
  have hcK : c K = L := by simp [c, hFK]
  have hc_mono : Monotone c := fun j₁ j₂ h12 ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hF_mono h12) (Nat.cast_nonneg L))
  have hc_le : ∀ j, (c j : ℝ) ≤ (L : ℝ) * F j := fun j ↦
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (hF_nonneg j))
  have hlt_c : ∀ j, (L : ℝ) * F j < (c j : ℝ) + 1 := fun j ↦ Nat.lt_floor_add_one _
  have hne_set : ∀ i : Fin L, (Finset.univ.filter fun s : Fin K ↦ i.1 < c (s.1 + 1)).Nonempty := by
    intro i
    refine ⟨⟨K - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Nat.sub_add_cancel hKpos, hcK]; exact i.2
  let idx : Fin L → Fin K := fun i ↦
    (Finset.univ.filter fun s : Fin K ↦ i.1 < c (s.1 + 1)).min' (hne_set i)
  have hidx_iff : ∀ (i : Fin L) (s : Fin K), idx i = s ↔ c s.1 ≤ i.1 ∧ i.1 < c (s.1 + 1) := by
    intro i s
    constructor
    · rintro rfl
      have hmem := Finset.min'_mem _ (hne_set i)
      refine ⟨?_, (Finset.mem_filter.mp hmem).2⟩
      by_cases hs0 : (idx i).1 = 0
      · rw [hs0, hc0]; exact Nat.zero_le _
      · have hprev_not : (⟨(idx i).1 - 1, by omega⟩ : Fin K) ∉
            Finset.univ.filter fun u : Fin K ↦ i.1 < c (u.1 + 1) := fun hmem' ↦ by
          have hle := Finset.min'_le _ _ hmem'
          change (idx i).1 ≤ (idx i).1 - 1 at hle; omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hprev_not
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)] at hprev_not
    · rintro ⟨hlo, hhi⟩
      have hmem : s ∈ Finset.univ.filter fun u : Fin K ↦ i.1 < c (u.1 + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩
      refine le_antisymm (Finset.min'_le _ _ hmem) ?_
      refine Finset.le_min' _ _ _ fun u hu ↦ ?_
      have hu_hi := (Finset.mem_filter.mp hu).2
      by_contra hlt; push Not at hlt
      have hle_c : c (u.1 + 1) ≤ c s.1 := hc_mono (by omega)
      omega
  refine ⟨fun i ↦ e.symm (idx i), fun a ↦ ?_⟩
  set s := e a
  have hfilt : (Finset.univ.filter fun i : Fin L ↦ e.symm (idx i) = a) =
      Finset.univ.filter fun i : Fin L ↦ c s.1 ≤ i.1 ∧ i.1 < c (s.1 + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hidx_iff i s, show e.symm (idx i) = a ↔ idx i = s from by
      constructor
      · intro h; dsimp only [s]; rw [← h, Equiv.apply_symm_apply]
      · intro h; dsimp only [s] at h; rw [h, Equiv.symm_apply_apply]]
  have hcard : (Finset.univ.filter fun i : Fin L ↦ c s.1 ≤ i.1 ∧ i.1 < c (s.1 + 1)).card =
      c (s.1 + 1) - c s.1 := by
    have hcs1_le : c (s.1 + 1) ≤ L := (hc_mono (by omega : s.1 + 1 ≤ K)).trans_eq hcK
    conv_rhs => rw [← Nat.card_Ico (c s.1) (c (s.1 + 1))]
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2; exact Finset.mem_Ico.mpr this)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hcs1_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
  rw [hfilt, hcard]
  have hcs_le : c s.1 ≤ c (s.1 + 1) := hc_mono (Nat.le_succ s.1)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqa : (q a).toReal = F (s.1 + 1) - F s.1 := by
    rw [hF_step s, Equiv.symm_apply_apply]
  have hcast : ((c (s.1 + 1) - c s.1 : ℕ) : ℝ) = (c (s.1 + 1) : ℝ) - (c s.1 : ℝ) :=
    Nat.cast_sub hcs_le
  rw [hcast, hqa, abs_le]
  have h1 := hc_le s.1; have h2 := hlt_c s.1
  have h3 := hc_le (s.1 + 1); have h4 := hlt_c (s.1 + 1)
  constructor
  · have hnum : (L : ℝ) * (F (s.1 + 1) - F s.1) - 1 ≤ (c (s.1 + 1) : ℝ) - (c s.1 : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hLpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hLpos.ne'] at hdiv
    linarith
  · have hnum : (c (s.1 + 1) : ℝ) - (c s.1 : ℝ) ≤ (L : ℝ) * (F (s.1 + 1) - F s.1) + 1 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hLpos.le
    rw [add_div, mul_div_cancel_left₀ _ hLpos.ne'] at hdiv
    linarith

/-- Chebyshev's inequality for empirical averages of an i.i.d. finite-alphabet random variable. -/
theorem iid_chebyshev {Z : Type*} [Fintype Z] (ν : PMF Z) (g : Z → ℝ) {L : ℕ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ ω : Fin L → Z,
        if |(∑ i : Fin L, g (ω i)) / (L : ℝ) - ∑ z : Z, (ν z).toReal * g z| > δ then
          ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0) ≤
      (∑ z : Z, (ν z).toReal * (g z - ∑ w : Z, (ν w).toReal * g w) ^ 2) / ((L : ℝ) * δ ^ 2) := by
  classical
  set μg : ℝ := ∑ z : Z, (ν z).toReal * g z
  let h : Z → ℝ := fun z ↦ g z - μg
  have hh_mean : ∑ z : Z, (ν z).toReal * h z = 0 := by
    simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    exact sub_self μg
  set Vg : ℝ := ∑ z : Z, (ν z).toReal * (h z) ^ 2
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmarkov : ∀ ω : Fin L → Z,
      (if |(∑ i : Fin L, g (ω i)) / (L : ℝ) - μg| > δ then
        ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0) ≤
      ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal *
        ((∑ i : Fin L, h (ω i)) ^ 2 / ((L : ℝ) ^ 2 * δ ^ 2)) := fun ω ↦ by
    have hdiff : (∑ i : Fin L, g (ω i)) / (L : ℝ) - μg = (∑ i : Fin L, h (ω i)) / (L : ℝ) := by
      simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hLpos.ne']
    split_ifs with hgt
    · rw [hdiff] at hgt
      have hsq : δ ^ 2 ≤ ((∑ i : Fin L, h (ω i)) / (L : ℝ)) ^ 2 := by
        rw [← sq_abs ((∑ i : Fin L, h (ω i)) / (L : ℝ))]
        exact pow_le_pow_left₀ hδ.le hgt.le 2
      have hge1 : 1 ≤ (∑ i : Fin L, h (ω i)) ^ 2 / ((L : ℝ) ^ 2 * δ ^ 2) := by
        rw [div_pow] at hsq
        rw [one_le_div (by positivity)]
        have := mul_le_mul_of_nonneg_right hsq (sq_nonneg (L : ℝ))
        rw [div_mul_cancel₀ _
          (sq_nonneg (L : ℝ) |>.eq_or_lt.resolve_left (by positivity) |>.ne')] at this
        linarith
      exact le_mul_of_one_le_right ENNReal.toReal_nonneg hge1
    · exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hvar_eq : ∑ ω : Fin L → Z,
        ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal * (∑ i : Fin L, h (ω i)) ^ 2 = (L : ℝ) * Vg := by
    have hsq_exp : ∀ ω : Fin L → Z,
        (∑ i : Fin L, h (ω i)) ^ 2 = ∑ i : Fin L, ∑ j : Fin L, h (ω i) * h (ω j) := fun ω ↦ by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpair : ∀ i : Fin L,
        ∑ ω : Fin L → Z, ∑ j : Fin L,
            ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal * (h (ω i) * h (ω j)) = Vg := fun i ↦ by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · have hprod : ∀ ω : Fin L → Z,
            ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal * (h (ω i) * h (ω i)) =
              ∏ k : Fin L, if k = i then (ν (ω k)).toReal * (h (ω k)) ^ 2
                else (ν (ω k)).toReal := by
          intro ω
          rw [toReal_pi_apply, Finset.prod_ite, Finset.filter_eq']
          simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_singleton]
          rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (ν (ω k)).toReal) (Finset.mem_univ i)]
          have hfilt : (Finset.univ.filter fun k : Fin L ↦ ¬ k = i) = Finset.univ.erase i := by
            ext k; simp
          rw [hfilt]; ring
        simp_rw [hprod]
        rw [← Fintype.prod_sum (fun k z ↦ if k = i then (ν z).toReal * (h z) ^ 2
            else (ν z).toReal)]
        have hpeq : (∏ k : Fin L, ∑ z : Z, if k = i then (ν z).toReal * (h z) ^ 2
              else (ν z).toReal) =
            ∏ k : Fin L, if k = i then Vg else 1 :=
          Finset.prod_congr rfl fun k _ ↦ by
            by_cases hk : k = i
            · simp [hk, Vg]
            · simp [hk, PMF.sum_toReal_eq_one]
        rw [hpeq, Finset.prod_ite_eq']
        simp
      · intro j _ hji
        have hprod : ∀ ω : Fin L → Z,
            ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal * (h (ω i) * h (ω j)) =
              ∏ k : Fin L, if k = i ∨ k = j then (ν (ω k)).toReal * h (ω k)
                else (ν (ω k)).toReal := fun ω ↦ by
          rw [toReal_pi_apply]
          have hsplit := Finset.mul_prod_erase Finset.univ (fun k ↦ (ν (ω k)).toReal)
            (Finset.mem_univ i)
          have hsplit2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ (ν (ω k)).toReal)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          have hsplit_rhs := Finset.mul_prod_erase Finset.univ
            (fun k ↦ if k = i ∨ k = j then (ν (ω k)).toReal * h (ω k) else (ν (ω k)).toReal)
            (Finset.mem_univ i)
          have hsplit_rhs2 := Finset.mul_prod_erase (Finset.univ.erase i)
            (fun k ↦ if k = i ∨ k = j then (ν (ω k)).toReal * h (ω k) else (ν (ω k)).toReal)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          rw [← hsplit, ← hsplit2, ← hsplit_rhs, ← hsplit_rhs2]
          simp only [true_or, or_true, ↓reduceIte]
          have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
                (if k = i ∨ k = j then (ν (ω k)).toReal * h (ω k) else (ν (ω k)).toReal) =
              ∏ k ∈ (Finset.univ.erase i).erase j, (ν (ω k)).toReal :=
            Finset.prod_congr rfl fun k hk ↦ by
              have hne1 : k ≠ j := (Finset.mem_erase.mp hk).1
              have hne2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [hne1, hne2]
          rw [hrest]; ring
        simp_rw [hprod]
        rw [← Fintype.prod_sum (fun k z ↦ if k = i ∨ k = j then (ν z).toReal * h z
            else (ν z).toReal)]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hh_mean])
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpair]
    simp [Finset.sum_const, nsmul_eq_mul]
  calc (∑ ω : Fin L → Z,
          if |(∑ i : Fin L, g (ω i)) / (L : ℝ) - μg| > δ then
            ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0)
      ≤ ∑ ω : Fin L → Z, ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal *
          ((∑ i : Fin L, h (ω i)) ^ 2 / ((L : ℝ) ^ 2 * δ ^ 2)) :=
        Finset.sum_le_sum fun ω _ ↦ hmarkov ω
    _ = (∑ ω : Fin L → Z, ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal *
          (∑ i : Fin L, h (ω i)) ^ 2) / ((L : ℝ) ^ 2 * δ ^ 2) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun ω _ ↦ (mul_div_assoc _ _ _).symm
    _ = ((L : ℝ) * Vg) / ((L : ℝ) ^ 2 * δ ^ 2) := by rw [hvar_eq]
    _ = Vg / ((L : ℝ) * δ ^ 2) := by field_simp [hLpos.ne', hδ.ne']

private lemma rd_avg_fail_eq {X : Type*} [Fintype X] {L M : ℕ} (p q₀ : PMF X)
    (isGood : (Fin L → X) → (Fin L → X) → Prop) [∀ x y, Decidable (isGood x y)] :
    let qL : PMF (Fin L → X) := PMF.pi fun _ : Fin L ↦ q₀
    let pL : PMF (Fin L → X) := PMF.pi fun _ : Fin L ↦ p
    let μC : PMF (Fin M → Fin L → X) := PMF.pi fun _ : Fin M ↦ qL
    ∑ cb : Fin M → Fin L → X, (μC cb).toReal *
        (∑ x : Fin L → X, if ∀ m : Fin M, ¬ isGood x (cb m) then (pL x).toReal else 0) =
      ∑ x : Fin L → X, (pL x).toReal *
        (1 - ∑ y : Fin L → X, if isGood x y then (qL y).toReal else 0) ^ M := by
  intro qL pL μC
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod : ∑ cb : Fin M → Fin L → X,
        (μC cb).toReal * (if ∀ m : Fin M, ¬ isGood x (cb m) then (pL x).toReal else 0) =
      (pL x).toReal * ∑ cb : Fin M → Fin L → X,
        ∏ m : Fin M, if ¬ isGood x (cb m) then (qL (cb m)).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cb _ ↦ ?_
    by_cases hall : ∀ m : Fin M, ¬ isGood x (cb m)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      have hpeq : ∏ m : Fin M, (if ¬ isGood x (cb m) then (qL (cb m)).toReal else 0) =
          (μC cb).toReal := by
        dsimp only [μC]
        rw [toReal_pi_apply]
        exact Finset.prod_congr rfl fun m _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall m) h
      rw [hpeq]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall, mul_zero]
      push Not at hall; obtain ⟨m, hm⟩ := hall
      have hm0 : (if ¬ isGood x (cb m) then (qL (cb m)).toReal else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd hm h
      rw [Finset.prod_eq_zero (Finset.mem_univ m) hm0, mul_zero]
  rw [hprod, ← Fintype.prod_sum (fun (_ : Fin M) y ↦ if ¬ isGood x y then (qL y).toReal else 0)]
  congr 1
  have hcompl : (∑ y : Fin L → X, if ¬ isGood x y then (qL y).toReal else 0) =
      1 - ∑ y : Fin L → X, if isGood x y then (qL y).toReal else 0 := by
    have hadd : (∑ y : Fin L → X, if isGood x y then (qL y).toReal else 0) +
        (∑ y : Fin L → X, if ¬ isGood x y then (qL y).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hsum1 : ∀ y : Fin L → X,
          (if isGood x y then (qL y).toReal else 0) +
            (if ¬ isGood x y then (qL y).toReal else 0) = (qL y).toReal := fun y ↦ by
        by_cases h : isGood x y <;> simp [h]
      simp_rw [hsum1, PMF.sum_toReal_eq_one]
    linarith
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcompl]

private lemma rd_point_fail_le {X : Type*} [Fintype X] {L M : ℕ} (Q₀ : X → PMF X) (q₀ : PMF X)
    (isGood : (Fin L → X) → (Fin L → X) → Prop) [∀ x y, Decidable (isGood x y)]
    {α : ℝ} (hα_pos : 0 < α) (x : Fin L → X)
    (hdensity : ∀ y : Fin L → X, isGood x y →
      (∏ i : Fin L, (Q₀ (x i) (y i)).toReal) ≤ α * ((PMF.pi fun _ : Fin L ↦ q₀) y).toReal) :
    let qL : PMF (Fin L → X) := PMF.pi fun _ : Fin L ↦ q₀
    (1 - ∑ y : Fin L → X, if isGood x y then (qL y).toReal else 0) ^ M ≤
      2 * (1 - ∑ y : Fin L → X, if isGood x y then ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0) +
        Real.exp (- (M : ℝ) / (2 * α)) := by
  intro qL
  set goodProb : ℝ := ∑ y : Fin L → X, if isGood x y then (qL y).toReal else 0
  set condGood : ℝ := ∑ y : Fin L → X,
    if isGood x y then ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0
  have hgp_nn : 0 ≤ goodProb := Finset.sum_nonneg fun y _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hgp_le1 : goodProb ≤ 1 := by
    calc goodProb ≤ ∑ y : Fin L → X, (qL y).toReal :=
          Finset.sum_le_sum fun y _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      _ = 1 := PMF.sum_toReal_eq_one qL
  have hcg_le_α : condGood ≤ α * goodProb := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hg
    · exact hdensity y hg
    · rw [mul_zero]
  by_cases hv : condGood ≤ 1 / 2
  · have hpow : (1 - goodProb) ^ M ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith [Real.exp_pos (- (M : ℝ) / (2 * α))]
  · push Not at hv
    have hu : 1 / (2 * α) ≤ goodProb := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1u : 1 - goodProb ≤ Real.exp (- (1 / (2 * α))) := by
      linarith [Real.add_one_le_exp (- (1 / (2 * α)))]
    have hpow : (1 - goodProb) ^ M ≤ Real.exp (- (M : ℝ) / (2 * α)) := by
      calc (1 - goodProb) ^ M
          ≤ (Real.exp (- (1 / (2 * α)))) ^ M := pow_le_pow_left₀ (by linarith) h1u M
        _ = Real.exp ((M : ℝ) * (- (1 / (2 * α)))) := (Real.exp_nat_mul _ M).symm
        _ = Real.exp (- (M : ℝ) / (2 * α)) := by congr 1; ring
    have hcg_le1 : condGood ≤ 1 := by
      calc condGood ≤ ∑ y : Fin L → X, ∏ i : Fin L, (Q₀ (x i) (y i)).toReal :=
            Finset.sum_le_sum fun y _ ↦ by
              split_ifs
              · exact le_rfl
              · exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        _ = ∏ i : Fin L, ∑ y : X, (Q₀ (x i) y).toReal :=
            (Fintype.prod_sum fun i y ↦ (Q₀ (x i) y).toReal).symm
        _ = 1 := Finset.prod_eq_one fun i _ ↦ PMF.sum_toReal_eq_one (Q₀ (x i))
    linarith

private lemma rd_bad_eq {X : Type*} [Fintype X] {L : ℕ} (p : PMF X) (Q₀ : X → PMF X)
    (ν : PMF (X × X)) (hν_toReal : ∀ z : X × X, (ν z).toReal = (p z.1).toReal * (Q₀ z.1 z.2).toReal)
    (isGood : (Fin L → X) → (Fin L → X) → Prop) [∀ x y, Decidable (isGood x y)] :
    let pL : PMF (Fin L → X) := PMF.pi fun _ : Fin L ↦ p
    ∑ x : Fin L → X, (pL x).toReal *
        (1 - ∑ y : Fin L → X, if isGood x y then ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0) =
      ∑ ω : Fin L → X × X,
        if ¬ isGood (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) then
          ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0 := by
  intro pL
  let ePair : (Fin L → X × X) ≃ (Fin L → X) × (Fin L → X) := Equiv.arrowProdEquivProdArrow _ _ _
  rw [← ePair.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hfactor : ∀ y : Fin L → X,
      ((PMF.pi fun _ : Fin L ↦ ν) (ePair.symm (x, y))).toReal =
        (pL x).toReal * ∏ i : Fin L, (Q₀ (x i) (y i)).toReal := fun y ↦ by
    dsimp only [pL]
    rw [toReal_pi_apply, toReal_pi_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hν_toReal (x i, y i)
  simp_rw [hfactor]
  have htot : ∑ y : Fin L → X, ∏ i : Fin L, (Q₀ (x i) (y i)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun i y ↦ (Q₀ (x i) y).toReal)]
    exact Finset.prod_eq_one fun i _ ↦ PMF.sum_toReal_eq_one (Q₀ (x i))
  have hadd : (∑ y : Fin L → X, if isGood x y then ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0) +
      (∑ y : Fin L → X, if ¬ isGood x y then ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← htot]
    exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : isGood x y <;> simp [h]
  have hrew : (∑ y : Fin L → X,
        if ¬ isGood x y then (pL x).toReal * ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0) =
      (pL x).toReal * ∑ y : Fin L → X,
        if ¬ isGood x y then ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  have hsymm : ∀ y : Fin L → X,
      (fun i ↦ (ePair.symm (x, y) i).1) = x ∧ (fun i ↦ (ePair.symm (x, y) i).2) = y := fun _ ↦
    ⟨rfl, rfl⟩
  simp_rw [fun y ↦ (hsymm y).1, fun y ↦ (hsymm y).2]
  rw [hrew]; congr 1; linarith

/-- Typical-codeword rate-distortion covering lemma: for any test channel `Q₀` and non-negative
distortion `d`, for all sufficiently large blocklengths `L` there exists a deterministic block code
achieving rate at most `mutualInfo p Q₀ + η`, distortion at most `expectedDistortion p Q₀ d + η`,
and empirical type within `η` of `inducedMarginal p Q₀` for every codeword. -/
theorem exists_typical_rd_code {X : Type*} [Fintype X] [DecidableEq X] (p : PMF X) (Q₀ : X → PMF X)
    {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ ≥ 1, ∀ L ≥ L₀, ∃ M ≥ 1, ∃ code : DeterministicCode X L M,
      (M : ℝ) ≤ Real.exp ((L : ℝ) * (mutualInfo p Q₀ + η)) ∧
      codeDistortion p d code ≤ expectedDistortion p Q₀ d + η ∧
      ∀ (m : Fin M) (a : X),
        |((Finset.univ.filter fun i : Fin L ↦ code.dec m i = a).card : ℝ) / (L : ℝ) -
          (inducedMarginal p Q₀ a).toReal| ≤ η := by
  classical
  set q₀ := inducedMarginal p Q₀
  set I := mutualInfo p Q₀
  set Ed := expectedDistortion p Q₀ d
  have hI_nn : 0 ≤ I := mutualInfo_nonneg p Q₀
  let ν : PMF (X × X) := p.bind fun x ↦ (Q₀ x).map fun y ↦ (x, y)
  have hν_toReal : ∀ z : X × X, (ν z).toReal = (p z.1).toReal * (Q₀ z.1 z.2).toReal := by
    rintro ⟨x, y⟩
    simp only [ν, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp [ENNReal.toReal_mul]
      · intro y' _ hy'; simp [Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      simp [Ne.symm hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  let w : X × X → ℝ := fun z ↦ Real.log ((Q₀ z.1 z.2).toReal / (q₀ z.2).toReal)
  have hEd_eq : ∑ z : X × X, (ν z).toReal * d z.1 z.2 = Ed := by
    rw [Fintype.sum_prod_type]; simp_rw [hν_toReal]; dsimp only [Ed]; rw [expectedDistortion_def]
  have hI_eq : ∑ z : X × X, (ν z).toReal * w z = I := by
    rw [Fintype.sum_prod_type]; simp_rw [hν_toReal]; dsimp only [I]; rw [mutualInfo_def]
  have hq_eq : ∀ a : X, ∑ z : X × X, (ν z).toReal * (if z.2 = a then (1 : ℝ) else 0) =
      (q₀ a).toReal := fun a ↦ by
    rw [Fintype.sum_prod_type, toReal_inducedMarginal_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [hν_toReal]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  set Vd := ∑ z : X × X, (ν z).toReal * (d z.1 z.2 - Ed) ^ 2
  set Vw := ∑ z : X × X, (ν z).toReal * (w z - I) ^ 2
  set Va : X → ℝ := fun a ↦ ∑ z : X × X,
    (ν z).toReal * ((if z.2 = a then (1 : ℝ) else 0) - (q₀ a).toReal) ^ 2
  set C : ℝ := Vd / (η / 2) ^ 2 + Vw / (η / 4) ^ 2 + ∑ a : X, Va a / η ^ 2
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ Vd := Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have h2 : 0 ≤ Vw := Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have h3 : ∀ a, 0 ≤ Va a := fun a ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    exact add_nonneg (add_nonneg (div_nonneg h1 (sq_nonneg _)) (div_nonneg h2 (sq_nonneg _)))
      (Finset.sum_nonneg fun a _ ↦ div_nonneg (h3 a) (sq_nonneg _))
  have hXne : Nonempty X := ⟨p.support_nonempty.choose⟩
  set dMax : ℝ := Finset.univ.sup' ⟨(Classical.arbitrary X, Classical.arbitrary X),
    Finset.mem_univ _⟩ (fun z : X × X ↦ d z.1 z.2)
  have hdMax_nn : 0 ≤ dMax :=
    (hd (Classical.arbitrary X) (Classical.arbitrary X)).trans
      (Finset.le_sup' (f := fun z : X × X ↦ d z.1 z.2)
        (Finset.mem_univ (Classical.arbitrary X, Classical.arbitrary X)))
  have hd_le_max : ∀ x y : X, d x y ≤ dMax := fun x y ↦
    Finset.le_sup' (f := fun z : X × X ↦ d z.1 z.2) (Finset.mem_univ (x, y))
  set B : ℝ := η / (2 * (dMax + 1))
  have hB_pos : 0 < B := div_pos hη (by positivity)
  set L₀ : ℕ := max 1 (max ⌈1 / η⌉₊ (max ⌈2 / η⌉₊
    (max ⌈(4 * C + 1) / B⌉₊ ⌈16 / (η * B)⌉₊)))
  refine ⟨L₀, le_max_left _ _, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_inv_η : 1 / (L : ℝ) ≤ η := by
    have h1 : 1 / η ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_trans (le_max_left _ _) ((le_max_right _ _).trans hL)))
    rw [div_le_iff₀ hLpos]
    rw [div_le_iff₀ hη] at h1; linarith
  have hL_rate : 2 / η ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_trans (le_max_left _ _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hL))))
  have hL_C : (4 * C + 1) / B ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_trans (le_max_left _ _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))))
  have hL_exp : 16 / (η * B) ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_trans (le_max_right _ _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))))
  obtain ⟨y_typ, hy_typ⟩ := exists_typical_seq q₀ (by omega : 0 < L)
  let isTyp : (Fin L → X) → Prop := fun y ↦ ∀ a : X,
    |((Finset.univ.filter fun i : Fin L ↦ y i = a).card : ℝ) / (L : ℝ) - (q₀ a).toReal| ≤ η
  have hy_typ_ok : isTyp y_typ := fun a ↦ (hy_typ a).trans hL_inv_η
  let isGood : (Fin L → X) → (Fin L → X) → Prop := fun x y ↦
    (∀ i : Fin L, 0 < (p (x i)).toReal ∧ 0 < (Q₀ (x i) (y i)).toReal) ∧
    (∑ i : Fin L, d (x i) (y i)) / (L : ℝ) ≤ Ed + η / 2 ∧
    (∑ i : Fin L, w (x i, y i)) / (L : ℝ) ≤ I + η / 4 ∧
    isTyp y
  set α : ℝ := Real.exp ((L : ℝ) * (I + η / 4))
  have hα_pos : 0 < α := Real.exp_pos _
  have hdensity : ∀ x y : Fin L → X, isGood x y →
      (∏ i : Fin L, (Q₀ (x i) (y i)).toReal) ≤
        α * ((PMF.pi fun _ : Fin L ↦ q₀) y).toReal := fun x y hg ↦ by
    have hq_pos : ∀ i : Fin L, 0 < (q₀ (y i)).toReal := fun i ↦ by
      rw [toReal_inducedMarginal_apply]
      exact lt_of_lt_of_le (mul_pos (hg.1 i).1 (hg.1 i).2)
        (Finset.single_le_sum (f := fun u ↦ (p u).toReal * (Q₀ u (y i)).toReal)
          (fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (Finset.mem_univ (x i)))
    have hprod_q : 0 < ∏ i : Fin L, (q₀ (y i)).toReal := Finset.prod_pos fun i _ ↦ hq_pos i
    have hratio : (∏ i : Fin L, (Q₀ (x i) (y i)).toReal) /
        (∏ i : Fin L, (q₀ (y i)).toReal) = Real.exp (∑ i : Fin L, w (x i, y i)) := by
      rw [← Finset.prod_div_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦
        (Real.exp_log (div_pos (hg.1 i).2 (hq_pos i))).symm
    have hsum_le : ∑ i : Fin L, w (x i, y i) ≤ (L : ℝ) * (I + η / 4) := by
      have := hg.2.2.1; rwa [div_le_iff₀ hLpos, mul_comm] at this
    rw [toReal_pi_apply, ← div_le_iff₀ hprod_q, hratio]
    exact Real.exp_le_exp.mpr hsum_le
  -- Bound the bad-pair probability under ν^L using Chebyshev's inequality
  have hbad_prob : (∑ ω : Fin L → X × X,
        if ¬ isGood (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) then
          ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0) ≤ C / (L : ℝ) := by
    have hsplit : ∀ ω : Fin L → X × X,
        (if ¬ isGood (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) then
          ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0) ≤
        (if |(∑ i : Fin L, d (ω i).1 (ω i).2) / (L : ℝ) - Ed| > η / 2 then
          ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0) +
        (if |(∑ i : Fin L, w (ω i)) / (L : ℝ) - I| > η / 4 then
          ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0) +
        (∑ a : X, if |(∑ i : Fin L, if (ω i).2 = a then (1 : ℝ) else 0) / (L : ℝ) -
            (q₀ a).toReal| > η then ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0) := fun ω ↦ by
      set Pω := ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal
      have hPnn : 0 ≤ Pω := ENNReal.toReal_nonneg
      by_cases hP0 : Pω = 0
      · simp [Pω, hP0]
      have hPpos : 0 < Pω := lt_of_le_of_ne hPnn (Ne.symm hP0)
      have hsupp : ∀ i : Fin L, 0 < (p (ω i).1).toReal ∧ 0 < (Q₀ (ω i).1 (ω i).2).toReal := by
        intro i
        have hνi : 0 < (ν (ω i)).toReal := by
          by_contra hle
          have h0 : (ν (ω i)).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
          have : Pω = 0 := by
            simp only [Pω, toReal_pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ i) h0
          exact hPpos.ne' this
        rw [hν_toReal] at hνi
        exact ⟨pos_of_mul_pos_left hνi ENNReal.toReal_nonneg,
          pos_of_mul_pos_right hνi ENNReal.toReal_nonneg⟩
      have h1_nn : 0 ≤ if |(∑ i : Fin L, d (ω i).1 (ω i).2) / (L : ℝ) - Ed| > η / 2 then Pω
          else 0 := by split_ifs <;> linarith
      have h2_nn : 0 ≤ if |(∑ i : Fin L, w (ω i)) / (L : ℝ) - I| > η / 4 then Pω else 0 := by
        split_ifs <;> linarith
      have h3_nn : 0 ≤ ∑ a : X, if |(∑ i : Fin L, if (ω i).2 = a then (1 : ℝ) else 0) / (L : ℝ) -
          (q₀ a).toReal| > η then Pω else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
      by_cases hg : isGood (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
      · simp only [hg, not_true_eq_false, ↓reduceIte]; linarith
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        simp only [isGood, isTyp, not_and_or, not_forall, not_le] at hg
        rcases hg with hbad_s | hbad_d | hbad_w | ⟨a, hbad_a⟩
        · obtain ⟨i, hi | hi⟩ := hbad_s
          · exact absurd (hsupp i).1 hi
          · exact absurd (hsupp i).2 hi
        · have h1 : |(∑ i : Fin L, d (ω i).1 (ω i).2) / (L : ℝ) - Ed| > η / 2 :=
            lt_of_lt_of_le (by linarith) (le_abs_self _)
          simp only [h1, ↓reduceIte]; linarith
        · have h2 : |(∑ i : Fin L, w (ω i)) / (L : ℝ) - I| > η / 4 :=
            lt_of_lt_of_le (by linarith) (le_abs_self _)
          simp only [h2, ↓reduceIte]; linarith
        · have hcnt : (∑ i : Fin L, if (ω i).2 = a then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun i : Fin L ↦ (ω i).2 = a).card : ℝ) := by
            simp [Finset.sum_boole]
          have ha : |(∑ i : Fin L, if (ω i).2 = a then (1 : ℝ) else 0) / (L : ℝ) -
              (q₀ a).toReal| > η := by rwa [hcnt]
          have h3 : Pω ≤ ∑ b : X, if |(∑ i : Fin L, if (ω i).2 = b then (1 : ℝ) else 0) / (L : ℝ) -
              (q₀ b).toReal| > η then Pω else 0 := by
            calc Pω = if |(∑ i : Fin L, if (ω i).2 = a then (1 : ℝ) else 0) / (L : ℝ) -
                  (q₀ a).toReal| > η then Pω else 0 :=
                (ite_eq_left_iff.mpr fun h ↦ absurd ha h).symm
              _ ≤ _ := Finset.single_le_sum
                (f := fun b ↦ if |(∑ i : Fin L, if (ω i).2 = b then (1 : ℝ) else 0) / (L : ℝ) -
                  (q₀ b).toReal| > η then Pω else 0)
                (fun _ _ ↦ by split_ifs <;> linarith)
                (Finset.mem_univ a)
          linarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦ hsplit ω
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at hsum_le
    have hcd := iid_chebyshev ν (fun z ↦ d z.1 z.2) (by omega : 0 < L) (by linarith : 0 < η / 2)
    rw [hEd_eq] at hcd
    have hcw := iid_chebyshev ν w (by omega : 0 < L) (by linarith : 0 < η / 4)
    rw [hI_eq] at hcw
    have hca : ∀ a : X,
        (∑ ω : Fin L → X × X,
          if |(∑ i : Fin L, if (ω i).2 = a then (1 : ℝ) else 0) / (L : ℝ) - (q₀ a).toReal| > η
          then ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0) ≤
        Va a / ((L : ℝ) * η ^ 2) := fun a ↦ by
      have h := iid_chebyshev ν (fun z ↦ if z.2 = a then (1 : ℝ) else 0) (by omega : 0 < L) hη
      simpa only [hq_eq a] using h
    calc (∑ ω : Fin L → X × X,
            if ¬ isGood (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) then
              ((PMF.pi fun _ : Fin L ↦ ν) ω).toReal else 0)
        ≤ Vd / ((L : ℝ) * (η / 2) ^ 2) + Vw / ((L : ℝ) * (η / 4) ^ 2) +
            ∑ a : X, Va a / ((L : ℝ) * η ^ 2) :=
          hsum_le.trans (add_le_add (add_le_add hcd hcw) (Finset.sum_le_sum fun a _ ↦ hca a))
      _ = C / (L : ℝ) := by
          simp only [C, add_div, Finset.sum_div, div_div, mul_comm (L : ℝ)]
  -- Choose codebook size M and apply first-moment averaging over random codebooks
  set M : ℕ := ⌈Real.exp ((L : ℝ) * (I + η / 2))⌉₊
  have hM_ge_exp : Real.exp ((L : ℝ) * (I + η / 2)) ≤ (M : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ Real.exp ((L : ℝ) * (I + η / 2)) :=
      Real.one_le_exp (mul_nonneg hLpos.le (by linarith))
    have : (1 : ℝ) ≤ (M : ℝ) := h1.trans hM_ge_exp
    exact_mod_cast this
  have hM_rate : (M : ℝ) ≤ Real.exp ((L : ℝ) * (I + η)) := by
    have hlt : (M : ℝ) < Real.exp ((L : ℝ) * (I + η / 2)) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hge1 : (1 : ℝ) ≤ Real.exp ((L : ℝ) * (I + η / 2)) :=
      Real.one_le_exp (mul_nonneg hLpos.le (by linarith))
    have h2 : (2 : ℝ) ≤ Real.exp ((L : ℝ) * (η / 2)) := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) * (η / 2) := by
        rw [div_le_iff₀ hη] at hL_rate; linarith
      linarith [Real.add_one_le_exp ((L : ℝ) * (η / 2))]
    have hexp_split : Real.exp ((L : ℝ) * (I + η)) =
        Real.exp ((L : ℝ) * (I + η / 2)) * Real.exp ((L : ℝ) * (η / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    nlinarith
  let qL : PMF (Fin L → X) := PMF.pi fun _ : Fin L ↦ q₀
  let pL : PMF (Fin L → X) := PMF.pi fun _ : Fin L ↦ p
  let μC : PMF (Fin M → Fin L → X) := PMF.pi fun _ : Fin M ↦ qL
  let failProb : (Fin M → Fin L → X) → ℝ := fun cb ↦
    ∑ x : Fin L → X, if ∀ m : Fin M, ¬ isGood x (cb m) then (pL x).toReal else 0
  have hEfail_le : ∑ cb : Fin M → Fin L → X, (μC cb).toReal * failProb cb ≤ B := by
    rw [rd_avg_fail_eq p q₀ isGood]
    have hstep1 : ∑ x : Fin L → X, (pL x).toReal *
          (1 - ∑ y : Fin L → X, if isGood x y then (qL y).toReal else 0) ^ M ≤
        2 * (C / (L : ℝ)) + Real.exp (- (M : ℝ) / (2 * α)) := by
      calc ∑ x : Fin L → X, (pL x).toReal *
              (1 - ∑ y : Fin L → X, if isGood x y then (qL y).toReal else 0) ^ M
          ≤ ∑ x : Fin L → X, (pL x).toReal *
              (2 * (1 - ∑ y : Fin L → X,
                  if isGood x y then ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0) +
                Real.exp (- (M : ℝ) / (2 * α))) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left
                (rd_point_fail_le Q₀ q₀ isGood hα_pos x (hdensity x)) ENNReal.toReal_nonneg
        _ = 2 * (∑ x : Fin L → X, (pL x).toReal *
              (1 - ∑ y : Fin L → X,
                if isGood x y then ∏ i : Fin L, (Q₀ (x i) (y i)).toReal else 0)) +
              Real.exp (- (M : ℝ) / (2 * α)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
              one_mul, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Finset.mul_sum]
        _ ≤ 2 * (C / (L : ℝ)) + Real.exp (- (M : ℝ) / (2 * α)) := by
            rw [rd_bad_eq p Q₀ ν hν_toReal isGood]; linarith
    have ht1 : 2 * (C / (L : ℝ)) ≤ B / 2 := by
      rw [div_le_iff₀ hB_pos] at hL_C
      have h1 : 4 * C ≤ (L : ℝ) * B := by linarith
      rw [show 2 * (C / (L : ℝ)) = (2 * C) / (L : ℝ) by ring, div_le_iff₀ hLpos]
      linarith
    have ht2 : Real.exp (- (M : ℝ) / (2 * α)) ≤ B / 2 := by
      have hM_div : Real.exp ((L : ℝ) * (η / 4)) ≤ (M : ℝ) / α := by
        rw [le_div_iff₀ hα_pos, ← Real.exp_add,
          show (L : ℝ) * (η / 4) + (L : ℝ) * (I + η / 4) = (L : ℝ) * (I + η / 2) by ring]
        exact hM_ge_exp
      have hlin : (L : ℝ) * (η / 4) ≤ Real.exp ((L : ℝ) * (η / 4)) := by
        linarith [Real.add_one_le_exp ((L : ℝ) * (η / 4))]
      have harg : 2 / B ≤ (M : ℝ) / (2 * α) := by
        rw [div_le_iff₀ (mul_pos hη hB_pos)] at hL_exp
        have h1 : 2 / B ≤ (L : ℝ) * (η / 4) / 2 := by
          rw [div_le_iff₀ hB_pos]; linarith
        linarith [show (M : ℝ) / (2 * α) = ((M : ℝ) / α) / 2 by ring]
      have hrecip : Real.exp (- (M : ℝ) / (2 * α)) ≤ 1 / ((M : ℝ) / (2 * α)) := by
        rw [neg_div, Real.exp_neg, one_div]
        exact inv_anti₀ (lt_of_lt_of_le (div_pos two_pos hB_pos) harg)
          (by linarith [Real.add_one_le_exp ((M : ℝ) / (2 * α))])
      calc Real.exp (- (M : ℝ) / (2 * α))
          ≤ 1 / ((M : ℝ) / (2 * α)) := hrecip
        _ ≤ 1 / (2 / B) := one_div_le_one_div_of_le (div_pos two_pos hB_pos) harg
        _ = B / 2 := by field_simp [hB_pos.ne']
    linarith
  -- Extract a deterministic codebook achieving failProb cb ≤ B
  obtain ⟨cb, hcb⟩ : ∃ cb : Fin M → Fin L → X, failProb cb ≤ B := by
    by_contra hall; push Not at hall
    have hgt : B < ∑ cb : Fin M → Fin L → X, (μC cb).toReal * failProb cb := by
      have hpos_ex : ∃ cb, 0 < (μC cb).toReal := by
        obtain ⟨cb, hcb⟩ := μC.support_nonempty
        exact ⟨cb, ENNReal.toReal_pos hcb (μC.apply_ne_top cb)⟩
      calc B = ∑ cb : Fin M → Fin L → X, (μC cb).toReal * B := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ < ∑ cb : Fin M → Fin L → X, (μC cb).toReal * failProb cb :=
            Finset.sum_lt_sum
              (fun cb _ ↦ mul_le_mul_of_nonneg_left (hall cb).le ENNReal.toReal_nonneg)
              (by obtain ⟨cb, hcb⟩ := hpos_ex
                  exact ⟨cb, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall cb) hcb⟩)
    linarith
  let dec : Fin M → (Fin L → X) := fun m ↦ if isTyp (cb m) then cb m else y_typ
  let enc : (Fin L → X) → Fin M := fun x ↦
    if h : ∃ m : Fin M, isGood x (dec m) then h.choose else ⟨0, by omega⟩
  let code : DeterministicCode X L M := ⟨enc, dec⟩
  refine ⟨M, hM1, code, hM_rate, ?_, ?_⟩
  · have hpoint_d : ∀ x : Fin L → X,
        (pL x).toReal * ((∑ i : Fin L, d (x i) (code.dec (code.enc x) i)) / (L : ℝ)) ≤
          (pL x).toReal * (Ed + η / 2) +
          dMax * (if ∀ m : Fin M, ¬ isGood x (cb m) then (pL x).toReal else 0) := fun x ↦ by
      by_cases hcov : ∃ m : Fin M, isGood x (cb m)
      · have hcov_dec : ∃ m : Fin M, isGood x (dec m) := by
          obtain ⟨m, hm⟩ := hcov
          exact ⟨m, by simp [dec, hm.2.2.2, hm]⟩
        have hgood : isGood x (code.dec (code.enc x)) := by
          simp only [code, enc, hcov_dec, ↓reduceDIte]; exact hcov_dec.choose_spec
        have hnot : ¬ ∀ m : Fin M, ¬ isGood x (cb m) := by push Not; exact hcov
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left hgood.2.1 ENNReal.toReal_nonneg
      · push Not at hcov
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcov h]
        have hle_max : (∑ i : Fin L, d (x i) (code.dec (code.enc x) i)) / (L : ℝ) ≤ dMax := by
          rw [div_le_iff₀ hLpos]
          calc ∑ i : Fin L, d (x i) (code.dec (code.enc x) i)
              ≤ ∑ _i : Fin L, dMax := Finset.sum_le_sum fun i _ ↦ hd_le_max _ _
            _ = dMax * (L : ℝ) := by simp [mul_comm]
        have hEd_nn : 0 ≤ Ed := expectedDistortion_nonneg p Q₀ hd
        nlinarith [ENNReal.toReal_nonneg (a := pL x)]
    rw [codeDistortion_def]
    calc ∑ x : Fin L → X, ((pL x).toReal *
            ((∑ i : Fin L, d (x i) (code.dec (code.enc x) i)) / (L : ℝ)))
        ≤ ∑ x : Fin L → X, ((pL x).toReal * (Ed + η / 2) +
            dMax * (if ∀ m : Fin M, ¬ isGood x (cb m) then (pL x).toReal else 0)) :=
          Finset.sum_le_sum fun x _ ↦ hpoint_d x
      _ = Ed + η / 2 + dMax * failProb cb := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
            ← Finset.mul_sum]
      _ ≤ Ed + η / 2 + dMax * B := by nlinarith
      _ ≤ Ed + η := by
          have hdB : dMax * B ≤ η / 2 := by
            simp only [B]
            rw [show dMax * (η / (2 * (dMax + 1))) = (η / 2) * (dMax / (dMax + 1)) by
              field_simp]
            have hfrac : dMax / (dMax + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            nlinarith
          linarith
  · intro m a
    simp only [code, dec]
    split_ifs with ht
    · exact ht a
    · exact hy_typ_ok a

end TypicalityCovering

end Papers.arxiv_2305_04604
end
