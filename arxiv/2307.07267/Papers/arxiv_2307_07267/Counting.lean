module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Davide Cenzato, Sung-Hwan
   Kim, Bojana Kodric, Riccardo Maso, Nicola Prezza, "Random Wheeler Automata",
   arXiv:2307.07267, https://arxiv.org/abs/2307.07267. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2307_07267.Bijection
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Wheeler DFAs and Asymptotic Information-Theoretic Bounds

This module formalizes Section 5 and Appendix C of *Random Wheeler Automata* (`arXiv:2307.07267`):

* `card_validInVec`: exact fiber cardinality `|\mathcal{I}_O| = \binom{m - \sigma}{n - \sigma - 1}`
  (`main.tex:611, 638`).
* `card_outMatrix_eq`: inclusion-exclusion formula for `|\mathcal{O}_{n, \sigma, m}|`
  (Lemma `cardinality`, `main.tex:634, 789`).
* `card_wdfa_eq`: exact formula for `|\mathcal{D}_{n, m, \sigma}|` (Theorem `th: number of WDFAs`,
  `main.tex:641`).
* `card_nonEffectiveWDFA_eq`: exact formula for `|\hat{\mathcal{D}}_{n, m, \sigma}|` over
  non-effective alphabets (Corollary `cor: number of WDFAs non-effective`, `main.tex:816`).
* `logb_card_allWDFA_ge`, `logb_card_allWDFA_le_explicit`, and `logb_card_allWDFA_le`: tight
  base-2 logarithmic bounds on `|\mathcal{D}_{n, \sigma}|` (Theorem `thm:bound n sigma`,
  `main.tex:650, 826`), reusing `Cslib.mul_logb_div_le_logb_choose` and
  `Cslib.logb_choose_le_mul_logb_exp_mul_div` from `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2307_07267

/-! ## Exact Fiber Size `|\mathcal{I}_O|` and Inclusion-Exclusion for `|\mathcal{O}_{n, σ, m}|` -/

/-- Exact cardinality `|\mathcal{I}_O| = \binom{m - \sigma}{n - \sigma - 1}` for every
`O ∈ \mathcal{O}_{n, \sigma, m}` when `σ ≤ n - 1` (`main.tex:611, 638`). -/
theorem card_validInVec {n σ m : ℕ} (O : OutMatrix n σ m) (hσ : σ ≤ n - 1) :
    Fintype.card (ValidInVec O) = (m - σ).choose (n - σ - 1) := by
  classical
  set forced : Finset (Fin m) := Finset.univ.image O.colStart
  have hforced_card : forced.card = σ := by
    rw [Finset.card_image_of_injective _ O.colStart_strictMono.injective, Finset.card_fin]
  have hcompl_card : forcedᶜ.card = m - σ := by
    rw [Finset.card_compl, Fintype.card_fin, hforced_card]
  have hsub_eq : n - 1 - σ = n - σ - 1 := by omega
  have hequiv : ValidInVec O ≃ (forcedᶜ.powersetCard (n - σ - 1)) :=
    { toFun := fun I ↦
        ⟨(Finset.univ.filter fun k : Fin m ↦ I.inVec.val k = true) \ forced, by
          rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro k hk
            simp only [Finset.mem_sdiff, Finset.mem_compl] at hk ⊢
            exact hk.2
          · have hsub : forced ⊆ Finset.univ.filter fun k : Fin m ↦ I.inVec.val k = true := by
              intro k hk
              simp only [forced, Finset.mem_image, Finset.mem_univ, true_and] at hk
              rcases hk with ⟨j, rfl⟩
              simp [I.bit_colStart j]
            rw [Finset.card_sdiff_of_subset hsub]
            have hnorm : (Finset.univ.filter fun k : Fin m ↦ I.inVec.val k = true).card = n - 1 :=
              I.inVec.norm_eq
            rw [hnorm, hforced_card]
            omega⟩
      invFun := fun S ↦
        ⟨⟨fun k ↦ decide (k ∈ forced ∪ S.1), by
          have hSmem := Finset.mem_powersetCard.mp S.2
          have hdisj : Disjoint forced S.1 :=
            Disjoint.mono_right hSmem.1 disjoint_compl_right
          rw [bitNorm_decide_mem, Finset.card_union_of_disjoint hdisj, hforced_card, hSmem.2]
          omega⟩,
        fun j ↦ by simp [forced]⟩
      left_inv := fun I ↦ by
        apply ValidInVec.ext
        apply InVec.ext
        funext k
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (hk | ⟨hk, _⟩)
          · simp only [forced, Finset.mem_image, Finset.mem_univ, true_and] at hk
            rcases hk with ⟨j, rfl⟩
            exact I.bit_colStart j
          · exact hk
        · intro hk
          by_cases hf : k ∈ forced
          · exact Or.inl hf
          · exact Or.inr ⟨hk, hf⟩
      right_inv := fun S ↦ by
        apply Subtype.ext
        ext k
        have hSmem := Finset.mem_powersetCard.mp S.2
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨hk | hk, hnf⟩
          · exact False.elim (hnf hk)
          · exact hk
        · intro hk
          have hnf : k ∉ forced := by
            have := hSmem.1 hk
            simpa using this
          exact ⟨Or.inr hk, hnf⟩ }
  rw [Fintype.card_congr hequiv, Fintype.card_coe, Finset.card_powersetCard, hcompl_card]

/-- Cardinality of all `n × σ` bit-matrices with `L₁,₁`-norm `m` whose columns in `T` are zero
equals `\binom{n(\sigma - |T|)}{m}`. -/
private theorem card_zero_cols_eq {n σ m : ℕ} (T : Finset (Fin σ)) :
    (Finset.univ.filter fun O : { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m } ↦
      ∀ c ∈ T, colNorm O.1 c = 0).card =
      (n * (σ - T.card)).choose m := by
  classical
  set allowed : Finset (Fin n × Fin σ) := Finset.univ.filter fun p ↦ p.2 ∉ T
  have hcard_allowed : allowed.card = n * (σ - T.card) := by
    have hprod : allowed = (Finset.univ : Finset (Fin n)) ×ˢ Tᶜ := by
      ext ⟨u, j⟩
      simp [allowed]
    rw [hprod, Finset.card_product, Finset.card_fin, Finset.card_compl, Fintype.card_fin]
  have heq :
      (Finset.univ.filter fun O : { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m } ↦
        ∀ c ∈ T, colNorm O.1 c = 0).card =
        (allowed.powersetCard m).card := by
    refine Finset.card_bij
      (fun O _ ↦ Finset.univ.filter fun p : Fin n × Fin σ ↦ O.1 p.1 p.2 = true) ?_ ?_ ?_
    · intro O hO
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO
      rw [Finset.mem_powersetCard]
      refine ⟨?_, O.2⟩
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hcT
      have h0 : (Finset.univ.filter fun u : Fin n ↦ O.1 u p.2 = true).card = 0 := hO p.2 hcT
      have hpos : 0 < (Finset.univ.filter fun u : Fin n ↦ O.1 u p.2 = true).card :=
        Finset.card_pos.mpr ⟨p.1, by simp [hp]⟩
      omega
    · intro O₁ _ O₂ _ heq'
      apply Subtype.ext
      funext u j
      have hmem := Finset.ext_iff.mp heq' (u, j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      set O : Matrix (Fin n) (Fin σ) Bool := fun u j ↦ decide ((u, j) ∈ S)
      have hnorm : matNorm O = m := by
        rw [matNorm_decide_mem, hS.2]
      refine ⟨⟨O, hnorm⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro c hcT
        rw [colNorm_eq_zero_iff]
        intro u
        simp only [O, decide_eq_false_iff_not]
        intro hu
        have hmem := hS.1 hu
        simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem hcT
      · ext p
        simp [O]
  rw [heq, Finset.card_powersetCard, hcard_allowed]

/-- **Lemma (`cardinality`, `main.tex:634, 789`)**: Exact inclusion-exclusion cardinality of
`\mathcal{O}_{n, \sigma, m}`:
`|\mathcal{O}_{n, \sigma, m}| = ∑_{j=0}^{σ} (-1)^j \binom{σ}{j} \binom{n(σ - j)}{m}`. -/
theorem card_outMatrix_eq (n σ m : ℕ) :
    (Fintype.card (OutMatrix n σ m) : ℤ) =
      ∑ j ∈ Finset.range (σ + 1),
        (-1 : ℤ) ^ j * (σ.choose j : ℤ) * ((n * (σ - j)).choose m : ℤ) := by
  classical
  let α := { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m }
  let S : Fin σ → Finset α := fun c ↦ Finset.univ.filter fun O : α ↦ colNorm O.1 c = 0
  have hcard_inf :
      Fintype.card (OutMatrix n σ m) =
        ((Finset.univ : Finset (Fin σ)).inf fun c ↦ (S c)ᶜ).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun O ↦
          ⟨⟨O.val, O.norm_eq⟩, by
            simp only [Finset.mem_inf, Finset.mem_univ, forall_true_left, Finset.mem_compl, S,
              Finset.mem_filter, true_and]
            intro c
            exact Nat.ne_of_gt (O.colNorm_pos c)⟩
        invFun := fun p ↦
          ⟨p.1.1, p.1.2, fun c ↦ by
            have hmem := p.2
            simp only [Finset.mem_inf, Finset.mem_univ, forall_true_left, Finset.mem_compl, S,
              Finset.mem_filter, true_and] at hmem
            exact Nat.pos_of_ne_zero (hmem c)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hie := Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Fin σ)) S
  rw [hcard_inf, hie]
  -- Evaluate `(T.inf S).card` for every subset `T ⊆ Fin σ`.
  have hinf_card : ∀ T : Finset (Fin σ), (T.inf S).card = (n * (σ - T.card)).choose m := by
    intro T
    have hset : T.inf S = Finset.univ.filter fun O : α ↦ ∀ c ∈ T, colNorm O.1 c = 0 := by
      ext O
      simp [Finset.mem_inf, S]
    rw [hset]
    exact card_zero_cols_eq T
  have hsum_pow :
      (∑ T ∈ (Finset.univ : Finset (Fin σ)).powerset, (-1 : ℤ) ^ T.card * ((T.inf S).card : ℤ)) =
        ∑ T ∈ (Finset.univ : Finset (Fin σ)).powerset,
          (-1 : ℤ) ^ T.card * ((n * (σ - T.card)).choose m : ℤ) := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [hinf_card T]
  rw [hsum_pow]
  -- Group subsets `T ⊆ Fin σ` by cardinality `j = T.card ∈ {0, ..., σ}`.
  have hgroup :
      (∑ T ∈ (Finset.univ : Finset (Fin σ)).powerset,
          (-1 : ℤ) ^ T.card * ((n * (σ - T.card)).choose m : ℤ)) =
        ∑ j ∈ Finset.range (σ + 1),
          ∑ T ∈ ((Finset.univ : Finset (Fin σ)).powerset).filter (fun T ↦ T.card = j),
            (-1 : ℤ) ^ T.card * ((n * (σ - T.card)).choose m : ℤ) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro T _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T))
  rw [hgroup]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      (∑ T ∈ ((Finset.univ : Finset (Fin σ)).powerset).filter (fun T ↦ T.card = j),
          (-1 : ℤ) ^ T.card * ((n * (σ - T.card)).choose m : ℤ)) =
        ∑ _T ∈ (Finset.univ : Finset (Fin σ)).powersetCard j,
          (-1 : ℤ) ^ j * ((n * (σ - j)).choose m : ℤ) := by
    have hfilt :
        ((Finset.univ : Finset (Fin σ)).powerset).filter (fun T ↦ T.card = j) =
          (Finset.univ : Finset (Fin σ)).powersetCard j := by
      ext T
      simp [Finset.mem_powersetCard]
    rw [hfilt]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  ring

/-! ## Exact Formula for `|\mathcal{D}_{n, m, \sigma}|` (Theorem 14) and Corollary 18 -/

/-- Exact product formula `|\mathcal{D}_{n, m, \sigma}| = \binom{m - σ}{n - σ - 1} ·
|\mathcal{O}_{n, \sigma, m}|` in `ℕ` for `σ ≤ n - 1`. -/
theorem card_wdfa_eq_mul {n m σ : ℕ} (hσ : σ ≤ n - 1) :
    Fintype.card (WDFA n m σ) = (m - σ).choose (n - σ - 1) * Fintype.card (OutMatrix n σ m) := by
  rw [Fintype.card_congr (wdfaEquivSignature n m σ),
    Fintype.card_congr (signatureEquivSigma n m σ), Fintype.card_sigma]
  have hconst : ∀ O : OutMatrix n σ m, Fintype.card (ValidInVec O) = (m - σ).choose (n - σ - 1) :=
    fun O ↦ card_validInVec O hσ
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]

/-- **Theorem (`th: number of WDFAs`, `main.tex:641`)**: Exact formula for the number of WDFAs
with `n` states, `m` transitions, effective alphabet `[σ]`, and Wheeler order `1 < 2 < ... < n`:
`|\mathcal{D}_{n, m, \sigma}| = \binom{m - σ}{n - σ - 1} ∑_{j=0}^{σ} (-1)^j \binom{σ}{j}
\binom{n(σ - j)}{m}`. -/
theorem card_wdfa_eq {n m σ : ℕ} (hσ : σ ≤ n - 1) :
    (Fintype.card (WDFA n m σ) : ℤ) =
      ((m - σ).choose (n - σ - 1) : ℤ) *
        ∑ j ∈ Finset.range (σ + 1),
          (-1 : ℤ) ^ j * (σ.choose j : ℤ) * ((n * (σ - j)).choose m : ℤ) := by
  rw [card_wdfa_eq_mul hσ, Nat.cast_mul, card_outMatrix_eq]

/-- Effective alphabet of a `NonEffectiveWDFA`: the subset of letters labeling at least one
transition. -/
@[expose]
def effAlphabet {n m σ : ℕ} (D : NonEffectiveWDFA n m σ) : Finset (Fin σ) :=
  Finset.univ.filter fun j : Fin σ ↦ ∃ u v : Fin n, D.δ u j = some v

/-- Restricting a `NonEffectiveWDFA` with effective alphabet `S` along the canonical order
isomorphism `Fin S.card ≃o S` yields a bijection with `WDFA n m S.card`. -/
private noncomputable def nonEffectiveFiberEquiv {n m σ : ℕ} (S : Finset (Fin σ)) :
    { D : NonEffectiveWDFA n m σ // effAlphabet D = S } ≃ WDFA n m S.card := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let emb : Fin S.card ↪o Fin σ := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ S))
  refine
    { toFun := fun D ↦
        ⟨fun u c ↦ D.1.δ u (emb c),
          ?_, ?_, ?_, ?_⟩
      invFun := fun W ↦
        ⟨⟨fun u j ↦ if hj : j ∈ S then W.δ u (e.symm ⟨j, hj⟩) else none,
          ?_, ?_, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- edgeCount_eq (forward)
    calc
      edgeCount (fun u c ↦ D.1.δ u (emb c)) = edgeCount D.1.δ :=
        edgeCount_comp_emb D.1.δ emb.toEmbedding fun u j hj ↦ by
          rcases Option.isSome_iff_exists.mp hj with ⟨v, hv⟩
          have hmem : j ∈ S := by
            rw [← D.2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, v, hv⟩⟩
          exact ⟨e.symm ⟨j, hmem⟩, by simp [emb]⟩
      _ = m := D.1.edgeCount_eq
  · -- inDeg_pos_iff (forward)
    intro v
    rw [← D.1.inDeg_pos_iff v]
    constructor
    · rintro ⟨u, c, hc⟩
      exact ⟨u, emb c, hc⟩
    · rintro ⟨u, j, hj⟩
      have hmem : j ∈ S := by
        rw [← D.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, v, hj⟩⟩
      refine ⟨u, e.symm ⟨j, hmem⟩, ?_⟩
      have hcoe : emb (e.symm ⟨j, hmem⟩) = j := by simp [emb]
      rwa [hcoe]
  · -- effective (forward)
    intro c
    have hmem : emb c ∈ effAlphabet D.1 := by
      rw [D.2]
      exact (e c).2
    simpa [effAlphabet] using hmem
  · -- wheeler (forward)
    refine ⟨?_, ?_⟩
    · intro u v u' v' a a' hu hv haa'
      exact D.1.wheeler.1 u v u' v' (emb a) (emb a') hu hv (emb.lt_iff_lt.mpr haa')
    · intro u v u' v' a hu hv hne huv
      exact D.1.wheeler.2 u v u' v' (emb a) hu hv hne huv
  · -- edgeCount_eq (backward)
    calc
      edgeCount (fun u j ↦ if hj : j ∈ S then W.δ u (e.symm ⟨j, hj⟩) else none) =
          edgeCount W.δ := by
        let δ' : Fin n → Fin σ → Option (Fin n) :=
          fun u j ↦ if hj : j ∈ S then W.δ u (e.symm ⟨j, hj⟩) else none
        have hcomp : (fun u c ↦ δ' u (emb c)) = W.δ := by
          funext u c
          have hmem : emb c ∈ S := (e c).2
          simp only [δ', hmem, ↓reduceDIte]
          have hsymm : e.symm ⟨emb c, hmem⟩ = c := by
            apply e.injective
            apply Subtype.ext
            simp [emb]
          rw [hsymm]
        conv_rhs => rw [← hcomp]
        exact (edgeCount_comp_emb δ' emb.toEmbedding fun u j hj ↦ by
          by_cases hmem : j ∈ S
          · exact ⟨e.symm ⟨j, hmem⟩, by simp [emb]⟩
          · simp [δ', hmem] at hj).symm
      _ = m := W.edgeCount_eq
  · -- inDeg_pos_iff (backward)
    intro v
    rw [← W.inDeg_pos_iff v]
    constructor
    · rintro ⟨u, j, hj⟩
      by_cases hmem : j ∈ S
      · simp only [hmem, ↓reduceDIte] at hj
        exact ⟨u, e.symm ⟨j, hmem⟩, hj⟩
      · simp only [hmem, ↓reduceDIte, reduceCtorEq] at hj
    · rintro ⟨u, c, hc⟩
      refine ⟨u, emb c, ?_⟩
      have hmem : emb c ∈ S := (e c).2
      simp only [hmem, ↓reduceDIte]
      have hsymm : e.symm ⟨emb c, hmem⟩ = c := by
        apply e.injective
        apply Subtype.ext
        simp [emb]
      rwa [hsymm]
  · -- wheeler (backward)
    refine ⟨?_, ?_⟩
    · intro u v u' v' a a' hu hv haa'
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceDIte] at hu
        by_cases ha' : a' ∈ S
        · simp only [ha', ↓reduceDIte] at hv
          have hlt : e.symm ⟨a, ha⟩ < e.symm ⟨a', ha'⟩ := by
            rw [← e.lt_iff_lt, e.apply_symm_apply, e.apply_symm_apply]
            exact haa'
          exact W.wheeler.1 u v u' v' _ _ hu hv hlt
        · simp only [ha', ↓reduceDIte, reduceCtorEq] at hv
      · simp only [ha, ↓reduceDIte, reduceCtorEq] at hu
    · intro u v u' v' a hu hv hne huv
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceDIte] at hu hv
        exact W.wheeler.2 u v u' v' _ hu hv hne huv
      · simp only [ha, ↓reduceDIte, reduceCtorEq] at hu
  · -- effAlphabet = S (backward)
    ext j
    simp only [effAlphabet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, v, huv⟩
      by_contra hnot
      simp [hnot] at huv
    · intro hj
      rcases W.effective (e.symm ⟨j, hj⟩) with ⟨u, v, huv⟩
      exact ⟨u, v, by simp only [hj, ↓reduceDIte]; exact huv⟩
  · -- left_inv
    intro D
    apply Subtype.ext
    apply NonEffectiveWDFA.ext
    funext u j
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceDIte]
      have hcoe : emb (e.symm ⟨j, hj⟩) = j := by simp [emb]
      rw [hcoe]
    · simp only [hj, ↓reduceDIte]
      cases h : D.1.δ u j with
      | none => rfl
      | some v =>
        have hmem : j ∈ S := by
          rw [← D.2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, v, h⟩⟩
        exact False.elim (hj hmem)
  · -- right_inv
    intro W
    apply WDFA.ext
    funext u c
    have hmem : emb c ∈ S := (e c).2
    simp only [hmem, ↓reduceDIte]
    have hsymm : e.symm ⟨emb c, hmem⟩ = c := by
      apply e.injective
      apply Subtype.ext
      simp [emb]
    rw [hsymm]

/-- **Corollary (`cor: number of WDFAs non-effective`, `main.tex:816`)**: Exact count of WDFAs
over a fixed totally ordered alphabet of size `σ` without requiring effectiveness (`2 ≤ n` and
`σ ≤ n - 1`). -/
theorem card_nonEffectiveWDFA_eq {n m σ : ℕ} (hn : 2 ≤ n) (hσ : σ ≤ n - 1) :
    (Fintype.card (NonEffectiveWDFA n m σ) : ℤ) =
      ∑ k ∈ Finset.Icc 1 σ,
        (σ.choose k : ℤ) * ((m - k).choose (n - k - 1) : ℤ) *
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((n * (k - j)).choose m : ℤ) := by
  classical
  have hpart :
      Fintype.card (NonEffectiveWDFA n m σ) =
        ∑ S ∈ (Finset.univ : Finset (Fin σ)).powerset.filter (·.Nonempty),
          Fintype.card (WDFA n m S.card) := by
    have heq :
        NonEffectiveWDFA n m σ ≃
          Σ S : { S : Finset (Fin σ) // S.Nonempty },
            { D : NonEffectiveWDFA n m σ // effAlphabet D = S.1 } :=
      { toFun := fun D ↦
          ⟨⟨effAlphabet D, by
            rcases (D.inDeg_pos_iff ⟨1, by omega⟩).mpr (by simp) with ⟨u, j, huj⟩
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, ⟨1, by omega⟩, huj⟩⟩⟩⟩,
            ⟨D, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨S, hSne⟩, ⟨D, hD⟩⟩ ↦ by
          dsimp only at hD
          subst hD
          rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    have hsum :
        (∑ S : { S : Finset (Fin σ) // S.Nonempty },
          Fintype.card { D : NonEffectiveWDFA n m σ // effAlphabet D = S.1 }) =
        ∑ S ∈ (Finset.univ : Finset (Fin σ)).powerset.filter (·.Nonempty),
          Fintype.card (WDFA n m S.card) := by
      refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
      · intro S _
        simp [Finset.mem_filter, S.2]
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
        exact ⟨⟨S, hS⟩, Finset.mem_univ _, rfl⟩
      · intro S _
        exact Fintype.card_congr (nonEffectiveFiberEquiv S.1)
    exact hsum
  have hgroup :
      (∑ S ∈ (Finset.univ : Finset (Fin σ)).powerset.filter (·.Nonempty),
          Fintype.card (WDFA n m S.card)) =
        ∑ k ∈ Finset.Icc 1 σ, σ.choose k * Fintype.card (WDFA n m k) := by
    have hfib :
        (∑ S ∈ (Finset.univ : Finset (Fin σ)).powerset.filter (·.Nonempty),
            Fintype.card (WDFA n m S.card)) =
          ∑ k ∈ Finset.Icc 1 σ,
            ∑ S ∈ ((Finset.univ : Finset (Fin σ)).powerset.filter (·.Nonempty)).filter
              (fun S ↦ S.card = k), Fintype.card (WDFA n m S.card) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hS, by simpa using Finset.card_le_univ S⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfilt :
        ((Finset.univ : Finset (Fin σ)).powerset.filter (·.Nonempty)).filter (fun S ↦ S.card = k) =
          (Finset.univ : Finset (Fin σ)).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_powersetCard]
      constructor
      · exact fun h ↦ h.2
      · intro h
        exact ⟨Finset.card_pos.mp (by omega), h⟩
    rw [hfilt]
    have hconst :
        (∑ S ∈ (Finset.univ : Finset (Fin σ)).powersetCard k, Fintype.card (WDFA n m S.card)) =
          ∑ _S ∈ (Finset.univ : Finset (Fin σ)).powersetCard k, Fintype.card (WDFA n m k) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
  rw [hpart, hgroup, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n - 1 := le_trans (Finset.mem_Icc.mp hk).2 hσ
  rw [Nat.cast_mul, card_wdfa_eq hk_le, mul_assoc]

/-! ## Cardinality of `\mathcal{D}_{n, \sigma}` and Asymptotic Bounds (Theorem 15) -/

/-- Exact decomposition `|\mathcal{D}_{n, \sigma}| = ∑_{m = n - 1}^{n σ} |\mathcal{D}_{n, m, σ}|`.
-/
theorem card_allWDFA_eq_sum (n σ : ℕ) :
    Fintype.card (AllWDFA n σ) =
      ∑ m ∈ Finset.Icc (n - 1) (n * σ), Fintype.card (WDFA n m σ) := by
  classical
  have heq :
      AllWDFA n σ ≃ Σ m : Finset.Icc (n - 1) (n * σ), WDFA n m.1 σ :=
    { toFun := fun D ↦
        let W : WDFA n (edgeCount D.δ) σ :=
          ⟨D.δ, rfl, D.inDeg_pos_iff, D.effective, D.wheeler⟩
        ⟨⟨edgeCount D.δ, Finset.mem_Icc.mpr ⟨W.le_edgeCount, W.edgeCount_le⟩⟩, W⟩
      invFun := fun p ↦ ⟨p.2.δ, p.2.inDeg_pos_iff, p.2.effective, p.2.wheeler⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨m, hm⟩, W⟩ ↦ by
        rcases W with ⟨δ, hcount, hin, heff, hw⟩
        dsimp only at hcount
        subst hcount
        rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  exact Finset.sum_coe_sort (Finset.Icc (n - 1) (n * σ)) (fun m ↦ Fintype.card (WDFA n m σ))

/-- Lower bound `|\mathcal{O}_{n, \sigma, m}| \ge \binom{n\sigma - \sigma}{m - \sigma}` obtained
from out-matrices whose first row is identically `1` (`main.tex:828-834`). -/
private theorem choose_le_card_outMatrix {n σ m : ℕ} (hn : 1 ≤ n) (hσm : σ ≤ m) :
    (n * σ - σ).choose (m - σ) ≤ Fintype.card (OutMatrix n σ m) := by
  classical
  set row0 : Finset (Fin n × Fin σ) := Finset.univ.filter fun p ↦ p.1.val = 0
  have hrow0_card : row0.card = σ := by
    have heq : row0 = Finset.univ.image fun j : Fin σ ↦ ((⟨0, hn⟩ : Fin n), j) := by
      ext ⟨u, j⟩
      simp only [row0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro hu; exact ⟨j, Fin.ext hu.symm, rfl⟩
      · rintro ⟨_, hu, _⟩; simpa using congrArg Fin.val hu.symm
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin]
  have hcompl_card : row0ᶜ.card = n * σ - σ := by
    rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hrow0_card]
  rw [← hcompl_card, ← Finset.card_powersetCard, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective
    (fun S : row0ᶜ.powersetCard (m - σ) ↦
      (⟨fun u j ↦ decide ((u, j) ∈ row0 ∪ S.1), by
        have hSmem := Finset.mem_powersetCard.mp S.2
        have hdisj : Disjoint row0 S.1 := Disjoint.mono_right hSmem.1 disjoint_compl_right
        rw [matNorm_decide_mem, Finset.card_union_of_disjoint hdisj, hrow0_card, hSmem.2]
        omega,
        fun j ↦ (colNorm_pos_iff _ j).mpr ⟨⟨0, hn⟩, by simp [row0]⟩⟩ : OutMatrix n σ m)) ?_
  intro S₁ S₂ heq
  apply Subtype.ext
  ext p
  have hS₁ := (Finset.mem_powersetCard.mp S₁.2).1
  have hS₂ := (Finset.mem_powersetCard.mp S₂.2).1
  have hval := congrFun (congrFun (congrArg OutMatrix.val heq) p.1) p.2
  have hiff : p ∈ row0 ∪ S₁.1 ↔ p ∈ row0 ∪ S₂.1 := by
    simpa only [decide_eq_decide] using hval
  by_cases hr : p ∈ row0
  · have h1 : p ∉ S₁.1 := fun hp ↦ by simpa [hr] using hS₁ hp
    have h2 : p ∉ S₂.1 := fun hp ↦ by simpa [hr] using hS₂ hp
    simp [h1, h2]
  · simpa [Finset.mem_union, hr] using hiff

/-- Binomial product identity `\binom{A}{k + B} \binom{k + B}{B} = \binom{A}{B} \binom{A - B}{k}`
for `k + B ≤ A` (`main.tex:834-837`). -/
private theorem choose_mul_choose_eq {A B k : ℕ} (h : k + B ≤ A) :
    A.choose (k + B) * (k + B).choose B = A.choose B * (A - B).choose k := by
  have h1 : B ≤ k + B := Nat.le_add_left B k
  have h2 : B ≤ A := le_trans h1 h
  have h3 : k ≤ A - B := by omega
  have hfac_pos : 0 < (k + B).factorial * (A - (k + B)).factorial * B.factorial * k.factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  have e1 := Nat.choose_mul_factorial_mul_factorial h
  have e2 := Nat.choose_mul_factorial_mul_factorial h1
  have e3 := Nat.choose_mul_factorial_mul_factorial h2
  have e4 := Nat.choose_mul_factorial_mul_factorial h3
  have hsub1 : k + B - B = k := by omega
  have hsub2 : A - B - k = A - (k + B) := by omega
  rw [hsub1] at e2
  rw [hsub2] at e4
  calc
    A.choose (k + B) * (k + B).choose B *
        ((k + B).factorial * (A - (k + B)).factorial * B.factorial * k.factorial)
        = (A.choose (k + B) * (k + B).factorial * (A - (k + B)).factorial) *
            ((k + B).choose B * B.factorial * k.factorial) := by ring
    _ = A.factorial * (k + B).factorial := by rw [e1, e2]
    _ = (A.choose B * B.factorial * (A - B).factorial) * (k + B).factorial := by rw [e3]
    _ = A.choose B * B.factorial *
          ((A - B).choose k * k.factorial * (A - (k + B)).factorial) * (k + B).factorial := by
        rw [e4]
    _ = A.choose B * (A - B).choose k *
          ((k + B).factorial * (A - (k + B)).factorial * B.factorial * k.factorial) := by ring

/-- Exact combinatorial lower bound `|\mathcal{D}_{n, \sigma}| ≥
\binom{n\sigma - \sigma}{n - 1 - \sigma} · 2^{n\sigma - n + 1}` (`main.tex:855`). -/
theorem card_allWDFA_ge_choose_mul_two_pow {n σ : ℕ} (hσ1 : 1 ≤ σ) (hσ : σ ≤ n - 1) :
    (n * σ - σ).choose (n - 1 - σ) * 2 ^ (n * σ - n + 1) ≤ Fintype.card (AllWDFA n σ) := by
  have hn : 2 ≤ n := by omega
  have hns_ge_n : n ≤ n * σ := Nat.le_mul_of_pos_right n hσ1
  have hns_ge_σ : σ ≤ n * σ := Nat.le_mul_of_pos_left σ (by omega)
  have hle_ns : n - 1 ≤ n * σ := by omega
  have hlen : n * σ - n + 1 = (n * σ - σ) - (n - 1 - σ) := by omega
  rw [card_allWDFA_eq_sum]
  calc
    (n * σ - σ).choose (n - 1 - σ) * 2 ^ (n * σ - n + 1)
        = (n * σ - σ).choose (n - 1 - σ) *
            ∑ k ∈ Finset.range (n * σ - n + 1 + 1), (n * σ - n + 1).choose k := by
          rw [Nat.sum_range_choose]
    _ = ∑ k ∈ Finset.range (n * σ - n + 1 + 1),
          (n * σ - σ).choose (n - 1 - σ) * (n * σ - n + 1).choose k := by
          rw [Finset.mul_sum]
    _ = ∑ m ∈ Finset.Icc (n - 1) (n * σ),
          (n * σ - σ).choose (m - σ) * (m - σ).choose (n - σ - 1) := by
          refine Finset.sum_bij (fun k _ ↦ k + (n - 1)) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_range] at hk
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k₁ _ k₂ _ heq
            omega
          · intro m hm
            rw [Finset.mem_Icc] at hm
            exact ⟨m - (n - 1), Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk
            rw [Finset.mem_range] at hk
            have hkB : k + (n - 1 - σ) ≤ n * σ - σ := by omega
            have h1 : k + (n - 1) - σ = k + (n - 1 - σ) := by omega
            have h2 : n - σ - 1 = n - 1 - σ := by omega
            rw [h1, h2, hlen]
            exact (choose_mul_choose_eq hkB).symm
    _ ≤ ∑ m ∈ Finset.Icc (n - 1) (n * σ), Fintype.card (WDFA n m σ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          rw [card_wdfa_eq_mul hσ]
          rw [Nat.mul_comm ((n * σ - σ).choose (m - σ)) ((m - σ).choose (n - σ - 1))]
          exact Nat.mul_le_mul_left _ (choose_le_card_outMatrix (by omega) (by omega))

/-- **Theorem (`thm:bound n sigma` Part 1, `main.tex:653`)**: Information-theoretic lower bound
`\log_2 |\mathcal{D}_{n, \sigma}| ≥ n\sigma + (n - \sigma)\log_2 \sigma - (n + \log_2 \sigma)`
for any `1 ≤ σ ≤ n - 1`. -/
theorem logb_card_allWDFA_ge {n σ : ℕ} (hσ1 : 1 ≤ σ) (hσ : σ ≤ n - 1) :
    (n : ℝ) * (σ : ℝ) + ((n : ℝ) - (σ : ℝ)) * Real.logb 2 (σ : ℝ) -
        ((n : ℝ) + Real.logb 2 (σ : ℝ)) ≤
      Real.logb 2 (Fintype.card (AllWDFA n σ) : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hns_ge_n : n ≤ n * σ := Nat.le_mul_of_pos_right n hσ1
  have hA_ge : n - 1 - σ ≤ n * σ - σ := by omega
  have hcomb := card_allWDFA_ge_choose_mul_two_pow hσ1 hσ
  have hchoose_pos : 0 < (n * σ - σ).choose (n - 1 - σ) := Nat.choose_pos hA_ge
  have hprod_pos : (0 : ℝ) <
      (((n * σ - σ).choose (n - 1 - σ) : ℕ) : ℝ) * ((2 ^ (n * σ - n + 1) : ℕ) : ℝ) := by
    positivity
  have hcomb_real :
      (((n * σ - σ).choose (n - 1 - σ) : ℕ) : ℝ) * ((2 ^ (n * σ - n + 1) : ℕ) : ℝ) ≤
        (Fintype.card (AllWDFA n σ) : ℝ) := by
    exact_mod_cast hcomb
  have hlog1 :
      Real.logb 2 (((n * σ - σ).choose (n - 1 - σ) : ℕ) : ℝ) + ((n * σ - n + 1 : ℕ) : ℝ) ≤
        Real.logb 2 (Fintype.card (AllWDFA n σ) : ℝ) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hprod_pos hcomb_real
    rw [Real.logb_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hle
    exact hle
  have hcast_exp : ((n * σ - n + 1 : ℕ) : ℝ) = (n : ℝ) * (σ : ℝ) - (n : ℝ) + 1 := by
    have hle : n ≤ n * σ := by nlinarith
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_one]
  -- Bound `logb 2 ((n * σ - σ).choose (n - 1 - σ)) ≥ (n - 1 - σ) * logb 2 σ`.
  have hlog_choose :
      ((n - 1 - σ : ℕ) : ℝ) * Real.logb 2 (σ : ℝ) ≤
        Real.logb 2 (((n * σ - σ).choose (n - 1 - σ) : ℕ) : ℝ) := by
    by_cases hzero : n - 1 - σ = 0
    · rw [hzero]
      simp
    · have hk1 : 1 ≤ n - 1 - σ := by omega
      have hcslib := Cslib.mul_logb_div_le_logb_choose hk1 hA_ge
      have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ1
      have hk_pos : (0 : ℝ) < ((n - 1 - σ : ℕ) : ℝ) := by exact_mod_cast hk1
      have hdiv_ge : (σ : ℝ) ≤ ((n * σ - σ : ℕ) : ℝ) / ((n - 1 - σ : ℕ) : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have hnat : σ * (n - 1 - σ) ≤ n * σ - σ := by
          have hsub : n * σ - σ = (n - 1) * σ := by
            cases n with
            | zero => omega
            | succ m => simp [Nat.add_mul]
          rw [hsub, Nat.mul_comm (n - 1) σ]
          exact Nat.mul_le_mul_left σ (Nat.sub_le (n - 1) σ)
        exact_mod_cast hnat
      have hlog_div :
          Real.logb 2 (σ : ℝ) ≤
            Real.logb 2 (((n * σ - σ : ℕ) : ℝ) / ((n - 1 - σ : ℕ) : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hσ_pos hdiv_ge
      have hmul :
          ((n - 1 - σ : ℕ) : ℝ) * Real.logb 2 (σ : ℝ) ≤
            ((n - 1 - σ : ℕ) : ℝ) *
              Real.logb 2 (((n * σ - σ : ℕ) : ℝ) / ((n - 1 - σ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_div (le_of_lt hk_pos)
      exact le_trans hmul hcslib
  have hcast_k : ((n - 1 - σ : ℕ) : ℝ) = (n : ℝ) - (σ : ℝ) - 1 := by
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hσ, Nat.cast_sub h1, Nat.cast_one]
    ring
  rw [hcast_exp] at hlog1
  rw [hcast_k] at hlog_choose
  linarith

/-- Sum of `|\mathcal{O}_{n, \sigma, m}|` over all `m ∈ [n - 1, nσ]` is at most `2^{nσ}`
(`main.tex:876`). -/
private theorem sum_card_outMatrix_le_two_pow (n σ : ℕ) :
    ∑ m ∈ Finset.Icc (n - 1) (n * σ), Fintype.card (OutMatrix n σ m) ≤ 2 ^ (n * σ) := by
  classical
  have hsum :
      ∑ m ∈ Finset.Icc (n - 1) (n * σ), Fintype.card (OutMatrix n σ m) =
        Fintype.card (Σ m : Finset.Icc (n - 1) (n * σ), OutMatrix n σ m.1) := by
    rw [Fintype.card_sigma]
    exact (Finset.sum_coe_sort (Finset.Icc (n - 1) (n * σ))
      (fun m ↦ Fintype.card (OutMatrix n σ m))).symm
  rw [hsum]
  have hinj :
      Function.Injective
        (fun p : Σ m : Finset.Icc (n - 1) (n * σ), OutMatrix n σ m.1 ↦ p.2.val) := by
    intro ⟨⟨m₁, hm₁⟩, O₁⟩ ⟨⟨m₂, hm₂⟩, O₂⟩ heq
    dsimp only at heq
    have hm : m₁ = m₂ := by
      have h1 : matNorm O₁.val = m₁ := O₁.norm_eq
      have h2 : matNorm O₂.val = m₂ := O₂.norm_eq
      rw [heq] at h1
      exact h1.symm.trans h2
    subst hm
    have hO : O₁ = O₂ := OutMatrix.ext heq
    subst hO
    rfl
  calc
    Fintype.card (Σ m : Finset.Icc (n - 1) (n * σ), OutMatrix n σ m.1)
        ≤ Fintype.card (Matrix (Fin n) (Fin σ) Bool) := Fintype.card_le_of_injective _ hinj
    _ = 2 ^ (n * σ) := by
      change Fintype.card (Fin n → Fin σ → Bool) = 2 ^ (n * σ)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul, Nat.mul_comm]

/-- **Theorem (`thm:bound n sigma` Part 2, explicit constant, `main.tex:654, 867-890`)**:
For any `ε ∈ (0, 1/2]`, `n ≥ 2 / ε`, and `1 ≤ σ ≤ (1 - ε) n`,
`\log_2 |\mathcal{D}_{n, \sigma}| ≤ n\sigma + (n - \sigma)\log_2 \sigma +
\log_2(2 e / \varepsilon) · n`. -/
theorem logb_card_allWDFA_le_explicit {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {n σ : ℕ} (hσ1 : 1 ≤ σ) (hn : 2 / ε ≤ (n : ℝ)) (hσ : (σ : ℝ) ≤ (1 - ε) * (n : ℝ)) :
    Real.logb 2 (Fintype.card (AllWDFA n σ) : ℝ) ≤
      (n : ℝ) * (σ : ℝ) + ((n : ℝ) - (σ : ℝ)) * Real.logb 2 (σ : ℝ) +
        Real.logb 2 (2 * Real.exp 1 / ε) * (n : ℝ) := by
  have hεn : 2 ≤ ε * (n : ℝ) := by
    have h := (div_le_iff₀ hε0).mp hn
    linarith
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn_nat : 4 ≤ n := by exact_mod_cast hn4
  have hσ_lt : (σ : ℝ) ≤ (n : ℝ) - 2 := by nlinarith
  have hσ_le : σ ≤ n - 2 := by
    have : (σ : ℝ) + 2 ≤ (n : ℝ) := by linarith
    have hnat : σ + 2 ≤ n := by exact_mod_cast this
    omega
  have hσ_n1 : σ ≤ n - 1 := by omega
  have hk_pos_nat : 1 ≤ n - σ - 1 := by omega
  have hns_ge_n : n ≤ n * σ := Nat.le_mul_of_pos_right n hσ1
  have hN_ge_k : n - σ - 1 ≤ n * σ - σ := by omega
  -- Combinatorial upper bound `|\mathcal{D}_{n, σ}| ≤ \binom{nσ - σ}{n - σ - 1} · 2^{nσ}`.
  have hcard_le :
      Fintype.card (AllWDFA n σ) ≤ (n * σ - σ).choose (n - σ - 1) * 2 ^ (n * σ) := by
    rw [card_allWDFA_eq_sum]
    calc
      ∑ m ∈ Finset.Icc (n - 1) (n * σ), Fintype.card (WDFA n m σ)
          = ∑ m ∈ Finset.Icc (n - 1) (n * σ),
              (m - σ).choose (n - σ - 1) * Fintype.card (OutMatrix n σ m) := by
            refine Finset.sum_congr rfl fun m _ ↦ card_wdfa_eq_mul hσ_n1
      _ ≤ ∑ m ∈ Finset.Icc (n - 1) (n * σ),
            (n * σ - σ).choose (n - σ - 1) * Fintype.card (OutMatrix n σ m) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmle : m ≤ n * σ := (Finset.mem_Icc.mp hm).2
            exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right hmle σ))
      _ = (n * σ - σ).choose (n - σ - 1) *
            ∑ m ∈ Finset.Icc (n - 1) (n * σ), Fintype.card (OutMatrix n σ m) := by
            rw [← Finset.mul_sum]
      _ ≤ (n * σ - σ).choose (n - σ - 1) * 2 ^ (n * σ) :=
            Nat.mul_le_mul_left _ (sum_card_outMatrix_le_two_pow n σ)
  -- `AllWDFA n σ` is nonempty since `1 ≤ σ ≤ n - 1`.
  have hcard_pos : 0 < Fintype.card (AllWDFA n σ) := by
    have hge := card_allWDFA_ge_choose_mul_two_pow hσ1 hσ_n1
    have hcpos : 0 < (n * σ - σ).choose (n - 1 - σ) := Nat.choose_pos (by omega)
    have h2pos : 0 < 2 ^ (n * σ - n + 1) := by positivity
    exact lt_of_lt_of_le (Nat.mul_pos hcpos h2pos) hge
  have hlog_card :
      Real.logb 2 (Fintype.card (AllWDFA n σ) : ℝ) ≤
        Real.logb 2 (((n * σ - σ).choose (n - σ - 1) : ℕ) : ℝ) + (n : ℝ) * (σ : ℝ) := by
    have hpos_r : (0 : ℝ) < (Fintype.card (AllWDFA n σ) : ℝ) := by exact_mod_cast hcard_pos
    have hle_r :
        (Fintype.card (AllWDFA n σ) : ℝ) ≤
          (((n * σ - σ).choose (n - σ - 1) * 2 ^ (n * σ) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_r hle_r
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_mul (by exact_mod_cast (Nat.choose_pos hN_ge_k).ne') (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Nat.cast_mul] at hle
    exact hle
  -- Bound `\log_2 \binom{nσ - σ}{n - σ - 1}` via `Cslib.logb_choose_le_mul_logb_exp_mul_div`.
  have hcslib := Cslib.logb_choose_le_mul_logb_exp_mul_div hN_ge_k
  have hk_real_pos : (0 : ℝ) < ((n - σ - 1 : ℕ) : ℝ) := by exact_mod_cast hk_pos_nat
  have hk_real_eq : ((n - σ - 1 : ℕ) : ℝ) = (n : ℝ) - (σ : ℝ) - 1 := by
    have h1 : σ ≤ n := by omega
    have h2 : 1 ≤ n - σ := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
  have hN_real_le : ((n * σ - σ : ℕ) : ℝ) ≤ (n : ℝ) * (σ : ℝ) := by
    have hle : n * σ - σ ≤ n * σ := Nat.sub_le _ _
    exact_mod_cast hle
  -- Show `(n : ℝ) / (n - σ - 1) ≤ 2 / ε`.
  have hdenom_ge : ε * (n : ℝ) / 2 ≤ ((n - σ - 1 : ℕ) : ℝ) := by
    rw [hk_real_eq]
    nlinarith
  have hfrac_le :
      Real.exp 1 * ((n * σ - σ : ℕ) : ℝ) / ((n - σ - 1 : ℕ) : ℝ) ≤
        (2 * Real.exp 1 / ε) * (σ : ℝ) := by
    have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ1
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    calc
      Real.exp 1 * ((n * σ - σ : ℕ) : ℝ) / ((n - σ - 1 : ℕ) : ℝ)
          ≤ Real.exp 1 * ((n : ℝ) * (σ : ℝ)) / ((n - σ - 1 : ℕ) : ℝ) := by
            gcongr
      _ ≤ Real.exp 1 * ((n : ℝ) * (σ : ℝ)) / (ε * (n : ℝ) / 2) := by
            gcongr
      _ = (2 * Real.exp 1 / ε) * (σ : ℝ) := by
            have hn_ne : (n : ℝ) ≠ 0 := by linarith
            have hε_ne : ε ≠ 0 := ne_of_gt hε0
            field_simp [hn_ne, hε_ne]
  have hlog_arg_pos :
      0 < Real.exp 1 * ((n * σ - σ : ℕ) : ℝ) / ((n - σ - 1 : ℕ) : ℝ) := by
    have hN_pos : (0 : ℝ) < ((n * σ - σ : ℕ) : ℝ) := by
      have : 1 ≤ n * σ - σ := le_trans hk_pos_nat hN_ge_k
      exact_mod_cast this
    positivity
  have hlog_step :
      Real.logb 2 (Real.exp 1 * ((n * σ - σ : ℕ) : ℝ) / ((n - σ - 1 : ℕ) : ℝ)) ≤
        Real.logb 2 (2 * Real.exp 1 / ε) + Real.logb 2 (σ : ℝ) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlog_arg_pos hfrac_le
    have hσ_ne : (σ : ℝ) ≠ 0 := by exact_mod_cast (show σ ≠ 0 by omega)
    rw [Real.logb_mul (by positivity) hσ_ne] at hle
    exact hle
  have hC_nonneg : 0 ≤ Real.logb 2 (2 * Real.exp 1 / ε) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    rw [le_div_iff₀ hε0]
    nlinarith
  have hlogσ_nonneg : 0 ≤ Real.logb 2 (σ : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hσ1)
  have hk_le_nsub : ((n - σ - 1 : ℕ) : ℝ) ≤ (n : ℝ) - (σ : ℝ) := by
    rw [hk_real_eq]; linarith
  have hnsub_le_n : (n : ℝ) - (σ : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (σ : ℝ) := Nat.cast_nonneg σ
    linarith
  have hchoose_bound :
      Real.logb 2 (((n * σ - σ).choose (n - σ - 1) : ℕ) : ℝ) ≤
        ((n : ℝ) - (σ : ℝ)) * Real.logb 2 (σ : ℝ) +
          Real.logb 2 (2 * Real.exp 1 / ε) * (n : ℝ) := by
    calc
      Real.logb 2 (((n * σ - σ).choose (n - σ - 1) : ℕ) : ℝ)
          ≤ ((n - σ - 1 : ℕ) : ℝ) *
              Real.logb 2 (Real.exp 1 * ((n * σ - σ : ℕ) : ℝ) / ((n - σ - 1 : ℕ) : ℝ)) := hcslib
      _ ≤ ((n - σ - 1 : ℕ) : ℝ) * (Real.logb 2 (2 * Real.exp 1 / ε) + Real.logb 2 (σ : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_step (le_of_lt hk_real_pos)
      _ ≤ ((n : ℝ) - (σ : ℝ)) * (Real.logb 2 (2 * Real.exp 1 / ε) + Real.logb 2 (σ : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_le_nsub (add_nonneg hC_nonneg hlogσ_nonneg)
      _ = ((n : ℝ) - (σ : ℝ)) * Real.logb 2 (σ : ℝ) +
            Real.logb 2 (2 * Real.exp 1 / ε) * ((n : ℝ) - (σ : ℝ)) := by ring
      _ ≤ ((n : ℝ) - (σ : ℝ)) * Real.logb 2 (σ : ℝ) +
            Real.logb 2 (2 * Real.exp 1 / ε) * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hnsub_le_n hC_nonneg
            linarith
  linarith

/-- **Theorem (`thm:bound n sigma` Part 2, asymptotic `O(n)` form, `main.tex:654-655`)**:
For any constant `ε ∈ (0, 1/2]`, there exists `C > 0` such that for all `n ≥ 2 / ε` and
`1 ≤ σ ≤ (1 - ε) n`,
`\log_2 |\mathcal{D}_{n, \sigma}| ≤ n\sigma + (n - \sigma)\log_2 \sigma + C · n`. -/
theorem logb_card_allWDFA_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n σ : ℕ}, 1 ≤ σ → 2 / ε ≤ (n : ℝ) → (σ : ℝ) ≤ (1 - ε) * (n : ℝ) →
        Real.logb 2 (Fintype.card (AllWDFA n σ) : ℝ) ≤
          (n : ℝ) * (σ : ℝ) + ((n : ℝ) - (σ : ℝ)) * Real.logb 2 (σ : ℝ) + C * (n : ℝ) := by
  refine ⟨Real.logb 2 (2 * Real.exp 1 / ε), ?_, ?_⟩
  · apply Real.logb_pos (by norm_num : (1 : ℝ) < 2)
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    rw [lt_div_iff₀ hε0]
    nlinarith
  · intro n σ hσ1 hn hσ
    exact logb_card_allWDFA_le_explicit hε0 hε1 hσ1 hn hσ

end Papers.arxiv_2307_07267
