module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.OpValCumulants
public import TauCeti.Probability.FreeProbability.Cumulant.Free
public import TauCeti.Probability.FreeProbability.Semicircular.System
public import TauCeti.Probability.FreeProbability.StarIndependence

/-!
# $\mathfrak{S}_k$-Circularity, $\mathfrak{S}_k$-Freeness, and Comparison with Scalar Freeness

Definitions of $\mathfrak{S}_k$-centeredness, $\mathfrak{S}_k$-circularity, and
$\mathfrak{S}_k$-freeness, the pairing Wick expansion for
centered $\mathfrak{S}_k$-circular elements, the vanishing-covariance freeness criterion,
comparison with scalar semicircular systems and $*$-freeness
(`\label{Lem:CompareFreeness}` under the repaired centering hypothesis), and the non-centered
counterexample on $\mathbb{C}[\mathfrak{S}_2]$.

## Main declarations

- `ncExtension_opValCumulant_eq_zero_of_block`: vanishing of $\mathcal{K}_\xi$ from a block.
- `IsSkCentered`, `IsSkCircular`, `IsSkFree`: definitions of $\mathfrak{S}_k$-centeredness,
  $\mathfrak{S}_k$-circularity, and $\mathfrak{S}_k$-freeness.
- `IsSkCircular.condExp_prod_eq_sum_isPairing`: noncrossing pairing expansion.
- `isSkFree_iff_cov_eq_zero`: covariance criterion for $\mathfrak{S}_k$-freeness.
- `isSemicircularSystem_of_isSkCircular`, `isStarFreelyIndependentElements_of_isSkCircular`:
  centered comparison with scalar circularity/$*$-freeness.
- `not_compareFreeness_without_centered`: counterexample refuting the uncentered statement in
  `arXiv:2307.11439v1`.

## Source correspondence

Formalizes Definition `\label{def:CircularFreeness}`, Lemma `\label{Lem:NulCovToFree}`, and
Lemma `\label{Lem:CompareFreeness}` of `arXiv:2307.11439v1`.

## Formalization Notes

In `arXiv:2307.11439v1`, Lemma `\label{Lem:CompareFreeness}` omits centering of $\mathbf{m}$: when
$\mathcal{E}(m_j) \notin \mathbb{C} u_1$, shifting by $\mathcal{E}(m_j)$ alters scalar free
cumulants (`not_compareFreeness_without_centered` on $\mathbb{C}[\mathfrak{S}_2]$ at $u_{(0\,1)}$).
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))
local notation3 "NCFin " n:arg => NoncrossingPartition (univ : Finset (Fin n))

section CircularAndFreeness

open scoped SkGroupAlgStar

variable {k : ℕ} {A J I : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- If a block $B \in \xi$ has vanishing $\mathfrak{S}_k$-cumulants under all
$\mathbb{C}[\mathfrak{S}_k]$-bimodule scalings of its entries, then $\mathcal{K}_\xi(a) = 0$. -/
theorem ncExtension_opValCumulant_eq_zero_of_block {n : ℕ} (S : SkProbSpace k A)
    (ξ : NCFin n) (a : Fin n → A) {B : Finset (Fin n)} (hB : B ∈ ξ.1.parts)
    (hzero : ∀ (c₀ : SkAlg k) (c : Fin B.card → SkAlg k),
      opValCumulant S B.card (fun t ↦
        (if t.val = 0 then S.incl c₀ * a (B.orderEmbOfFin rfl t) else a (B.orderEmbOfFin rfl t)) *
          S.incl (c t)) = 0) :
    ncExtension S.incl (opValCumulant S) ξ a = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | n
  · exact absurd hB (by rw [Finpartition.parts_eq_empty_iff.2 (by simp)]; simp)
  by_cases hξ : ξ = ⊤
  · subst hξ; rw [ncExtension_top (Nat.succ_pos n)]
    obtain rfl : B = univ := mem_singleton.1 <| by
      rwa [NoncrossingPartition.coe_top,
        Finpartition.parts_top (univ_nonempty (α := Fin (n + 1))).ne_empty] at hB
    have hcard : (univ : Finset (Fin (n + 1))).card = n + 1 :=
      card_univ.trans (Fintype.card_fin _)
    have hemb : ⇑(Fin.castOrderIso hcard) =
        ⇑((univ : Finset (Fin (n + 1))).orderEmbOfFin rfl) :=
      orderEmbOfFin_unique rfl (fun _ ↦ mem_univ _) (Fin.castOrderIso hcard).strictMono
    have h1 := hzero 1 (fun _ ↦ 1)
    simp only [map_one, one_mul, mul_one, ite_self] at h1; rw [← h1]
    exact congrArg_M_cast (opValCumulant S) hcard.symm fun t ↦ by
      simp only [← hemb, Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_eq_self]
  · rw [ncExtension_eq_stepWord S.incl (opValCumulant S) hξ]
    set i := ncFirstStart (Nat.succ_pos n) ξ; set B₀ := ncFirstBlock (Nat.succ_pos n) ξ
    set m := B₀.card; set hm_le : i.val + m ≤ n + 1 := ncFirstBlock_add_le (Nat.succ_pos n) ξ
    set e := ncSkipEmb hm_le
    have hm_lt : n + 1 - m < n + 1 := Nat.sub_lt (Nat.succ_pos n)
      (Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ)))
    by_cases hBB₀ : B = B₀
    · subst hBB₀
      have hb0 : opValCumulant S m (a ∘ ncBlockEmb i.val m hm_le) = 0 := by
        rw [ncBlockEmb_eq_orderEmbOfFin (Nat.succ_pos n) ξ]
        simpa [Function.comp_def] using hzero 1 (fun _ ↦ 1)
      have hsw : ncStepWord S.incl (opValCumulant S) hξ a =
          Function.update (a ∘ e) (ncStepIdx hξ) ((0 : ℂ) • (0 : A)) := by
        rw [ncStepWord_def]; dsimp only
        change (if 0 < i.val then
            Function.update (a ∘ e) (ncStepIdx hξ)
              (a (e (ncStepIdx hξ)) *
                S.incl (opValCumulant S m (a ∘ ncBlockEmb i.val m hm_le)))
          else
            Function.update (a ∘ e) (ncStepIdx hξ)
              (S.incl (opValCumulant S m (a ∘ ncBlockEmb i.val m hm_le)) *
                a (e (ncStepIdx hξ)))) = _
        rw [hb0, map_zero]; split_ifs <;> simp
      rw [hsw, ncExtension_opValCumulant_update_smul, zero_smul]
    · have hBerase : B ∈ ξ.1.parts.erase B₀ := mem_erase.2 ⟨hBB₀, hB⟩
      rw [← ncFirstReduce_parts_image (Nat.succ_pos n) ξ, mem_image] at hBerase
      obtain ⟨C', hC', hC'img⟩ := hBerase; subst hC'img
      have hCcard : (C'.image e).card = C'.card := Finset.card_image_of_injective C' e.injective
      have hcomp (t : Fin C'.card) :
          (C'.image (ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos n) ξ))).orderEmbOfFin rfl
            (Fin.cast hCcard.symm t) = e (C'.orderEmbOfFin rfl t) := by
        have hfun :
            (fun s : Fin (C'.image e).card ↦ e (C'.orderEmbOfFin rfl (Fin.cast hCcard s))) =
              ⇑((C'.image e).orderEmbOfFin rfl) :=
          orderEmbOfFin_unique rfl (fun _ ↦ mem_image_of_mem e (orderEmbOfFin_mem C' rfl _))
            fun _ _ h ↦ e.strictMono
              ((C'.orderEmbOfFin rfl).strictMono ((Fin.cast_lt_cast hCcard).2 h))
        simpa [e] using (congrFun hfun (Fin.cast hCcard.symm t)).symm
      refine ih _ hm_lt (ncFirstReduce (Nat.succ_pos n) ξ)
        (ncStepWord S.incl (opValCumulant S) hξ a) hC' fun c₀ c ↦ ?_
      set bVal := opValCumulant S m (a ∘ ncBlockEmb i.val m hm_le)
      have hstep_idx : ncStepWord S.incl (opValCumulant S) hξ a (ncStepIdx hξ) =
          if 0 < i.val then a (e (ncStepIdx hξ)) * S.incl bVal
          else S.incl bVal * a (e (ncStepIdx hξ)) :=
        ncStepWord_apply_idx S.incl (opValCumulant S) hξ a
      have hpull (d₀ : SkAlg k) (d : Fin C'.card → SkAlg k) :
          opValCumulant S C'.card (fun t ↦
            (if t.val = 0 then S.incl d₀ * a (e (C'.orderEmbOfFin rfl t))
              else a (e (C'.orderEmbOfFin rfl t))) * S.incl (d t)) = 0 := by
        rw [← hzero d₀ (fun t ↦ d (Fin.cast hCcard t))]
        exact congrArg_M_cast (opValCumulant S) hCcard.symm fun t ↦ by
          have hval : (Fin.cast hCcard.symm t).val = t.val := rfl
          simp only [hval, hcomp t, Fin.cast_cast, Fin.cast_eq_self]
      by_cases hidx : ncStepIdx hξ ∈ C'
      · set t₀ : Fin C'.card := (C'.orderIsoOfFin rfl).symm ⟨ncStepIdx hξ, hidx⟩
        have ht₀_eq : C'.orderEmbOfFin rfl t₀ = ncStepIdx hξ :=
          congrArg Subtype.val ((C'.orderIsoOfFin rfl).apply_symm_apply ⟨ncStepIdx hξ, hidx⟩)
        by_cases hi_pos : 0 < i.val
        · rw [show (fun t : Fin C'.card ↦
              (if t.val = 0 then S.incl c₀ * ncStepWord S.incl (opValCumulant S) hξ a
                (C'.orderEmbOfFin rfl t) else ncStepWord S.incl (opValCumulant S) hξ a
                  (C'.orderEmbOfFin rfl t)) * S.incl (c t)) =
              fun t ↦ (if t.val = 0 then S.incl c₀ * a (e (C'.orderEmbOfFin rfl t))
                else a (e (C'.orderEmbOfFin rfl t))) *
                S.incl (if t = t₀ then bVal * c t else c t) from funext fun t ↦ by
            by_cases ht : t = t₀
            · subst ht; rw [ht₀_eq, hstep_idx, ite_eq_left hi_pos, ite_eq_left rfl, map_mul]
              split_ifs <;> simp [mul_assoc]
            · rw [ncStepWord_apply_of_ne S.incl (opValCumulant S) hξ a
                (fun h ↦ ht ((C'.orderEmbOfFin rfl).injective (h.trans ht₀_eq.symm))),
                ite_eq_right ht]]
          exact hpull c₀ _
        · have ht₀_zero : t₀.val = 0 := by
            have hs0 : (ncStepIdx hξ).val = 0 := by rw [ncStepIdx_val]; omega
            have hcpos := ((ncFirstReduce (Nat.succ_pos n) ξ).1.nonempty_of_mem_parts hC').card_pos
            have hle0 : (⟨0, hcpos⟩ : Fin C'.card) ≤ t₀ := Nat.zero_le t₀.val
            have hle := (C'.orderEmbOfFin rfl).monotone hle0; rw [ht₀_eq] at hle
            have h0eq : C'.orderEmbOfFin rfl ⟨0, hcpos⟩ = ncStepIdx hξ :=
              Fin.ext (by have hv : (C'.orderEmbOfFin rfl ⟨0, hcpos⟩).val ≤ _ := hle; omega)
            exact congrArg Fin.val ((C'.orderEmbOfFin rfl).injective (ht₀_eq.trans h0eq.symm))
          rw [show (fun t : Fin C'.card ↦
              (if t.val = 0 then S.incl c₀ * ncStepWord S.incl (opValCumulant S) hξ a
                (C'.orderEmbOfFin rfl t) else ncStepWord S.incl (opValCumulant S) hξ a
                  (C'.orderEmbOfFin rfl t)) * S.incl (c t)) =
              fun t ↦ (if t.val = 0 then S.incl (c₀ * bVal) * a (e (C'.orderEmbOfFin rfl t))
                else a (e (C'.orderEmbOfFin rfl t))) * S.incl (c t) from funext fun t ↦ by
            by_cases ht : t = t₀
            · subst ht; rw [ht₀_eq, hstep_idx, ite_eq_right hi_pos, ite_eq_left ht₀_zero,
                ite_eq_left ht₀_zero, map_mul]; simp only [mul_assoc]
            · have ht0 : t.val ≠ 0 := fun h0 ↦ ht (Fin.ext (h0.trans ht₀_zero.symm))
              rw [ncStepWord_apply_of_ne S.incl (opValCumulant S) hξ a
                (fun h ↦ ht ((C'.orderEmbOfFin rfl).injective (h.trans ht₀_eq.symm))),
                ite_eq_right ht0, ite_eq_right ht0]]
          exact hpull (c₀ * bVal) c
      · rw [show (fun t : Fin C'.card ↦
            (if t.val = 0 then S.incl c₀ * ncStepWord S.incl (opValCumulant S) hξ a
              (C'.orderEmbOfFin rfl t) else ncStepWord S.incl (opValCumulant S) hξ a
                (C'.orderEmbOfFin rfl t)) * S.incl (c t)) =
            fun t ↦ (if t.val = 0 then S.incl c₀ * a (e (C'.orderEmbOfFin rfl t))
              else a (e (C'.orderEmbOfFin rfl t))) * S.incl (c t) from funext fun t ↦ by
          rw [ncStepWord_apply_of_ne S.incl (opValCumulant S) hξ a
            (fun h ↦ hidx (h ▸ orderEmbOfFin_mem C' rfl t))]]
        exact hpull c₀ c

/-- A family $m : J \to \mathcal{A}$ is *centered* if $\mathcal{E}(m_j) = 0$ for all $j \in J$. -/
def IsSkCentered (S : SkProbSpace k A) (m : J → A) : Prop := ∀ j : J, S.condExp (m j) = 0

theorem isSkCentered_iff (S : SkProbSpace k A) (m : J → A) :
    IsSkCentered S m ↔ ∀ j : J, S.condExp (m j) = 0 := by rw [IsSkCentered]

/-- Centeredness extends to adjoints and bimodule products $\mathcal{E}(b_0 m_j^\varepsilon b_1)=0$.
-/
theorem IsSkCentered.condExp_withStar_eq_zero {S : SkProbSpace k A} {m : J → A}
    (hc : IsSkCentered S m) (x : J × Bool) (b₀ b₁ : SkAlg k) :
    S.condExp (S.incl b₀ * StarPolynomial.withStar m x * S.incl b₁) = 0 := by
  rw [S.bimodule]; obtain ⟨j, _ | _⟩ := x <;> simp [S.condExp_star, hc j]

/-- A collection $m : J \to \mathcal{A}$ is *$\mathfrak{S}_k$-circular* if all $\mathfrak{S}_k$-free
cumulants of order $L \ge 3$ vanish (`\label{def:CircularFreeness}` item 1). -/
def IsSkCircular (S : SkProbSpace k A) (m : J → A) : Prop :=
  ∀ (L : ℕ), 3 ≤ L → ∀ (x : Fin L → J × Bool) (b : Fin L → SkAlg k),
    opValCumulant S L (fun ℓ ↦ StarPolynomial.withStar m (x ℓ) * S.incl (b ℓ)) = 0

theorem isSkCircular_iff (S : SkProbSpace k A) (m : J → A) :
    IsSkCircular S m ↔ ∀ (L : ℕ), 3 ≤ L → ∀ (x : Fin L → J × Bool) (b : Fin L → SkAlg k),
      opValCumulant S L (fun ℓ ↦ StarPolynomial.withStar m (x ℓ) * S.incl (b ℓ)) = 0 := by
  rw [IsSkCircular]

/-- Ensembles $F : I \to \mathrm{Set}\,\mathcal{A}$ are *free over $\mathfrak{S}_k$* if all mixed
$\mathfrak{S}_k$-cumulants vanish (`\label{def:CircularFreeness}` item 2). -/
def IsSkFree (S : SkProbSpace k A) (F : I → Set A) : Prop :=
  ∀ (L : ℕ) (a : Fin L → A) (idx : Fin L → I) (ε : Fin L → Bool) (b : Fin L → SkAlg k),
    (∀ ℓ, a ℓ ∈ F (idx ℓ)) → (∃ ℓ₁ ℓ₂ : Fin L, idx ℓ₁ ≠ idx ℓ₂) →
      opValCumulant S L (fun ℓ ↦ (if ε ℓ then star (a ℓ) else a ℓ) * S.incl (b ℓ)) = 0

theorem isSkFree_iff (S : SkProbSpace k A) (F : I → Set A) :
    IsSkFree S F ↔
      ∀ (L : ℕ) (a : Fin L → A) (idx : Fin L → I) (ε : Fin L → Bool) (b : Fin L → SkAlg k),
        (∀ ℓ, a ℓ ∈ F (idx ℓ)) → (∃ ℓ₁ ℓ₂ : Fin L, idx ℓ₁ ≠ idx ℓ₂) →
          opValCumulant S L (fun ℓ ↦ (if ε ℓ then star (a ℓ) else a ℓ) * S.incl (b ℓ)) = 0 := by
  rw [IsSkFree]

/-- Pairing moment formula for centered $\mathfrak{S}_k$-circular elements: only noncrossing
pairings $\mathrm{NC}_2(n)$ contribute to $\mathcal{E}(\prod_\ell m_{j_\ell}^{\varepsilon_\ell}
b_\ell)$. -/
theorem IsSkCircular.condExp_prod_eq_sum_isPairing {n : ℕ} {S : SkProbSpace k A} {m : J → A}
    (hcirc : IsSkCircular S m) (hcent : IsSkCentered S m) (hn : 0 < n)
    (x : Fin n → J × Bool) (b : Fin n → SkAlg k) :
    S.condExp (List.ofFn fun ℓ ↦ StarPolynomial.withStar m (x ℓ) * S.incl (b ℓ)).prod =
      ∑ ξ ∈ (univ : Finset (NCFin n)).filter (fun ξ ↦ ξ.1.IsPairing),
        ncExtension S.incl (opValCumulant S) ξ
          (fun ℓ ↦ StarPolynomial.withStar m (x ℓ) * S.incl (b ℓ)) := by
  rw [condExp_listProd_eq_sum_opValCumulant S hn]; symm
  refine Finset.sum_subset (filter_subset _ _) fun ξ _ hnot ↦ ?_
  have hnotP : ¬ ξ.1.IsPairing := fun hp ↦ hnot (mem_filter.2 ⟨mem_univ ξ, hp⟩)
  rw [Finpartition.isPairing_iff] at hnotP; push Not at hnotP
  obtain ⟨B, hB, hBcard⟩ := hnotP
  have hBpos : 0 < B.card := (ξ.1.nonempty_of_mem_parts hB).card_pos
  refine ncExtension_opValCumulant_eq_zero_of_block S ξ _ hB fun c₀ c ↦ ?_
  rcases eq_or_ne B.card 1 with h1 | hne1
  · have h1' : ∀ d (hd : d = 1) (f : Fin d → A),
        (∀ t : Fin d, f t = S.incl c₀ *
          StarPolynomial.withStar m (x (B.orderEmbOfFin rfl ⟨0, hBpos⟩)) *
          S.incl (b (B.orderEmbOfFin rfl ⟨0, hBpos⟩) * c ⟨0, hBpos⟩)) →
        opValCumulant S d f = 0 := by
      rintro _ rfl f hf; rw [opValCumulant_one, hf 0, hcent.condExp_withStar_eq_zero]
    exact h1' B.card h1 _ fun t ↦ by
      have ht0 : t.val = 0 := by omega
      rw [ite_eq_left ht0, show t = ⟨0, hBpos⟩ from Fin.ext ht0, map_mul]; simp only [mul_assoc]
  · set w : Fin B.card → A := fun t ↦
      StarPolynomial.withStar m (x (B.orderEmbOfFin rfl t)) *
        S.incl (b (B.orderEmbOfFin rfl t) * c t)
    have hrew : (fun t : Fin B.card ↦
        (if t.val = 0 then S.incl c₀ * (StarPolynomial.withStar m (x (B.orderEmbOfFin rfl t)) *
            S.incl (b (B.orderEmbOfFin rfl t)))
          else StarPolynomial.withStar m (x (B.orderEmbOfFin rfl t)) *
            S.incl (b (B.orderEmbOfFin rfl t))) * S.incl (c t)) =
        Function.update w ⟨0, hBpos⟩ (S.incl c₀ * w ⟨0, hBpos⟩) := funext fun t ↦ by
      by_cases ht : t.val = 0
      · obtain rfl : t = ⟨0, hBpos⟩ := Fin.ext ht; simp [w, map_mul, mul_assoc]
      · simp [ht, show t ≠ ⟨0, hBpos⟩ from fun h ↦ ht (congrArg Fin.val h), w, map_mul, mul_assoc]
    rw [hrew, isBimoduleMultilinear_mul_left
      (isBimoduleMultilinear_all S B.card hBpos).1 hBpos w c₀, hcirc B.card (by omega) _ _,
      mul_zero]

private lemma if_bool_eq_withStar {B K : Type*} [Star B] (m : K → B) (j : K) (ε : Bool) :
    (if ε = true then star (m j) else m j) = StarPolynomial.withStar m (j, ε) := by
  cases ε <;> simp

/-- Covariance criterion for $\mathfrak{S}_k$-freeness. -/
theorem isSkFree_iff_cov_eq_zero {S : SkProbSpace k A} {m : J → A}
    (hcent : IsSkCentered S m) (hcirc : IsSkCircular S m) {F : I → Set A}
    (hF : ∀ i, F i ⊆ Set.range m) :
    IsSkFree S F ↔
      ∀ ⦃i₁ i₂ : I⦄, i₁ ≠ i₂ → ∀ ⦃a₁ a₂ : A⦄, a₁ ∈ F i₁ → a₂ ∈ F i₂ →
        ∀ (ε₁ ε₂ : Bool) (b : SkAlg k),
          S.condExp ((if ε₁ then star a₁ else a₁) * S.incl b *
            (if ε₂ then star a₂ else a₂)) = 0 := by
  refine ⟨fun hfree i₁ i₂ hi a₁ a₂ ha₁ ha₂ ε₁ ε₂ b ↦ ?_,
    fun hcov L a idx ε b ha ⟨ℓ₁, ℓ₂, hℓ⟩ ↦ ?_⟩
  · obtain ⟨j₁, rfl⟩ := hF i₁ ha₁; obtain ⟨j₂, rfl⟩ := hF i₂ ha₂
    have hvan := hfree 2 ![m j₁, m j₂] ![i₁, i₂] ![ε₁, ε₂] ![b, 1]
      (fun ℓ ↦ by fin_cases ℓ <;> assumption) ⟨0, 1, hi⟩
    rw [opValCumulant_two] at hvan
    have h0 : (if (![ε₁, ε₂] : Fin 2 → Bool) 0 = true then star ((![m j₁, m j₂] : Fin 2 → A) 0)
        else (![m j₁, m j₂] : Fin 2 → A) 0) * S.incl ((![b, 1] : Fin 2 → _) 0) =
        (if ε₁ = true then star (m j₁) else m j₁) * S.incl b := rfl
    have h1 : (if (![ε₁, ε₂] : Fin 2 → Bool) 1 = true then star ((![m j₁, m j₂] : Fin 2 → A) 1)
        else (![m j₁, m j₂] : Fin 2 → A) 1) * S.incl ((![b, 1] : Fin 2 → _) 1) =
        (if ε₂ = true then star (m j₂) else m j₂) := by
      change (if ε₂ = true then star (m j₂) else m j₂) * S.incl 1 = _; rw [map_one, mul_one]
    rw [h0, h1] at hvan
    have hc1 : S.condExp ((if ε₁ = true then star (m j₁) else m j₁) * S.incl b) = 0 := by
      rw [if_bool_eq_withStar]; simpa using hcent.condExp_withStar_eq_zero (j₁, ε₁) 1 b
    rw [hc1, zero_mul, sub_zero] at hvan; exact hvan
  · choose j hj using fun ℓ : Fin L ↦ hF (idx ℓ) (ha ℓ)
    rw [show (fun ℓ : Fin L ↦ (if ε ℓ then star (a ℓ) else a ℓ) * S.incl (b ℓ)) =
      fun ℓ ↦ StarPolynomial.withStar m (j ℓ, ε ℓ) * S.incl (b ℓ) from
      funext fun ℓ ↦ by rw [← hj ℓ, if_bool_eq_withStar]]
    rcases lt_trichotomy L 2 with hL1 | rfl | hL3
    · have : Subsingleton (Fin L) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact absurd (congrArg idx (Subsingleton.elim ℓ₁ ℓ₂)) hℓ
    · have h01 : idx 0 ≠ idx 1 := by
        intro heq; apply hℓ
        rcases Fin.exists_fin_two.1 ⟨ℓ₁, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.1 ⟨ℓ₂, rfl⟩ with rfl | rfl <;>
          first | rfl | exact heq | exact heq.symm
      have hc0 : S.condExp (StarPolynomial.withStar m (j 0, ε 0) * S.incl (b 0)) = 0 := by
        simpa using hcent.condExp_withStar_eq_zero (j 0, ε 0) 1 (b 0)
      have hprod :
          (StarPolynomial.withStar m (j 0, ε 0) * S.incl (b 0)) *
            (StarPolynomial.withStar m (j 1, ε 1) * S.incl (b 1)) =
          ((if ε 0 = true then star (a 0) else a 0) * S.incl (b 0) *
            (if ε 1 = true then star (a 1) else a 1)) * S.incl (b 1) := by
        rw [← hj 0, ← hj 1, if_bool_eq_withStar, if_bool_eq_withStar]; simp only [mul_assoc]
      rw [opValCumulant_two, hc0, zero_mul, sub_zero, hprod, S.condExp_mul_right,
        hcov h01 (ha 0) (ha 1) (ε 0) (ε 1) (b 0), zero_mul]
    · exact hcirc L hL3 (fun ℓ ↦ (j ℓ, ε ℓ)) b

/-- Centered comparison lemma: if $m : J \to \mathcal{A}$ is a
centered $\mathfrak{S}_k$-circular family with scalar pairwise conditional expectations, then
`StarPolynomial.withStar m` is a semicircular system in $(\mathcal{A}, \phi)$. -/
theorem isSemicircularSystem_of_isSkCircular {S : SkProbSpace k A} {m : J → A}
    (hcent : IsSkCentered S m) (hcirc : IsSkCircular S m)
    (hscal : ∀ x y : J × Bool, ∃ c : ℂ,
      S.condExp (StarPolynomial.withStar m x * StarPolynomial.withStar m y) = c • 1) :
    IsSemicircularSystem S.canonicalState (StarPolynomial.withStar m)
      (Matrix.of fun x y : J × Bool ↦
        S.canonicalState (StarPolynomial.withStar m x * StarPolynomial.withStar m y)) := by
  have hcond_pair (x y : J × Bool) :
      S.condExp (StarPolynomial.withStar m x * StarPolynomial.withStar m y) =
        S.canonicalState (StarPolynomial.withStar m x * StarPolynomial.withStar m y) • 1 := by
    obtain ⟨c, hc⟩ := hscal x y
    rw [show S.canonicalState (StarPolynomial.withStar m x * StarPolynomial.withStar m y) = c by
      rw [SkProbSpace.canonicalState_def, hc, map_smul, unitCoeff_one, smul_eq_mul, mul_one], hc]
  let fTarget : ∀ {n : ℕ}, (Fin n → J × Bool) → ℂ
    | 2, w => S.canonicalState (StarPolynomial.withStar m (w 0) * StarPolynomial.withStar m (w 1))
    | _, _ => 0
  have hf_two (w : Fin 2 → J × Bool) :
      fTarget w =
        S.canonicalState (StarPolynomial.withStar m (w 0) * StarPolynomial.withStar m (w 1)) := rfl
  have hf_ne {n : ℕ} (hn₂ : n ≠ 2) (w : Fin n → J × Bool) : fTarget w = 0 := by
    rcases n with _ | _ | _ | n <;> first | exact absurd rfl hn₂ | rfl
  have hK_pair {d : ℕ} (hd : d = 2) (f : Fin d → J × Bool) :
      opValCumulant S d (StarPolynomial.withStar m ∘ f) = fTarget f • 1 := by
    subst hd; rw [opValCumulant_two, hf_two]
    have hc0 : S.condExp (StarPolynomial.withStar m (f 0)) = 0 := by
      simpa using hcent.condExp_withStar_eq_zero (f 0) 1 1
    simp only [Function.comp_apply, hc0, zero_mul, sub_zero, hcond_pair]
  have hmom : ∀ {n : ℕ} (hn : 0 < n) (w : Fin n → J × Bool),
      S.canonicalState (List.ofFn (StarPolynomial.withStar m ∘ w)).prod =
        ∑ ξ : NCFin n, ∏ B ∈ ξ.1.parts, fTarget (w ∘ B.orderEmbOfFin rfl) := by
    intro n hn w
    have h1 := hcirc.condExp_prod_eq_sum_isPairing hcent hn w (fun _ ↦ 1)
    simp only [map_one, mul_one] at h1
    change S.canonicalState (List.ofFn (fun ℓ ↦ StarPolynomial.withStar m (w ℓ))).prod = _
    rw [SkProbSpace.canonicalState_def, h1, map_sum]
    have hterm (ξ : NCFin n) (hξ : ξ.1.IsPairing) :
        unitCoeff (ncExtension S.incl (opValCumulant S) ξ
            (fun ℓ ↦ StarPolynomial.withStar m (w ℓ))) =
          ∏ B ∈ ξ.1.parts, fTarget (w ∘ B.orderEmbOfFin rfl) := by
      change unitCoeff (ncExtension S.incl (opValCumulant S) ξ (StarPolynomial.withStar m ∘ w)) = _
      rw [ncExtension_eq_prod_of_scalar S.incl (opValCumulant S)
        (fun _ u p z y ↦ opValCumulant_update_smul S u p z y) ξ
        (StarPolynomial.withStar m ∘ w) (fun B ↦ fTarget (w ∘ B.orderEmbOfFin rfl))
        fun B hB ↦ hK_pair (Finpartition.isPairing_iff.1 hξ B hB) _,
        map_smul, unitCoeff_one, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun ξ hξ ↦ hterm ξ (mem_filter.1 hξ).2]
    refine Finset.sum_subset (filter_subset _ _) fun ξ _ hnot ↦ ?_
    have hnotP : ¬ ξ.1.IsPairing := fun hp ↦ hnot (mem_filter.2 ⟨mem_univ ξ, hp⟩)
    rw [Finpartition.isPairing_iff] at hnotP; push Not at hnotP
    obtain ⟨B, hB, hB2⟩ := hnotP; exact Finset.prod_eq_zero hB (hf_ne hB2 _)
  have hcum : ∀ n : ℕ, 0 < n → ∀ w : Fin n → J × Bool,
      freeCumulant S.canonicalState (StarPolynomial.withStar m ∘ w) univ = fTarget w := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro hn w
    have h1 := apply_prod_ofFn_eq_sum_prod_freeCumulant S.canonicalState hn.ne'
      (StarPolynomial.withStar m ∘ w)
    rw [hmom hn w, ← Finset.add_sum_erase univ _ (mem_univ (⊤ : NCFin n))] at h1
    conv_rhs at h1 => rw [← Finset.add_sum_erase univ _ (mem_univ (⊤ : NCFin n))]
    have hne_u : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    have htop_parts : (⊤ : NCFin n).1.parts = {univ} := by
      rw [NoncrossingPartition.coe_top, Finpartition.parts_top hne_u.ne_empty]
    have hcard : (univ : Finset (Fin n)).card = n := card_univ.trans (Fintype.card_fin _)
    have hemb : ⇑(Fin.castOrderIso hcard) = ⇑((univ : Finset (Fin n)).orderEmbOfFin rfl) :=
      orderEmbOfFin_unique rfl (fun _ ↦ mem_univ _) (Fin.castOrderIso hcard).strictMono
    have htop_f : fTarget (w ∘ (univ : Finset (Fin n)).orderEmbOfFin rfl) = fTarget w := by
      have hfcast : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (u : Fin d₁ → J × Bool) (v : Fin d₂ → J × Bool),
          (∀ t, u t = v (Fin.cast hd t)) → fTarget u = fTarget v := by
        rintro _ _ rfl u v huv; exact congrArg fTarget (funext huv)
      exact hfcast hcard _ _ fun t ↦ by
        simp only [Function.comp_apply, ← hemb, Fin.castOrderIso_apply]
    have hrest :
        (∑ ξ ∈ (univ : Finset (NCFin n)).erase ⊤,
          ∏ B ∈ ξ.1.parts, freeCumulant S.canonicalState (StarPolynomial.withStar m ∘ w) B) =
        ∑ ξ ∈ (univ : Finset (NCFin n)).erase ⊤,
          ∏ B ∈ ξ.1.parts, fTarget (w ∘ B.orderEmbOfFin rfl) :=
      Finset.sum_congr rfl fun ξ hξ ↦ Finset.prod_congr rfl fun B hB ↦ by
        have hBlt : B.card < n := by
          refine lt_of_le_of_ne (B.card_le_univ.trans_eq (Fintype.card_fin _)) fun hBn ↦ ?_
          have hBu : B = univ := Finset.eq_of_subset_of_card_le (subset_univ _) (by simp [hBn])
          exact (mem_erase.1 hξ).1 (Subtype.ext (Finpartition.eq_top_of_mem_parts (hBu ▸ hB)))
        rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin S.canonicalState _ B,
          Function.comp_assoc, ih B.card hBlt (ξ.1.nonempty_of_mem_parts hB).card_pos _]
    rw [htop_parts, prod_singleton, prod_singleton, htop_f, hrest] at h1
    exact add_right_cancel h1.symm
  exact ⟨S.canonicalState_one, fun w ↦ hcum 2 Nat.two_pos w,
    fun hn₀ hn₂ w ↦ (hcum _ (Nat.pos_of_ne_zero hn₀) w).trans (hf_ne hn₂ w)⟩

/-- Scalar $*$-freeness consequence of `\label{Lem:CompareFreeness}`: a centered
$\mathfrak{S}_k$-circular family with scalar pairwise conditional expectations and vanishing
off-diagonal covariances is $*$-freely independent in $(\mathcal{A}, \phi)$. -/
theorem isStarFreelyIndependentElements_of_isSkCircular {S : SkProbSpace k A} {m : J → A}
    (hcent : IsSkCentered S m) (hcirc : IsSkCircular S m)
    (hscal : ∀ x y : J × Bool, ∃ c : ℂ,
      S.condExp (StarPolynomial.withStar m x * StarPolynomial.withStar m y) = c • 1)
    (horth : ∀ ⦃j₁ j₂ : J⦄, j₁ ≠ j₂ → ∀ ε₁ ε₂ : Bool,
      S.canonicalState (StarPolynomial.withStar m (j₁, ε₁) *
        StarPolynomial.withStar m (j₂, ε₂)) = 0) :
    IsStarFreelyIndependentElements S.canonicalState m := by
  have hsemi := isSemicircularSystem_of_isSkCircular hcent hcirc hscal
  rw [isStarFreelyIndependentElements_iff,
    show (fun j : J ↦ (StarAlgebra.adjoin ℂ {m j}).toSubalgebra) =
      fun j : J ↦ Algebra.adjoin ℂ ({m j, star (m j)} : Set A) from funext fun j ↦ by
        rw [StarAlgebra.adjoin_toSubalgebra, Set.star_singleton]; rfl]
  refine isFreelyIndependent_adjoin_of_freeCumulant_eq_zero S.canonicalState_one
    fun n a ℓ ha p q hpq ↦ ?_
  have hmem (r : Fin n) : ∃ flag : Bool, a r = StarPolynomial.withStar m (ℓ r, flag) := by
    rcases ha r with hr | hr
    · exact ⟨false, by simpa using hr⟩
    · rw [Set.mem_singleton_iff] at hr; exact ⟨true, by simpa using hr⟩
  choose flag hflag using hmem
  rw [show a = StarPolynomial.withStar m ∘ fun r ↦ (ℓ r, flag r) from funext hflag]
  rcases eq_or_ne n 2 with rfl | hn₂
  · rw [hsemi.freeCumulant_two]
    refine horth (fun h01 ↦ hpq ?_) (flag 0) (flag 1)
    fin_cases p <;> fin_cases q <;> simp_all
  · exact hsemi.freeCumulant_eq_zero (fun hn0 ↦ (Fin.cast hn0 p).elim0) hn₂ _

private lemma opValCumulant_self_eq_ite {n : ℕ} (a : Fin n → SkAlg k) :
    opValCumulant (SkProbSpace.self k) n a = if hn : n = 1 then a ⟨0, by omega⟩ else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  let K : ∀ m : ℕ, (Fin m → SkAlg k) → SkAlg k := fun m w ↦
    if hm : m = 1 then w ⟨0, by omega⟩ else 0
  have hbot : ∀ (m : ℕ) (hm : 0 < m) (w : Fin m → SkAlg k),
      ncExtension (SkProbSpace.self k).incl K (⊥ : NCFin m) w = (List.ofFn w).prod := by
    intro m; induction m with
    | zero => intro hm; exact absurd hm (lt_irrefl 0)
    | succ d ih =>
      intro _ w; rcases d with _ | d'
      · rw [NoncrossingPartition.bot_eq_top_iff_card_le_one.2 (by simp),
          ncExtension_top Nat.one_pos, List.ofFn_succ, List.ofFn_zero]; simp [K]
      · rw [ncExtension_bot_succ, ih (Nat.succ_pos d'), SkProbSpace.self_incl,
          show K 1 (fun _ ↦ w 0) = w 0 from rfl, List.ofFn_succ, List.prod_cons,
          Function.update_self]
        conv_rhs => rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
        rw [show w 1 = w (Fin.succ 0) from rfl, mul_assoc]
        exact congrArg (fun t ↦ w 0 * (w (Fin.succ 0) * t)) (congrArg List.prod (congrArg List.ofFn
          (funext fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _)))
  have hvan : ∀ (m : ℕ) (ξ : NCFin m) (w : Fin m → SkAlg k), ξ ≠ ⊥ →
      ncExtension (SkProbSpace.self k).incl K ξ w = 0 := by
    intro m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro ξ w hξ; rcases m with _ | m; · exact absurd (Subsingleton.elim ξ ⊥) hξ
    by_cases htop : ξ = ⊤
    · subst htop; rw [ncExtension_top (Nat.succ_pos m)]
      have hm1 : m + 1 ≠ 1 := fun h1 ↦ hξ <| by
        rw [NoncrossingPartition.bot_eq_top_iff_card_le_one.2 (by simp [h1])]
      dsimp only [K]; rw [dite_eq_right hm1]
    · rw [ncExtension_eq_stepWord _ K htop]
      set m₀ := (ncFirstBlock (Nat.succ_pos m) ξ).card
      have hm_lt : m + 1 - m₀ < m + 1 := Nat.sub_lt (Nat.succ_pos m)
        (Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ)))
      by_cases hm₀1 : m₀ = 1
      · refine ih _ hm_lt _ _ fun hred_bot ↦ hξ (Subtype.ext
          (Finpartition.eq_bot_iff_forall_card_eq_one.2 fun B hB ↦ ?_))
        by_cases hBB₀ : B = ncFirstBlock (Nat.succ_pos m) ξ
        · exact hBB₀ ▸ hm₀1
        · obtain ⟨C, hC, rfl⟩ := mem_image.1
            (by rw [ncFirstReduce_parts_image (Nat.succ_pos m) ξ]; exact mem_erase.2 ⟨hBB₀, hB⟩)
          rw [Finset.card_image_of_injective C (ncSkipEmb _).injective]
          rw [hred_bot] at hC; exact (Finpartition.eq_bot_iff_forall_card_eq_one.1 rfl) C hC
      · have hK0 : K m₀ (w ∘ ncBlockEmb (ncFirstStart (Nat.succ_pos m) ξ).val m₀
            (ncFirstBlock_add_le (Nat.succ_pos m) ξ)) = 0 := by
          dsimp only [K]; rw [dite_eq_right hm₀1]
        have hsw : ncStepWord (SkProbSpace.self k).incl K htop w =
            Function.update (w ∘ ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos m) ξ))
              (ncStepIdx htop) ((0 : ℂ) • (0 : _)) := by
          rw [ncStepWord_def]; dsimp only
          change (if 0 < (ncFirstStart (Nat.succ_pos m) ξ).val then
              Function.update (w ∘ ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos m) ξ))
                (ncStepIdx htop) (_ * (SkProbSpace.self k).incl (K m₀ _))
            else Function.update (w ∘ ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos m) ξ))
                (ncStepIdx htop) ((SkProbSpace.self k).incl (K m₀ _) * _)) = _
          rw [hK0, map_zero]; split_ifs <;> simp
        rw [hsw, ncExtension_update_smul _ K (fun r u p z x ↦ by
          dsimp only [K]; split_ifs with hr
          · subst hr; obtain rfl : p = 0 := Fin.ext (by omega); simp
          · simp), zero_smul]
  exact (opValCumulant_unique (SkProbSpace.self k) K (fun m hm w ↦ by
    rw [SkProbSpace.self_condExp, ← Finset.add_sum_erase univ _ (mem_univ (⊥ : NCFin m)),
      hbot m hm w, Finset.sum_eq_zero fun ξ hξ ↦ hvan m ξ w (mem_erase.1 hξ).1, add_zero])
    n (Nat.pos_of_ne_zero hn0) a).symm

/-- Counterexample showing that the centering hypothesis in `\label{Lem:CompareFreeness}` cannot be
omitted: in $\mathbb{C}[\mathfrak{S}_2]$, the singleton family $m = u_{(0\,1)}$ is
$\mathfrak{S}_2$-circular with $\mathcal{E}(m^{\varepsilon_1} m^{\varepsilon_2}) = 1$, yet
`StarPolynomial.withStar m` is not a semicircular system in $(\mathbb{C}[\mathfrak{S}_2], \phi)$
since $\phi(u_{(0\,1)}^4) = 1 \ne 2 = \mathrm{catalan}(2)$. -/
theorem not_compareFreeness_without_centered :
    let S := SkProbSpace.self 2
    let u := groupAlgBasis 2 (Equiv.swap (0 : Fin 2) 1)
    let m : Unit → SkAlg 2 := fun _ ↦ u
    IsSkCircular S m ∧
      (∀ x y : Unit × Bool, ∃ c : ℂ,
        S.condExp (StarPolynomial.withStar m x * StarPolynomial.withStar m y) = c • 1) ∧
      ¬ IsSemicircularSystem S.canonicalState (StarPolynomial.withStar m)
          (Matrix.of fun x y : Unit × Bool ↦
            S.canonicalState (StarPolynomial.withStar m x * StarPolynomial.withStar m y)) := by
  set S := SkProbSpace.self 2; set u := groupAlgBasis 2 (Equiv.swap (0 : Fin 2) 1)
  set m : Unit → SkAlg 2 := fun _ ↦ u
  have hu_star : star u = u := by rw [groupAlgBasis_star, Equiv.swap_inv]
  have hu_sq : u * u = 1 := by simp [u]
  have hwith (x : Unit × Bool) : StarPolynomial.withStar m x = u := by
    obtain ⟨⟨⟩, _ | _⟩ := x <;> simp [m, hu_star]
  refine ⟨fun L hL x b ↦ ?_, fun x y ↦ ⟨1, by rw [SkProbSpace.self_condExp, hwith, hwith, hu_sq,
      one_smul]⟩, fun hsemi ↦ ?_⟩
  · rw [opValCumulant_self_eq_ite, dite_eq_right (by omega)]
  · have h4 := (hsemi.isSemicircular ((), false)).apply_pow_two_mul 2
    have hvar : S.canonicalState (u * u) = 1 := by rw [hu_sq, S.canonicalState_one]
    have hu4 : u ^ (2 * 2) = 1 := by rw [pow_mul, sq, sq, hu_sq, one_mul]
    have hwf : StarPolynomial.withStar (fun _ : Unit ↦ u) ((), false) = u := hwith ((), false)
    rw [Matrix.of_apply, hwf, hu4, S.canonicalState_one, hvar, catalan_two] at h4
    norm_num at h4

end CircularAndFreeness

end Papers.arxiv_2307_11439
