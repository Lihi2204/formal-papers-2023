module
/- Source paper attribution (adapted work):
   Original source: Son Nguyen, "The Cactus Group Property for Ordinal Sums of Disjoint Unions
   of Chains", arXiv:2308.07240 (v1), https://arxiv.org/abs/2308.07240v1.
   Copyright © 2023 Son Nguyen, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source
   preprint; nothing herein implies endorsement by the original author or licensor. -/

public import Papers.arxiv_2308_07240.CactusCompatibility
public import Papers.arxiv_2308_07240.IteratedOrdinalSum
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

/-!
# Characterization of LE-Cactus Ordinal Sums of Disjoint Unions of Chains

This module completes the formalization of Son Nguyen, *"The Cactus Group Property for Ordinal Sums
of Disjoint Unions of Chains"* (`arXiv:2308.07240v1`), inside `namespace Papers.arxiv_2308_07240`,
assembling the main characterization theorems, the Ferrers-poset / standard Young tableau
correspondence, antichain-prefix corollaries, and explicit multi-layer poset benchmarks:

1. **Ferrers posets and standard Young tableaux** (`linearExtensionCellsEquivSYT`):
   canonical equivalence between bundled linear extensions of the Ferrers cell poset `↥μ.cells`
   (under the product partial order on `ℕ × ℕ`) and `0`-indexed standard Young tableaux
   `TauCeti.StandardYoungTableau μ`, relating `0`-indexed tableau entries to `1`-indexed poset
   labels via `(linearExtensionCellsEquivSYT μ f c).val + 1 = f.label c` and equating
   `Nat.card (Order.LinearExtension ↥μ.cells)` with `TauCeti.standardCount μ`.
2. **Main characterization of iterated ordinal sums** (`isLECactus_sigmaLex_iff` and
   sentinel-padded `isLECactus_sigmaLex_padded_iff`): for $D_i \in \mathfrak{D}_{a_i}$, the
   iterated ordinal sum `Σₗ i : Fin ℓ, D i` is LE-cactus if and only if every layer triple
   `(∑ r < i, a r, a i, ∑ r > i, a r)` is cactus-compatible, together with unconditional
   `(0, n, 0)` cactus-compatibility (`isCactusCompatible_zero_zero`) derived directly from the
   three arithmetic classifications and the `ℓ = 1` corollary (`isLECactus_sigmaLex_fin_one`).
3. **Ordinal sums topped by an arbitrary LE-cactus poset** (`isLECactus_sigmaLex_lexSum_iff`
   and sentinel-padded `isLECactus_sigmaLex_lexSum_padded_iff`): characterization of
   `IsLECactus ((Σₗ i : Fin ℓ, D i) ⊕ₗ P)` when `P` is a finite LE-cactus poset.
4. **Antichain-prefix ordinal sums and bottom-layer bound**: LE-cactus closure of `A_1 ⊕ₗ P` and
   `A_2 ⊕ₗ P` for LE-cactus `P` (`isLECactus_antichainPoset_one_lexSum`,
   `isLECactus_antichainPoset_two_lexSum`), failure of `IsLECactus (A_m ⊕ₗ P)` for every
   nonempty finite poset `P` and all `m ≥ 3`
   (`not_isLECactus_antichainPoset_lexSum_of_three_le`,
   `not_isLECactus_antichainPoset_lexSum_of_three_lt`), and the multi-layer bottom bound
   `a ⟨0, _⟩ ≤ 2` (`first_layer_le_two_of_isLECactus_sigmaLex`).
5. **Concrete multi-layer poset benchmarks**: explicit multi-chain poset families exercising every
   regime of the characterization (`ErratumThreeLayerPoset`, `CondTwoFourLayerPoset`,
   `CondThreeFiveLayerPoset`, `NonCactusFourLayerPoset`).

## Main declarations

- `youngDiagram_natCard_cells`, `linearExtensionCellsEquivSYT`,
  `linearExtensionCellsEquivSYT_def`, `val_linearExtensionCellsEquivSYT_apply`,
  `val_linearExtensionCellsEquivSYT_apply_add_one`,
  `toEquiv_linearExtensionCellsEquivSYT_symm`, `label_linearExtensionCellsEquivSYT_symm`,
  `natCard_linearExtension_cells`
- `isLECactus_sigmaLex_iff`, `isLECactus_sigmaLex_padded_iff`, `isCactusCompatible_zero_zero`,
  `isLECactus_sigmaLex_fin_one`
- `isLECactus_sigmaLex_lexSum_iff`, `isLECactus_sigmaLex_lexSum_padded_iff`
- `isLECactus_antichainPoset_one_lexSum`, `isLECactus_antichainPoset_two_lexSum`,
  `not_isCactusCompatible_zero_of_three_le`,
  `not_isLECactus_antichainPoset_lexSum_of_three_le`,
  `not_isLECactus_antichainPoset_lexSum_of_three_lt`,
  `first_layer_le_two_of_isLECactus_sigmaLex`
- `ErratumThreeLayerPoset`, `isLECactus_erratumThreeLayerPoset`,
  `erratum_sigmaLex_counterexample`, `CondTwoFourLayerPoset`,
  `isLECactus_condTwoFourLayerPoset`, `CondThreeFiveLayerPoset`,
  `isLECactus_condThreeFiveLayerPoset`, `NonCactusFourLayerPoset`,
  `not_isLECactus_nonCactusFourLayerPoset`

## Source correspondence

Citing `main.tex` (`arXiv:2308.07240v1`):
- `\label{subsec:BK-involutions}`, `\label{fig:SYT-Ferrer}` (`main.tex` lines 198–207):
  `linearExtensionCellsEquivSYT`, `val_linearExtensionCellsEquivSYT_apply_add_one`,
  `natCard_linearExtension_cells`
- `\label{thm:char}` (`main.tex` lines 155–161, 840–846):
  `isLECactus_sigmaLex_iff`, `isLECactus_sigmaLex_padded_iff`
- `\label{cor:D-cactus}` (`main.tex` lines 850–852):
  `isCactusCompatible_zero_zero`, `isLECactus_sigmaLex_fin_one`
- `\label{prop:A_ioplusP}` (`main.tex` lines 109–111) and `\label{sec:discussion}` (`main.tex`
  line 870): `isLECactus_antichainPoset_one_lexSum`, `isLECactus_antichainPoset_two_lexSum`,
  `not_isLECactus_antichainPoset_lexSum_of_three_le`,
  `not_isLECactus_antichainPoset_lexSum_of_three_lt`,
  `first_layer_le_two_of_isLECactus_sigmaLex`
- `\label{sec:discussion}` (`main.tex` lines 872–884, second proposition):
  `isLECactus_sigmaLex_lexSum_iff`, `isLECactus_sigmaLex_lexSum_padded_iff`

## Formalization Notes

1. In `arXiv:2308.07240v1`, Proposition `\label{prop:A_ioplusP}` (`main.tex` line 110) states that
   for any nonempty finite poset $P$, $A_m \oplus P$ is not LE-cactus for $m > 3$, whereas Section 5
   (`main.tex` line 870) states the sharper bound $m \ge 3$ citing the same source propositions.
   Both statements hold mathematically and are proved in
   `not_isLECactus_antichainPoset_lexSum_of_three_le` ($m \ge 3$) and
   `not_isLECactus_antichainPoset_lexSum_of_three_lt` ($m > 3$).
2. At the iterated-ordinal-sum level of `\label{thm:char}`, the 6-element 3-layer poset
   `Σₗ i : Fin 3, ErratumThreeLayerPoset i` ($C_1 \oplus (C_2 + C_1) \oplus A_2$, positive
   layer sizes `![1, 3, 2]`) has middle-layer triple $(p, n, q) = (1, 3, 2)$ satisfying
   $p \le q - 1$, yet is LE-cactus (`isLECactus_erratumThreeLayerPoset`,
   `erratum_sigmaLex_counterexample`), witnessing within the intended multi-layer domain that
   the concluding remark $p \le q - 1 \implies \neg\text{cactus-compatible}$ in `\label{prop:D3}`
   requires strict inequality $p < q - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2308_07240

open PaperLib PaperLib.Order

/-! ### 1. Ferrers Posets and Standard Young Tableaux -/

/-- Cardinality of the Ferrers cell poset `↥μ.cells` equals `μ.card`. -/
theorem youngDiagram_natCard_cells (μ : YoungDiagram) :
    Nat.card ↥μ.cells = μ.card :=
  Nat.card_eq_fintype_card.trans (Fintype.card_coe μ.cells)

private lemma youngDiagram_cells_lt_of_row_lt {μ : YoungDiagram} {i j₁ j₂ : ℕ} (h : j₁ < j₂)
    (hcell : (i, j₂) ∈ μ) :
    (⟨(i, j₁), μ.up_left_mem le_rfl h.le hcell⟩ : ↥μ.cells) < ⟨(i, j₂), hcell⟩ := by
  refine lt_of_le_of_ne ?_ fun heq ↦ h.ne (congr_arg (fun c : ↥μ.cells ↦ c.1.2) heq)
  exact Prod.mk_le_mk.mpr ⟨le_rfl, h.le⟩

private lemma youngDiagram_cells_lt_of_col_lt {μ : YoungDiagram} {i₁ i₂ j : ℕ} (h : i₁ < i₂)
    (hcell : (i₂, j) ∈ μ) :
    (⟨(i₁, j), μ.up_left_mem h.le le_rfl hcell⟩ : ↥μ.cells) < ⟨(i₂, j), hcell⟩ := by
  refine lt_of_le_of_ne ?_ fun heq ↦ h.ne (congr_arg (fun c : ↥μ.cells ↦ c.1.1) heq)
  exact Prod.mk_le_mk.mpr ⟨h.le, le_rfl⟩

private lemma syt_monotone {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    Monotone T := by
  rintro ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ hle
  obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hle
  have hmid : (i₁, j₂) ∈ μ := μ.up_left_mem hi le_rfl hc₂
  have hrow : T ⟨(i₁, j₁), hc₁⟩ ≤ T ⟨(i₁, j₂), hmid⟩ := by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rfl
    · exact (T.row_strict hlt hmid).le
  have hcol : T ⟨(i₁, j₂), hmid⟩ ≤ T ⟨(i₂, j₂), hc₂⟩ := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · exact (T.col_strict hlt hc₂).le
  exact hrow.trans hcol

/-- Canonical equivalence between bundled linear extensions of the Ferrers cell poset `↥μ.cells`
(under the product partial order on `ℕ × ℕ`) and `0`-indexed standard Young tableaux
`TauCeti.StandardYoungTableau μ` of shape `μ`. -/
noncomputable def linearExtensionCellsEquivSYT (μ : YoungDiagram) :
    Order.LinearExtension ↥μ.cells ≃ TauCeti.StandardYoungTableau μ where
  toFun f :=
    { toTableau := f.rank.trans (finCongr (youngDiagram_natCard_cells μ))
      row_strict' := fun h hcell ↦ by
        simpa only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast] using
          f.rank_strictMono (youngDiagram_cells_lt_of_row_lt h hcell)
      col_strict' := fun h hcell ↦ by
        simpa only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast] using
          f.rank_strictMono (youngDiagram_cells_lt_of_col_lt h hcell) }
  invFun T :=
    { toEquiv := (finCongr (youngDiagram_natCard_cells μ)).trans T.toTableau.symm
      isLinearExtension := fun u v huv ↦ by
        have hle := syt_monotone T huv
        simpa only [Equiv.trans_apply, ← TauCeti.StandardYoungTableau.toTableau_apply,
          Equiv.apply_symm_apply, finCongr_apply, Fin.cast_le_cast] using hle }
  left_inv f := Order.LinearExtension.ext_toEquiv fun u ↦ by simp
  right_inv T := TauCeti.StandardYoungTableau.ext fun c ↦ by
    rw [← TauCeti.StandardYoungTableau.toTableau_apply]
    simp [Order.LinearExtension.rank_def]

/-- Underlying `YoungTableau` of `linearExtensionCellsEquivSYT μ f`. -/
theorem linearExtensionCellsEquivSYT_def (μ : YoungDiagram)
    (f : Order.LinearExtension ↥μ.cells) :
    (linearExtensionCellsEquivSYT μ f).toTableau =
      f.rank.trans (finCongr (youngDiagram_natCard_cells μ)) := rfl

/-- The `0`-indexed standard Young tableau entry at `c` equals the `0`-indexed rank
`(f.rank c).val`. -/
theorem val_linearExtensionCellsEquivSYT_apply (μ : YoungDiagram)
    (f : Order.LinearExtension ↥μ.cells) (c : ↥μ.cells) :
    (linearExtensionCellsEquivSYT μ f c).val = (f.rank c).val := rfl

/-- Shifting the `0`-indexed standard Young tableau entry at `c` by `1` recovers the `1`-indexed
linear extension label `f.label c`. -/
@[simp, grind =] theorem val_linearExtensionCellsEquivSYT_apply_add_one (μ : YoungDiagram)
    (f : Order.LinearExtension ↥μ.cells) (c : ↥μ.cells) :
    (linearExtensionCellsEquivSYT μ f c).val + 1 = f.label c :=
  (f.label_def c).symm

/-- Pointwise `toEquiv` formula for `(linearExtensionCellsEquivSYT μ).symm T`. -/
@[simp, grind =] theorem toEquiv_linearExtensionCellsEquivSYT_symm (μ : YoungDiagram)
    (T : TauCeti.StandardYoungTableau μ) (u : Fin (Nat.card ↥μ.cells)) :
    ((linearExtensionCellsEquivSYT μ).symm T).toEquiv u =
      T.toTableau.symm (finCongr (youngDiagram_natCard_cells μ) u) := rfl

/-- The `1`-indexed linear extension label of `(linearExtensionCellsEquivSYT μ).symm T` at `c`
equals `(T c).val + 1`. -/
@[simp, grind =] theorem label_linearExtensionCellsEquivSYT_symm (μ : YoungDiagram)
    (T : TauCeti.StandardYoungTableau μ) (c : ↥μ.cells) :
    ((linearExtensionCellsEquivSYT μ).symm T).label c = (T c).val + 1 := by
  have heq : (linearExtensionCellsEquivSYT μ) ((linearExtensionCellsEquivSYT μ).symm T) = T :=
    (linearExtensionCellsEquivSYT μ).apply_symm_apply T
  rw [← val_linearExtensionCellsEquivSYT_apply_add_one, heq]

/-- The number of linear extensions of the Ferrers poset `↥μ.cells` equals the number of standard
Young tableaux `TauCeti.standardCount μ` of shape `μ`. -/
theorem natCard_linearExtension_cells (μ : YoungDiagram) :
    Nat.card (Order.LinearExtension ↥μ.cells) = TauCeti.standardCount μ := by
  rw [Nat.card_congr (linearExtensionCellsEquivSYT μ), Nat.card_eq_fintype_card,
    ← TauCeti.standardCount_def]

/-! ### 2. Main Characterization of Iterated Ordinal Sums of Disjoint Unions of Chains -/

section PaddedSums

private lemma sum_Iio_succ_castSucc {ℓ : ℕ} (a : Fin (ℓ + 2) → ℕ) (i : Fin ℓ) :
    ∑ r ∈ Finset.Iio i.succ.castSucc, a r =
      a 0 + ∑ s ∈ Finset.Iio i, a s.succ.castSucc := by
  have h0 : (0 : Fin (ℓ + 2)) ∈ Finset.Iio i.succ.castSucc :=
    Finset.mem_Iio.mpr (Fin.lt_def.mpr (by simp))
  rw [← Finset.add_sum_erase _ _ h0]
  congr 1
  symm
  refine Finset.sum_nbij (fun s : Fin ℓ ↦ s.succ.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    have hsi : s < i := Finset.mem_Iio.mp hs
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Iio.mpr ?_⟩
    · intro h
      have hv := congr_arg Fin.val h
      simp at hv
    · exact Fin.lt_def.mpr (by simp [Fin.lt_def.mp hsi])
  · intro s₁ _ s₂ _ h
    exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro r hr
    obtain ⟨hr0, hri⟩ := Finset.mem_erase.mp hr
    have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h)
    have hr_lt : r.val < i.val + 1 := by
      simpa using Fin.lt_def.mp (Finset.mem_Iio.mp hri)
    let s : Fin ℓ := ⟨r.val - 1, by omega⟩
    refine ⟨s, Finset.mem_Iio.mpr (Fin.lt_def.mpr (by dsimp [s]; omega)), ?_⟩
    exact Fin.ext (by dsimp [s]; omega)

private lemma sum_Ioi_succ_castSucc {ℓ : ℕ} (a : Fin (ℓ + 2) → ℕ) (i : Fin ℓ) :
    ∑ r ∈ Finset.Ioi i.succ.castSucc, a r =
      (∑ s ∈ Finset.Ioi i, a s.succ.castSucc) + a (Fin.last (ℓ + 1)) := by
  have hlast : Fin.last (ℓ + 1) ∈ Finset.Ioi i.succ.castSucc :=
    Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by simp))
  rw [← Finset.sum_erase_add _ _ hlast]
  congr 1
  symm
  refine Finset.sum_nbij (fun s : Fin ℓ ↦ s.succ.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    have his : i < s := Finset.mem_Ioi.mp hs
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Ioi.mpr ?_⟩
    · intro h
      have hv := congr_arg Fin.val h
      simp at hv
      omega
    · exact Fin.lt_def.mpr (by simp [Fin.lt_def.mp his])
  · intro s₁ _ s₂ _ h
    exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro r hr
    obtain ⟨hrl, hri⟩ := Finset.mem_erase.mp hr
    have hr_gt : i.val + 1 < r.val := by
      simpa using Fin.lt_def.mp (Finset.mem_Ioi.mp hri)
    have hr_ne : r.val ≠ ℓ + 1 := fun h ↦ hrl (Fin.ext h)
    have hr_lt : r.val < ℓ + 1 := by have := r.isLt; omega
    let s : Fin ℓ := ⟨r.val - 1, by omega⟩
    refine ⟨s, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp [s]; omega)), ?_⟩
    exact Fin.ext (by dsimp [s]; omega)

end PaddedSums

section MainCharacterization

/-- **Characterization of LE-Cactus Iterated Ordinal Sums of Disjoint Unions of Chains**: given
finite posets `D : Fin ℓ → Type*` with $D_i \in \mathfrak{D}_{a_i}$ for every `i : Fin ℓ`, the
iterated ordinal sum `Σₗ i : Fin ℓ, D i` is LE-cactus if and only if for every layer `i : Fin ℓ`,
the triple `(∑ r ∈ Finset.Iio i, a r, a i, ∑ r ∈ Finset.Ioi i, a r)` is cactus-compatible. -/
theorem isLECactus_sigmaLex_iff {ℓ : ℕ} {a : Fin ℓ → ℕ} {D : Fin ℓ → Type*}
    [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)]
    (hD : ∀ i, IsDisjointChainUnion (a i) (D i)) :
    IsLECactus (Σₗ i : Fin ℓ, D i) ↔
      ∀ i : Fin ℓ,
        IsCactusCompatible (∑ r ∈ Finset.Iio i, a r) (a i) (∑ r ∈ Finset.Ioi i, a r) := by
  refine ⟨fun hcac i ↦ ?_, isLECactus_sigmaLex_of_forall_compatible hD⟩
  have hsplit : IsLECactus
      (((Σₗ r : {r : Fin ℓ // r < i}, D r.1) ⊕ₗ D i) ⊕ₗ
        (Σₗ r : {r : Fin ℓ // i < r}, D r.1)) :=
    (sigmaLexSplitOrderIso D i).isLECactus_iff.mp hcac
  have hPi : Nat.card (Σₗ r : {r : Fin ℓ // r < i}, D r.1) = ∑ r ∈ Finset.Iio i, a r := by
    rw [natCard_sigmaLex_lt]; exact Finset.sum_congr rfl fun r _ ↦ (hD r).natCard_eq
  have hQi : Nat.card (Σₗ r : {r : Fin ℓ // i < r}, D r.1) = ∑ r ∈ Finset.Ioi i, a r := by
    rw [natCard_sigmaLex_gt]; exact Finset.sum_congr rfl fun r _ ↦ (hD r).natCard_eq
  refine (isCactusCompatible_iff_for_posets hPi (hD i) hQi).mp fun f m j k hm hmj hjk hk x ↦ ?_
  have hk' : k ≤ Nat.card
      (((Σₗ r : {r : Fin ℓ // r < i}, D r.1) ⊕ₗ D i) ⊕ₗ
        (Σₗ r : {r : Fin ℓ // i < r}, D r.1)) := by
    rwa [LinearExtension.natCard_lexSum, LinearExtension.natCard_lexSum, hPi,
      (hD i).natCard_eq, hQi]
  rw [hsplit hm hmj hjk hk', Equiv.Perm.one_apply]

/-- Sentinel-padded sequence formulation of the main characterization: for `a : Fin (ℓ + 2) → ℕ`
with boundary sentinels `a 0 = 0` and `a (Fin.last (ℓ + 1)) = 0` and posets `D : Fin ℓ → Type*`
satisfying `IsDisjointChainUnion (a i.succ.castSucc) (D i)`, the iterated ordinal sum
`Σₗ i : Fin ℓ, D i` is LE-cactus if and only if for every `i : Fin ℓ`,
`(∑ r ∈ Finset.Iio i.succ.castSucc, a r, a i.succ.castSucc, ∑ r ∈ Finset.Ioi i.succ.castSucc, a r)`
is cactus-compatible. -/
theorem isLECactus_sigmaLex_padded_iff {ℓ : ℕ} {a : Fin (ℓ + 2) → ℕ} {D : Fin ℓ → Type*}
    [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)]
    (ha0 : a 0 = 0) (hal : a (Fin.last (ℓ + 1)) = 0)
    (hD : ∀ i : Fin ℓ, IsDisjointChainUnion (a i.succ.castSucc) (D i)) :
    IsLECactus (Σₗ i : Fin ℓ, D i) ↔
      ∀ i : Fin ℓ,
        IsCactusCompatible (∑ r ∈ Finset.Iio i.succ.castSucc, a r) (a i.succ.castSucc)
          (∑ r ∈ Finset.Ioi i.succ.castSucc, a r) := by
  rw [isLECactus_sigmaLex_iff hD]
  refine forall_congr' fun i ↦ ?_
  rw [sum_Iio_succ_castSucc, ha0, zero_add, sum_Ioi_succ_castSucc, hal, add_zero]

/-- For every `n : ℕ`, the boundary triple `(0, n, 0)` is cactus-compatible, derived directly from
the three arithmetic classifications (`n ≤ 2`, `n = 3`, and `3 < n`). -/
theorem isCactusCompatible_zero_zero (n : ℕ) : IsCactusCompatible 0 n 0 := by
  rcases le_or_gt n 2 with hn2 | hn2
  · exact isCactusCompatible_of_le_two hn2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · exact (isCactusCompatible_three_iff 0 0).mpr (Or.inl (by decide))
    · rw [isCactusCompatible_of_three_lt_iff hn3]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
      · refine Or.inr (Or.inl ⟨by decide, ?_, ?_⟩)
        · rw [Nat.cast_zero, posMod_zero_four]; decide
        · rw [Nat.cast_zero, posMod_zero_four]; decide
      · refine Or.inr (Or.inr ⟨n, hn4, by omega, ?_⟩)
        rw [posMod_nat_eq_ite 0 (by omega), ite_eq_left (Nat.zero_mod n)]
        omega

/-- Every single-layer ordinal sum `Σₗ i : Fin 1, D i` with $D_0 \in \mathfrak{D}_n$ is LE-cactus,
recovered directly as the `ℓ = 1` specialization of `isLECactus_sigmaLex_iff` via
`isCactusCompatible_zero_zero`. -/
theorem isLECactus_sigmaLex_fin_one {n : ℕ} {D : Fin 1 → Type*}
    [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)]
    (hD : IsDisjointChainUnion n (D 0)) :
    IsLECactus (Σₗ i : Fin 1, D i) := by
  have hD' : ∀ i : Fin 1, IsDisjointChainUnion ((fun _ : Fin 1 ↦ n) i) (D i) := fun i ↦ by
    rcases i with ⟨k, hk⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact hD
  rw [isLECactus_sigmaLex_iff hD']
  intro i
  have hlt : Finset.Iio i = ∅ := by
    ext r; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false]
    have := i.isLt; have := r.isLt; omega
  have hgt : Finset.Ioi i = ∅ := by
    ext r; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
    have := i.isLt; have := r.isLt; omega
  rw [hlt, hgt, Finset.sum_empty]
  exact isCactusCompatible_zero_zero n

end MainCharacterization

/-! ### 3. Ordinal Sums Topped by an Arbitrary LE-Cactus Poset -/

section ToppedByLECactus

/-- **Characterization of Iterated Chain-Union Ordinal Sums Topped by an LE-Cactus Poset**: if `P`
is a finite LE-cactus poset and $D_i \in \mathfrak{D}_{a_i}$ for every `i : Fin ℓ`, then
`(Σₗ i : Fin ℓ, D i) ⊕ₗ P` is LE-cactus if and only if for every layer `i : Fin ℓ`, the triple
`(∑ r ∈ Finset.Iio i, a r, a i, (∑ r ∈ Finset.Ioi i, a r) + Nat.card P)` is cactus-compatible. -/
theorem isLECactus_sigmaLex_lexSum_iff {ℓ : ℕ} {a : Fin ℓ → ℕ}
    {D : Fin ℓ → Type*} {P : Type*}
    [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)] [PartialOrder P] [Finite P]
    (hP : IsLECactus P) (hD : ∀ i, IsDisjointChainUnion (a i) (D i)) :
    IsLECactus ((Σₗ i : Fin ℓ, D i) ⊕ₗ P) ↔
      ∀ i : Fin ℓ,
        IsCactusCompatible (∑ r ∈ Finset.Iio i, a r) (a i)
          ((∑ r ∈ Finset.Ioi i, a r) + Nat.card P) := by
  refine ⟨fun hcac i ↦ ?_, isLECactus_sigmaLex_lexSum_of_forall_compatible hP hD⟩
  have hsplit : IsLECactus
      (((Σₗ r : {r : Fin ℓ // r < i}, D r.1) ⊕ₗ D i) ⊕ₗ
        ((Σₗ r : {r : Fin ℓ // i < r}, D r.1) ⊕ₗ P)) :=
    (sigmaLexTopSplitOrderIso D P i).isLECactus_iff.mp hcac
  have hPi : Nat.card (Σₗ r : {r : Fin ℓ // r < i}, D r.1) = ∑ r ∈ Finset.Iio i, a r := by
    rw [natCard_sigmaLex_lt]; exact Finset.sum_congr rfl fun r _ ↦ (hD r).natCard_eq
  have hQiP : Nat.card ((Σₗ r : {r : Fin ℓ // i < r}, D r.1) ⊕ₗ P) =
      (∑ r ∈ Finset.Ioi i, a r) + Nat.card P := by
    rw [natCard_sigmaLex_gt_lexSum]
    exact congr_arg (· + Nat.card P) (Finset.sum_congr rfl fun r _ ↦ (hD r).natCard_eq)
  refine (isCactusCompatible_iff_for_posets hPi (hD i) hQiP).mp fun f m j k hm hmj hjk hk x ↦ ?_
  have hk' : k ≤ Nat.card
      (((Σₗ r : {r : Fin ℓ // r < i}, D r.1) ⊕ₗ D i) ⊕ₗ
        ((Σₗ r : {r : Fin ℓ // i < r}, D r.1) ⊕ₗ P)) := by
    rwa [LinearExtension.natCard_lexSum, LinearExtension.natCard_lexSum, hPi,
      (hD i).natCard_eq, hQiP]
  rw [hsplit hm hmj hjk hk', Equiv.Perm.one_apply]

/-- Sentinel-padded sequence formulation for iterated chain-union ordinal sums topped by a finite
LE-cactus poset `P`: for `a : Fin (ℓ + 2) → ℕ` with `a 0 = 0` and
`a (Fin.last (ℓ + 1)) = Nat.card P`, `(Σₗ i : Fin ℓ, D i) ⊕ₗ P` is LE-cactus if and only if for
every `i : Fin ℓ`,
`(∑ r ∈ Finset.Iio i.succ.castSucc, a r, a i.succ.castSucc, ∑ r ∈ Finset.Ioi i.succ.castSucc, a r)`
is cactus-compatible. -/
theorem isLECactus_sigmaLex_lexSum_padded_iff {ℓ : ℕ} {a : Fin (ℓ + 2) → ℕ}
    {D : Fin ℓ → Type*} {P : Type*}
    [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)] [PartialOrder P] [Finite P]
    (ha0 : a 0 = 0) (hal : a (Fin.last (ℓ + 1)) = Nat.card P)
    (hP : IsLECactus P) (hD : ∀ i : Fin ℓ, IsDisjointChainUnion (a i.succ.castSucc) (D i)) :
    IsLECactus ((Σₗ i : Fin ℓ, D i) ⊕ₗ P) ↔
      ∀ i : Fin ℓ,
        IsCactusCompatible (∑ r ∈ Finset.Iio i.succ.castSucc, a r) (a i.succ.castSucc)
          (∑ r ∈ Finset.Ioi i.succ.castSucc, a r) := by
  rw [isLECactus_sigmaLex_lexSum_iff hP hD]
  refine forall_congr' fun i ↦ ?_
  rw [sum_Iio_succ_castSucc, ha0, zero_add, sum_Ioi_succ_castSucc, hal]

end ToppedByLECactus

/-! ### 4. Antichain-Prefix Ordinal Sums and Bottom-Layer Bound -/

section AntichainPrefix

private def sumLexLeftCongr {A A' B : Type*} [PartialOrder A] [PartialOrder A'] [PartialOrder B]
    (eA : A ≃o A') : A ⊕ₗ B ≃o A' ⊕ₗ B where
  toEquiv := toLex.symm.trans ((Equiv.sumCongr eA.toEquiv (Equiv.refl B)).trans toLex)
  map_rel_iff' := by
    intro x y
    obtain ⟨a₁ | b₁, rfl⟩ := toLex.surjective x <;>
      obtain ⟨a₂ | b₂, rfl⟩ := toLex.surjective y <;>
      simp

private def finZeroLexSumOrderIso (D : Type*) [PartialOrder D] : (Fin 0 ⊕ₗ D) ≃o D where
  toFun z := match ofLex z with
    | Sum.inl u => u.elim0
    | Sum.inr x => x
  invFun x := toLex (Sum.inr x)
  left_inv z := by
    obtain ⟨u | x, rfl⟩ := toLex.surjective z
    · exact u.elim0
    · rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro z₁ z₂
    obtain ⟨u₁ | x₁, rfl⟩ := toLex.surjective z₁
    · exact u₁.elim0
    · obtain ⟨u₂ | x₂, rfl⟩ := toLex.surjective z₂
      · exact u₂.elim0
      · exact Sum.Lex.inr_le_inr_iff.symm

/-- If `P` is a finite LE-cactus poset, then `AntichainPoset (Fin 1) ⊕ₗ P` ($A_1 \oplus P$) is
LE-cactus. -/
theorem isLECactus_antichainPoset_one_lexSum {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsLECactus P) : IsLECactus (AntichainPoset (Fin 1) ⊕ₗ P) := by
  let D : Fin 1 → Type := fun _ ↦ AntichainPoset (Fin 1)
  have hD : ∀ i : Fin 1, IsDisjointChainUnion ((fun _ : Fin 1 ↦ 1) i) (D i) :=
    fun _ ↦ isDisjointChainUnion_antichainPoset le_rfl
  have hcac : IsLECactus ((Σₗ i : Fin 1, D i) ⊕ₗ P) :=
    (isLECactus_sigmaLex_lexSum_iff hP hD).mpr fun _ ↦ isCactusCompatible_one _ _
  exact (sumLexLeftCongr (sigmaLexFinOneOrderIso D)).isLECactus_iff.mp hcac

/-- If `P` is a finite LE-cactus poset, then `AntichainPoset (Fin 2) ⊕ₗ P` ($A_2 \oplus P$) is
LE-cactus. -/
theorem isLECactus_antichainPoset_two_lexSum {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsLECactus P) : IsLECactus (AntichainPoset (Fin 2) ⊕ₗ P) := by
  let D : Fin 1 → Type := fun _ ↦ AntichainPoset (Fin 2)
  have hD : ∀ i : Fin 1, IsDisjointChainUnion ((fun _ : Fin 1 ↦ 2) i) (D i) :=
    fun _ ↦ isDisjointChainUnion_antichainPoset (show 1 ≤ 2 by decide)
  have hcac : IsLECactus ((Σₗ i : Fin 1, D i) ⊕ₗ P) :=
    (isLECactus_sigmaLex_lexSum_iff hP hD).mpr fun _ ↦ isCactusCompatible_two _ _
  exact (sumLexLeftCongr (sigmaLexFinOneOrderIso D)).isLECactus_iff.mp hcac

/-- For any `3 ≤ m` and `0 < q`, the bottom-layer triple `(0, m, q)` is not cactus-compatible. -/
theorem not_isCactusCompatible_zero_of_three_le {m q : ℕ} (hm : 3 ≤ m) (hq : 0 < q) :
    ¬ IsCactusCompatible 0 m q := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · rw [isCactusCompatible_three_iff]
    rintro (hlt | ⟨heq, hne1, _⟩)
    · omega
    · have hq1 : q = 1 := by omega
      subst hq1
      exact hne1 (posMod_of_mem_Icc le_rfl (by decide))
  · exact not_isCactusCompatible_of_le_sub_one hm3 (by omega)

/-- For any nonempty finite poset `P` (not necessarily LE-cactus) and any `3 ≤ m`, the ordinal sum
`AntichainPoset (Fin m) ⊕ₗ P` ($A_m \oplus P$) is not LE-cactus. -/
theorem not_isLECactus_antichainPoset_lexSum_of_three_le {P : Type*} [PartialOrder P] [Finite P]
    [Nonempty P] {m : ℕ} (hm : 3 ≤ m) : ¬ IsLECactus (AntichainPoset (Fin m) ⊕ₗ P) := by
  intro hcac
  let e : ((Fin 0 ⊕ₗ AntichainPoset (Fin m)) ⊕ₗ P) ≃o AntichainPoset (Fin m) ⊕ₗ P :=
    sumLexLeftCongr (finZeroLexSumOrderIso (AntichainPoset (Fin m)))
  have htriple : IsLECactus ((Fin 0 ⊕ₗ AntichainPoset (Fin m)) ⊕ₗ P) :=
    e.isLECactus_iff.mpr hcac
  have hD : IsDisjointChainUnion m (AntichainPoset (Fin m)) :=
    isDisjointChainUnion_antichainPoset (by omega)
  have hcomp : IsCactusCompatible 0 m (Nat.card P) :=
    isCactusCompatible_of_isSumDecomposable htriple (Nat.card_fin 0) hD.natCard_eq rfl
      (hD.isSumDecomposable (by omega))
  exact not_isCactusCompatible_zero_of_three_le hm Nat.card_pos hcomp

/-- For any nonempty finite poset `P` and any `3 < m`, the ordinal sum
`AntichainPoset (Fin m) ⊕ₗ P` ($A_m \oplus P$) is not LE-cactus. -/
theorem not_isLECactus_antichainPoset_lexSum_of_three_lt {P : Type*} [PartialOrder P] [Finite P]
    [Nonempty P] {m : ℕ} (hm : 3 < m) : ¬ IsLECactus (AntichainPoset (Fin m) ⊕ₗ P) :=
  not_isLECactus_antichainPoset_lexSum_of_three_le hm.le

/-- In any multi-layer LE-cactus ordinal sum `Σₗ i : Fin ℓ, D i` (`2 ≤ ℓ`) with
$D_i \in \mathfrak{D}_{a_i}$, the bottom summand has size `a ⟨0, _⟩ ≤ 2`. -/
theorem first_layer_le_two_of_isLECactus_sigmaLex {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : Fin ℓ → ℕ}
    {D : Fin ℓ → Type*} [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)]
    (hD : ∀ i, IsDisjointChainUnion (a i) (D i))
    (hcac : IsLECactus (Σₗ i : Fin ℓ, D i)) :
    a ⟨0, by omega⟩ ≤ 2 := by
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  let i₁ : Fin ℓ := ⟨1, by omega⟩
  have hcomp := (isLECactus_sigmaLex_iff hD).mp hcac i₀
  have hIio : Finset.Iio i₀ = ∅ := by
    ext r
    simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.le_def.mpr (Nat.zero_le r.val)
  have hq_pos : 0 < ∑ r ∈ Finset.Ioi i₀, a r := by
    have hmem : i₁ ∈ Finset.Ioi i₀ :=
      Finset.mem_Ioi.mpr (Fin.lt_def.mpr (show 0 < 1 by decide))
    have h1 : 1 ≤ a i₁ := (hD i₁).one_le
    have hle : a i₁ ≤ ∑ r ∈ Finset.Ioi i₀, a r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  rw [hIio, Finset.sum_empty] at hcomp
  by_contra! hgt
  exact not_isCactusCompatible_zero_of_three_le hgt hq_pos hcomp

end AntichainPrefix

/-! ### 5. Concrete Multi-Layer Poset Benchmarks -/

section Benchmarks

private lemma natCard_sigmaLex_of_isDisjointChainUnion {ℓ : ℕ} {a : Fin ℓ → ℕ}
    {D : Fin ℓ → Type*} [∀ i, PartialOrder (D i)] [∀ i, Finite (D i)]
    (hD : ∀ i, IsDisjointChainUnion (a i) (D i)) :
    Nat.card (Σₗ i : Fin ℓ, D i) = ∑ i : Fin ℓ, a i :=
  (natCard_sigmaLex_fin D).trans (Finset.sum_congr rfl fun i _ ↦ (hD i).natCard_eq)

private lemma isDisjointChainUnion_two_one :
    IsDisjointChainUnion 3 (ChainUnionPoset ![2, 1]) :=
  isDisjointChainUnion_chainUnionPoset ![2, 1] (by decide)
    (fun r ↦ match r with | ⟨0, _⟩ => by dsimp; omega | ⟨1, _⟩ => by dsimp; omega) (by decide)

private lemma isDisjointChainUnion_three_two :
    IsDisjointChainUnion 5 (ChainUnionPoset ![3, 2]) :=
  isDisjointChainUnion_chainUnionPoset ![3, 2] (by decide)
    (fun r ↦ match r with | ⟨0, _⟩ => by dsimp; omega | ⟨1, _⟩ => by dsimp; omega) (by decide)

private lemma isDisjointChainUnion_two_two_one :
    IsDisjointChainUnion 5 (ChainUnionPoset ![2, 2, 1]) :=
  isDisjointChainUnion_chainUnionPoset ![2, 2, 1] (by decide)
    (fun r ↦ match r with
      | ⟨0, _⟩ => by dsimp; omega
      | ⟨1, _⟩ => by dsimp; omega
      | ⟨2, _⟩ => by dsimp; omega)
    (by decide)

/-- Six-element three-layer poset family `![Fin 1, ChainUnionPoset ![2, 1], AntichainPoset (Fin 2)]`
($C_1 \oplus (C_2 + C_1) \oplus A_2$, layer sizes `![1, 3, 2]`), witnessing an LE-cactus ordinal
sum whose middle layer of size `3` satisfies `p ≤ q - 1` (`1 ≤ 2 - 1`). -/
def ErratumThreeLayerPoset : Fin 3 → Type
  | ⟨0, _⟩ => Fin 1
  | ⟨1, _⟩ => ChainUnionPoset ![2, 1]
  | ⟨2, _⟩ => AntichainPoset (Fin 2)

/-- `ErratumThreeLayerPoset` agrees with the vector
`![Fin 1, ChainUnionPoset ![2, 1], AntichainPoset (Fin 2)]`. -/
theorem erratumThreeLayerPoset_eq :
    ErratumThreeLayerPoset = ![Fin 1, ChainUnionPoset ![2, 1], AntichainPoset (Fin 2)] := by
  funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

/-- Layerwise `PartialOrder` instance on `ErratumThreeLayerPoset`. -/
instance instPartialOrderErratumThreeLayerPoset :
    ∀ i : Fin 3, PartialOrder (ErratumThreeLayerPoset i)
  | ⟨0, _⟩ => inferInstanceAs (PartialOrder (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (PartialOrder (ChainUnionPoset ![2, 1]))
  | ⟨2, _⟩ => inferInstanceAs (PartialOrder (AntichainPoset (Fin 2)))

/-- Layerwise `Finite` instance on `ErratumThreeLayerPoset`. -/
instance instFiniteErratumThreeLayerPoset :
    ∀ i : Fin 3, Finite (ErratumThreeLayerPoset i)
  | ⟨0, _⟩ => inferInstanceAs (Finite (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (Finite (ChainUnionPoset ![2, 1]))
  | ⟨2, _⟩ => inferInstanceAs (Finite (AntichainPoset (Fin 2)))

/-- Each layer `i : Fin 3` of `ErratumThreeLayerPoset` belongs to $\mathfrak{D}_{a_i}$ for
`a = ![1, 3, 2]`. -/
theorem isDisjointChainUnion_erratumThreeLayerPoset (i : Fin 3) :
    IsDisjointChainUnion (![1, 3, 2] i) (ErratumThreeLayerPoset i) :=
  match i with
  | ⟨0, _⟩ => isDisjointChainUnion_one_iff.mpr ⟨inferInstance, Nat.card_fin 1⟩
  | ⟨1, _⟩ => isDisjointChainUnion_two_one
  | ⟨2, _⟩ => isDisjointChainUnion_antichainPoset (show 1 ≤ 2 by decide)

/-- The three-layer ordinal sum `Σₗ i : Fin 3, ErratumThreeLayerPoset i` has cardinality `6`. -/
theorem natCard_sigmaLex_erratumThreeLayerPoset :
    Nat.card (Σₗ i : Fin 3, ErratumThreeLayerPoset i) = 6 :=
  (natCard_sigmaLex_of_isDisjointChainUnion isDisjointChainUnion_erratumThreeLayerPoset).trans
    (by decide)

/-- The six-element three-layer ordinal sum `Σₗ i : Fin 3, ErratumThreeLayerPoset i`
($C_1 \oplus (C_2 + C_1) \oplus A_2$) is LE-cactus. -/
theorem isLECactus_erratumThreeLayerPoset :
    IsLECactus (Σₗ i : Fin 3, ErratumThreeLayerPoset i) := by
  rw [isLECactus_sigmaLex_iff isDisjointChainUnion_erratumThreeLayerPoset]
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact isCactusCompatible_one _ _
  | 1, _ =>
    have hp : ∑ r ∈ Finset.Iio (1 : Fin 3), (![1, 3, 2] r) = 1 := by decide
    have hq : ∑ r ∈ Finset.Ioi (1 : Fin 3), (![1, 3, 2] r) = 2 := by decide
    change IsCactusCompatible (∑ r ∈ Finset.Iio (1 : Fin 3), (![1, 3, 2] r)) 3
      (∑ r ∈ Finset.Ioi (1 : Fin 3), (![1, 3, 2] r))
    rw [hp, hq]; exact isCactusCompatible_one_three_two
  | 2, _ => exact isCactusCompatible_two _ _

/-- Poset-level intended-domain witness for the `n = 3` boundary case: the positive sequence
`a = ![1, 3, 2]` and multi-chain poset family `ErratumThreeLayerPoset` satisfy
$D_i \in \mathfrak{D}_{a_i}$ for all `i : Fin 3`, have middle layer `a 1 = 3` with prefix sum
`p = 1` and suffix sum `q = 2` obeying `(p : ℤ) ≤ (q : ℤ) - 1`, and yield an LE-cactus ordinal sum
`Σₗ i : Fin 3, ErratumThreeLayerPoset i`. -/
theorem erratum_sigmaLex_counterexample :
    (∀ i : Fin 3, 0 < (![1, 3, 2] i)) ∧
    (∀ i : Fin 3, IsDisjointChainUnion (![1, 3, 2] i) (ErratumThreeLayerPoset i)) ∧
    ![1, 3, 2] (1 : Fin 3) = 3 ∧
    ((∑ r ∈ Finset.Iio (1 : Fin 3), (![1, 3, 2] r) : ℕ) : ℤ) ≤
      ((∑ r ∈ Finset.Ioi (1 : Fin 3), (![1, 3, 2] r) : ℕ) : ℤ) - 1 ∧
    IsLECactus (Σₗ i : Fin 3, ErratumThreeLayerPoset i) :=
  ⟨by decide, isDisjointChainUnion_erratumThreeLayerPoset, rfl, by decide,
    isLECactus_erratumThreeLayerPoset⟩

/-- Ten-element four-layer poset family
`![AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2], AntichainPoset (Fin 2)]` (layer sizes
`![2, 1, 5, 2]`), exercising the `n = 5 > 3`, `p = q + n - 4` (`3 = 2 + 5 - 4`, `posMod 2 5 = 2`)
condition on the multi-chain summand $C_3 + C_2$. -/
def CondTwoFourLayerPoset : Fin 4 → Type
  | ⟨0, _⟩ => AntichainPoset (Fin 2)
  | ⟨1, _⟩ => Fin 1
  | ⟨2, _⟩ => ChainUnionPoset ![3, 2]
  | ⟨3, _⟩ => AntichainPoset (Fin 2)

/-- `CondTwoFourLayerPoset` agrees with
`![AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2], AntichainPoset (Fin 2)]`. -/
theorem condTwoFourLayerPoset_eq :
    CondTwoFourLayerPoset =
      ![AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2], AntichainPoset (Fin 2)] := by
  funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

/-- Layerwise `PartialOrder` instance on `CondTwoFourLayerPoset`. -/
instance instPartialOrderCondTwoFourLayerPoset :
    ∀ i : Fin 4, PartialOrder (CondTwoFourLayerPoset i)
  | ⟨0, _⟩ => inferInstanceAs (PartialOrder (AntichainPoset (Fin 2)))
  | ⟨1, _⟩ => inferInstanceAs (PartialOrder (Fin 1))
  | ⟨2, _⟩ => inferInstanceAs (PartialOrder (ChainUnionPoset ![3, 2]))
  | ⟨3, _⟩ => inferInstanceAs (PartialOrder (AntichainPoset (Fin 2)))

/-- Layerwise `Finite` instance on `CondTwoFourLayerPoset`. -/
instance instFiniteCondTwoFourLayerPoset :
    ∀ i : Fin 4, Finite (CondTwoFourLayerPoset i)
  | ⟨0, _⟩ => inferInstanceAs (Finite (AntichainPoset (Fin 2)))
  | ⟨1, _⟩ => inferInstanceAs (Finite (Fin 1))
  | ⟨2, _⟩ => inferInstanceAs (Finite (ChainUnionPoset ![3, 2]))
  | ⟨3, _⟩ => inferInstanceAs (Finite (AntichainPoset (Fin 2)))

/-- Each layer `i : Fin 4` of `CondTwoFourLayerPoset` belongs to $\mathfrak{D}_{a_i}$ for
`a = ![2, 1, 5, 2]`. -/
theorem isDisjointChainUnion_condTwoFourLayerPoset (i : Fin 4) :
    IsDisjointChainUnion (![2, 1, 5, 2] i) (CondTwoFourLayerPoset i) :=
  match i with
  | ⟨0, _⟩ => isDisjointChainUnion_antichainPoset (show 1 ≤ 2 by decide)
  | ⟨1, _⟩ => isDisjointChainUnion_one_iff.mpr ⟨inferInstance, Nat.card_fin 1⟩
  | ⟨2, _⟩ => isDisjointChainUnion_three_two
  | ⟨3, _⟩ => isDisjointChainUnion_antichainPoset (show 1 ≤ 2 by decide)

/-- The four-layer ordinal sum `Σₗ i : Fin 4, CondTwoFourLayerPoset i` has cardinality `10`. -/
theorem natCard_sigmaLex_condTwoFourLayerPoset :
    Nat.card (Σₗ i : Fin 4, CondTwoFourLayerPoset i) = 10 :=
  (natCard_sigmaLex_of_isDisjointChainUnion isDisjointChainUnion_condTwoFourLayerPoset).trans
    (by decide)

/-- The ten-element four-layer ordinal sum `Σₗ i : Fin 4, CondTwoFourLayerPoset i`
($A_2 \oplus C_1 \oplus (C_3 + C_2) \oplus A_2$) is LE-cactus. -/
theorem isLECactus_condTwoFourLayerPoset :
    IsLECactus (Σₗ i : Fin 4, CondTwoFourLayerPoset i) := by
  rw [isLECactus_sigmaLex_iff isDisjointChainUnion_condTwoFourLayerPoset]
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact isCactusCompatible_two _ _
  | 1, _ => exact isCactusCompatible_one _ _
  | 2, _ =>
    have hp : ∑ r ∈ Finset.Iio (2 : Fin 4), (![2, 1, 5, 2] r) = 3 := by decide
    have hq : ∑ r ∈ Finset.Ioi (2 : Fin 4), (![2, 1, 5, 2] r) = 2 := by decide
    change IsCactusCompatible (∑ r ∈ Finset.Iio (2 : Fin 4), (![2, 1, 5, 2] r)) 5
      (∑ r ∈ Finset.Ioi (2 : Fin 4), (![2, 1, 5, 2] r))
    rw [hp, hq, isCactusCompatible_iff_of_eq_sub_four (by decide) (by decide),
      posMod_of_mem_Icc (m := 2) (by decide) (by decide)]
    decide
  | 3, _ => exact isCactusCompatible_two _ _

/-- Fifteen-element five-layer poset family
`![AntichainPoset (Fin 2), AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2],
  ChainUnionPoset ![2, 2, 1]]` (layer sizes `![2, 2, 1, 5, 5]`), simultaneously exercising the
`p = q + n - r` (`r = 5 > 4`, `posMod 5 5 = 5 > 4`) condition at `i = 3` and the `q + n - 4 < p`
condition at `i = 4`. -/
def CondThreeFiveLayerPoset : Fin 5 → Type
  | ⟨0, _⟩ => AntichainPoset (Fin 2)
  | ⟨1, _⟩ => AntichainPoset (Fin 2)
  | ⟨2, _⟩ => Fin 1
  | ⟨3, _⟩ => ChainUnionPoset ![3, 2]
  | ⟨4, _⟩ => ChainUnionPoset ![2, 2, 1]

/-- `CondThreeFiveLayerPoset` agrees with
`![AntichainPoset (Fin 2), AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2],
  ChainUnionPoset ![2, 2, 1]]`. -/
theorem condThreeFiveLayerPoset_eq :
    CondThreeFiveLayerPoset =
      ![AntichainPoset (Fin 2), AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2],
        ChainUnionPoset ![2, 2, 1]] := by
  funext ⟨k, hk⟩
  match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl

/-- Layerwise `PartialOrder` instance on `CondThreeFiveLayerPoset`. -/
instance instPartialOrderCondThreeFiveLayerPoset :
    ∀ i : Fin 5, PartialOrder (CondThreeFiveLayerPoset i)
  | ⟨0, _⟩ => inferInstanceAs (PartialOrder (AntichainPoset (Fin 2)))
  | ⟨1, _⟩ => inferInstanceAs (PartialOrder (AntichainPoset (Fin 2)))
  | ⟨2, _⟩ => inferInstanceAs (PartialOrder (Fin 1))
  | ⟨3, _⟩ => inferInstanceAs (PartialOrder (ChainUnionPoset ![3, 2]))
  | ⟨4, _⟩ => inferInstanceAs (PartialOrder (ChainUnionPoset ![2, 2, 1]))

/-- Layerwise `Finite` instance on `CondThreeFiveLayerPoset`. -/
instance instFiniteCondThreeFiveLayerPoset :
    ∀ i : Fin 5, Finite (CondThreeFiveLayerPoset i)
  | ⟨0, _⟩ => inferInstanceAs (Finite (AntichainPoset (Fin 2)))
  | ⟨1, _⟩ => inferInstanceAs (Finite (AntichainPoset (Fin 2)))
  | ⟨2, _⟩ => inferInstanceAs (Finite (Fin 1))
  | ⟨3, _⟩ => inferInstanceAs (Finite (ChainUnionPoset ![3, 2]))
  | ⟨4, _⟩ => inferInstanceAs (Finite (ChainUnionPoset ![2, 2, 1]))

/-- Each layer `i : Fin 5` of `CondThreeFiveLayerPoset` belongs to $\mathfrak{D}_{a_i}$ for
`a = ![2, 2, 1, 5, 5]`. -/
theorem isDisjointChainUnion_condThreeFiveLayerPoset (i : Fin 5) :
    IsDisjointChainUnion (![2, 2, 1, 5, 5] i) (CondThreeFiveLayerPoset i) :=
  match i with
  | ⟨0, _⟩ => isDisjointChainUnion_antichainPoset (show 1 ≤ 2 by decide)
  | ⟨1, _⟩ => isDisjointChainUnion_antichainPoset (show 1 ≤ 2 by decide)
  | ⟨2, _⟩ => isDisjointChainUnion_one_iff.mpr ⟨inferInstance, Nat.card_fin 1⟩
  | ⟨3, _⟩ => isDisjointChainUnion_three_two
  | ⟨4, _⟩ => isDisjointChainUnion_two_two_one

/-- The five-layer ordinal sum `Σₗ i : Fin 5, CondThreeFiveLayerPoset i` has cardinality `15`. -/
theorem natCard_sigmaLex_condThreeFiveLayerPoset :
    Nat.card (Σₗ i : Fin 5, CondThreeFiveLayerPoset i) = 15 :=
  (natCard_sigmaLex_of_isDisjointChainUnion isDisjointChainUnion_condThreeFiveLayerPoset).trans
    (by decide)

/-- The fifteen-element five-layer ordinal sum `Σₗ i : Fin 5, CondThreeFiveLayerPoset i`
($A_2 \oplus A_2 \oplus C_1 \oplus (C_3 + C_2) \oplus (C_2 + C_2 + C_1)$) is LE-cactus. -/
theorem isLECactus_condThreeFiveLayerPoset :
    IsLECactus (Σₗ i : Fin 5, CondThreeFiveLayerPoset i) := by
  rw [isLECactus_sigmaLex_iff isDisjointChainUnion_condThreeFiveLayerPoset]
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact isCactusCompatible_two _ _
  | 1, _ => exact isCactusCompatible_two _ _
  | 2, _ => exact isCactusCompatible_one _ _
  | 3, _ =>
    have hp : ∑ r ∈ Finset.Iio (3 : Fin 5), (![2, 2, 1, 5, 5] r) = 5 := by decide
    have hq : ∑ r ∈ Finset.Ioi (3 : Fin 5), (![2, 2, 1, 5, 5] r) = 5 := by decide
    change IsCactusCompatible (∑ r ∈ Finset.Iio (3 : Fin 5), (![2, 2, 1, 5, 5] r)) 5
      (∑ r ∈ Finset.Ioi (3 : Fin 5), (![2, 2, 1, 5, 5] r))
    rw [hp, hq, isCactusCompatible_iff_of_eq_sub_gt_four (r := 5) (by decide) (by decide)
      (by decide), posMod_of_mem_Icc (m := 5) (by decide) le_rfl]
    decide
  | 4, _ =>
    have hp : ∑ r ∈ Finset.Iio (4 : Fin 5), (![2, 2, 1, 5, 5] r) = 10 := by decide
    have hq : ∑ r ∈ Finset.Ioi (4 : Fin 5), (![2, 2, 1, 5, 5] r) = 0 := by decide
    change IsCactusCompatible (∑ r ∈ Finset.Iio (4 : Fin 5), (![2, 2, 1, 5, 5] r)) 5
      (∑ r ∈ Finset.Ioi (4 : Fin 5), (![2, 2, 1, 5, 5] r))
    rw [hp, hq]; exact isCactusCompatible_of_gt (by decide)

/-- Eleven-element four-layer poset family
`![AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2], ChainUnionPoset ![2, 1]]` (layer sizes
`![2, 1, 5, 3]`), failing cactus-compatibility at `i = 2` (`(p, n, q) = (3, 5, 3)`, `r = 5`,
`posMod 3 5 = 3 ≤ 4`). -/
def NonCactusFourLayerPoset : Fin 4 → Type
  | ⟨0, _⟩ => AntichainPoset (Fin 2)
  | ⟨1, _⟩ => Fin 1
  | ⟨2, _⟩ => ChainUnionPoset ![3, 2]
  | ⟨3, _⟩ => ChainUnionPoset ![2, 1]

/-- `NonCactusFourLayerPoset` agrees with
`![AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2], ChainUnionPoset ![2, 1]]`. -/
theorem nonCactusFourLayerPoset_eq :
    NonCactusFourLayerPoset =
      ![AntichainPoset (Fin 2), Fin 1, ChainUnionPoset ![3, 2], ChainUnionPoset ![2, 1]] := by
  funext ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

/-- Layerwise `PartialOrder` instance on `NonCactusFourLayerPoset`. -/
instance instPartialOrderNonCactusFourLayerPoset :
    ∀ i : Fin 4, PartialOrder (NonCactusFourLayerPoset i)
  | ⟨0, _⟩ => inferInstanceAs (PartialOrder (AntichainPoset (Fin 2)))
  | ⟨1, _⟩ => inferInstanceAs (PartialOrder (Fin 1))
  | ⟨2, _⟩ => inferInstanceAs (PartialOrder (ChainUnionPoset ![3, 2]))
  | ⟨3, _⟩ => inferInstanceAs (PartialOrder (ChainUnionPoset ![2, 1]))

/-- Layerwise `Finite` instance on `NonCactusFourLayerPoset`. -/
instance instFiniteNonCactusFourLayerPoset :
    ∀ i : Fin 4, Finite (NonCactusFourLayerPoset i)
  | ⟨0, _⟩ => inferInstanceAs (Finite (AntichainPoset (Fin 2)))
  | ⟨1, _⟩ => inferInstanceAs (Finite (Fin 1))
  | ⟨2, _⟩ => inferInstanceAs (Finite (ChainUnionPoset ![3, 2]))
  | ⟨3, _⟩ => inferInstanceAs (Finite (ChainUnionPoset ![2, 1]))

/-- Each layer `i : Fin 4` of `NonCactusFourLayerPoset` belongs to $\mathfrak{D}_{a_i}$ for
`a = ![2, 1, 5, 3]`. -/
theorem isDisjointChainUnion_nonCactusFourLayerPoset (i : Fin 4) :
    IsDisjointChainUnion (![2, 1, 5, 3] i) (NonCactusFourLayerPoset i) :=
  match i with
  | ⟨0, _⟩ => isDisjointChainUnion_antichainPoset (show 1 ≤ 2 by decide)
  | ⟨1, _⟩ => isDisjointChainUnion_one_iff.mpr ⟨inferInstance, Nat.card_fin 1⟩
  | ⟨2, _⟩ => isDisjointChainUnion_three_two
  | ⟨3, _⟩ => isDisjointChainUnion_two_one

/-- The four-layer ordinal sum `Σₗ i : Fin 4, NonCactusFourLayerPoset i` has cardinality `11`. -/
theorem natCard_sigmaLex_nonCactusFourLayerPoset :
    Nat.card (Σₗ i : Fin 4, NonCactusFourLayerPoset i) = 11 :=
  (natCard_sigmaLex_of_isDisjointChainUnion isDisjointChainUnion_nonCactusFourLayerPoset).trans
    (by decide)

/-- The eleven-element four-layer ordinal sum `Σₗ i : Fin 4, NonCactusFourLayerPoset i`
($A_2 \oplus C_1 \oplus (C_3 + C_2) \oplus (C_2 + C_1)$, layer sizes `![2, 1, 5, 3]`) is not
LE-cactus, failing at layer `i = 2` where `(p, n, q) = (3, 5, 3)` has `r = 5` and
`posMod 3 5 = 3 ≤ 4`. -/
theorem not_isLECactus_nonCactusFourLayerPoset :
    ¬ IsLECactus (Σₗ i : Fin 4, NonCactusFourLayerPoset i) := by
  rw [isLECactus_sigmaLex_iff isDisjointChainUnion_nonCactusFourLayerPoset]
  intro hall
  have h2 := hall 2
  have hp : ∑ r ∈ Finset.Iio (2 : Fin 4), (![2, 1, 5, 3] r) = 3 := by decide
  have hq : ∑ r ∈ Finset.Ioi (2 : Fin 4), (![2, 1, 5, 3] r) = 3 := by decide
  change IsCactusCompatible (∑ r ∈ Finset.Iio (2 : Fin 4), (![2, 1, 5, 3] r)) 5
    (∑ r ∈ Finset.Ioi (2 : Fin 4), (![2, 1, 5, 3] r)) at h2
  rw [hp, hq, isCactusCompatible_iff_of_eq_sub_gt_four (r := 5) (by decide) (by decide)
    (by decide), posMod_of_mem_Icc (m := 3) (by decide) (by decide)] at h2
  exact absurd h2 (by decide)

end Benchmarks

end Papers.arxiv_2308_07240
