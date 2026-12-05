module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Arseny M. Shur, Stefan
   Zorcic, "Power-free complementary binary morphisms", arXiv:2310.15064,
   https://arxiv.org/abs/2310.15064v3, DOI: https://doi.org/10.1016/j.jcta.2024.105910. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Combinatorics.Words.Pseudoperiodic
public import PaperLib.Combinatorics.Words.UniformMorphism
public import PaperLib.ModelTheory.Buchi.Definability

/-!
# Shared Definitions for "Power-free Complementary Binary Morphisms"

This module defines the paper-specific objects and notation inside
`namespace Papers.arxiv_2310_15064`, built directly on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:
- `ExtReal` ($\hat{\mathbb{R}}$, real numbers with `r⁺` partners) and `ExtReal.ceil`;
- `critExp` (critical exponent on `List β`) and `IsExtPowerFreeWord` / `IsExtPowerFreeInf`;
- `IsUniformMorphism`, `IsComplementary`, `IsExtPowerFreeMorphism`, `IsCubefreeMorphism`;
- the Thue–Morse morphism `tmMorph` ($\mu$), swap `thetaMorph` ($\theta$), truncated Thue–Morse
  morphisms `truncTM` ($h_k$), clipped Thue–Morse morphisms `clipTM` ($f_{\ell,k}$) and
  `clipFactorMorph` ($f_v$), the 12-uniform morphism `gMorph` ($g$), the 3-uniform morphisms
  `rhoMorph` ($\rho$) and `psiMorph` ($\psi$);
- the automatic sequences `xSeq` ($\mathbf{x}$) and `ySeq` ($\mathbf{y}$), their associated
  morphisms `fSeqMorph` ($f_k$) and `gSeqMorph` ($g_k$), the 4-state DFA `hc3DFA` ($\mathcal{A}$),
  and the minimal 2-automatic DFAOs `xDFAO` and `yDFAO`.
-/

public section

namespace Papers.arxiv_2310_15064

/-! ### 1. Extended Reals $\hat{\mathbb{R}}$ -/

/-- Extended reals $\hat{\mathbb{R}}$ adjoining an immediate successor `r⁺` to each real `r : ℝ`.
-/
inductive ExtReal : Type
  | ofReal (r : ℝ)
  | plus (r : ℝ)

namespace ExtReal

/-- Canonical embedding into the lexicographic order on `ℝ ×ₗ Bool`. -/
@[expose] def toLex : ExtReal → ℝ ×ₗ Bool
  | ofReal r => _root_.toLex (r, false)
  | plus r => _root_.toLex (r, true)

lemma toLex_injective : Function.Injective toLex := by
  intro a b h
  have h' := congrArg ofLex h
  cases a <;> cases b <;> simp only [toLex, ofLex_toLex, Prod.mk.injEq] at h'
  · exact congrArg ofReal h'.1
  · exact absurd h'.2 Bool.noConfusion
  · exact absurd h'.2 Bool.noConfusion
  · exact congrArg plus h'.1

noncomputable instance instLinearOrder : LinearOrder ExtReal :=
  LinearOrder.lift' toLex toLex_injective

/-- Coercion `ℝ → ExtReal` (`ofReal`). -/
scoped instance instCoeReal : Coe ℝ ExtReal := ⟨ofReal⟩

/-- Partner `r⁺` immediately following `r : ℝ` in `ExtReal`. -/
scoped postfix:max "⁺" => plus

lemma le_iff_toLex {x y : ExtReal} : x ≤ y ↔ x.toLex ≤ y.toLex := Iff.rfl
lemma lt_iff_toLex {x y : ExtReal} : x < y ↔ x.toLex < y.toLex := Iff.rfl

@[simp] lemma ofReal_lt_plus (r : ℝ) : ofReal r < plus r := by
  simp [lt_iff_toLex, toLex, Prod.Lex.toLex_lt_toLex]

@[simp] lemma ofReal_lt_ofReal {r s : ℝ} : ofReal r < ofReal s ↔ r < s := by
  simp [lt_iff_toLex, toLex, Prod.Lex.toLex_lt_toLex]

@[simp] lemma ofReal_le_ofReal {r s : ℝ} : ofReal r ≤ ofReal s ↔ r ≤ s := by
  rw [le_iff_lt_or_eq, ofReal_lt_ofReal]
  simp only [ofReal.injEq, le_iff_lt_or_eq]

@[simp] lemma plus_lt_ofReal {r s : ℝ} : plus r < ofReal s ↔ r < s := by
  simp [lt_iff_toLex, toLex, Prod.Lex.toLex_lt_toLex]

@[simp] lemma plus_le_ofReal {r s : ℝ} : plus r ≤ ofReal s ↔ r < s := by
  simp [le_iff_toLex, toLex, Prod.Lex.toLex_le_toLex]

@[simp] lemma ofReal_lt_plus_iff {r s : ℝ} : ofReal r < plus s ↔ r ≤ s := by
  simp [lt_iff_toLex, toLex, Prod.Lex.toLex_lt_toLex, le_iff_lt_or_eq]

@[simp] lemma ofReal_le_plus_iff {r s : ℝ} : ofReal r ≤ plus s ↔ r ≤ s := by
  rw [le_iff_lt_or_eq, ofReal_lt_plus_iff]
  exact ⟨fun h ↦ h.elim id (fun hc ↦ ExtReal.noConfusion hc), Or.inl⟩

@[simp] lemma plus_lt_plus {r s : ℝ} : plus r < plus s ↔ r < s := by
  simp [lt_iff_toLex, toLex, Prod.Lex.toLex_lt_toLex]

@[simp] lemma plus_le_plus {r s : ℝ} : plus r ≤ plus s ↔ r ≤ s := by
  rw [le_iff_lt_or_eq, plus_lt_plus]
  simp only [plus.injEq, le_iff_lt_or_eq]

/-- Extended ceiling: `⌈α⁺⌉ = ⌈α⌉` for `α ∈ ℝ`. -/
@[expose] noncomputable def ceil : ExtReal → ℤ
  | ofReal r => ⌈r⌉
  | plus r => ⌈r⌉

@[simp] lemma ceil_ofReal (r : ℝ) : ceil (ofReal r) = ⌈r⌉ := rfl
@[simp] lemma ceil_plus (r : ℝ) : ceil (plus r) = ⌈r⌉ := rfl

lemma ceil_le_of_lt_natCast {α : ExtReal} {x : ℕ} (hx : α < ofReal (x : ℝ)) :
    ceil α ≤ (x : ℤ) := by
  cases α with
  | ofReal r =>
    simp only [ceil_ofReal, ofReal_lt_ofReal] at hx ⊢
    exact Int.ceil_le.mpr (by exact_mod_cast hx.le)
  | plus r =>
    simp only [ceil_plus, plus_lt_ofReal] at hx ⊢
    exact Int.ceil_le.mpr (by exact_mod_cast hx.le)

lemma coe_le_ceil (α : ExtReal) :
    match α with
    | ofReal r => r ≤ (ceil α : ℝ)
    | plus r => r ≤ (ceil α : ℝ) := by
  cases α <;> exact Int.le_ceil _

end ExtReal

/-! ### 2. Critical Exponent and $\alpha$-Free Words -/

section CriticalExponent

variable {β : Type*}

/-- The critical exponent `ce(w)` of a finite word `w : List β`, defined as the supremum of
`|u| / p` over all nonempty factors `u` of `w` with bounded period `p`. Totalized to `0` for
`w = []`. -/
@[expose] noncomputable def critExp (w : List β) : ℝ :=
  sSup { r : ℝ | ∃ (u : List β) (p : ℕ), u <:+: w ∧ List.HasBoundedPeriod u p ∧
    r = (u.length : ℝ) / (p : ℝ) }

lemma critExp_def (w : List β) :
    critExp w = sSup { r : ℝ | ∃ (u : List β) (p : ℕ), u <:+: w ∧ List.HasBoundedPeriod u p ∧
      r = (u.length : ℝ) / (p : ℝ) } := rfl

@[simp] lemma critExp_nil : critExp ([] : List β) = 0 := by
  rw [critExp_def]
  have h : { r : ℝ | ∃ (u : List β) (p : ℕ), u <:+: ([] : List β) ∧
      List.HasBoundedPeriod u p ∧ r = (u.length : ℝ) / (p : ℝ) } = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, List.infix_nil, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, p, rfl, hp, _⟩
    exact List.not_hasBoundedPeriod_nil p hp
  rw [h, Real.sSup_empty]

private lemma critExp_bddAbove (w : List β) :
    BddAbove { r : ℝ | ∃ (u : List β) (p : ℕ), u <:+: w ∧ List.HasBoundedPeriod u p ∧
      r = (u.length : ℝ) / (p : ℝ) } := by
  refine ⟨(w.length : ℝ), ?_⟩
  rintro r ⟨u, p, hu, hp, rfl⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have huw : (u.length : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hu.length_le
  exact (div_le_self (by positivity) hp1).trans huw

lemma critExp_le_of_forall {w : List β} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : List β, u <:+: w → ∀ p : ℕ, List.HasBoundedPeriod u p →
      (u.length : ℝ) / (p : ℝ) ≤ B) :
    critExp w ≤ B := by
  rw [critExp_def]
  exact Real.sSup_le (fun r ⟨u, p, hu, hp, hr⟩ ↦ hr ▸ h u hu p hp) hB

lemma le_critExp_of_hasBoundedPeriod {w u : List β} {p : ℕ}
    (hu : u <:+: w) (hp : List.HasBoundedPeriod u p) :
    (u.length : ℝ) / (p : ℝ) ≤ critExp w :=
  le_csSup (critExp_bddAbove w) ⟨u, p, hu, hp, rfl⟩

lemma one_le_critExp_of_ne_nil {w : List β} (hw : w ≠ []) : 1 ≤ critExp w := by
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  have hper := List.hasBoundedPeriod_length hlen
  have hle := le_critExp_of_hasBoundedPeriod (List.infix_refl w) hper
  rwa [div_self (Nat.cast_ne_zero.mpr hlen.ne')] at hle

/-- A nonempty word `w` attains `critExp w = |u| / p` for some factor `u` and bounded period `p`.
-/
theorem exists_factor_critExp {w : List β} (hw : w ≠ []) :
    ∃ (u : List β) (p : ℕ), u <:+: w ∧ List.HasBoundedPeriod u p ∧
      critExp w = (u.length : ℝ) / (p : ℝ) := by
  classical
  let S : Finset ℝ := (w.tails.flatMap List.inits).toFinset.biUnion fun u ↦
    ((Finset.Icc 1 u.length).filter (fun p ↦ u.HasBoundedPeriod p)).image
      (fun (p : ℕ) ↦ (u.length : ℝ) / (p : ℝ))
  have hset : { r : ℝ | ∃ (u : List β) (p : ℕ), u <:+: w ∧ List.HasBoundedPeriod u p ∧
      r = (u.length : ℝ) / (p : ℝ) } = (S : Set ℝ) := by
    ext r
    simp only [S, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset, List.mem_flatMap,
      Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, p, hu, hp, rfl⟩
      obtain ⟨t, ht, hut⟩ := List.infix_iff_mem_tails_inits.mp hu
      exact ⟨u, ⟨t, ht, hut⟩, p, ⟨⟨hp.pos, hp.le_length⟩, hp⟩, rfl⟩
    · rintro ⟨u, ⟨t, ht, hut⟩, p, ⟨_, hp⟩, rfl⟩
      exact ⟨u, p, List.infix_iff_mem_tails_inits.mpr ⟨t, ht, hut⟩, hp, rfl⟩
  have hne : S.Nonempty := by
    have hmem : (1 : ℝ) ∈ (S : Set ℝ) := by
      rw [← hset]
      have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
      exact ⟨w, w.length, List.infix_refl w, List.hasBoundedPeriod_length hlen,
        (div_self (Nat.cast_ne_zero.mpr hlen.ne')).symm⟩
    exact ⟨1, hmem⟩
  have hmax : S.max' hne ∈ (S : Set ℝ) := Finset.max'_mem S hne
  have hsSup : critExp w = S.max' hne := by
    rw [critExp_def, hset]
    exact le_antisymm
      (csSup_le hne fun r hr ↦ Finset.le_max' S r hr)
      (le_csSup (Finset.bddAbove S) (Finset.max'_mem S hne))
  rw [← hset] at hmax
  rcases hmax with ⟨u, p, hu, hp, hr⟩
  exact ⟨u, p, hu, hp, hsSup.trans hr⟩

/-- An `α`-free word for `α ∈ ExtReal`: `List.IsPowerFreeWord r` if `α = ofReal r`, and
`List.IsStrictPowerFreeWord r` if `α = r⁺`. -/
@[expose] def IsExtPowerFreeWord (α : ExtReal) (w : List β) : Prop :=
  match α with
  | .ofReal r => List.IsPowerFreeWord r w
  | .plus r => List.IsStrictPowerFreeWord r w

lemma isExtPowerFreeWord_ofReal (r : ℝ) (w : List β) :
    IsExtPowerFreeWord (ExtReal.ofReal r) w = List.IsPowerFreeWord r w := rfl

lemma isExtPowerFreeWord_plus (r : ℝ) (w : List β) :
    IsExtPowerFreeWord (ExtReal.plus r) w = List.IsStrictPowerFreeWord r w := rfl

@[simp] lemma isExtPowerFreeWord_ofReal_iff {r : ℝ} {w : List β} :
    IsExtPowerFreeWord (ExtReal.ofReal r) w ↔ List.IsPowerFreeWord r w := Iff.rfl

@[simp] lemma isExtPowerFreeWord_plus_iff {r : ℝ} {w : List β} :
    IsExtPowerFreeWord (ExtReal.plus r) w ↔ List.IsStrictPowerFreeWord r w := Iff.rfl

lemma isExtPowerFreeWord_nil {α : ExtReal} : IsExtPowerFreeWord α ([] : List β) := by
  cases α with
  | ofReal r => exact List.isPowerFreeWord_nil r
  | plus r => exact List.isStrictPowerFreeWord_nil r

lemma isExtPowerFreeWord_singleton {α : ExtReal} (hα : ExtReal.ofReal 1 < α) (a : β) :
    IsExtPowerFreeWord α [a] := by
  cases α with
  | ofReal r =>
    simp only [ExtReal.ofReal_lt_ofReal] at hα
    exact List.isPowerFreeWord_singleton hα a
  | plus r =>
    simp only [ExtReal.ofReal_lt_plus_iff] at hα
    exact List.isStrictPowerFreeWord_singleton hα a

lemma IsExtPowerFreeWord.of_infix {α : ExtReal} {u w : List β}
    (hw : IsExtPowerFreeWord α w) (h : u <:+: w) : IsExtPowerFreeWord α u := by
  cases α with
  | ofReal r => exact List.IsPowerFreeWord.of_infix hw h
  | plus r => exact List.IsStrictPowerFreeWord.of_infix hw h

lemma IsExtPowerFreeWord.mono {α₁ α₂ : ExtReal} (hα : α₁ ≤ α₂) {w : List β}
    (hw : IsExtPowerFreeWord α₁ w) : IsExtPowerFreeWord α₂ w := by
  cases α₁ with
  | ofReal r₁ =>
    cases α₂ with
    | ofReal r₂ =>
      exact List.IsPowerFreeWord.mono (ExtReal.ofReal_le_ofReal.mp hα) hw
    | plus r₂ =>
      exact (List.IsPowerFreeWord.mono
        (ExtReal.ofReal_le_plus_iff.mp hα) hw).isStrictPowerFreeWord
  | plus r₁ =>
    cases α₂ with
    | ofReal r₂ =>
      exact List.IsStrictPowerFreeWord.isPowerFreeWord_of_lt
        (ExtReal.plus_le_ofReal.mp hα) hw
    | plus r₂ =>
      exact List.IsStrictPowerFreeWord.mono (ExtReal.plus_le_plus.mp hα) hw

lemma isExtPowerFreeWord_reverse_iff {α : ExtReal} {w : List β} :
    IsExtPowerFreeWord α w.reverse ↔ IsExtPowerFreeWord α w := by
  cases α with
  | ofReal r => exact List.isPowerFreeWord_reverse_iff
  | plus r => exact List.isStrictPowerFreeWord_reverse_iff

lemma isExtPowerFreeWord_map_iff_of_injective {γ : Type*} {f : β → γ}
    (hf : Function.Injective f) {α : ExtReal} {w : List β} :
    IsExtPowerFreeWord α (w.map f) ↔ IsExtPowerFreeWord α w := by
  cases α with
  | ofReal r => exact List.isPowerFreeWord_map_iff_of_injective hf
  | plus r => exact List.isStrictPowerFreeWord_map_iff_of_injective hf

lemma isExtPowerFreeWord_bitCompl_iff {α : ExtReal} {w : List Bool} :
    IsExtPowerFreeWord α w.bitCompl ↔ IsExtPowerFreeWord α w :=
  isExtPowerFreeWord_map_iff_of_injective Bool.involutive_not.injective

/-- Characterization of `IsExtPowerFreeWord` via `critExp`: for `α > 1`, `w` is `α`-free iff
`critExp w < α` in `ExtReal`. -/
theorem isExtPowerFreeWord_iff_critExp_lt {α : ExtReal} (hα : ExtReal.ofReal 1 < α)
    {w : List β} :
    IsExtPowerFreeWord α w ↔ ExtReal.ofReal (critExp w) < α := by
  rcases eq_or_ne w [] with rfl | hw
  · simp only [isExtPowerFreeWord_nil, critExp_nil, true_iff]
    exact lt_trans (by simp) hα
  cases α with
  | ofReal r =>
    simp only [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod,
      ExtReal.ofReal_lt_ofReal]
    constructor
    · intro h
      obtain ⟨u, p, hu, hp, heq⟩ := exists_factor_critExp hw
      rw [heq]; exact lt_of_not_ge (h u hu p hp)
    · intro h u hu p hp
      exact not_le_of_gt (lt_of_le_of_lt (le_critExp_of_hasBoundedPeriod hu hp) h)
  | plus r =>
    simp only [isExtPowerFreeWord_plus_iff, List.isStrictPowerFreeWord_iff_hasBoundedPeriod,
      ExtReal.ofReal_lt_plus_iff]
    constructor
    · intro h
      obtain ⟨u, p, hu, hp, heq⟩ := exists_factor_critExp hw
      rw [heq]; exact le_of_not_gt (h u hu p hp)
    · intro h u hu p hp
      exact not_lt_of_ge (le_trans (le_critExp_of_hasBoundedPeriod hu hp) h)

/-- `2⁺`-freeness in `ExtReal` coincides with overlap-freeness `List.IsOverlapFreeWord`. -/
theorem isExtPowerFreeWord_two_plus_iff {w : List β} :
    IsExtPowerFreeWord (ExtReal.plus 2) w ↔ List.IsOverlapFreeWord w :=
  List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord

/-- `3`-freeness (cubefreeness) in `ExtReal` coincides with avoiding nonempty `u ++ u ++ u`. -/
theorem isExtPowerFreeWord_three_iff {w : List β} :
    IsExtPowerFreeWord (ExtReal.ofReal 3) w ↔
      ∀ u : List β, u ≠ [] → ¬ (u ++ u ++ u <:+: w) := by
  simp only [isExtPowerFreeWord_ofReal_iff, List.isPowerFreeWord_iff_hasBoundedPeriod]
  constructor
  · intro h u hu hinf
    have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
    have hper : List.HasBoundedPeriod (u ++ u ++ u) u.length := by
      rw [List.hasBoundedPeriod_iff_take_eq_drop]
      refine ⟨hpos, by simp, ?_⟩
      have hsub : (u ++ u ++ u).length - u.length = 2 * u.length := by simp; omega
      rw [hsub]
      have ht : (u ++ u ++ u).take (2 * u.length) = u ++ u := by
        rw [List.append_assoc, show 2 * u.length = (u ++ u).length by simp; omega]
        rw [← List.append_assoc, List.take_left]
      have hd : (u ++ u ++ u).drop u.length = u ++ u := by
        rw [List.append_assoc, List.drop_left]
      exact ht.trans hd.symm
    have hnot := h (u ++ u ++ u) hinf u.length hper
    apply hnot
    have hlen3 : ((u ++ u ++ u).length : ℝ) = 3 * (u.length : ℝ) := by
      simp only [List.length_append, Nat.cast_add]; ring
    rw [hlen3, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]
  · intro h u hu p hp hle
    have hppos : 0 < p := hp.pos
    have h3p : 3 * p ≤ u.length := by
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
      rw [le_div_iff₀ hp_pos_r] at hle
      exact_mod_cast (by linarith : (3 : ℝ) * (p : ℝ) ≤ (u.length : ℝ))
    let v := u.take p
    have hv_len : v.length = p := List.length_take_of_le hp.le_length
    have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (hv_len ▸ hppos)
    have htake3p : u.take (3 * p) = v ++ v ++ v := by
      have hper3 := hp.take (by omega : p ≤ 3 * p)
      have hlen3p : (u.take (3 * p)).length = 3 * p := List.length_take_of_le h3p
      have hp_take : (u.take (3 * p)).take p = v := by
        simp [v, List.take_take, Nat.min_eq_left (by omega : p ≤ 3 * p)]
      have hper_vvv : List.HasBoundedPeriod (v ++ v ++ v) p := by
        rw [List.hasBoundedPeriod_iff_take_eq_drop]
        refine ⟨hppos, by simp [hv_len], ?_⟩
        rw [show (v ++ v ++ v).length - p = 2 * p by simp [hv_len]; omega]
        have h1 : (v ++ v ++ v).take (2 * p) = v ++ v := by
          rw [show 2 * p = (v ++ v).length by simp [hv_len]; omega, List.take_left]
        have h2 : (v ++ v ++ v).drop p = v ++ v := by
          rw [List.append_assoc, ← hv_len, List.drop_left]
        exact h1.trans h2.symm
      refine List.HasBoundedPeriod.eq_of_take_eq hper3 hper_vvv
        (by simp [hlen3p, hv_len]; ring) ?_
      rw [hp_take, ← hv_len, List.append_assoc, List.take_left]
    have hinf : v ++ v ++ v <:+: w := htake3p ▸ (List.take_prefix (3 * p) u).isInfix.trans hu
    exact h v hv_ne hinf

end CriticalExponent

/-! ### 3. Morphism Predicates and Named Morphisms -/

section Morphisms

/-- A word morphism `h : WordMorphism β` is `k`-uniform if `(h.mapLetter a).length = k` for all
`a : β`. -/
@[expose] def IsUniformMorphism {β : Type*} (k : ℕ) (h : WordMorphism β) : Prop :=
  ∀ a : β, (h.mapLetter a).length = k

lemma isUniformMorphism_def {β : Type*} (k : ℕ) (h : WordMorphism β) :
    IsUniformMorphism k h = ∀ a : β, (h.mapLetter a).length = k := rfl

@[simp] lemma isUniformMorphism_iff {β : Type*} {k : ℕ} {h : WordMorphism β} :
    IsUniformMorphism k h ↔ ∀ a : β, (h.mapLetter a).length = k := Iff.rfl

lemma IsUniformMorphism.length_expand {β : Type*} {k : ℕ} {h : WordMorphism β}
    (hk : IsUniformMorphism k h) (w : List β) : (h.expand w).length = k * w.length :=
  List.length_subst_of_isUniformSubst hk w

/-- A binary word morphism `h : WordMorphism Bool` is complementary if
`h.mapLetter true = (h.mapLetter false).bitCompl`. -/
@[expose] def IsComplementary (h : WordMorphism Bool) : Prop :=
  h.mapLetter true = (h.mapLetter false).bitCompl

lemma isComplementary_def (h : WordMorphism Bool) :
    IsComplementary h = (h.mapLetter true = (h.mapLetter false).bitCompl) := rfl

@[simp] lemma isComplementary_iff {h : WordMorphism Bool} :
    IsComplementary h ↔ h.mapLetter true = (h.mapLetter false).bitCompl := Iff.rfl

lemma IsComplementary.isUniform {h : WordMorphism Bool} (hc : IsComplementary h) :
    IsUniformMorphism (h.mapLetter false).length h := by
  intro b
  rw [isComplementary_iff] at hc
  cases b
  · rfl
  · simp [hc]

/-- A word morphism `h : WordMorphism β` is `α`-free (`α ∈ ExtReal`) if it preserves `α`-freeness
of finite words. -/
@[expose] def IsExtPowerFreeMorphism {β : Type*} (α : ExtReal) (h : WordMorphism β) : Prop :=
  ∀ w : List β, IsExtPowerFreeWord α w → IsExtPowerFreeWord α (h.expand w)

lemma isExtPowerFreeMorphism_def {β : Type*} (α : ExtReal) (h : WordMorphism β) :
    IsExtPowerFreeMorphism α h =
      ∀ w : List β, IsExtPowerFreeWord α w → IsExtPowerFreeWord α (h.expand w) := rfl

@[simp] lemma isExtPowerFreeMorphism_iff {β : Type*} {α : ExtReal} {h : WordMorphism β} :
    IsExtPowerFreeMorphism α h ↔
      ∀ w : List β, IsExtPowerFreeWord α w → IsExtPowerFreeWord α (h.expand w) := Iff.rfl

lemma IsExtPowerFreeMorphism.comp {β : Type*} {α : ExtReal} {g h : WordMorphism β}
    (hg : IsExtPowerFreeMorphism α g) (hh : IsExtPowerFreeMorphism α h) :
    IsExtPowerFreeMorphism α (g.comp h) := by
  intro w hw
  rw [WordMorphism.expand_comp]
  exact hg _ (hh w hw)

lemma IsExtPowerFreeMorphism.pow {β : Type*} {α : ExtReal} {h : WordMorphism β}
    (hh : IsExtPowerFreeMorphism α h) (n : ℕ) :
    IsExtPowerFreeMorphism α (h.pow n) := by
  induction n with
  | zero => intro w hw; simpa [WordMorphism.pow_zero] using hw
  | succ n ih => rw [WordMorphism.pow_succ]; exact hh.comp ih

/-- Thue's morphism `μ : 0 ↦ 01, 1 ↦ 10`. -/
@[expose] def tmMorph : WordMorphism Bool :=
  ⟨fun b ↦ [b, !b]⟩

@[simp] lemma tmMorph_mapLetter (b : Bool) : tmMorph.mapLetter b = [b, !b] := rfl

lemma tmMorph_eq_ofUniformMorphism :
    tmMorph = WordMorphism.ofUniformMorphism TauCeti.thueMorseMorphism := by
  apply WordMorphism.ext
  funext b
  rw [tmMorph_mapLetter, WordMorphism.ofUniformMorphism_mapLetter,
    TauCeti.UniformMorphism.wordBlock_def]
  simp [List.finRange_succ, List.finRange_zero, TauCeti.thueMorseMorphism_block]

lemma expand_tmMorph_eq (w : List Bool) :
    tmMorph.expand w = TauCeti.thueMorseMorphism.expandWord w := by
  rw [tmMorph_eq_ofUniformMorphism, WordMorphism.expand_ofUniformMorphism]

lemma isUniformMorphism_tmMorph : IsUniformMorphism 2 tmMorph := fun b ↦ by cases b <;> rfl

lemma isComplementary_tmMorph : IsComplementary tmMorph := by
  rw [isComplementary_iff]; rfl

/-- The letter-swapping involution morphism `θ : 0 ↦ 1, 1 ↦ 0`. -/
@[expose] def thetaMorph : WordMorphism Bool :=
  ⟨fun b ↦ [!b]⟩

@[simp] lemma thetaMorph_mapLetter (b : Bool) : thetaMorph.mapLetter b = [!b] := rfl

lemma expand_thetaMorph (w : List Bool) : thetaMorph.expand w = w.bitCompl := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [WordMorphism.expand_cons, thetaMorph_mapLetter, ih]
    rfl

lemma isExtPowerFreeMorphism_thetaMorph (α : ExtReal) :
    IsExtPowerFreeMorphism α thetaMorph := by
  intro w hw
  rw [expand_thetaMorph, isExtPowerFreeWord_bitCompl_iff]
  exact hw

/-- Complementary morphism built from a finite binary word `v` (`f_v(0) = v`, `f_v(1) = v̄`). -/
@[expose] def clipFactorMorph (v : List Bool) : WordMorphism Bool :=
  ⟨fun b ↦ if b then v.bitCompl else v⟩

@[simp] lemma clipFactorMorph_false (v : List Bool) :
    (clipFactorMorph v).mapLetter false = v := rfl

@[simp] lemma clipFactorMorph_true (v : List Bool) :
    (clipFactorMorph v).mapLetter true = v.bitCompl := rfl

lemma isComplementary_clipFactorMorph (v : List Bool) :
    IsComplementary (clipFactorMorph v) := by
  rw [isComplementary_iff]; rfl

lemma isUniformMorphism_clipFactorMorph (v : List Bool) :
    IsUniformMorphism v.length (clipFactorMorph v) :=
  (isComplementary_clipFactorMorph v).isUniform

/-- The clipped Thue–Morse morphism `f_{ℓ,k}` (`0 ↦ t[ℓ..ℓ+k-1]`, `1 ↦ complement`). -/
@[expose] def clipTM (ℓ k : ℕ) : WordMorphism Bool :=
  clipFactorMorph (List.infSlice TauCeti.thueMorse ℓ k)

lemma clipTM_def (ℓ k : ℕ) :
    clipTM ℓ k = clipFactorMorph (List.infSlice TauCeti.thueMorse ℓ k) := rfl

/-- The truncated Thue–Morse morphism `h_k` (`0 ↦ t[0..k-1]`, `1 ↦ complement`). -/
@[expose] def truncTM (k : ℕ) : WordMorphism Bool :=
  clipFactorMorph (List.infPrefix TauCeti.thueMorse k)

lemma truncTM_eq_clipTM (k : ℕ) : truncTM k = clipTM 0 k := by
  simp [truncTM, clipTM]

lemma isComplementary_truncTM (k : ℕ) : IsComplementary (truncTM k) :=
  isComplementary_clipFactorMorph _

lemma isUniformMorphism_truncTM (k : ℕ) : IsUniformMorphism k (truncTM k) := by
  rw [truncTM_eq_clipTM, clipTM_def]
  simpa only [List.length_infSlice] using
    isUniformMorphism_clipFactorMorph (List.infSlice TauCeti.thueMorse 0 k)

/-- The 12-uniform cubefree complementary morphism `g : 0 ↦ 011001001101, 1 ↦ complement`. -/
@[expose] def gMorph : WordMorphism Bool :=
  clipFactorMorph
    [false, true, true, false, false, true, false, false, true, true, false, true]

/-- The 3-uniform cubefree morphism `ρ : 0 ↦ 001, 1 ↦ 011`. -/
@[expose] def rhoMorph : WordMorphism Bool :=
  ⟨fun b ↦ if b then [false, true, true] else [false, false, true]⟩

/-- The 3-uniform cubefree morphism `ψ : 0 ↦ 010, 1 ↦ 011`. -/
@[expose] def psiMorph : WordMorphism Bool :=
  ⟨fun b ↦ if b then [false, true, true] else [false, true, false]⟩

lemma isUniformMorphism_gMorph : IsUniformMorphism 12 gMorph := by
  simp [gMorph]

lemma isComplementary_gMorph : IsComplementary gMorph := by
  rw [isComplementary_iff]; rfl

lemma isUniformMorphism_rhoMorph : IsUniformMorphism 3 rhoMorph := fun b ↦ by cases b <;> rfl
lemma isUniformMorphism_psiMorph : IsUniformMorphism 3 psiMorph := fun b ↦ by cases b <;> rfl

end Morphisms

/-! ### 4. Section 3 Sequences and Automata -/

section AutomataAndSequences

/-- The binary sequence `x = 0 :: !t` (`x(0) = false`, `x(n+1) = !t(n)`). -/
@[expose] def xSeq (n : ℕ) : Bool :=
  if n = 0 then false else !(TauCeti.thueMorse (n - 1))

lemma xSeq_def (n : ℕ) :
    xSeq n = if n = 0 then false else !(TauCeti.thueMorse (n - 1)) := rfl

@[simp] lemma xSeq_zero : xSeq 0 = false := rfl
@[simp] lemma xSeq_succ (n : ℕ) : xSeq (n + 1) = !(TauCeti.thueMorse n) := rfl

/-- The binary sequence `y` (OEIS A059448 shifted) where `y(n)` is the parity of nonleading `0`s
in the binary representation of `n + 1`. -/
@[expose] def ySeq (n : ℕ) : Bool :=
  decide (((Nat.digits 2 (n + 1)).dropLast.count 0) % 2 = 1)

lemma ySeq_def (n : ℕ) :
    ySeq n = decide (((Nat.digits 2 (n + 1)).dropLast.count 0) % 2 = 1) := rfl

/-- Morphism `f_k` based on length-`k` prefixes of `xSeq`. -/
@[expose] def fSeqMorph (k : ℕ) : WordMorphism Bool :=
  clipFactorMorph (List.infPrefix xSeq k)

lemma fSeqMorph_def (k : ℕ) : fSeqMorph k = clipFactorMorph (List.infPrefix xSeq k) := rfl

@[simp] lemma fSeqMorph_mapLetter_false (k : ℕ) :
    (fSeqMorph k).mapLetter false = List.infPrefix xSeq k := rfl

@[simp] lemma fSeqMorph_mapLetter_true (k : ℕ) :
    (fSeqMorph k).mapLetter true = (List.infPrefix xSeq k).bitCompl := rfl

lemma isComplementary_fSeqMorph (k : ℕ) : IsComplementary (fSeqMorph k) :=
  isComplementary_clipFactorMorph _

lemma isUniformMorphism_fSeqMorph (k : ℕ) : IsUniformMorphism k (fSeqMorph k) := by
  simp [fSeqMorph, List.length_infPrefix]

/-- Morphism `g_k` based on length-`k` prefixes of `ySeq`. -/
@[expose] def gSeqMorph (k : ℕ) : WordMorphism Bool :=
  clipFactorMorph (List.infPrefix ySeq k)

lemma gSeqMorph_def (k : ℕ) : gSeqMorph k = clipFactorMorph (List.infPrefix ySeq k) := rfl

@[simp] lemma gSeqMorph_mapLetter_false (k : ℕ) :
    (gSeqMorph k).mapLetter false = List.infPrefix ySeq k := rfl

@[simp] lemma gSeqMorph_mapLetter_true (k : ℕ) :
    (gSeqMorph k).mapLetter true = (List.infPrefix ySeq k).bitCompl := rfl

lemma isComplementary_gSeqMorph (k : ℕ) : IsComplementary (gSeqMorph k) :=
  isComplementary_clipFactorMorph _

lemma isUniformMorphism_gSeqMorph (k : ℕ) : IsUniformMorphism k (gSeqMorph k) := by
  simp [gSeqMorph, List.length_infPrefix]

/-- The MSB-first base-2 digit word of `k` over `Bool` (`0 ↦ []`). -/
@[expose] def msdBits (k : ℕ) : List Bool :=
  (Nat.digits 2 k).reverse.map (fun d ↦ decide (d = 1))

lemma msdBits_def (k : ℕ) :
    msdBits k = (Nat.digits 2 k).reverse.map (fun d ↦ decide (d = 1)) := rfl

/-- The 4-state DFA $\mathcal{A}$ accepting `msdBits k` iff `h_{k+1}` is cubefree.
States `0..3` correspond to prefixes `""`, `"1"`, `"10"`, `"101"`. -/
@[expose] def hc3DFA : DFA Bool (Fin 4) where
  step q a :=
    match q, a with
    | 0, false => 0
    | 0, true => 1
    | 1, false => 2
    | 1, true => 1
    | 2, false => 1
    | 2, true => 3
    | 3, false => 2
    | 3, true => 3
  start := 0
  accept := {0, 1}

@[simp] lemma hc3DFA_start : hc3DFA.start = 0 := rfl
lemma hc3DFA_accept : hc3DFA.accept = {0, 1} := rfl
@[simp] lemma hc3DFA_mem_accept_iff (q : Fin 4) : q ∈ hc3DFA.accept ↔ q = 0 ∨ q = 1 := by
  simp [hc3DFA]
@[simp] lemma hc3DFA_step_zero_false : hc3DFA.step 0 false = 0 := rfl
@[simp] lemma hc3DFA_step_zero_true : hc3DFA.step 0 true = 1 := rfl
@[simp] lemma hc3DFA_step_one_false : hc3DFA.step 1 false = 2 := rfl
@[simp] lemma hc3DFA_step_one_true : hc3DFA.step 1 true = 1 := rfl
@[simp] lemma hc3DFA_step_two_false : hc3DFA.step 2 false = 1 := rfl
@[simp] lemma hc3DFA_step_two_true : hc3DFA.step 2 true = 3 := rfl
@[simp] lemma hc3DFA_step_three_false : hc3DFA.step 3 false = 2 := rfl
@[simp] lemma hc3DFA_step_three_true : hc3DFA.step 3 true = 3 := rfl

lemma hc3DFA_step (q : Fin 4) (a : Bool) :
    hc3DFA.step q a =
      match q, a with
      | 0, false => 0
      | 0, true => 1
      | 1, false => 2
      | 1, true => 1
      | 2, false => 1
      | 2, true => 3
      | 3, false => 2
      | 3, true => 3 := rfl

/-- Minimal 4-state LSB-first DFAO generating `xSeq`. -/
@[expose] def xDFAO : TauCeti.DFAO (Fin 2) (Fin 4) Bool where
  step q d :=
    match q, d with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 0
    | 1, 1 => 3
    | 2, 0 => 2
    | 2, 1 => 3
    | 3, 0 => 3
    | 3, 1 => 2
  start := 0
  output
    | 0 => false
    | 1 => false
    | 2 => true
    | 3 => false

@[simp] lemma xDFAO_start : xDFAO.start = 0 := rfl
@[simp] lemma xDFAO_step_zero_zero : xDFAO.step 0 0 = 1 := rfl
@[simp] lemma xDFAO_step_zero_one : xDFAO.step 0 1 = 2 := rfl
@[simp] lemma xDFAO_step_one_zero : xDFAO.step 1 0 = 0 := rfl
@[simp] lemma xDFAO_step_one_one : xDFAO.step 1 1 = 3 := rfl
@[simp] lemma xDFAO_step_two_zero : xDFAO.step 2 0 = 2 := rfl
@[simp] lemma xDFAO_step_two_one : xDFAO.step 2 1 = 3 := rfl
@[simp] lemma xDFAO_step_three_zero : xDFAO.step 3 0 = 3 := rfl
@[simp] lemma xDFAO_step_three_one : xDFAO.step 3 1 = 2 := rfl
@[simp] lemma xDFAO_output_zero : xDFAO.output 0 = false := rfl
@[simp] lemma xDFAO_output_one : xDFAO.output 1 = false := rfl
@[simp] lemma xDFAO_output_two : xDFAO.output 2 = true := rfl
@[simp] lemma xDFAO_output_three : xDFAO.output 3 = false := rfl

/-- Minimal 6-state LSB-first DFAO generating `ySeq`. -/
@[expose] def yDFAO : TauCeti.DFAO (Fin 2) (Fin 6) Bool where
  step q d :=
    match q, d with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 3
    | 1, 1 => 1
    | 2, 0 => 4
    | 2, 1 => 0
    | 3, 0 => 1
    | 3, 1 => 4
    | 4, 0 => 5
    | 4, 1 => 4
    | 5, 0 => 4
    | 5, 1 => 1
  start := 0
  output
    | 0 => false
    | 1 => false
    | 2 => true
    | 3 => false
    | 4 => true
    | 5 => true

@[simp] lemma yDFAO_start : yDFAO.start = 0 := rfl
@[simp] lemma yDFAO_step_zero_zero : yDFAO.step 0 0 = 1 := rfl
@[simp] lemma yDFAO_step_zero_one : yDFAO.step 0 1 = 2 := rfl
@[simp] lemma yDFAO_step_one_zero : yDFAO.step 1 0 = 3 := rfl
@[simp] lemma yDFAO_step_one_one : yDFAO.step 1 1 = 1 := rfl
@[simp] lemma yDFAO_step_two_zero : yDFAO.step 2 0 = 4 := rfl
@[simp] lemma yDFAO_step_two_one : yDFAO.step 2 1 = 0 := rfl
@[simp] lemma yDFAO_step_three_zero : yDFAO.step 3 0 = 1 := rfl
@[simp] lemma yDFAO_step_three_one : yDFAO.step 3 1 = 4 := rfl
@[simp] lemma yDFAO_step_four_zero : yDFAO.step 4 0 = 5 := rfl
@[simp] lemma yDFAO_step_four_one : yDFAO.step 4 1 = 4 := rfl
@[simp] lemma yDFAO_step_five_zero : yDFAO.step 5 0 = 4 := rfl
@[simp] lemma yDFAO_step_five_one : yDFAO.step 5 1 = 1 := rfl
@[simp] lemma yDFAO_output_zero : yDFAO.output 0 = false := rfl
@[simp] lemma yDFAO_output_one : yDFAO.output 1 = false := rfl
@[simp] lemma yDFAO_output_two : yDFAO.output 2 = true := rfl
@[simp] lemma yDFAO_output_three : yDFAO.output 3 = false := rfl
@[simp] lemma yDFAO_output_four : yDFAO.output 4 = true := rfl
@[simp] lemma yDFAO_output_five : yDFAO.output 5 = true := rfl

end AutomataAndSequences

end Papers.arxiv_2310_15064
