module

/- Source paper attribution (adapted work):
   Adapted from: Swastik Kopparty and Vishvajeet N, "Extracting Mergers and Projections of
   Partitions", arXiv:2306.16915v1, https://arxiv.org/abs/2306.16915v1. Copyright (c) 2023
   Swastik Kopparty and Vishvajeet N, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Sources, Extracting Mergers, and Multimergers

Foundational definitions for somewhere-random sources, $s$-where random sources, strong and weak
extracting mergers, and strong and weak extracting multimergers over bitstrings $\{0,1\}^n$ and
over general finite nonempty alphabets $[N]$ (including `Fin N`, `Fin D`, `Fin M`), with equivalence
transport, prefix truncation, strong-to-weak bounds, and concrete nontrivial witnesses.

## Main declarations

- **Transport & truncation**: `map_uniformFintype_equiv`, `map_uniformFintype_fst`,
  `map_uniformFintype_pi_eval`, `map_uniformFintype_pi_castLE`, `map_uniformFintype_pi_comp`,
  `statisticalDistance_map_equiv`, `statisticalDistance_bind_le_sum`, `finTwoPowEquivBoolVec`,
  `prefixTrunc`, `map_prefixTrunc_uniformFintype`.
- **Sources & mergers**: `IsSomewhereRandomSource`, `IsSWhereRandomSource`, `pairFirstSource`,
  `pairSecondSource`, `IsStrongExtractingMergerOn`, `IsWeakExtractingMergerOn`,
  `IsStrongExtractingMultimergerOn`, `IsWeakExtractingMultimergerOn`, `transportMerger`,
  `IsStrongExtractingMerger`, `IsWeakExtractingMerger`, `IsStrongExtractingMultimerger`,
  `IsWeakExtractingMultimerger`, and strong-to-weak / `Fin (2 ^ _)` transport equivalences.
- **Witnesses**: `exists_nontrivial_isSomewhereRandomSource`,
  `exists_nontrivial_not_isSomewhereRandomSource`,
  `exists_nontrivial_isSWhereRandomSource_not_full`,
  `exists_nontrivial_isSomewhereRandomSource_not_twoWhere`, `coordSelect`, `xorPair`, and
  positive/negative/separation witnesses on bitstrings and `Fin 2`.

## Source correspondence

`mergerdefs.tex` (Section 2, Definitions 2–5, lines 3–70).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_16915

/-! ### Uniform pushforward and statistical distance transport -/

section UniformPushforward

variable {α β γ : Type*}

/-- Pushing forward `PMF.uniformFintype` along an equivalence gives `PMF.uniformFintype`. -/
theorem map_uniformFintype_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro a _ ha; have hne : b ≠ e a := fun h ↦ ha (e.symm_apply_eq.mpr h).symm; simp [hne]
  · simp

private lemma map_equiv_eq_uniformFintype_iff [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (p : PMF α) : p.map e = PMF.uniformFintype β ↔ p = PMF.uniformFintype α := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_uniformFintype_equiv e]⟩
  have h' := congrArg (PMF.map e.symm) h
  rw [PMF.map_comp, map_uniformFintype_equiv e.symm] at h'; simpa [PMF.map_id] using h'

/-- The first marginal of `PMF.uniformFintype (α × β)` is `PMF.uniformFintype α`. -/
theorem map_uniformFintype_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (PMF.uniformFintype (α × β)).map Prod.fst = PMF.uniformFintype α := by
  ext a; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [↓reduceIte, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha'.symm]
  · simp

/-- Evaluating `PMF.uniformFintype (Fin s → α)` at coordinate `j` yields
`PMF.uniformFintype α`. -/
theorem map_uniformFintype_pi_eval [Fintype α] [Nonempty α] {s : ℕ} (j : Fin s) :
    (PMF.uniformFintype (Fin s → α)).map (fun y ↦ y j) = PMF.uniformFintype α := by
  let e := Equiv.piSplitAt j (fun _ : Fin s ↦ α)
  rw [show (fun y : Fin s → α ↦ y j) = Prod.fst ∘ e from rfl, ← PMF.map_comp,
    map_uniformFintype_equiv e, map_uniformFintype_fst]

/-- Projecting `PMF.uniformFintype (Fin s → α)` onto a prefix of length `s' ≤ s` yields
`PMF.uniformFintype (Fin s' → α)`. -/
theorem map_uniformFintype_pi_castLE [Fintype α] [Nonempty α] {s s' : ℕ} (hle : s' ≤ s) :
    (PMF.uniformFintype (Fin s → α)).map (fun y k ↦ y (Fin.castLE hle k)) =
      PMF.uniformFintype (Fin s' → α) := by
  let e : (Fin s → α) ≃ (Fin s' → α) × ({j : Fin s // s' ≤ (j : ℕ)} → α) :=
    { toFun := fun y ↦ (fun k ↦ y (Fin.castLE hle k), fun j ↦ y j.1)
      invFun := fun p j ↦ if hj : (j : ℕ) < s' then p.1 ⟨j, hj⟩ else p.2 ⟨j, Nat.le_of_not_lt hj⟩
      left_inv := fun y ↦ by ext j; by_cases hj : (j : ℕ) < s' <;> simp [hj]
      right_inv := fun p ↦ Prod.ext (funext fun k ↦ by simp [k.isLt])
        (funext fun k ↦ by simp [Nat.not_lt.mpr k.2]) }
  rw [show (fun y : Fin s → α ↦ fun k ↦ y (Fin.castLE hle k)) = Prod.fst ∘ e from rfl,
    ← PMF.map_comp, map_uniformFintype_equiv e, map_uniformFintype_fst]

/-- Applying a uniform-preserving map `f : α → β` coordinatewise preserves `PMF.uniformFintype`. -/
theorem map_uniformFintype_pi_comp [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {s : ℕ} {f : α → β} (hf : (PMF.uniformFintype α).map f = PMF.uniformFintype β) :
    (PMF.uniformFintype (Fin s → α)).map (fun y j ↦ f (y j)) =
      PMF.uniformFintype (Fin s → β) := by
  classical
  ext z
  have hfib : ∀ z₀ : β, ((Finset.univ.filter fun d : α ↦ f d = z₀).card : ℝ≥0∞) *
      (Fintype.card α : ℝ≥0∞)⁻¹ = (Fintype.card β : ℝ≥0∞)⁻¹ := fun z₀ ↦ by
    have hz := congrArg (fun p : PMF β ↦ p z₀) hf
    rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply] at hz; rw [← hz]
    have hcomm : (∑ d : α, if z₀ = f d then PMF.uniformFintype α d else 0) =
        ∑ d : α, if f d = z₀ then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 :=
      Finset.sum_congr rfl fun d _ ↦ by simp only [eq_comm, PMF.uniformFintype_apply]
    rw [hcomm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let S := Fintype.piFinset fun j : Fin s ↦ Finset.univ.filter fun d : α ↦ f d = z j
  have hmem : ∀ y : Fin s → α, (z = fun j ↦ f (y j)) ↔ y ∈ S :=
    fun y ↦ by simp [S, Fintype.mem_piFinset, funext_iff, eq_comm]
  rw [PMF.map_apply, tsum_fintype]
  trans ∑ y : Fin s → α, if y ∈ S then (Fintype.card (Fin s → α) : ℝ≥0∞)⁻¹ else 0
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [hmem y, PMF.uniformFintype_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [S, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow, PMF.uniformFintype_apply]
  rw [show ((Fintype.card α : ℝ≥0∞)⁻¹) ^ s = ∏ _j : Fin s, (Fintype.card α : ℝ≥0∞)⁻¹ by
      simp [Finset.prod_const], ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun j _ ↦ hfib (z j), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Statistical distance is invariant under pushforward along an equivalence. -/
theorem statisticalDistance_map_equiv [Fintype α] [Fintype β] (e : α ≃ β) (P Q : PMF α) :
    Computability.statisticalDistance (P.map e) (Q.map e) =
      Computability.statisticalDistance P Q := by
  rw [Computability.statisticalDistance_def, Computability.statisticalDistance_def]
  congr 1; rw [← e.sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have happly : ∀ R : PMF α, R.map e (e a) = R a := fun R ↦ by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [e.injective.ne ha'.symm]
    · simp
  rw [happly P, happly Q]

/-- Convexity bound for statistical distance of a `PMF.bind` mixture against `Q`. -/
theorem statisticalDistance_bind_le_sum [Fintype β] [Fintype γ] (P : PMF β) (K : β → PMF γ)
    (Q : PMF γ) : Computability.statisticalDistance (P.bind K) Q ≤
      ∑ j : β, (P j).toReal * Computability.statisticalDistance (K j) Q := by
  rw [Computability.statisticalDistance_def]
  have hterm : ∀ z : γ, |((P.bind K) z).toReal - (Q z).toReal| ≤
      ∑ j : β, (P j).toReal * |(K j z).toReal - (Q z).toReal| := fun z ↦ by
    have hbind : ((P.bind K) z).toReal = ∑ j : β, (P j).toReal * (K j z).toReal := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
        (fun j _ ↦ ENNReal.mul_ne_top (P.apply_ne_top j) ((K j).apply_ne_top z))]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    have hq : (Q z).toReal = ∑ j : β, (P j).toReal * (Q z).toReal := by
      rw [← Finset.sum_mul]; simp_rw [← PMF.toProbDist_apply]
      rw [P.isProbDist_toProbDist.sum_eq_one, one_mul]
    rw [show ((P.bind K) z).toReal - (Q z).toReal = ∑ j : β, (P j).toReal *
        ((K j z).toReal - (Q z).toReal) by
      rw [hbind]; conv_lhs => rw [hq]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
  calc (1 / 2 : ℝ) * ∑ z : γ, |((P.bind K) z).toReal - (Q z).toReal|
      ≤ (1 / 2 : ℝ) * ∑ z : γ, ∑ j : β, (P j).toReal * |(K j z).toReal - (Q z).toReal| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hterm z) (by norm_num)
    _ = ∑ j : β, (P j).toReal * Computability.statisticalDistance (K j) Q := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, Computability.statisticalDistance_def]; ring

/-- Commuting independent sampling of `X` and a uniform seed in the weak merger output. -/
theorem bind_uniformFintype_map_comm [Fintype β] [Nonempty β] (X : PMF α) (E : α → β → γ) :
    (X.bind fun x ↦ (PMF.uniformFintype β).map fun j ↦ E x j) =
      (PMF.uniformFintype β).bind fun j ↦ X.map fun x ↦ E x j := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm X (PMF.uniformFintype β) (fun x j ↦ PMF.pure (E x j))

/-- Canonical bijection `Fin (2 ^ n) ≃ (Fin n → Bool)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def finTwoPowEquivBoolVec (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm

/-- Definitional unfolding of `finTwoPowEquivBoolVec`. -/
theorem finTwoPowEquivBoolVec_def (n : ℕ) : finTwoPowEquivBoolVec n =
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm := rfl

end UniformPushforward

/-! ### Bitstring prefix truncation -/

section PrefixTruncation

/-- Truncation of an `n`-bit string to its `m`-bit prefix when `m ≤ n`. -/
@[expose, nolint defsWithUnderscore]
def prefixTrunc {n m : ℕ} (hmn : m ≤ n) (x : Fin n → Bool) : Fin m → Bool :=
  fun i ↦ x (Fin.castLE hmn i)

/-- Definitional unfolding of `prefixTrunc`. -/
theorem prefixTrunc_def {n m : ℕ} (hmn : m ≤ n) (x : Fin n → Bool) :
    prefixTrunc hmn x = fun i ↦ x (Fin.castLE hmn i) := rfl

/-- Pointwise evaluation of `prefixTrunc`. -/
@[simp, grind =] theorem prefixTrunc_apply {n m : ℕ} (hmn : m ≤ n) (x : Fin n → Bool) (i : Fin m) :
    prefixTrunc hmn x i = x (Fin.castLE hmn i) := rfl

/-- Prefix truncation pushes uniform `n`-bit strings forward to uniform `m`-bit strings. -/
theorem map_prefixTrunc_uniformFintype {n m : ℕ} (hmn : m ≤ n) :
    (PMF.uniformFintype (Fin n → Bool)).map (prefixTrunc hmn) =
      PMF.uniformFintype (Fin m → Bool) := map_uniformFintype_pi_castLE hmn

end PrefixTruncation

/-! ### Somewhere-random and $s$-where random sources -/

section RandomSources

/-- A `t`-part `D`-valued joint distribution `X` is a somewhere-random source if some coordinate
`i : Fin t` has uniform marginal distribution over `D`. -/
@[expose, nolint defsWithUnderscore]
def IsSomewhereRandomSource {D : Type*} [Fintype D] [Nonempty D]
    (t : ℕ) (X : PMF (Fin t → D)) : Prop :=
  ∃ i : Fin t, X.map (fun x ↦ x i) = PMF.uniformFintype D

/-- Definitional unfolding of `IsSomewhereRandomSource`. -/
theorem isSomewhereRandomSource_def {D : Type*} [Fintype D] [Nonempty D] (t : ℕ)
    (X : PMF (Fin t → D)) : IsSomewhereRandomSource t X =
      (∃ i : Fin t, X.map (fun x ↦ x i) = PMF.uniformFintype D) := rfl

/-- Characterization of `IsSomewhereRandomSource`. -/
@[simp, grind =] theorem isSomewhereRandomSource_iff {D : Type*} [Fintype D] [Nonempty D]
    {t : ℕ} {X : PMF (Fin t → D)} : IsSomewhereRandomSource t X ↔
      ∃ i : Fin t, X.map (fun x ↦ x i) = PMF.uniformFintype D := Iff.rfl

/-- Applying a domain equivalence `e : D₁ ≃ D₂` coordinatewise preserves
`IsSomewhereRandomSource`. -/
theorem isSomewhereRandomSource_map_equiv_iff {D₁ D₂ : Type*} [Fintype D₁] [Nonempty D₁]
    [Fintype D₂] [Nonempty D₂] (e : D₁ ≃ D₂) {t : ℕ} (X : PMF (Fin t → D₁)) :
    IsSomewhereRandomSource t (X.map fun x i ↦ e (x i)) ↔ IsSomewhereRandomSource t X :=
  exists_congr fun i ↦ by
    rw [PMF.map_comp, show (fun y : Fin t → D₂ ↦ y i) ∘ (fun x : Fin t → D₁ ↦ fun j ↦ e (x j)) =
      e ∘ (fun x : Fin t → D₁ ↦ x i) from rfl, ← PMF.map_comp, map_equiv_eq_uniformFintype_iff e]

/-- Applying a uniform-preserving map `f : D → D'` coordinatewise preserves
`IsSomewhereRandomSource`. -/
theorem IsSomewhereRandomSource.map_uniform {D D' : Type*} [Fintype D] [Nonempty D]
    [Fintype D'] [Nonempty D'] {t : ℕ} {X : PMF (Fin t → D)} (hX : IsSomewhereRandomSource t X)
    {f : D → D'} (hf : (PMF.uniformFintype D).map f = PMF.uniformFintype D') :
    IsSomewhereRandomSource t (X.map fun x i ↦ f (x i)) :=
  let ⟨i, hi⟩ := hX; ⟨i, by rw [PMF.map_comp, show (fun y : Fin t → D' ↦ y i) ∘
    (fun x : Fin t → D ↦ fun j ↦ f (x j)) = f ∘ (fun x : Fin t → D ↦ x i) from rfl,
    ← PMF.map_comp, hi, hf]⟩

/-- Bitstring prefix truncation applied coordinatewise preserves `IsSomewhereRandomSource`. -/
theorem IsSomewhereRandomSource.truncate {t n m : ℕ} (hmn : m ≤ n)
    {X : PMF (Fin t → Fin n → Bool)} (hX : IsSomewhereRandomSource t X) :
    IsSomewhereRandomSource t (X.map fun x i ↦ prefixTrunc hmn (x i)) :=
  hX.map_uniform (map_prefixTrunc_uniformFintype hmn)

/-- Pushing uniform `D` forward along `g : D → Fin t → D` with `g d i₀ = d` gives a
somewhere-random source. -/
theorem isSomewhereRandomSource_of_fun {D : Type*} [Fintype D] [Nonempty D]
    {t : ℕ} (i₀ : Fin t) (g : D → Fin t → D) (hg : ∀ d, g d i₀ = d) :
    IsSomewhereRandomSource t ((PMF.uniformFintype D).map g) := ⟨i₀, by
  rw [PMF.map_comp, show (fun x : Fin t → D ↦ x i₀) ∘ g = id from funext hg, PMF.map_id]⟩

/-- The `2`-part source `(X, f(X))` where `X` is uniform on `D`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pairFirstSource {D : Type*} [Fintype D] [Nonempty D] (f : D → D) :
    PMF (Fin 2 → D) := (PMF.uniformFintype D).map fun x ↦ ![x, f x]

/-- Definitional unfolding of `pairFirstSource`. -/
theorem pairFirstSource_def {D : Type*} [Fintype D] [Nonempty D] (f : D → D) :
    pairFirstSource f = (PMF.uniformFintype D).map fun x ↦ ![x, f x] := rfl

/-- For every `f : D → D`, `pairFirstSource f` is a `2`-part somewhere-random source. -/
theorem isSomewhereRandomSource_pairFirstSource {D : Type*} [Fintype D] [Nonempty D]
    (f : D → D) : IsSomewhereRandomSource 2 (pairFirstSource f) :=
  isSomewhereRandomSource_of_fun 0 (fun x ↦ ![x, f x]) fun _ ↦ rfl

/-- The `2`-part source `(f(Y), Y)` where `Y` is uniform on `D`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pairSecondSource {D : Type*} [Fintype D] [Nonempty D] (f : D → D) :
    PMF (Fin 2 → D) := (PMF.uniformFintype D).map fun y ↦ ![f y, y]

/-- Definitional unfolding of `pairSecondSource`. -/
theorem pairSecondSource_def {D : Type*} [Fintype D] [Nonempty D] (f : D → D) :
    pairSecondSource f = (PMF.uniformFintype D).map fun y ↦ ![f y, y] := rfl

/-- For every `f : D → D`, `pairSecondSource f` is a `2`-part somewhere-random source. -/
theorem isSomewhereRandomSource_pairSecondSource {D : Type*} [Fintype D] [Nonempty D]
    (f : D → D) : IsSomewhereRandomSource 2 (pairSecondSource f) :=
  isSomewhereRandomSource_of_fun 1 (fun y ↦ ![f y, y]) fun _ ↦ rfl

/-- A `t`-part `D`-valued joint distribution `X` is an `s`-where random source if `0 < s` and
some `s` distinct coordinates `ι : Fin s ↪ Fin t` are jointly uniform over `Fin s → D`. -/
@[expose, nolint defsWithUnderscore]
def IsSWhereRandomSource {D : Type*} [Fintype D] [Nonempty D] (t s : ℕ)
    (X : PMF (Fin t → D)) : Prop :=
  0 < s ∧ ∃ ι : Fin s ↪ Fin t, X.map (fun x j ↦ x (ι j)) = PMF.uniformFintype (Fin s → D)

/-- Definitional unfolding of `IsSWhereRandomSource`. -/
theorem isSWhereRandomSource_def {D : Type*} [Fintype D] [Nonempty D] (t s : ℕ)
    (X : PMF (Fin t → D)) : IsSWhereRandomSource t s X = (0 < s ∧ ∃ ι : Fin s ↪ Fin t,
      X.map (fun x j ↦ x (ι j)) = PMF.uniformFintype (Fin s → D)) := rfl

/-- Characterization of `IsSWhereRandomSource`. -/
@[simp, grind =] theorem isSWhereRandomSource_iff {D : Type*} [Fintype D] [Nonempty D]
    {t s : ℕ} {X : PMF (Fin t → D)} : IsSWhereRandomSource t s X ↔
      0 < s ∧ ∃ ι : Fin s ↪ Fin t,
        X.map (fun x j ↦ x (ι j)) = PMF.uniformFintype (Fin s → D) := Iff.rfl

/-- For every `t : ℕ`, `IsSWhereRandomSource t 1 X ↔ IsSomewhereRandomSource t X`. -/
theorem isSWhereRandomSource_one_iff_isSomewhereRandomSource {D : Type*} [Fintype D] [Nonempty D]
    (t : ℕ) (X : PMF (Fin t → D)) : IsSWhereRandomSource t 1 X ↔ IsSomewhereRandomSource t X := by
  let e : (Fin 1 → D) ≃ D := Equiv.funUnique (Fin 1) D
  refine ⟨fun ⟨_, ι, hι⟩ ↦ ⟨ι 0, ?_⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  · rw [show (fun x : Fin t → D ↦ x (ι 0)) = e ∘ (fun x j ↦ x (ι j)) from rfl,
      ← PMF.map_comp, hι, map_uniformFintype_equiv e]
  · let ι : Fin 1 ↪ Fin t := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
    exact ⟨zero_lt_one, ι, by
      rw [show (fun x : Fin t → D ↦ fun j : Fin 1 ↦ x (ι j)) = e.symm ∘ (fun x ↦ x i) from rfl,
        ← PMF.map_comp, hi, map_uniformFintype_equiv e.symm]⟩

/-- Any `s`-where random source is also an `s'`-where random source for `0 < s' ≤ s`. -/
theorem IsSWhereRandomSource.mono {D : Type*} [Fintype D] [Nonempty D]
    {t s s' : ℕ} (hs' : 0 < s') (hle : s' ≤ s) {X : PMF (Fin t → D)}
    (hX : IsSWhereRandomSource t s X) : IsSWhereRandomSource t s' X :=
  let ⟨_, ι, hι⟩ := hX; ⟨hs', (Fin.castLEEmb hle).trans ι, by
    rw [show (fun x : Fin t → D ↦ fun k : Fin s' ↦ x (((Fin.castLEEmb hle).trans ι) k)) =
      (fun y : Fin s → D ↦ fun k : Fin s' ↦ y (Fin.castLE hle k)) ∘
        (fun x : Fin t → D ↦ fun j : Fin s ↦ x (ι j)) from rfl,
      ← PMF.map_comp, hι, map_uniformFintype_pi_castLE hle]⟩

/-- Every `s`-where random source (`s ≥ 1` via `0 < s`) is a somewhere-random source. -/
theorem IsSWhereRandomSource.isSomewhereRandomSource {D : Type*} [Fintype D] [Nonempty D]
    {t s : ℕ} {X : PMF (Fin t → D)} (hX : IsSWhereRandomSource t s X) :
    IsSomewhereRandomSource t X :=
  (isSWhereRandomSource_one_iff_isSomewhereRandomSource t X).mp (hX.mono zero_lt_one hX.1)

/-- Applying a domain equivalence `e : D₁ ≃ D₂` coordinatewise preserves `IsSWhereRandomSource`. -/
theorem isSWhereRandomSource_map_equiv_iff {D₁ D₂ : Type*} [Fintype D₁] [Nonempty D₁]
    [Fintype D₂] [Nonempty D₂] (e : D₁ ≃ D₂) {t s : ℕ} (X : PMF (Fin t → D₁)) :
    IsSWhereRandomSource t s (X.map fun x i ↦ e (x i)) ↔ IsSWhereRandomSource t s X :=
  and_congr_right fun _ ↦ exists_congr fun ι ↦ by
    let eS : (Fin s → D₁) ≃ (Fin s → D₂) := Equiv.piCongrRight fun _ ↦ e
    rw [PMF.map_comp, show (fun y : Fin t → D₂ ↦ fun j : Fin s ↦ y (ι j)) ∘
      (fun x : Fin t → D₁ ↦ fun i ↦ e (x i)) = eS ∘ (fun x : Fin t → D₁ ↦ fun j : Fin s ↦ x (ι j))
      from rfl, ← PMF.map_comp, map_equiv_eq_uniformFintype_iff eS]

/-- Applying a uniform-preserving map `f : D → D'` coordinatewise preserves
`IsSWhereRandomSource`. -/
theorem IsSWhereRandomSource.map_uniform {D D' : Type*} [Fintype D] [Nonempty D]
    [Fintype D'] [Nonempty D'] {t s : ℕ} {X : PMF (Fin t → D)} (hX : IsSWhereRandomSource t s X)
    {f : D → D'} (hf : (PMF.uniformFintype D).map f = PMF.uniformFintype D') :
    IsSWhereRandomSource t s (X.map fun x i ↦ f (x i)) :=
  let ⟨hs, ι, hι⟩ := hX; ⟨hs, ι, by
    rw [PMF.map_comp, show (fun y : Fin t → D' ↦ fun j : Fin s ↦ y (ι j)) ∘
      (fun x : Fin t → D ↦ fun i ↦ f (x i)) = (fun y : Fin s → D ↦ fun j : Fin s ↦ f (y j)) ∘
      (fun x : Fin t → D ↦ fun j : Fin s ↦ x (ι j)) from rfl,
      ← PMF.map_comp, hι, map_uniformFintype_pi_comp hf]⟩

/-- Bitstring prefix truncation applied coordinatewise preserves `IsSWhereRandomSource`. -/
theorem IsSWhereRandomSource.truncate {t s n m : ℕ} (hmn : m ≤ n)
    {X : PMF (Fin t → Fin n → Bool)} (hX : IsSWhereRandomSource t s X) :
    IsSWhereRandomSource t s (X.map fun x i ↦ prefixTrunc hmn (x i)) :=
  hX.map_uniform (map_prefixTrunc_uniformFintype hmn)

end RandomSources

/-! ### General alphabet extracting mergers and multimergers -/

section ExtractingMergersOn

variable {A B C A₁ B₁ C₁ A₂ B₂ C₂ : Type*}

/-- Strong `ε`-extracting merger on general finite types `A, B, C` (`A, C` nonempty). -/
@[expose, nolint defsWithUnderscore]
def IsStrongExtractingMergerOn [Fintype A] [Nonempty A] [Fintype B]
    [Fintype C] [Nonempty C] {t : ℕ} (ε : ℝ) (E : (Fin t → A) → B → C) : Prop :=
  ∀ X : PMF (Fin t → A), IsSomewhereRandomSource t X →
    ∃ S : Finset B, (1 - ε) * (Fintype.card B : ℝ) ≤ (S.card : ℝ) ∧
      ∀ j ∈ S, Computability.statisticalDistance (X.map fun x ↦ E x j) (PMF.uniformFintype C) ≤ ε

/-- Characterization of `IsStrongExtractingMergerOn`. -/
@[simp, grind =] theorem isStrongExtractingMergerOn_iff [Fintype A] [Nonempty A] [Fintype B]
    [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} {E : (Fin t → A) → B → C} :
    IsStrongExtractingMergerOn ε E ↔ (∀ X : PMF (Fin t → A), IsSomewhereRandomSource t X →
      ∃ S : Finset B, (1 - ε) * (Fintype.card B : ℝ) ≤ (S.card : ℝ) ∧ ∀ j ∈ S,
        Computability.statisticalDistance
          (X.map fun x ↦ E x j) (PMF.uniformFintype C) ≤ ε) := Iff.rfl

/-- Weak `ε`-extracting merger on general finite nonempty types `A, B, C`. -/
@[expose, nolint defsWithUnderscore]
def IsWeakExtractingMergerOn [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] {t : ℕ} (ε : ℝ) (E : (Fin t → A) → B → C) : Prop :=
  ∀ X : PMF (Fin t → A), IsSomewhereRandomSource t X → Computability.statisticalDistance
    (X.bind fun x ↦ (PMF.uniformFintype B).map fun j ↦ E x j) (PMF.uniformFintype C) ≤ ε

/-- Characterization of `IsWeakExtractingMergerOn`. -/
@[simp, grind =] theorem isWeakExtractingMergerOn_iff [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} {E : (Fin t → A) → B → C} :
    IsWeakExtractingMergerOn ε E ↔ (∀ X : PMF (Fin t → A), IsSomewhereRandomSource t X →
      Computability.statisticalDistance (X.bind fun x ↦ (PMF.uniformFintype B).map fun j ↦ E x j)
        (PMF.uniformFintype C) ≤ ε) := Iff.rfl

/-- Strong `(ε, s)`-extracting multimerger on general finite types `A, B, C` (`A, C` nonempty). -/
@[expose, nolint defsWithUnderscore]
def IsStrongExtractingMultimergerOn [Fintype A] [Nonempty A] [Fintype B]
    [Fintype C] [Nonempty C] {t : ℕ} (ε : ℝ) (s : ℕ) (E : (Fin t → A) → B → C) : Prop :=
  ∀ X : PMF (Fin t → A), IsSWhereRandomSource t s X →
    ∃ S : Finset B, (1 - ε) * (Fintype.card B : ℝ) ≤ (S.card : ℝ) ∧
      ∀ j ∈ S, Computability.statisticalDistance (X.map fun x ↦ E x j) (PMF.uniformFintype C) ≤ ε

/-- Characterization of `IsStrongExtractingMultimergerOn`. -/
@[simp, grind =] theorem isStrongExtractingMultimergerOn_iff [Fintype A] [Nonempty A] [Fintype B]
    [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} {s : ℕ} {E : (Fin t → A) → B → C} :
    IsStrongExtractingMultimergerOn ε s E ↔ (∀ X : PMF (Fin t → A), IsSWhereRandomSource t s X →
      ∃ S : Finset B, (1 - ε) * (Fintype.card B : ℝ) ≤ (S.card : ℝ) ∧ ∀ j ∈ S,
        Computability.statisticalDistance
          (X.map fun x ↦ E x j) (PMF.uniformFintype C) ≤ ε) := Iff.rfl

/-- Weak `(ε, s)`-extracting multimerger on general finite nonempty types `A, B, C`. -/
@[expose, nolint defsWithUnderscore]
def IsWeakExtractingMultimergerOn [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] {t : ℕ} (ε : ℝ) (s : ℕ) (E : (Fin t → A) → B → C) : Prop :=
  ∀ X : PMF (Fin t → A), IsSWhereRandomSource t s X → Computability.statisticalDistance
    (X.bind fun x ↦ (PMF.uniformFintype B).map fun j ↦ E x j) (PMF.uniformFintype C) ≤ ε

/-- Characterization of `IsWeakExtractingMultimergerOn`. -/
@[simp, grind =] theorem isWeakExtractingMultimergerOn_iff [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} {s : ℕ} {E : (Fin t → A) → B → C} :
    IsWeakExtractingMultimergerOn ε s E ↔ (∀ X : PMF (Fin t → A), IsSWhereRandomSource t s X →
      Computability.statisticalDistance (X.bind fun x ↦ (PMF.uniformFintype B).map fun j ↦ E x j)
        (PMF.uniformFintype C) ≤ ε) := Iff.rfl

/-- Transport a merger/multimerger along alphabet, seed, and output equivalences. -/
@[expose, nolint defsWithUnderscore]
def transportMerger {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂)
    (E : (Fin t → A₁) → B₁ → C₁) (x : Fin t → A₂) (j : B₂) : C₂ :=
  eC (E (fun i ↦ eA (x i)) (eB j))

/-- Definitional unfolding of `transportMerger`. -/
theorem transportMerger_def {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂)
    (E : (Fin t → A₁) → B₁ → C₁) :
    transportMerger eA eB eC E = fun x j ↦ eC (E (fun i ↦ eA (x i)) (eB j)) := rfl

/-- Pointwise evaluation of `transportMerger`. -/
@[simp, grind =] theorem transportMerger_apply {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁)
    (eC : C₁ ≃ C₂) (E : (Fin t → A₁) → B₁ → C₁) (x : Fin t → A₂) (j : B₂) :
    transportMerger eA eB eC E x j = eC (E (fun i ↦ eA (x i)) (eB j)) := rfl

private lemma transportMerger_seed_dist [Fintype C₁] [Nonempty C₁] [Fintype C₂] [Nonempty C₂]
    {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂) (E : (Fin t → A₁) → B₁ → C₁)
    (X : PMF (Fin t → A₂)) (j : B₂) : Computability.statisticalDistance
      (X.map fun x ↦ transportMerger eA eB eC E x j) (PMF.uniformFintype C₂) =
      Computability.statisticalDistance
        ((X.map fun x i ↦ eA (x i)).map fun y ↦ E y (eB j)) (PMF.uniformFintype C₁) := by
  rw [show (X.map fun x ↦ transportMerger eA eB eC E x j) =
      ((X.map fun x i ↦ eA (x i)).map fun y ↦ E y (eB j)).map eC by
    rw [PMF.map_comp, PMF.map_comp]; rfl,
    ← map_uniformFintype_equiv eC, statisticalDistance_map_equiv eC]

private lemma transportMerger_weak_dist [Fintype B₁] [Nonempty B₁] [Fintype C₁] [Nonempty C₁]
    [Fintype B₂] [Nonempty B₂] [Fintype C₂] [Nonempty C₂] {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁)
    (eC : C₁ ≃ C₂) (E : (Fin t → A₁) → B₁ → C₁) (X : PMF (Fin t → A₂)) :
    Computability.statisticalDistance
      (X.bind fun x ↦ (PMF.uniformFintype B₂).map fun j ↦ transportMerger eA eB eC E x j)
      (PMF.uniformFintype C₂) = Computability.statisticalDistance ((X.map fun x i ↦ eA (x i)).bind
        fun y ↦ (PMF.uniformFintype B₁).map fun j₁ ↦ E y j₁) (PMF.uniformFintype C₁) := by
  have hleft : (X.bind fun x ↦ (PMF.uniformFintype B₂).map fun j ↦ transportMerger eA eB eC E x j) =
      ((X.map fun x i ↦ eA (x i)).bind fun y ↦
        (PMF.uniformFintype B₁).map fun j₁ ↦ E y j₁).map eC := by
    rw [PMF.bind_map, PMF.map_bind, ← map_uniformFintype_equiv eB]
    refine congrArg (PMF.bind X) (funext fun x ↦ ?_)
    dsimp only [Function.comp_apply]; rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [hleft, ← map_uniformFintype_equiv eC, statisticalDistance_map_equiv eC]

private lemma map_pullback_eq {t : ℕ} (eA : A₂ ≃ A₁) (Y : PMF (Fin t → A₁)) :
    ((Y.map fun y i ↦ eA.symm (y i)).map fun x i ↦ eA (x i)) = Y := by
  rw [PMF.map_comp, show (fun x : Fin t → A₂ ↦ fun i ↦ eA (x i)) ∘
      (fun y : Fin t → A₁ ↦ fun i ↦ eA.symm (y i)) = id from
    funext fun y ↦ funext fun i ↦ eA.apply_symm_apply (y i), PMF.map_id]

private lemma transportMerger_strong_iff_of_pred [Fintype B₁] [Fintype C₁] [Nonempty C₁]
    [Fintype B₂] [Fintype C₂] [Nonempty C₂] {t : ℕ} (eA : A₂ ≃ A₁)
    (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂) {P₁ : PMF (Fin t → A₁) → Prop} {P₂ : PMF (Fin t → A₂) → Prop}
    (hP : ∀ X : PMF (Fin t → A₂), P₁ (X.map fun x i ↦ eA (x i)) ↔ P₂ X) {ε : ℝ}
    {E : (Fin t → A₁) → B₁ → C₁} :
    (∀ X : PMF (Fin t → A₂), P₂ X → ∃ S : Finset B₂,
      (1 - ε) * (Fintype.card B₂ : ℝ) ≤ (S.card : ℝ) ∧ ∀ j ∈ S, Computability.statisticalDistance
        (X.map fun x ↦ transportMerger eA eB eC E x j) (PMF.uniformFintype C₂) ≤ ε) ↔
      (∀ Y : PMF (Fin t → A₁), P₁ Y → ∃ S : Finset B₁,
        (1 - ε) * (Fintype.card B₁ : ℝ) ≤ (S.card : ℝ) ∧ ∀ j ∈ S, Computability.statisticalDistance
          (Y.map fun y ↦ E y j) (PMF.uniformFintype C₁) ≤ ε) := by
  have hcardB : Fintype.card B₂ = Fintype.card B₁ := Fintype.card_congr eB
  refine ⟨fun h Y hY ↦ ?_, fun h X hX ↦ ?_⟩
  · let X := Y.map fun y i ↦ eA.symm (y i); have hXmap := map_pullback_eq eA Y
    obtain ⟨S₂, hS₂c, hS₂d⟩ := h X ((hP X).mp (hXmap ▸ hY))
    refine ⟨S₂.map eB.toEmbedding, by simpa [hcardB] using hS₂c, fun j₁ hj₁ ↦ ?_⟩
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.mp hj₁
    have hdist := hS₂d j₂ hj₂; rwa [transportMerger_seed_dist eA eB eC E X j₂, hXmap] at hdist
  · obtain ⟨S₁, hS₁c, hS₁d⟩ := h (X.map fun x i ↦ eA (x i)) ((hP X).mpr hX)
    refine ⟨S₁.map eB.symm.toEmbedding, by simpa [hcardB] using hS₁c, fun j₂ hj₂ ↦ ?_⟩
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.mp hj₂
    rw [transportMerger_seed_dist eA eB eC E X]; simpa using hS₁d j₁ hj₁

private lemma transportMerger_weak_iff_of_pred [Fintype B₁] [Nonempty B₁] [Fintype C₁]
    [Nonempty C₁] [Fintype B₂] [Nonempty B₂] [Fintype C₂] [Nonempty C₂] {t : ℕ} (eA : A₂ ≃ A₁)
    (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂) {P₁ : PMF (Fin t → A₁) → Prop} {P₂ : PMF (Fin t → A₂) → Prop}
    (hP : ∀ X : PMF (Fin t → A₂), P₁ (X.map fun x i ↦ eA (x i)) ↔ P₂ X) {ε : ℝ}
    {E : (Fin t → A₁) → B₁ → C₁} :
    (∀ X : PMF (Fin t → A₂), P₂ X → Computability.statisticalDistance
      (X.bind fun x ↦ (PMF.uniformFintype B₂).map fun j ↦ transportMerger eA eB eC E x j)
      (PMF.uniformFintype C₂) ≤ ε) ↔
      (∀ Y : PMF (Fin t → A₁), P₁ Y → Computability.statisticalDistance
        (Y.bind fun y ↦ (PMF.uniformFintype B₁).map fun j ↦ E y j)
        (PMF.uniformFintype C₁) ≤ ε) :=
  ⟨fun h Y hY ↦ by
    let X := Y.map fun y i ↦ eA.symm (y i); have hXmap := map_pullback_eq eA Y
    have hdist := h X ((hP X).mp (hXmap ▸ hY)); rwa [transportMerger_weak_dist, hXmap] at hdist,
   fun h X hX ↦ by
    have hdist := h (X.map fun x i ↦ eA (x i)) ((hP X).mpr hX)
    rwa [← transportMerger_weak_dist eA eB eC E X] at hdist⟩

/-- Transport equivalence for `IsStrongExtractingMergerOn` along `(eA, eB, eC)`. -/
theorem isStrongExtractingMergerOn_transportMerger_iff [Fintype A₁] [Nonempty A₁] [Fintype B₁]
    [Fintype C₁] [Nonempty C₁] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    [Fintype C₂] [Nonempty C₂] {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂) {ε : ℝ}
    {E : (Fin t → A₁) → B₁ → C₁} :
    IsStrongExtractingMergerOn ε (transportMerger eA eB eC E) ↔ IsStrongExtractingMergerOn ε E :=
  transportMerger_strong_iff_of_pred eA eB eC (isSomewhereRandomSource_map_equiv_iff eA)

/-- Transport equivalence for `IsWeakExtractingMergerOn` along `(eA, eB, eC)`. -/
theorem isWeakExtractingMergerOn_transportMerger_iff [Fintype A₁] [Nonempty A₁] [Fintype B₁]
    [Nonempty B₁] [Fintype C₁] [Nonempty C₁] [Fintype A₂] [Nonempty A₂] [Fintype B₂] [Nonempty B₂]
    [Fintype C₂] [Nonempty C₂] {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂) {ε : ℝ}
    {E : (Fin t → A₁) → B₁ → C₁} :
    IsWeakExtractingMergerOn ε (transportMerger eA eB eC E) ↔ IsWeakExtractingMergerOn ε E :=
  transportMerger_weak_iff_of_pred eA eB eC (isSomewhereRandomSource_map_equiv_iff eA)

/-- Transport equivalence for `IsStrongExtractingMultimergerOn` along `(eA, eB, eC)`. -/
theorem isStrongExtractingMultimergerOn_transportMerger_iff [Fintype A₁] [Nonempty A₁] [Fintype B₁]
    [Fintype C₁] [Nonempty C₁] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    [Fintype C₂] [Nonempty C₂] {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂) {ε : ℝ}
    {s : ℕ} {E : (Fin t → A₁) → B₁ → C₁} : IsStrongExtractingMultimergerOn ε s
      (transportMerger eA eB eC E) ↔ IsStrongExtractingMultimergerOn ε s E :=
  transportMerger_strong_iff_of_pred eA eB eC (isSWhereRandomSource_map_equiv_iff eA)

/-- Transport equivalence for `IsWeakExtractingMultimergerOn` along `(eA, eB, eC)`. -/
theorem isWeakExtractingMultimergerOn_transportMerger_iff [Fintype A₁] [Nonempty A₁] [Fintype B₁]
    [Nonempty B₁] [Fintype C₁] [Nonempty C₁] [Fintype A₂] [Nonempty A₂] [Fintype B₂] [Nonempty B₂]
    [Fintype C₂] [Nonempty C₂] {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂) {ε : ℝ}
    {s : ℕ} {E : (Fin t → A₁) → B₁ → C₁} : IsWeakExtractingMultimergerOn ε s
      (transportMerger eA eB eC E) ↔ IsWeakExtractingMultimergerOn ε s E :=
  transportMerger_weak_iff_of_pred eA eB eC (isSWhereRandomSource_map_equiv_iff eA)

/-- The `s = 1` case of `IsStrongExtractingMultimergerOn` is `IsStrongExtractingMergerOn`. -/
theorem isStrongExtractingMultimergerOn_one_iff [Fintype A] [Nonempty A] [Fintype B]
    [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} {E : (Fin t → A) → B → C} :
    IsStrongExtractingMultimergerOn ε 1 E ↔ IsStrongExtractingMergerOn ε E :=
  forall_congr' fun X ↦ by rw [isSWhereRandomSource_one_iff_isSomewhereRandomSource t X]

/-- The `s = 1` case of `IsWeakExtractingMultimergerOn` is `IsWeakExtractingMergerOn`. -/
theorem isWeakExtractingMultimergerOn_one_iff [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} {E : (Fin t → A) → B → C} :
    IsWeakExtractingMultimergerOn ε 1 E ↔ IsWeakExtractingMergerOn ε E :=
  forall_congr' fun X ↦ by rw [isSWhereRandomSource_one_iff_isSomewhereRandomSource t X]

private lemma strong_goodSet_implies_weak_dist [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (E : (Fin t → A) → B → C) (X : PMF (Fin t → A))
    (S : Finset B) (hScard : (1 - ε) * (Fintype.card B : ℝ) ≤ (S.card : ℝ))
    (hSdist : ∀ j ∈ S,
      Computability.statisticalDistance (X.map fun x ↦ E x j) (PMF.uniformFintype C) ≤ ε) :
    Computability.statisticalDistance
      (X.bind fun x ↦ (PMF.uniformFintype B).map fun j ↦ E x j) (PMF.uniformFintype C) ≤ 2 * ε := by
  classical
  rcases le_or_gt 1 ε with _ | _
  · exact (Computability.statisticalDistance_le_one _ _).trans (by linarith)
  · rw [bind_uniformFintype_map_comm]
    have hle := statisticalDistance_bind_le_sum (PMF.uniformFintype B)
      (fun j ↦ X.map fun x ↦ E x j) (PMF.uniformFintype C)
    simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum] at hle
    let d : B → ℝ := fun j ↦
      Computability.statisticalDistance (X.map fun x ↦ E x j) (PMF.uniformFintype C)
    have hsplit := (Finset.sum_add_sum_compl S d).symm
    have hS : ∑ j ∈ S, d j ≤ (S.card : ℝ) * ε :=
      (Finset.sum_le_sum fun j hj ↦ hSdist j hj).trans_eq (by simp [nsmul_eq_mul])
    have hSc : ∑ j ∈ Sᶜ, d j ≤ (Sᶜ.card : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ Computability.statisticalDistance_le_one _ _).trans_eq (by simp)
    have hcard : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card B : ℝ) := by
      exact_mod_cast Finset.card_add_card_compl S
    have hBpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
    have hSε := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S :
      (S.card : ℝ) ≤ Fintype.card B) hε
    exact hle.trans ((mul_le_mul_of_nonneg_left (by linarith : ∑ j : B, d j ≤
      2 * ε * (Fintype.card B : ℝ)) (inv_nonneg.mpr hBpos.le)).trans_eq (by
      rw [mul_comm (2 * ε), ← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]))

private lemma strong_goodSet_subsingleton_iff_weak_dist [Fintype B] [Nonempty B] [Subsingleton B]
    [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} (E : (Fin t → A) → B → C) (X : PMF (Fin t → A)) :
    (∃ S : Finset B, (1 - ε) * (Fintype.card B : ℝ) ≤ (S.card : ℝ) ∧ ∀ j ∈ S,
      Computability.statisticalDistance (X.map fun x ↦ E x j) (PMF.uniformFintype C) ≤ ε) ↔
      Computability.statisticalDistance
        (X.bind fun x ↦ (PMF.uniformFintype B).map fun j ↦ E x j) (PMF.uniformFintype C) ≤ ε := by
  have hBcard : Fintype.card B = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary B, fun b ↦ Subsingleton.elim b _⟩
  let j₀ : B := Classical.arbitrary B
  have hunif : PMF.uniformFintype B = PMF.pure j₀ := by
    ext j; rw [Subsingleton.elim j j₀, PMF.uniformFintype_apply, hBcard, Nat.cast_one, inv_one]
    simp [PMF.pure_apply]
  rw [show (X.bind fun x ↦ (PMF.uniformFintype B).map fun j ↦ E x j) = X.map fun x ↦ E x j₀ by
      rw [hunif]; simp [PMF.pure_map]; rfl, hBcard, Nat.cast_one, mul_one]
  refine ⟨fun ⟨S, hScard, hSdist⟩ ↦ ?_, fun hdist ↦ ?_⟩
  · rcases lt_or_ge ε 1 with _ | hε1
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < S.card))
      simpa [Subsingleton.elim j j₀] using hSdist j hj
    · exact (Computability.statisticalDistance_le_one _ _).trans hε1
  · rcases lt_or_ge ε 1 with _ | hε1
    · refine ⟨{j₀}, ?_, fun j hj ↦ by simpa [Finset.mem_singleton.mp hj] using hdist⟩
      simp [(Computability.statisticalDistance_nonneg _ _).trans hdist]
    · exact ⟨∅, by simp [hε1], fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Every strong `ε`-merger on `A, B, C` with `0 ≤ ε` is a weak `(2 * ε)`-merger. -/
theorem IsStrongExtractingMergerOn.isWeakExtractingMergerOn [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {E : (Fin t → A) → B → C} (hE : IsStrongExtractingMergerOn ε E) :
    IsWeakExtractingMergerOn (2 * ε) E := fun X hX ↦
  let ⟨S, h1, h2⟩ := hE X hX; strong_goodSet_implies_weak_dist hε E X S h1 h2

/-- When `[Subsingleton B]`, a strong `ε`-merger is a weak `ε`-merger. -/
theorem IsStrongExtractingMergerOn.isWeakExtractingMergerOn_of_subsingleton [Fintype A]
    [Nonempty A] [Fintype B] [Nonempty B] [Subsingleton B] [Fintype C] [Nonempty C]
    {t : ℕ} {ε : ℝ} {E : (Fin t → A) → B → C} (hE : IsStrongExtractingMergerOn ε E) :
    IsWeakExtractingMergerOn ε E := fun X hX ↦
  (strong_goodSet_subsingleton_iff_weak_dist E X).mp (hE X hX)

/-- Every strong `(ε, s)`-multimerger with `0 ≤ ε` is a weak `(2 * ε, s)`-multimerger. -/
theorem IsStrongExtractingMultimergerOn.isWeakExtractingMultimergerOn [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {s : ℕ}
    {E : (Fin t → A) → B → C} (hE : IsStrongExtractingMultimergerOn ε s E) :
    IsWeakExtractingMultimergerOn (2 * ε) s E := fun X hX ↦
  let ⟨S, h1, h2⟩ := hE X hX; strong_goodSet_implies_weak_dist hε E X S h1 h2

/-- When `[Subsingleton B]`, a strong `(ε, s)`-multimerger is a weak `(ε, s)`-multimerger. -/
theorem IsStrongExtractingMultimergerOn.isWeakExtractingMultimergerOn_of_subsingleton
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Subsingleton B] [Fintype C] [Nonempty C]
    {t : ℕ} {ε : ℝ} {s : ℕ} {E : (Fin t → A) → B → C}
    (hE : IsStrongExtractingMultimergerOn ε s E) : IsWeakExtractingMultimergerOn ε s E :=
  fun X hX ↦ (strong_goodSet_subsingleton_iff_weak_dist E X).mp (hE X hX)

end ExtractingMergersOn

/-! ### Bitstring extracting mergers and multimergers -/

section ExtractingMergers

/-- Strong `(n, t, d, m, ε)`-extracting merger on `{0,1}^n`. -/
@[expose, nolint defsWithUnderscore]
def IsStrongExtractingMerger {n t d m : ℕ} (ε : ℝ)
    (E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)) : Prop :=
  IsStrongExtractingMergerOn ε E

/-- Characterization of `IsStrongExtractingMerger` in terms of `(1 - ε) * 2 ^ d` good seeds. -/
@[simp, grind =] theorem isStrongExtractingMerger_iff {n t d m : ℕ} {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsStrongExtractingMerger ε E ↔ ∀ X : PMF (Fin t → Fin n → Bool), IsSomewhereRandomSource t X →
      ∃ S : Finset (Fin d → Bool), (1 - ε) * (2 : ℝ) ^ d ≤ (S.card : ℝ) ∧ ∀ j ∈ S,
        Computability.statisticalDistance
          (X.map fun x ↦ E x j) (PMF.uniformFintype (Fin m → Bool)) ≤ ε := by
  change IsStrongExtractingMergerOn ε E ↔ _; simp

/-- Weak `(n, t, d, m, ε)`-extracting merger on `{0,1}^n`. -/
@[expose, nolint defsWithUnderscore]
def IsWeakExtractingMerger {n t d m : ℕ} (ε : ℝ)
    (E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)) : Prop :=
  IsWeakExtractingMergerOn ε E

/-- Characterization of `IsWeakExtractingMerger`. -/
@[simp, grind =] theorem isWeakExtractingMerger_iff {n t d m : ℕ} {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsWeakExtractingMerger ε E ↔ ∀ X : PMF (Fin t → Fin n → Bool), IsSomewhereRandomSource t X →
      Computability.statisticalDistance (X.bind fun x ↦ (PMF.uniformFintype (Fin d → Bool)).map
        fun j ↦ E x j) (PMF.uniformFintype (Fin m → Bool)) ≤ ε := Iff.rfl

/-- Strong `(n, d, t, m, ε, s)`-extracting multimerger on `{0,1}^n`. -/
@[expose, nolint defsWithUnderscore]
def IsStrongExtractingMultimerger {n t d m : ℕ} (ε : ℝ) (s : ℕ)
    (E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)) : Prop :=
  IsStrongExtractingMultimergerOn ε s E

/-- Characterization of `IsStrongExtractingMultimerger` via `(1 - ε) * 2 ^ d` good seeds. -/
@[simp, grind =] theorem isStrongExtractingMultimerger_iff {n t d m : ℕ} {ε : ℝ} {s : ℕ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsStrongExtractingMultimerger ε s E ↔ ∀ X : PMF (Fin t → Fin n → Bool),
      IsSWhereRandomSource t s X → ∃ S : Finset (Fin d → Bool),
        (1 - ε) * (2 : ℝ) ^ d ≤ (S.card : ℝ) ∧ ∀ j ∈ S, Computability.statisticalDistance
          (X.map fun x ↦ E x j) (PMF.uniformFintype (Fin m → Bool)) ≤ ε := by
  change IsStrongExtractingMultimergerOn ε s E ↔ _; simp

/-- Weak `(n, d, t, m, ε, s)`-extracting multimerger on `{0,1}^n`. -/
@[expose, nolint defsWithUnderscore]
def IsWeakExtractingMultimerger {n t d m : ℕ} (ε : ℝ) (s : ℕ)
    (E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)) : Prop :=
  IsWeakExtractingMultimergerOn ε s E

/-- Characterization of `IsWeakExtractingMultimerger`. -/
@[simp, grind =] theorem isWeakExtractingMultimerger_iff {n t d m : ℕ} {ε : ℝ} {s : ℕ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsWeakExtractingMultimerger ε s E ↔ ∀ X : PMF (Fin t → Fin n → Bool),
      IsSWhereRandomSource t s X → Computability.statisticalDistance (X.bind fun x ↦
        (PMF.uniformFintype (Fin d → Bool)).map fun j ↦ E x j)
        (PMF.uniformFintype (Fin m → Bool)) ≤ ε := Iff.rfl

/-- The `s = 1` case of `IsStrongExtractingMultimerger` is `IsStrongExtractingMerger`. -/
theorem isStrongExtractingMultimerger_one_iff {n t d m : ℕ} {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsStrongExtractingMultimerger ε 1 E ↔ IsStrongExtractingMerger ε E :=
  isStrongExtractingMultimergerOn_one_iff

/-- The `s = 1` case of `IsWeakExtractingMultimerger` is `IsWeakExtractingMerger`. -/
theorem isWeakExtractingMultimerger_one_iff {n t d m : ℕ} {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsWeakExtractingMultimerger ε 1 E ↔ IsWeakExtractingMerger ε E :=
  isWeakExtractingMultimergerOn_one_iff

/-- Every strong `ε`-extracting merger with `0 ≤ ε` is a weak `(2 * ε)`-extracting merger. -/
theorem IsStrongExtractingMerger.isWeakExtractingMerger {n t d m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsStrongExtractingMerger ε E) : IsWeakExtractingMerger (2 * ε) E :=
  IsStrongExtractingMergerOn.isWeakExtractingMergerOn hε hE

/-- When `d = 0`, every strong `ε`-merger is a weak `ε`-merger. -/
theorem IsStrongExtractingMerger.isWeakExtractingMerger_of_seed_zero {n t d m : ℕ} (hd : d = 0)
    {ε : ℝ} {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsStrongExtractingMerger ε E) : IsWeakExtractingMerger ε E := by
  subst hd; exact IsStrongExtractingMergerOn.isWeakExtractingMergerOn_of_subsingleton hE

/-- Every strong `(ε, s)`-multimerger with `0 ≤ ε` is a weak `(2 * ε, s)`-multimerger. -/
theorem IsStrongExtractingMultimerger.isWeakExtractingMultimerger {n t d m : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) {s : ℕ} {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsStrongExtractingMultimerger ε s E) : IsWeakExtractingMultimerger (2 * ε) s E :=
  IsStrongExtractingMultimergerOn.isWeakExtractingMultimergerOn hε hE

/-- When `d = 0`, every strong `(ε, s)`-multimerger is a weak `(ε, s)`-multimerger. -/
theorem IsStrongExtractingMultimerger.isWeakExtractingMultimerger_of_seed_zero {n t d m : ℕ}
    (hd : d = 0) {ε : ℝ} {s : ℕ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsStrongExtractingMultimerger ε s E) : IsWeakExtractingMultimerger ε s E := by
  subst hd; exact IsStrongExtractingMultimergerOn.isWeakExtractingMultimergerOn_of_subsingleton hE

/-- Transport `IsStrongExtractingMerger` to `IsStrongExtractingMergerOn` on `Fin (2 ^ _)`. -/
theorem isStrongExtractingMerger_iff_finTwoPow {n t d m : ℕ} {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsStrongExtractingMerger ε E ↔ IsStrongExtractingMergerOn ε (transportMerger
      (finTwoPowEquivBoolVec n) (finTwoPowEquivBoolVec d) (finTwoPowEquivBoolVec m).symm E) :=
  (isStrongExtractingMergerOn_transportMerger_iff _ _ _).symm

/-- Transport `IsWeakExtractingMerger` to `IsWeakExtractingMergerOn` on `Fin (2 ^ _)`. -/
theorem isWeakExtractingMerger_iff_finTwoPow {n t d m : ℕ} {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsWeakExtractingMerger ε E ↔ IsWeakExtractingMergerOn ε (transportMerger
      (finTwoPowEquivBoolVec n) (finTwoPowEquivBoolVec d) (finTwoPowEquivBoolVec m).symm E) :=
  (isWeakExtractingMergerOn_transportMerger_iff _ _ _).symm

/-- Transport `IsStrongExtractingMultimerger` to `IsStrongExtractingMultimergerOn`. -/
theorem isStrongExtractingMultimerger_iff_finTwoPow {n t d m : ℕ} {ε : ℝ} {s : ℕ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsStrongExtractingMultimerger ε s E ↔ IsStrongExtractingMultimergerOn ε s (transportMerger
      (finTwoPowEquivBoolVec n) (finTwoPowEquivBoolVec d) (finTwoPowEquivBoolVec m).symm E) :=
  (isStrongExtractingMultimergerOn_transportMerger_iff _ _ _).symm

/-- Transport `IsWeakExtractingMultimerger` to `IsWeakExtractingMultimergerOn`. -/
theorem isWeakExtractingMultimerger_iff_finTwoPow {n t d m : ℕ} {ε : ℝ} {s : ℕ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)} :
    IsWeakExtractingMultimerger ε s E ↔ IsWeakExtractingMultimergerOn ε s (transportMerger
      (finTwoPowEquivBoolVec n) (finTwoPowEquivBoolVec d) (finTwoPowEquivBoolVec m).symm E) :=
  (isWeakExtractingMultimergerOn_transportMerger_iff _ _ _).symm

end ExtractingMergers

/-! ### Concrete nontrivial positive, negative, and separation witnesses -/

section Witnesses

private lemma univ_fin_one_bool_pair (b : Fin 1 → Bool) :
    let b' : Fin 1 → Bool := fun _ ↦ !b 0
    b ≠ b' ∧ (Finset.univ : Finset (Fin 1 → Bool)) = {b, b'} :=
  ⟨fun h ↦ by cases hb : b 0 <;> simpa [hb] using congrFun h 0, by
    ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hf : f 0 = b 0
    · left; ext i; rw [Fin.eq_zero i]; exact hf
    · right; ext i; rw [Fin.eq_zero i]; cases hb : b 0 <;> cases hfi : f 0 <;> simp_all⟩

private lemma statisticalDistance_fin_one_bool_eq (P : PMF (Fin 1 → Bool)) :
    Computability.statisticalDistance P (PMF.uniformFintype (Fin 1 → Bool)) =
      |(P fun _ ↦ false).toReal - 1 / 2| := by
  let b₀ : Fin 1 → Bool := fun _ ↦ false; let b₁ : Fin 1 → Bool := fun _ ↦ !b₀ 0
  obtain ⟨hne, huniv⟩ := univ_fin_one_bool_pair b₀
  have hsum : (P b₀).toReal + (P b₁).toReal = 1 := by
    have h1 := P.isProbDist_toProbDist.sum_eq_one
    simp_rw [PMF.toProbDist_apply] at h1; rwa [huniv, Finset.sum_pair hne] at h1
  have hunif : ∀ b : Fin 1 → Bool, (PMF.uniformFintype (Fin 1 → Bool) b).toReal = 1 / 2 :=
    fun b ↦ by rw [PMF.uniformFintype_apply]; simp
  rw [Computability.statisticalDistance_def, huniv, Finset.sum_pair hne, hunif b₀, hunif b₁,
    show (P b₁).toReal - (1 / 2 : ℝ) = -((P b₀).toReal - (1 / 2 : ℝ)) by linarith, abs_neg]; ring

private lemma not_isSWhere_full_of_coord_eq {D₀ : Type*} [Fintype D₀] [Nonempty D₀] {t : ℕ}
    {a b : Fin t} (hab : a ≠ b) (g : D₀ → Fin t → Fin 1 → Bool) (hg : ∀ y, g y a 0 = g y b 0) :
    ¬ IsSWhereRandomSource t t ((PMF.uniformFintype D₀).map g) := by
  rintro ⟨_, ι, hι⟩; have hbij := Finite.injective_iff_bijective.mp ι.injective
  obtain ⟨ja, hja⟩ := hbij.2 a; obtain ⟨jb, hjb⟩ := hbij.2 b
  have hne : ja ≠ jb := fun h ↦ hab (hja.symm.trans (h ▸ hjb))
  let z : Fin t → Fin 1 → Bool := fun j _ ↦ if j = ja then true else false
  have hzx : (((PMF.uniformFintype D₀).map g).map fun x j ↦ x (ι j)) z = 0 := by
    rw [PMF.map_comp, PMF.map_apply]; refine (tsum_congr fun y ↦ ?_).trans tsum_zero
    have hneq : z ≠ fun j ↦ g y (ι j) := fun heq ↦ by
      have ha := congrFun (congrFun heq ja) 0; have hb := congrFun (congrFun heq jb) 0
      rw [show z ja 0 = true by simp [z], hja] at ha
      rw [show z jb 0 = false by simp [z, hne.symm], hjb] at hb
      exact Bool.false_ne_true (hb.trans ((hg y).symm.trans ha.symm))
    simp [hneq]
  exact (by simp : PMF.uniformFintype (Fin t → Fin 1 → Bool) z ≠ 0) (hι ▸ hzx)

/-- Positive nontrivial witness for `IsSomewhereRandomSource`. -/
theorem exists_nontrivial_isSomewhereRandomSource : ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D)
    (_ : Nontrivial D) (X : PMF (Fin 2 → D)), IsSomewhereRandomSource 2 X :=
  ⟨Fin 1 → Bool, inferInstance, inferInstance, inferInstance,
    pairFirstSource (fun _ _ ↦ false), isSomewhereRandomSource_pairFirstSource _⟩

/-- Negative nontrivial witness for `IsSomewhereRandomSource`. -/
theorem exists_nontrivial_not_isSomewhereRandomSource : ∃ (D : Type) (_ : Fintype D)
    (_ : Nonempty D) (_ : Nontrivial D) (X : PMF (Fin 2 → D)), ¬ IsSomewhereRandomSource 2 X := by
  refine ⟨Fin 1 → Bool, inferInstance, inferInstance, inferInstance,
    PMF.pure (fun _ _ ↦ false), fun ⟨i, hi⟩ ↦ ?_⟩
  have hdist := congrArg (fun p ↦ Computability.statisticalDistance p
    (PMF.uniformFintype (Fin 1 → Bool))) hi
  rw [PMF.pure_map, statisticalDistance_fin_one_bool_eq, Computability.statisticalDistance_self]
    at hdist
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] at hdist; norm_num at hdist

/-- Positive nontrivial witness for `IsSWhereRandomSource` (`3`-part `2`-where, not `3`-where). -/
theorem exists_nontrivial_isSWhereRandomSource_not_full : ∃ (D : Type) (_ : Fintype D)
    (_ : Nonempty D) (_ : Nontrivial D) (X : PMF (Fin 3 → D)),
    IsSWhereRandomSource 3 2 X ∧ ¬ IsSWhereRandomSource 3 3 X := by
  let g : (Fin 2 → Fin 1 → Bool) → Fin 3 → Fin 1 → Bool := fun y ↦ ![y 0, y 1, y 0]
  let ι : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective 2⟩
  refine ⟨Fin 1 → Bool, inferInstance, inferInstance, inferInstance, (PMF.uniformFintype _).map g,
    ⟨by norm_num, ι, ?_⟩,
    not_isSWhere_full_of_coord_eq (by decide : (0 : Fin 3) ≠ 2) g (fun _ ↦ rfl)⟩
  rw [PMF.map_comp, show (fun x : Fin 3 → Fin 1 → Bool ↦ fun j : Fin 2 ↦ x (ι j)) ∘ g = id by
    ext y j; fin_cases j <;> rfl, PMF.map_id]

/-- Separating witness between `1`-where (somewhere-random) and `2`-where random sources. -/
theorem exists_nontrivial_isSomewhereRandomSource_not_twoWhere : ∃ (D : Type) (_ : Fintype D)
    (_ : Nonempty D) (_ : Nontrivial D) (X : PMF (Fin 2 → D)),
    IsSomewhereRandomSource 2 X ∧ ¬ IsSWhereRandomSource 2 2 X :=
  ⟨Fin 1 → Bool, inferInstance, inferInstance, inferInstance,
    pairFirstSource id, isSomewhereRandomSource_pairFirstSource id,
    not_isSWhere_full_of_coord_eq (by decide : (0 : Fin 2) ≠ 1)
      (fun x : Fin 1 → Bool ↦ ![x, id x]) (fun _ ↦ rfl)⟩

/-- Concrete `1`-bit seed selector on `2` inputs of length `1`. -/
@[expose, nolint defsWithUnderscore]
def coordSelect (x : Fin 2 → Fin 1 → Bool) (j : Fin 1 → Bool) : Fin 1 → Bool :=
  if j 0 then x 1 else x 0

/-- Definitional unfolding of `coordSelect`. -/
theorem coordSelect_def : coordSelect = fun x j ↦ if j 0 then x 1 else x 0 := rfl

/-- Pointwise evaluation of `coordSelect`. -/
@[simp, grind =] theorem coordSelect_apply (x : Fin 2 → Fin 1 → Bool) (j : Fin 1 → Bool) :
    coordSelect x j = if j 0 then x 1 else x 0 := rfl

/-- `coordSelect` is a strong `(1, 2, 1, 1, 1/2)`-extracting merger. -/
theorem isStrongExtractingMerger_coordSelect :
    IsStrongExtractingMerger (1 / 2 : ℝ) coordSelect := by
  rw [isStrongExtractingMerger_iff]; rintro X ⟨i, hi⟩; fin_cases i <;> dsimp at hi
  · refine ⟨{fun _ ↦ false}, by norm_num, fun j hj ↦ ?_⟩
    rw [Finset.mem_singleton.mp hj, show (X.map fun x ↦ coordSelect x fun _ ↦ false) =
      X.map fun x ↦ x 0 from rfl, hi, Computability.statisticalDistance_self]; norm_num
  · refine ⟨{fun _ ↦ true}, by norm_num, fun j hj ↦ ?_⟩
    rw [Finset.mem_singleton.mp hj, show (X.map fun x ↦ coordSelect x fun _ ↦ true) =
      X.map fun x ↦ x 1 from rfl, hi, Computability.statisticalDistance_self]; norm_num

/-- `coordSelect` is a weak `(1, 2, 1, 1, 1/4)`-extracting merger. -/
theorem isWeakExtractingMerger_coordSelect : IsWeakExtractingMerger (1 / 4 : ℝ) coordSelect := by
  rw [isWeakExtractingMerger_iff]; rintro X ⟨i, hi⟩; rw [bind_uniformFintype_map_comm]
  let j₀ : Fin 1 → Bool := fun _ ↦ false; let j₁ : Fin 1 → Bool := fun _ ↦ !j₀ 0
  obtain ⟨hne, huniv⟩ := univ_fin_one_bool_pair j₀
  have hle : ∀ P : PMF (Fin 1 → Bool),
      Computability.statisticalDistance P (PMF.uniformFintype (Fin 1 → Bool)) ≤ 1 / 2 := fun P ↦ by
    rw [statisticalDistance_fin_one_bool_eq]
    have h0 : 0 ≤ (P fun _ ↦ false).toReal := ENNReal.toReal_nonneg
    have h1 : (P fun _ ↦ false).toReal ≤ 1 := by
      simpa using P.isProbDist_toProbDist.le_one (fun _ ↦ false)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound := statisticalDistance_bind_le_sum (PMF.uniformFintype (Fin 1 → Bool))
    (fun j ↦ X.map fun x ↦ coordSelect x j) (PMF.uniformFintype (Fin 1 → Bool))
  rw [huniv, Finset.sum_pair hne] at hbound
  simp_rw [show ∀ j : Fin 1 → Bool, (PMF.uniformFintype (Fin 1 → Bool) j).toReal = 1 / 2 from
    fun j ↦ by rw [PMF.uniformFintype_apply]; simp] at hbound
  fin_cases i <;> dsimp at hi
  · rw [show X.map (fun x ↦ coordSelect x j₀) = PMF.uniformFintype (Fin 1 → Bool) by
      simpa [j₀] using hi, Computability.statisticalDistance_self] at hbound
    linarith [hle (X.map fun x ↦ coordSelect x j₁)]
  · rw [show X.map (fun x ↦ coordSelect x j₁) = PMF.uniformFintype (Fin 1 → Bool) by
      simpa [j₁, j₀] using hi, Computability.statisticalDistance_self] at hbound
    linarith [hle (X.map fun x ↦ coordSelect x j₀)]

/-- Separation witness: `coordSelect` is a weak `1/4`-merger, yet NOT a strong `1/4`-merger. -/
theorem not_isStrongExtractingMerger_coordSelect :
    ¬ IsStrongExtractingMerger (1 / 4 : ℝ) coordSelect := by
  rw [isStrongExtractingMerger_iff]; push Not
  refine ⟨pairFirstSource (fun _ _ ↦ false), isSomewhereRandomSource_pairFirstSource _, ?_⟩
  intro S hScard; let j₁ : Fin 1 → Bool := fun _ ↦ true
  have hj₁ : j₁ ∈ S := by
    by_contra hnot
    have hle := Finset.card_le_card (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ hnot (heq ▸ hj), Finset.mem_univ j⟩ : S ⊆ Finset.univ.erase j₁)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₁)] at hle; norm_num at hScard
    linarith [(by exact_mod_cast (by simpa using hle : S.card ≤ 1) : (S.card : ℝ) ≤ 1)]
  refine ⟨j₁, hj₁, ?_⟩
  rw [pairFirstSource_def, PMF.map_comp,
    show (fun x ↦ coordSelect x j₁) ∘ (fun x ↦ ![x, fun _ ↦ false]) =
      Function.const (Fin 1 → Bool) (fun _ ↦ false) by ext x k; simp [j₁],
    PMF.map_const, statisticalDistance_fin_one_bool_eq]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]; norm_num

/-- Concrete seedless `2`-input `1`-bit XOR map `(x₀, x₁) ↦ x₀ ⊕ x₁`. -/
@[expose, nolint defsWithUnderscore]
def xorPair (x : Fin 2 → Fin 1 → Bool) (_ : Fin 0 → Bool) : Fin 1 → Bool :=
  fun k ↦ xor (x 0 k) (x 1 k)

/-- Definitional unfolding of `xorPair`. -/
theorem xorPair_def : xorPair = fun x _ k ↦ xor (x 0 k) (x 1 k) := rfl

/-- Pointwise evaluation of `xorPair`. -/
@[simp, grind =] theorem xorPair_apply (x : Fin 2 → Fin 1 → Bool) (j : Fin 0 → Bool) (k : Fin 1) :
    xorPair x j k = xor (x 0 k) (x 1 k) := rfl

/-- Positive nontrivial witness: `xorPair` is a strong `(1, 0, 2, 1, 0, 2)`-multimerger. -/
theorem isStrongExtractingMultimerger_xorPair :
    IsStrongExtractingMultimerger (0 : ℝ) 2 xorPair := by
  rw [isStrongExtractingMultimerger_iff]; rintro X ⟨_, ι, hι⟩
  refine ⟨Finset.univ, by simp, fun j _ ↦ ?_⟩
  let eι := Equiv.ofBijective ι (Finite.injective_iff_bijective.mp ι.injective)
  let f : (Fin 2 → Fin 1 → Bool) → (Fin 1 → Bool) :=
    fun y k ↦ xor (y (eι.symm 0) k) (y (eι.symm 1) k)
  rw [show (fun x : Fin 2 → Fin 1 → Bool ↦ xorPair x j) = f ∘ (fun x j' ↦ x (ι j')) by
    ext x k; have h0 : ι (eι.symm 0) = 0 := eι.apply_symm_apply 0
    have h1 : ι (eι.symm 1) = 1 := eι.apply_symm_apply 1; simp [f, h0, h1],
    ← PMF.map_comp, hι]
  classical
  let inv : (Fin 2 → Fin 1 → Bool) ≃ (Fin 1 → Bool) × (Fin 1 → Bool) :=
    { toFun := fun y ↦ (f y, y (eι.symm 1))
      invFun := fun p i ↦ if i = eι.symm 0 then (fun k ↦ xor (p.1 k) (p.2 k)) else p.2
      left_inv := fun y ↦ by
        ext i k; rcases eq_or_ne i (eι.symm 0) with rfl | hi
        · simp [f]
        · have hi1 : i = eι.symm 1 := by
            have hne := eι.symm.injective.ne (by decide : (0 : Fin 2) ≠ 1)
            have := i.isLt; have := (eι.symm 0).isLt; have := (eι.symm 1).isLt; ext; omega
          simp [hi1]
      right_inv := fun p ↦ by
        have hne := eι.symm.injective.ne (by decide : (1 : Fin 2) ≠ 0); ext k <;> simp [f, hne] }
  rw [show f = Prod.fst ∘ inv from rfl, ← PMF.map_comp, map_uniformFintype_equiv inv,
    map_uniformFintype_fst, Computability.statisticalDistance_self]

/-- Negative witness: for `ε < 1 / 2`, `xorPair` is NOT a weak `ε`-extracting merger. -/
theorem not_isWeakExtractingMerger_xorPair {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsWeakExtractingMerger ε xorPair := by
  rw [isWeakExtractingMerger_iff]; push Not
  refine ⟨pairFirstSource id, isSomewhereRandomSource_pairFirstSource id, ?_⟩
  have hunif0 : PMF.uniformFintype (Fin 0 → Bool) = PMF.pure Fin.elim0 := by
    ext j; rw [Subsingleton.elim j Fin.elim0, PMF.uniformFintype_apply, Fintype.card_fun,
      Fintype.card_fin, pow_zero, Nat.cast_one, inv_one]; simp [PMF.pure_apply]
  rw [show ((pairFirstSource (id : (Fin 1 → Bool) → Fin 1 → Bool)).bind fun x ↦
      (PMF.uniformFintype (Fin 0 → Bool)).map fun j ↦ xorPair x j) = PMF.pure (fun _ ↦ false) by
      rw [hunif0]; simp only [PMF.pure_map]
      change ((pairFirstSource _).bind (PMF.pure ∘ fun x ↦ xorPair x Fin.elim0)) = _
      rw [PMF.bind_pure_comp, pairFirstSource_def, PMF.map_comp,
        show (fun x ↦ xorPair x Fin.elim0) ∘ (fun x : Fin 1 → Bool ↦ ![x, id x]) =
          Function.const (Fin 1 → Bool) (fun _ ↦ false) by ext x k; simp, PMF.map_const],
    statisticalDistance_fin_one_bool_eq]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]; norm_num; exact hε

/-- For `ε < 1 / 2`, `xorPair` is NOT a strong `ε`-extracting merger. -/
theorem not_isStrongExtractingMerger_xorPair {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsStrongExtractingMerger ε xorPair := fun h ↦ not_isWeakExtractingMerger_xorPair hε
  (h.isWeakExtractingMerger_of_seed_zero rfl)

/-- Concrete `[Nontrivial]` witness on `Fin 2, Fin 2, Fin 2` via `finTwoPowEquivBoolVec`. -/
theorem exists_nontrivial_strong_and_weak_merger_fin :
    (∃ E : (Fin 2 → Fin 2) → Fin 2 → Fin 2, IsStrongExtractingMergerOn (1 / 2 : ℝ) E ∧
      IsWeakExtractingMergerOn (1 / 4 : ℝ) E ∧ ¬ IsStrongExtractingMergerOn (1 / 4 : ℝ) E) ∧
    (∃ E : (Fin 2 → Fin 2) → Fin 1 → Fin 2,
      IsStrongExtractingMultimergerOn (0 : ℝ) 2 E ∧ ¬ IsWeakExtractingMergerOn (1 / 4 : ℝ) E) :=
  ⟨⟨_, isStrongExtractingMerger_iff_finTwoPow.mp isStrongExtractingMerger_coordSelect,
      isWeakExtractingMerger_iff_finTwoPow.mp isWeakExtractingMerger_coordSelect,
      fun h ↦ not_isStrongExtractingMerger_coordSelect
        (isStrongExtractingMerger_iff_finTwoPow.mpr h)⟩,
   ⟨_, isStrongExtractingMultimerger_iff_finTwoPow.mp isStrongExtractingMultimerger_xorPair,
      fun h ↦ not_isWeakExtractingMerger_xorPair (by norm_num)
        (isWeakExtractingMerger_iff_finTwoPow.mpr h)⟩⟩

end Witnesses

end Papers.arxiv_2306_16915
