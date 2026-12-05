module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.Commutators
public import Papers.arxiv_2310_07474.LocalCentralNilpotency
public import Mathlib.Order.OrderIsoNat

/-!
# Central Nilpotency for Ideals and the Fitting Ideal

Formalization of the first part of Section 5 (`\label{sec:bnilp}`, lines 845–955) of
arXiv:2310.07474: lower and upper $B$-central series of an ideal, $B$-centrally nilpotent ideals
and their class (Definition `\ref{definitioncentralnilp}`), distributivity of ideal commutators
over joins (Lemma `\ref{lema:propietats_commut}`), Fitting's theorem for $B$-centrally nilpotent
ideals (Theorem `\ref{teo:Fitting-brace}`), the Fitting ideal $\mathrm{Fit}(B)$ and its
$B$-central nilpotency in noetherian braces (Corollary `\ref{cor:noetherian_Fit}`), centrality of
minimal ideals against $B$-centrally nilpotent ideals (Lemma `\ref{idealcentralizzato}`),
characterization of $\mathrm{Fit}(B)$ as the intersection of chief-factor centralizers (Theorem
`\ref{teo:Fit_centralisers}`), and self-centralization of the Fitting ideal in solvable braces
(Theorem `\ref{prop:Fiting_autocent_soluble}`).

## Main declarations

- **Lower and upper $B$-central series**: `Papers.arxiv_2310_07474.lowerBCentralSeries`,
  `Papers.arxiv_2310_07474.upperBCentralSeries`,
  `Papers.arxiv_2310_07474.upperBCentralSeries_succ_eq_inf_factorCentralizer`,
  `Papers.arxiv_2310_07474.lowerBCentralSeries_quotient_le_center`.
- **$B$-central nilpotency (Definition `\ref{definitioncentralnilp}`)**:
  `Papers.arxiv_2310_07474.IsBCentrallyNilpotent`,
  `Papers.arxiv_2310_07474.bCentralNilpotencyClass`,
  `Papers.arxiv_2310_07474.isBCentrallyNilpotent_iff_upperBCentralSeries`,
  `Papers.arxiv_2310_07474.isBCentrallyNilpotent_iff_exists_idealChain`,
  `Papers.arxiv_2310_07474.isBCentrallyNilpotent_top_iff`,
  `Papers.arxiv_2310_07474.IsBCentrallyNilpotent.map_quotient`,
  `Papers.arxiv_2310_07474.IsBCentrallyNilpotent.inf_subbrace`,
  `Papers.arxiv_2310_07474.IsBCentrallyNilpotent.isCentrallyNilpotent`.
- **Commutator distributivity and Fitting theorem**:
  `Papers.arxiv_2310_07474.idealCommutator_sup_right_eq`,
  `Papers.arxiv_2310_07474.iteratedIdealCommutator`,
  `Papers.arxiv_2310_07474.IsBCentrallyNilpotent.sup`,
  `Papers.arxiv_2310_07474.bCentralNilpotencyClass_sup_le`.
- **Fitting ideal, noetherian braces, chief-factor centralizers, and solvability**:
  `Papers.arxiv_2310_07474.fittingIdeal`,
  `Papers.arxiv_2310_07474.IsNoetherianBrace`,
  `Papers.arxiv_2310_07474.isBCentrallyNilpotent_fittingIdeal_of_noetherian`,
  `Papers.arxiv_2310_07474.isBCentrallyNilpotent_fittingIdeal_of_finite`,
  `Papers.arxiv_2310_07474.idealCommutator_eq_bot_of_isMinimal_of_isBCentrallyNilpotent`,
  `Papers.arxiv_2310_07474.wellFoundedGT_ideal_of_isChiefSeries`,
  `Papers.arxiv_2310_07474.fittingIdeal_eq_iInf_factorCentralizer`,
  `Papers.arxiv_2310_07474.centralizer_fittingIdeal_quotient_no_nonzero_solvableIdeal`,
  `Papers.arxiv_2310_07474.centralizer_fittingIdeal_le_of_isSolvable`,
  `Papers.arxiv_2310_07474.centralizer_fittingIdeal_eq_idealCore_center_of_isSolvable`.

## Source correspondence

- `main.tex` (arXiv:2310.07474, L845–955):
  - L850–853: `lowerBCentralSeries`, `upperBCentralSeries`,
    `lowerBCentralSeries_quotient_le_center`.
  - Definition `\label{definitioncentralnilp}` (L856–864): `IsBCentrallyNilpotent`,
    `bCentralNilpotencyClass`, `isBCentrallyNilpotent_iff_upperBCentralSeries`,
    `isBCentrallyNilpotent_iff_exists_idealChain`, `isBCentrallyNilpotent_top_iff`,
    `IsBCentrallyNilpotent.map_quotient`, `IsBCentrallyNilpotent.inf_subbrace`,
    `IsBCentrallyNilpotent.isCentrallyNilpotent`.
  - Lemma `\label{lema:propietats_commut}` (L867–878): `idealCommutator_sup_right_eq`.
  - Theorem `\label{teo:Fitting-brace}` (L882–896): `iteratedIdealCommutator`,
    `IsBCentrallyNilpotent.sup`, `bCentralNilpotencyClass_sup_le`.
  - Fitting ideal & Corollary `\label{cor:noetherian_Fit}` (L903–912): `fittingIdeal`,
    `IsNoetherianBrace`, `isBCentrallyNilpotent_fittingIdeal_of_noetherian`.
  - Lemma `\label{idealcentralizzato}` (L924–929):
    `idealCommutator_eq_bot_of_isMinimal_of_isBCentrallyNilpotent`.
  - Theorem `\label{teo:Fit_centralisers}` (L933–943): `wellFoundedGT_ideal_of_isChiefSeries`,
    `fittingIdeal_eq_iInf_factorCentralizer`.
  - Theorem `\label{prop:Fiting_autocent_soluble}` (L946–954):
    `centralizer_fittingIdeal_quotient_no_nonzero_solvableIdeal`,
    `centralizer_fittingIdeal_le_of_isSolvable`,
    `centralizer_fittingIdeal_eq_idealCore_center_of_isSolvable`.

## Formalization Notes

- **Erratum 1** (Definition `\ref{definitioncentralnilp}`, L857–859): L857 misprints
  `$\zeta_n(I)^B = 0$` for `$\zeta_n(I)^B = I$` (`isBCentrallyNilpotent_iff_upperBCentralSeries`);
  L859 writes a chain of ideals of $I$ instead of ideals of $B$
  (`isBCentrallyNilpotent_iff_exists_idealChain`).
- **Erratum 2** (Theorem `\ref{prop:Fiting_autocent_soluble}`, L948 & L953): in a solvable brace
  $B$ with $F = \mathrm{Fit}(B)$, $\mathrm{C}_B(F) \le F$ implies
  $\mathrm{C}_B(F) = \zeta(F)_B$ (the $B$-ideal core of $\zeta(F)$), rather than $\zeta(F)$ itself
  (which need not be an ideal of $B$; cf. `SmallBrace(32, 14649)`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

/-! ### 1. Lower and Upper $B$-Central Series of an Ideal -/

section BCentralSeries

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- For an ideal $I$ of $A$ and an ideal $K \le I$ of $A$, $K$ is contained in $\zeta(I)$ (viewed
inside $A$) if and only if $[K, I]^A = \bot$. -/
theorem ideal_toSubbrace_le_center_iff {I K : Ideal A} (hKI : K ≤ I) :
    K.toSubbrace ≤ (center I).toSubbrace.map I.subtype ↔ idealCommutator K I = ⊥ := by
  constructor
  · intro hle
    rw [eq_bot_iff, idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff,
      addCommSubgroup_le_iff]
    refine ⟨fun x hx y hy ↦ ?_, fun y hy x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · obtain ⟨⟨z, hzI⟩, hzC, rfl⟩ := hle hx
      have hs := (mem_center_iff_star_eq_zero.mp hzC).1 ⟨y, hy⟩
      exact Ideal.mem_bot.mpr (congrArg Subtype.val hs)
    · obtain ⟨⟨z, hzI⟩, hzC, rfl⟩ := hle hx
      have hs := (mem_center_iff_star_eq_zero.mp hzC).2.1 ⟨y, hy⟩
      exact Ideal.mem_bot.mpr (congrArg Subtype.val hs)
    · obtain ⟨⟨z, hzI⟩, hzC, rfl⟩ := hle hx
      have hs := (mem_center_iff_star_eq_zero.mp hzC).2.2 ⟨y, hy⟩
      exact Ideal.mem_bot.mpr (congrArg Subtype.val hs)
  · intro hcomm x hx
    refine ⟨⟨x, hKI hx⟩, mem_center_iff_star_eq_zero.mpr ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩, rfl⟩
    · exact Subtype.ext (Ideal.mem_bot.mp (hcomm ▸ star_mem_idealCommutator_left hx y.2))
    · exact Subtype.ext (Ideal.mem_bot.mp (hcomm ▸ star_mem_idealCommutator_right hx y.2))
    · exact Subtype.ext (Ideal.mem_bot.mp (hcomm ▸ addComm_mem_idealCommutator hx y.2))

/-- For ideals $J \le K \le I$ of $A$, the quotient ideal $K / J$ lies in $\zeta(I / J)$ (as a
subbrace of $A / J$) if and only if $[K, I]^A \le J$. -/
theorem map_quotient_le_center_ideal_iff {I J K : Ideal A} (hKI : K ≤ I) :
    (K.map (Ideal.Quotient.mk_surjective J)).toSubbrace ≤
      (center (I.map (Ideal.Quotient.mk_surjective J))).toSubbrace.map
        (I.map (Ideal.Quotient.mk_surjective J)).subtype ↔
      idealCommutator K I ≤ J := by
  have hmapKI : K.map (Ideal.Quotient.mk_surjective J) ≤
      I.map (Ideal.Quotient.mk_surjective J) := fun _ ⟨a, ha, hEq⟩ ↦ ⟨a, hKI ha, hEq⟩
  rw [ideal_toSubbrace_le_center_iff hmapKI, ← map_idealCommutator (Ideal.Quotient.mk_surjective J)]
  constructor
  · intro hbot a ha
    have hmem : Ideal.Quotient.mk J a ∈
        (idealCommutator K I).map (Ideal.Quotient.mk_surjective J) := ⟨a, ha, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact (Ideal.Quotient.mk_eq_zero_iff J).mp hmem
  · intro hle
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Ideal.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff J).mpr (hle ha))

/-- The $A$-ideal core of $\zeta(I)$ (viewed as a subbrace of $A$) equals $I \cap \mathrm{C}_A(I)$.
-/
theorem idealCore_center_eq_inf_centralizer (I : Ideal A) :
    idealCore ((center I).toSubbrace.map I.subtype) = I ⊓ Ideal.centralizer I := by
  refine le_antisymm ?_ ?_
  · have hleI : idealCore ((center I).toSubbrace.map I.subtype) ≤ I := fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := idealCore_le _ hx; exact y.2
    refine le_inf hleI (Ideal.le_centralizer_iff.mpr ?_)
    exact (ideal_toSubbrace_le_center_iff hleI).mp (idealCore_le _)
  · rw [le_idealCore_iff, ideal_toSubbrace_le_center_iff inf_le_left]
    exact eq_bot_iff.mpr ((idealCommutator_mono inf_le_right le_rfl).trans
      (Ideal.idealCommutator_centralizer_eq_bot I).le)

/-- The **lower $B$-central series** of an ideal $I \trianglelefteq A$ (0-indexed:
`lowerBCentralSeries I 0 = I` corresponds to $\Gamma_1(I)^B = I$, and
`lowerBCentralSeries I (n + 1) = idealCommutator (lowerBCentralSeries I n) I` corresponds to
$\Gamma_{n+2}(I)^B = [\Gamma_{n+1}(I)^B, I]^B$). Thus `lowerBCentralSeries ⊤ n =
lowerCentralSeries A n`. -/
def lowerBCentralSeries (I : Ideal A) : ℕ → Ideal A
  | 0 => I
  | n + 1 => idealCommutator (lowerBCentralSeries I n) I

theorem lowerBCentralSeries_def (I : Ideal A) (n : ℕ) :
    lowerBCentralSeries I n = Nat.rec I (fun _ K ↦ idealCommutator K I) n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun K ↦ idealCommutator K I) ih

@[simp, grind =]
theorem lowerBCentralSeries_zero (I : Ideal A) : lowerBCentralSeries I 0 = I := by rfl

@[simp, grind =]
theorem lowerBCentralSeries_succ (I : Ideal A) (n : ℕ) :
    lowerBCentralSeries I (n + 1) = idealCommutator (lowerBCentralSeries I n) I := by rfl

/-- `lowerBCentralSeries I` is antitone. -/
theorem lowerBCentralSeries_antitone (I : Ideal A) : Antitone (lowerBCentralSeries I) :=
  antitone_nat_of_succ_le fun n ↦ idealCommutator_le_left (lowerBCentralSeries I n) I

/-- `lowerBCentralSeries I n ≤ I` for all $n$. -/
theorem lowerBCentralSeries_le (I : Ideal A) (n : ℕ) : lowerBCentralSeries I n ≤ I :=
  lowerBCentralSeries_antitone I (Nat.zero_le n)

/-- Monotonicity of `lowerBCentralSeries` in the ideal argument. -/
theorem lowerBCentralSeries_mono {I J : Ideal A} (hIJ : I ≤ J) (n : ℕ) :
    lowerBCentralSeries I n ≤ lowerBCentralSeries J n := by
  induction n with
  | zero => exact hIJ
  | succ _ ih => exact idealCommutator_mono ih hIJ

/-- For $I = \top$, the lower $B$-central series coincides with `lowerCentralSeries A`. -/
theorem lowerBCentralSeries_top_eq (n : ℕ) :
    lowerBCentralSeries (⊤ : Ideal A) n = lowerCentralSeries A n := by
  induction n with
  | zero => rw [lowerBCentralSeries_zero, lowerCentralSeries_zero]
  | succ n ih => rw [lowerBCentralSeries_succ, lowerCentralSeries_succ, ih]

/-- Surjective skew left brace homomorphisms preserve `lowerBCentralSeries`. -/
theorem map_lowerBCentralSeries {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (I : Ideal A) (n : ℕ) :
    (lowerBCentralSeries I n).map hf = lowerBCentralSeries (I.map hf) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lowerBCentralSeries_succ, map_idealCommutator hf, ih, lowerBCentralSeries_succ]

/-- For every $n$, $\Gamma_n(I)^B / \Gamma_{n+1}(I)^B \le \zeta(I / \Gamma_{n+1}(I)^B)$ (L853). -/
theorem lowerBCentralSeries_quotient_le_center (I : Ideal A) (n : ℕ) :
    ((lowerBCentralSeries I n).map
      (Ideal.Quotient.mk_surjective (lowerBCentralSeries I (n + 1)))).toSubbrace ≤
      (center (I.map
        (Ideal.Quotient.mk_surjective (lowerBCentralSeries I (n + 1))))).toSubbrace.map
        (I.map (Ideal.Quotient.mk_surjective (lowerBCentralSeries I (n + 1)))).subtype :=
  (map_quotient_le_center_ideal_iff (lowerBCentralSeries_le I n)).mpr le_rfl

/-- The **upper $B$-central series** $\zeta_n(I)^B$ of an ideal $I \trianglelefteq A$ (L853):
$\zeta_0(I)^B = \bot$ and $\zeta_{n+1}(I)^B / \zeta_n(I)^B =
\zeta(I / \zeta_n(I)^B)_{B / \zeta_n(I)^B}$. -/
noncomputable def upperBCentralSeries (I : Ideal A) : ℕ → Ideal A
  | 0 => ⊥
  | n + 1 =>
      (idealCore ((center (I.map (Ideal.Quotient.mk_surjective
        (upperBCentralSeries I n)))).toSubbrace.map
          (I.map (Ideal.Quotient.mk_surjective (upperBCentralSeries I n))).subtype)).comap
        (Ideal.Quotient.mk (upperBCentralSeries I n))

@[simp, grind =]
theorem upperBCentralSeries_zero (I : Ideal A) : upperBCentralSeries I 0 = ⊥ := by rfl

theorem upperBCentralSeries_succ (I : Ideal A) (n : ℕ) :
    upperBCentralSeries I (n + 1) =
      (idealCore ((center (I.map (Ideal.Quotient.mk_surjective
        (upperBCentralSeries I n)))).toSubbrace.map
          (I.map (Ideal.Quotient.mk_surjective (upperBCentralSeries I n))).subtype)).comap
        (Ideal.Quotient.mk (upperBCentralSeries I n)) := by rfl

/-- Monotonicity of `upperBCentralSeries I`. -/
theorem upperBCentralSeries_mono (I : Ideal A) : Monotone (upperBCentralSeries I) :=
  monotone_nat_of_le_succ fun n a ha ↦ by
    rw [upperBCentralSeries_succ, Ideal.mem_comap,
      (Ideal.Quotient.mk_eq_zero_iff (upperBCentralSeries I n)).mpr ha]
    exact zero_mem _

/-- Every term of `upperBCentralSeries I` is contained in $I$. -/
theorem upperBCentralSeries_le (I : Ideal A) (n : ℕ) : upperBCentralSeries I n ≤ I := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    intro a ha
    rw [upperBCentralSeries_succ, Ideal.mem_comap, idealCore_center_eq_inf_centralizer] at ha
    obtain ⟨b, hbI, hEq⟩ := ha.1
    have hdiff : -b + a ∈ upperBCentralSeries I n :=
      QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hEq)
    exact (by simp only [add_neg_cancel_left] : a = b + (-b + a)) ▸ I.add_mem' hbI (ih hdiff)

/-- Equivalent factor-centralizer formula:
$\zeta_{n+1}(I)^B = I \cap \mathrm{C}_B(I / \zeta_n(I)^B)$. -/
theorem upperBCentralSeries_succ_eq_inf_factorCentralizer (I : Ideal A) (n : ℕ) :
    upperBCentralSeries I (n + 1) = I ⊓ Ideal.factorCentralizer I (upperBCentralSeries I n) := by
  refine le_antisymm ?_ ?_
  · refine le_inf (upperBCentralSeries_le I (n + 1)) (Ideal.le_factorCentralizer_iff.mpr ?_)
    rw [← map_quotient_le_center_ideal_iff (upperBCentralSeries_le I (n + 1))]
    rintro _ ⟨a, ha, rfl⟩
    exact idealCore_le _ ha
  · intro a ⟨haI, haC⟩
    rw [upperBCentralSeries_succ, Ideal.mem_comap, idealCore_center_eq_inf_centralizer]
    refine ⟨⟨a, haI, rfl⟩, ?_⟩
    rw [← Ideal.factorCentralizer_quotient]
    exact ⟨a, haC, rfl⟩

/-- Quotient characterization of `upperBCentralSeries` matching L853 verbatim. -/
theorem map_upperBCentralSeries_succ (I : Ideal A) (n : ℕ) :
    (upperBCentralSeries I (n + 1)).map
      (Ideal.Quotient.mk_surjective (upperBCentralSeries I n)) =
      idealCore ((center (I.map (Ideal.Quotient.mk_surjective
        (upperBCentralSeries I n)))).toSubbrace.map
          (I.map (Ideal.Quotient.mk_surjective (upperBCentralSeries I n))).subtype) := by
  ext q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (upperBCentralSeries I n) q
  simp only [Ideal.mem_map]
  constructor
  · rintro ⟨b, hb, hEq⟩; exact hEq ▸ hb
  · intro hq; exact ⟨a, hq, rfl⟩

/-- For $I = \top$, `upperBCentralSeries ⊤ n = upperCentralSeries A n`. -/
theorem upperBCentralSeries_top_eq (n : ℕ) :
    upperBCentralSeries (⊤ : Ideal A) n = upperCentralSeries A n := by
  induction n with
  | zero => rw [upperBCentralSeries_zero, upperCentralSeries_zero]
  | succ n ih =>
    rw [upperBCentralSeries_succ_eq_inf_factorCentralizer, top_inf_eq, ih]
    refine le_antisymm ?_ ?_
    · intro a ha
      have hmap : (Ideal.factorCentralizer (⊤ : Ideal A) (upperCentralSeries A n)).map
          (Ideal.Quotient.mk_surjective (upperCentralSeries A n)) ≤
          center (A ⧸ (upperCentralSeries A n).toAddSubgroup) :=
        (map_quotient_le_center_iff _ _).mpr (Ideal.idealCommutator_factorCentralizer_le _ _)
      rw [upperCentralSeries_succ]; exact hmap ⟨a, ha, rfl⟩
    · rw [Ideal.le_factorCentralizer_iff, ← map_quotient_le_center_iff]
      rintro _ ⟨a, ha, rfl⟩; rw [upperCentralSeries_succ] at ha; exact ha

/-- Adjointness between the lower and upper $B$-central series of $I$. -/
theorem lowerBCentralSeries_le_upperBCentralSeries_iff (I : Ideal A) (k m : ℕ) :
    lowerBCentralSeries I k ≤ upperBCentralSeries I (m + 1) ↔
      lowerBCentralSeries I (k + 1) ≤ upperBCentralSeries I m := by
  rw [upperBCentralSeries_succ_eq_inf_factorCentralizer, le_inf_iff,
    Ideal.le_factorCentralizer_iff, lowerBCentralSeries_succ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lowerBCentralSeries_le I k, h⟩⟩

/-- For every $n \in \mathbb{N}$, $\zeta_n(I)^B = I \iff \Gamma_{n+1}(I)^B = \bot$. -/
theorem upperBCentralSeries_eq_self_iff_lowerBCentralSeries_eq_bot (I : Ideal A) (n : ℕ) :
    upperBCentralSeries I n = I ↔ lowerBCentralSeries I n = ⊥ := by
  have hshift : ∀ k m : ℕ,
      lowerBCentralSeries I k ≤ upperBCentralSeries I m ↔
        lowerBCentralSeries I (k + m) ≤ ⊥ := fun k m ↦ by
    induction m generalizing k with
    | zero => simp [upperBCentralSeries_zero]
    | succ m ih =>
      rw [lowerBCentralSeries_le_upperBCentralSeries_iff, ih (k + 1),
        show k + 1 + m = k + (m + 1) by omega]
  have h0 := hshift 0 n
  rw [lowerBCentralSeries_zero, zero_add, le_bot_iff] at h0
  exact ⟨fun h ↦ h0.mp h.symm.le, fun h ↦ le_antisymm (upperBCentralSeries_le I n) (h0.mpr h)⟩

end BCentralSeries

/-! ### 2. Definition `\ref{definitioncentralnilp}`: $B$-Centrally Nilpotent Ideals -/

section BCentralNilpotency

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- **Definition `\ref{definitioncentralnilp}`**: an ideal $I \trianglelefteq A$ is
**$B$-centrally nilpotent** if its lower $B$-central series reaches $\bot$ in finitely many steps.
-/
def IsBCentrallyNilpotent (I : Ideal A) : Prop :=
  ∃ n : ℕ, lowerBCentralSeries I n = ⊥

theorem isBCentrallyNilpotent_def (I : Ideal A) :
    IsBCentrallyNilpotent I = (∃ n : ℕ, lowerBCentralSeries I n = ⊥) := by rfl

@[simp, grind =]
theorem isBCentrallyNilpotent_iff {I : Ideal A} :
    IsBCentrallyNilpotent I ↔ ∃ n : ℕ, lowerBCentralSeries I n = ⊥ := Iff.rfl

/-- The **$B$-central nilpotency class** of an ideal $I \trianglelefteq A$ (L861): the least $n$
with `lowerBCentralSeries I n = ⊥` (corresponding to $\Gamma_{n+1}(I)^B = 0$). -/
noncomputable def bCentralNilpotencyClass (I : Ideal A) : ℕ :=
  sInf {n : ℕ | lowerBCentralSeries I n = ⊥}

theorem bCentralNilpotencyClass_def (I : Ideal A) :
    bCentralNilpotencyClass I = sInf {n : ℕ | lowerBCentralSeries I n = ⊥} := by rfl

/-- If $I$ is $B$-centrally nilpotent, then `lowerBCentralSeries I (bCentralNilpotencyClass I) = ⊥`.
-/
theorem lowerBCentralSeries_bCentralNilpotencyClass_eq_bot {I : Ideal A}
    (hI : IsBCentrallyNilpotent I) :
    lowerBCentralSeries I (bCentralNilpotencyClass I) = ⊥ :=
  Nat.sInf_mem (s := {n : ℕ | lowerBCentralSeries I n = ⊥}) hI

/-- Minimality of `bCentralNilpotencyClass I`. -/
theorem bCentralNilpotencyClass_le_of_eq_bot {I : Ideal A} {n : ℕ}
    (hn : lowerBCentralSeries I n = ⊥) : bCentralNilpotencyClass I ≤ n :=
  Nat.sInf_le hn

/-- **Repaired Definition `\ref{definitioncentralnilp}` (upper series)**: $I$ is $B$-centrally
nilpotent iff $\zeta_n(I)^B = I$ for some $n \in \mathbb{N}$ (correcting the misprint
$\zeta_n(I)^B = 0$ on L857 of `main.tex`). -/
theorem isBCentrallyNilpotent_iff_upperBCentralSeries {I : Ideal A} :
    IsBCentrallyNilpotent I ↔ ∃ n : ℕ, upperBCentralSeries I n = I :=
  exists_congr fun n ↦ (upperBCentralSeries_eq_self_iff_lowerBCentralSeries_eq_bot I n).symm

/-- **Repaired Definition `\ref{definitioncentralnilp}` (finite central chain)**: $I$ is
$B$-centrally nilpotent iff there exists a finite ascending chain $0 = J_0 \le J_1 \le \dots \le
J_n = I$ of ideals of $A$ (not merely ideals of $I$, correcting L859) such that
$[J_{i+1}, I]^A \le J_i$ (equivalently $J_{i+1}/J_i \le \zeta(I/J_i)$) for all $i < n$. -/
theorem isBCentrallyNilpotent_iff_exists_idealChain {I : Ideal A} :
    IsBCentrallyNilpotent I ↔
      ∃ (n : ℕ) (J : Fin (n + 1) → Ideal A),
        J 0 = ⊥ ∧ J (Fin.last n) = I ∧ Monotone J ∧
          ∀ i : Fin n, idealCommutator (J i.succ) I ≤ J i.castSucc := by
  constructor
  · intro hI
    obtain ⟨n, hn⟩ := isBCentrallyNilpotent_iff_upperBCentralSeries.mp hI
    refine ⟨n, fun i ↦ upperBCentralSeries I i.1, upperBCentralSeries_zero I, hn,
      fun _ _ h ↦ upperBCentralSeries_mono I h, fun i ↦ ?_⟩
    have hle : upperBCentralSeries I (i.1 + 1) ≤
        Ideal.factorCentralizer I (upperBCentralSeries I i.1) := by
      rw [upperBCentralSeries_succ_eq_inf_factorCentralizer]; exact inf_le_right
    exact Ideal.le_factorCentralizer_iff.mp hle
  · rintro ⟨n, J, h0, hlast, hmono, hstep⟩
    have hle : ∀ k : ℕ, (hk : k ≤ n) → J ⟨k, by omega⟩ ≤ upperBCentralSeries I k := by
      intro k
      induction k with
      | zero => intro _; exact h0 ▸ bot_le
      | succ k ih =>
        intro hk
        rw [upperBCentralSeries_succ_eq_inf_factorCentralizer]
        refine le_inf (hlast ▸ hmono (Fin.le_last _)) (Ideal.le_factorCentralizer_iff.mpr ?_)
        exact (hstep ⟨k, by omega⟩).trans (ih (Nat.le_of_succ_le hk))
    exact isBCentrallyNilpotent_iff_upperBCentralSeries.mpr
      ⟨n, le_antisymm (upperBCentralSeries_le I n) (hlast ▸ hle n le_rfl)⟩

/-- Quotient-center form of the finite central chain characterization (L858–859). -/
theorem isBCentrallyNilpotent_iff_exists_centerChain {I : Ideal A} :
    IsBCentrallyNilpotent I ↔
      ∃ (n : ℕ) (J : Fin (n + 1) → Ideal A),
        J 0 = ⊥ ∧ J (Fin.last n) = I ∧ Monotone J ∧
          ∀ i : Fin n,
            ((J i.succ).map (Ideal.Quotient.mk_surjective (J i.castSucc))).toSubbrace ≤
              (center (I.map (Ideal.Quotient.mk_surjective (J i.castSucc)))).toSubbrace.map
                (I.map (Ideal.Quotient.mk_surjective (J i.castSucc))).subtype := by
  rw [isBCentrallyNilpotent_iff_exists_idealChain]
  refine exists_congr fun n ↦ exists_congr fun J ↦
    and_congr_right fun _ ↦ and_congr_right fun hlast ↦ and_congr_right fun hmono ↦
      forall_congr' fun i ↦ (map_quotient_le_center_ideal_iff (hlast ▸ hmono (Fin.le_last _))).symm

/-- The bottom ideal $\bot$ is $B$-centrally nilpotent of class $0$. -/
theorem isBCentrallyNilpotent_bot : IsBCentrallyNilpotent (⊥ : Ideal A) := ⟨0, rfl⟩

/-- Every ideal contained in a $B$-centrally nilpotent ideal is $B$-centrally nilpotent. -/
theorem IsBCentrallyNilpotent.mono {I J : Ideal A} (hJ : IsBCentrallyNilpotent J) (hIJ : I ≤ J) :
    IsBCentrallyNilpotent I := by
  obtain ⟨n, hn⟩ := hJ
  exact ⟨n, le_bot_iff.mp ((lowerBCentralSeries_mono hIJ n).trans hn.le)⟩

/-- Every abelian ideal $I$ (i.e. `IsAbelian I`) is $B$-centrally nilpotent of class $\le 1$. -/
theorem isBCentrallyNilpotent_of_isAbelian {I : Ideal A} (hI : IsAbelian I) :
    IsBCentrallyNilpotent I := by
  refine ⟨1, ?_⟩
  rw [lowerBCentralSeries_succ, lowerBCentralSeries_zero, ← ideal_toSubbrace_le_center_iff le_rfl]
  intro a ha
  exact ⟨⟨a, ha⟩, (isAbelian_iff (A := I)).mp hI ▸ Ideal.mem_top _, rfl⟩

/-- **L864 (1)**: $A$ is centrally nilpotent if and only if $\top$ is $A$-centrally nilpotent, and
their classes coincide. -/
theorem isBCentrallyNilpotent_top_iff :
    IsBCentrallyNilpotent (⊤ : Ideal A) ↔ IsCentrallyNilpotent A := by
  rw [isBCentrallyNilpotent_iff, isCentrallyNilpotent_iff_lowerCentralSeries]
  exact exists_congr fun n ↦ by rw [lowerBCentralSeries_top_eq]

/-- `bCentralNilpotencyClass (⊤ : Ideal A) = centralNilpotencyClass A`. -/
theorem bCentralNilpotencyClass_top_eq :
    bCentralNilpotencyClass (⊤ : Ideal A) = centralNilpotencyClass A := by
  rw [bCentralNilpotencyClass_def, centralNilpotencyClass_def]
  congr 1; ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lowerBCentralSeries_top_eq,
    upperCentralSeries_eq_top_iff_lowerCentralSeries_eq_bot]

/-- **L864 (2)**: if $I$ is $B$-centrally nilpotent and $J \trianglelefteq A$, then the image
$(I + J)/J$ is $(A/J)$-centrally nilpotent of class at most the class of $I$. -/
theorem IsBCentrallyNilpotent.map_quotient {I : Ideal A} (hI : IsBCentrallyNilpotent I)
    (J : Ideal A) :
    IsBCentrallyNilpotent (I.map (Ideal.Quotient.mk_surjective J)) ∧
      bCentralNilpotencyClass (I.map (Ideal.Quotient.mk_surjective J)) ≤
        bCentralNilpotencyClass I := by
  have hbot : lowerBCentralSeries (I.map (Ideal.Quotient.mk_surjective J))
      (bCentralNilpotencyClass I) = ⊥ := by
    rw [← map_lowerBCentralSeries (Ideal.Quotient.mk_surjective J),
      lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hI]
    ext q
    simp only [Ideal.mem_map, Ideal.mem_bot]
    exact ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha ▸ (Ideal.Quotient.mk J).map_zero,
      fun hq ↦ ⟨0, rfl, hq ▸ (Ideal.Quotient.mk J).map_zero⟩⟩
  exact ⟨⟨_, hbot⟩, bCentralNilpotencyClass_le_of_eq_bot hbot⟩

/-- **L864 (3)**: if $I$ is $B$-centrally nilpotent and $C \le A$ is a subbrace, then $I \cap C$
(as `I.comap C.subtype : Ideal C`) is $C$-centrally nilpotent of class at most that of $I$. -/
theorem IsBCentrallyNilpotent.inf_subbrace {I : Ideal A} (hI : IsBCentrallyNilpotent I)
    (C : Subbrace A) :
    IsBCentrallyNilpotent (I.comap C.subtype) ∧
      bCentralNilpotencyClass (I.comap C.subtype) ≤ bCentralNilpotencyClass I := by
  have hle : ∀ n : ℕ, lowerBCentralSeries (I.comap C.subtype) n ≤
      (lowerBCentralSeries I n).comap C.subtype := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [lowerBCentralSeries_succ, idealCommutator_le_iff, starSubgroup_le_iff,
        starSubgroup_le_iff, addCommSubgroup_le_iff]
      exact ⟨fun x hx y hy ↦ star_mem_idealCommutator_left (ih hx) hy,
        fun y hy x hx ↦ star_mem_idealCommutator_right (ih hx) hy,
        fun x hx y hy ↦ addComm_mem_idealCommutator (ih hx) hy⟩
  have hbot : lowerBCentralSeries (I.comap C.subtype) (bCentralNilpotencyClass I) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have hmem := hle (bCentralNilpotencyClass I) hx
    rw [lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hI, Ideal.mem_comap,
      Ideal.mem_bot] at hmem
    exact Ideal.mem_bot.mpr (C.subtype_injective hmem)
  exact ⟨⟨_, hbot⟩, bCentralNilpotencyClass_le_of_eq_bot hbot⟩

/-- Every $B$-centrally nilpotent ideal $I$ is centrally nilpotent as an independent skew left
brace (with class $\le$ its $B$-central nilpotency class). -/
theorem IsBCentrallyNilpotent.isCentrallyNilpotent {I : Ideal A} (hI : IsBCentrallyNilpotent I) :
    IsCentrallyNilpotent I := by
  have htop : I.comap I.toSubbrace.subtype = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ x.2
  have hsub := (hI.inf_subbrace I.toSubbrace).1
  rw [htop, isBCentrallyNilpotent_top_iff] at hsub
  exact hsub

end BCentralNilpotency

/-! ### 3. Lemma `\ref{lema:propietats_commut}` and Theorem `\ref{teo:Fitting-brace}` -/

section FittingTheorem

variable {A : Type*} [SkewLeftBrace A]

/-- **Lemma `\ref{lema:propietats_commut}`**: for ideals $I, J, K$ of $A$,
$[I, J \sqcup K]^A = [I, J]^A \sqcup [I, K]^A$, where $J \sqcup K$ has underlying set
$J + K = J \cdot K$ (`Ideal.coe_sup_add`, `Ideal.coe_sup_mul`). -/
theorem idealCommutator_sup_right_eq (I J K : Ideal A) :
    idealCommutator I (J ⊔ K) = idealCommutator I J ⊔ idealCommutator I K ∧
      ((J ⊔ K : Ideal A) : Set A) = (J : Set A) + (K : Set A) ∧
      ((J ⊔ K : Ideal A) : Set A) = (J : Set A) * (K : Set A) :=
  ⟨idealCommutator_sup_right I J K, Ideal.coe_sup_add J K, Ideal.coe_sup_mul J K⟩

/-- Left-iterated ideal commutator $[I_0, I_1, \dots, I_k]^A$ (L882–883):
`iteratedIdealCommutator [I_0] = I_0`, and
`iteratedIdealCommutator (L ++ [K]) = idealCommutator (iteratedIdealCommutator L) K`. -/
def iteratedIdealCommutator : ∀ {k : ℕ}, (Fin (k + 1) → Ideal A) → Ideal A
  | 0, f => f 0
  | _ + 1, f => idealCommutator (iteratedIdealCommutator (fun i ↦ f i.castSucc)) (f (Fin.last _))

@[simp, grind =]
theorem iteratedIdealCommutator_zero (f : Fin 1 → Ideal A) :
    iteratedIdealCommutator f = f 0 := by rfl

@[simp, grind =]
theorem iteratedIdealCommutator_succ {k : ℕ} (f : Fin (k + 2) → Ideal A) :
    iteratedIdealCommutator f =
      idealCommutator (iteratedIdealCommutator (fun i ↦ f i.castSucc)) (f (Fin.last _)) := by rfl

private lemma iteratedIdealCommutator_le_lowerBCentralSeries [DecidableEq (Ideal A)] {k : ℕ}
    (f : Fin (k + 1) → Ideal A) (L : Ideal A) (c : ℕ)
    (hcnt : c + 1 ≤ (Finset.univ.filter fun i : Fin (k + 1) ↦ f i = L).card) :
    iteratedIdealCommutator f ≤ lowerBCentralSeries L c := by
  induction k generalizing c with
  | zero =>
    let S := Finset.univ.filter fun i : Fin 1 ↦ f i = L
    have hcard : S.card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
    change c + 1 ≤ S.card at hcnt
    have hc0 : c = 0 := by omega
    subst hc0
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hf0 : f 0 = L := by rw [Fin.eq_zero i] at hi; exact (Finset.mem_filter.mp hi).2
    rw [iteratedIdealCommutator_zero, lowerBCentralSeries_zero, hf0]
  | succ k ih =>
    let g : Fin (k + 1) → Ideal A := fun i ↦ f i.castSucc
    let S := Finset.univ.filter fun i : Fin (k + 2) ↦ f i = L
    let T := Finset.univ.filter fun i : Fin (k + 1) ↦ g i = L
    have hcard_split : S.card = T.card + if f (Fin.last (k + 1)) = L then 1 else 0 := by
      have hT : T.card = (T.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩).card :=
        (Finset.card_map _).symm
      rw [hT]
      by_cases hlast : f (Fin.last (k + 1)) = L
      · simp only [hlast, ↓reduceIte]
        have hS : S = insert (Fin.last (k + 1))
            (T.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩) := by
          ext i
          simp only [S, T, g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [Fin.castSucc_ne_last]) i
        rw [hS, Finset.card_insert_of_notMem]; simp [Fin.castSucc_ne_last]
      · simp only [hlast, ↓reduceIte, add_zero]
        congr 1; ext i
        simp only [S, T, g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [Fin.castSucc_inj]) i
    change c + 1 ≤ S.card at hcnt
    rw [iteratedIdealCommutator_succ]
    by_cases hlast : f (Fin.last (k + 1)) = L
    · simp only [hlast, ↓reduceIte] at hcard_split
      cases c with
      | zero => rw [lowerBCentralSeries_zero, ← hlast]; exact idealCommutator_le_right _ _
      | succ c =>
        rw [lowerBCentralSeries_succ, hlast]
        exact idealCommutator_mono (ih g c (by change c + 1 ≤ T.card; omega)) le_rfl
    · simp only [hlast, ↓reduceIte, add_zero] at hcard_split
      exact (idealCommutator_le_left _ _).trans (ih g c (by change c + 1 ≤ T.card; omega))

private lemma lowerBCentralSeries_sup_eq_iSup (I J : Ideal A) (k : ℕ) :
    lowerBCentralSeries (I ⊔ J) k =
      ⨆ (w : Fin (k + 1) → Bool), iteratedIdealCommutator (fun i ↦ cond (w i) I J) := by
  induction k with
  | zero =>
    rw [lowerBCentralSeries_zero]
    exact le_antisymm
      (sup_le (le_iSup_of_le (fun _ ↦ true) le_rfl) (le_iSup_of_le (fun _ ↦ false) le_rfl))
      (iSup_le fun w ↦ by rw [iteratedIdealCommutator_zero]; cases w 0 <;> simp)
  | succ k ih =>
    rw [lowerBCentralSeries_succ, ih, idealCommutator_sup_right]
    have hsplit : ∀ L : Ideal A,
        idealCommutator (⨆ w : Fin (k + 1) → Bool,
            iteratedIdealCommutator (fun i ↦ cond (w i) I J)) L =
          ⨆ w : Fin (k + 1) → Bool,
            idealCommutator (iteratedIdealCommutator (fun i ↦ cond (w i) I J)) L := fun L ↦ by
      rw [← sSup_range, idealCommutator_sSup_left, iSup_range]
    rw [hsplit I, hsplit J]
    refine le_antisymm (sup_le (iSup_le fun w ↦ ?_) (iSup_le fun w ↦ ?_)) (iSup_le fun w ↦ ?_)
    · let w' : Fin (k + 2) → Bool := Fin.snoc w true
      refine le_iSup_of_le w' ?_
      have h1 : (fun i : Fin (k + 1) ↦ cond (w' i.castSucc) I J) =
          (fun i ↦ cond (w i) I J) := by ext i; simp [w', Fin.snoc_castSucc]
      have h2 : cond (w' (Fin.last (k + 1))) I J = I := by simp [w', Fin.snoc_last]
      rw [iteratedIdealCommutator_succ, h1, h2]
    · let w' : Fin (k + 2) → Bool := Fin.snoc w false
      refine le_iSup_of_le w' ?_
      have h1 : (fun i : Fin (k + 1) ↦ cond (w' i.castSucc) I J) =
          (fun i ↦ cond (w i) I J) := by ext i; simp [w', Fin.snoc_castSucc]
      have h2 : cond (w' (Fin.last (k + 1))) I J = J := by simp [w', Fin.snoc_last]
      rw [iteratedIdealCommutator_succ, h1, h2]
    · rw [iteratedIdealCommutator_succ]
      cases hw : w (Fin.last (k + 1))
      · exact le_trans (le_iSup_of_le (fun i ↦ w i.castSucc) le_rfl) le_sup_right
      · exact le_trans (le_iSup_of_le (fun i ↦ w i.castSucc) le_rfl) le_sup_left

/-- **Theorem `\ref{teo:Fitting-brace}`** (quantitative form): if $\Gamma_{n_0+1}(I)^B = 0$ and
$\Gamma_{m_0+1}(J)^B = 0$, then $\Gamma_{n_0 + m_0 + 1}(I + J)^B = 0$. -/
theorem lowerBCentralSeries_sup_eq_bot {I J : Ideal A} {n₀ m₀ : ℕ}
    (hI : lowerBCentralSeries I n₀ = ⊥) (hJ : lowerBCentralSeries J m₀ = ⊥) :
    lowerBCentralSeries (I ⊔ J) (n₀ + m₀) = ⊥ := by
  classical
  rw [lowerBCentralSeries_sup_eq_iSup, eq_bot_iff]
  refine iSup_le fun w ↦ ?_
  let f : Fin (n₀ + m₀ + 1) → Ideal A := fun i ↦ cond (w i) I J
  let S₁ := Finset.univ.filter fun i : Fin (n₀ + m₀ + 1) ↦ w i = true
  let S₂ := Finset.univ.filter fun i : Fin (n₀ + m₀ + 1) ↦ w i = false
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases w i <;> simp
  have hsum : S₁.card + S₂.card = n₀ + m₀ + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases h1 : n₀ + 1 ≤ S₁.card
  · have hsub : S₁ ⊆ Finset.univ.filter fun i ↦ f i = I := fun i hi ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change cond (w i) I J = I; rw [hi]; rfl
    exact (iteratedIdealCommutator_le_lowerBCentralSeries f I n₀
      (h1.trans (Finset.card_le_card hsub))).trans hI.le
  · have h2 : m₀ + 1 ≤ S₂.card := by omega
    have hsub : S₂ ⊆ Finset.univ.filter fun i ↦ f i = J := fun i hi ↦ by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change cond (w i) I J = J; rw [hi]; rfl
    exact (iteratedIdealCommutator_le_lowerBCentralSeries f J m₀
      (h2.trans (Finset.card_le_card hsub))).trans hJ.le

/-- **Theorem `\ref{teo:Fitting-brace}`**: the join $I + J$ of two $B$-centrally nilpotent ideals
is $B$-centrally nilpotent. -/
theorem IsBCentrallyNilpotent.sup {I J : Ideal A}
    (hI : IsBCentrallyNilpotent I) (hJ : IsBCentrallyNilpotent J) :
    IsBCentrallyNilpotent (I ⊔ J) :=
  ⟨bCentralNilpotencyClass I + bCentralNilpotencyClass J,
    lowerBCentralSeries_sup_eq_bot (lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hI)
      (lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hJ)⟩

/-- **Theorem `\ref{teo:Fitting-brace}`** (class bound): the $B$-central nilpotency class of
$I + J$ is at most the sum of the classes of $I$ and $J$. -/
theorem bCentralNilpotencyClass_sup_le {I J : Ideal A}
    (hI : IsBCentrallyNilpotent I) (hJ : IsBCentrallyNilpotent J) :
    bCentralNilpotencyClass (I ⊔ J) ≤ bCentralNilpotencyClass I + bCentralNilpotencyClass J :=
  bCentralNilpotencyClass_le_of_eq_bot
    (lowerBCentralSeries_sup_eq_bot (lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hI)
      (lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hJ))

end FittingTheorem

/-! ### 4. Fitting Ideal, Noetherian Braces, Chief-Factor Centralizers, and Solvability -/

section FittingIdeal

variable {A : Type*} [SkewLeftBrace A]

variable (A) in
/-- **Definition (L903–905)**: the **Fitting ideal** $\mathrm{Fit}(A)$ is the ideal generated by
all $A$-centrally nilpotent ideals of $A$. -/
noncomputable def fittingIdeal : Ideal A :=
  sSup {I : Ideal A | IsBCentrallyNilpotent I}

variable (A) in
theorem fittingIdeal_def : fittingIdeal A = sSup {I : Ideal A | IsBCentrallyNilpotent I} := by rfl

/-- Every $B$-centrally nilpotent ideal is contained in `fittingIdeal A`. -/
theorem le_fittingIdeal {I : Ideal A} (hI : IsBCentrallyNilpotent I) : I ≤ fittingIdeal A :=
  le_sSup hI

/-- If $A$ is centrally nilpotent, then `fittingIdeal A = ⊤`. -/
theorem fittingIdeal_eq_top_of_isCentrallyNilpotent [hA : IsCentrallyNilpotent A] :
    fittingIdeal A = ⊤ :=
  top_le_iff.mp (le_fittingIdeal (isBCentrallyNilpotent_top_iff.mpr hA))

variable (A) in
/-- A skew left brace $A$ is **noetherian** if its lattice of ideals satisfies the ascending chain
condition (`WellFoundedGT (Ideal A)`). -/
def IsNoetherianBrace : Prop := WellFoundedGT (Ideal A)

variable (A) in
theorem isNoetherianBrace_def : IsNoetherianBrace A = WellFoundedGT (Ideal A) := by rfl

variable (A) in
@[simp, grind =]
theorem isNoetherianBrace_iff : IsNoetherianBrace A ↔ WellFoundedGT (Ideal A) := Iff.rfl

/-- Every finite skew left brace is noetherian. -/
theorem isNoetherianBrace_of_finite [Finite A] : IsNoetherianBrace A :=
  ⟨(Finite.wellFounded_of_trans_of_irrefl (fun x y : Ideal A ↦ y < x)).apply⟩

/-- **Corollary `\ref{cor:noetherian_Fit}`**: in a noetherian skew left brace $A$, the Fitting
ideal $\mathrm{Fit}(A)$ is $A$-centrally nilpotent. -/
theorem isBCentrallyNilpotent_fittingIdeal_of_noetherian (hA : IsNoetherianBrace A) :
    IsBCentrallyNilpotent (fittingIdeal A) := by
  let 𝒮 : Set (Ideal A) := {I : Ideal A | IsBCentrallyNilpotent I}
  obtain ⟨M, hM, hMmax⟩ :=
    WellFounded.has_min ((isNoetherianBrace_iff A).mp hA) 𝒮 ⟨⊥, isBCentrallyNilpotent_bot⟩
  have htop : fittingIdeal A = M :=
    le_antisymm (sSup_le fun I hI ↦ by
      have heq : M ⊔ I = M := by
        by_contra hne
        exact hMmax (M ⊔ I) (hM.sup hI) (lt_of_le_of_ne (le_sup_left : M ≤ M ⊔ I) (Ne.symm hne))
      exact le_sup_right.trans heq.le) (le_fittingIdeal hM)
  exact htop ▸ hM

/-- In a finite skew left brace $A$, $\mathrm{Fit}(A)$ is $A$-centrally nilpotent (L907). -/
theorem isBCentrallyNilpotent_fittingIdeal_of_finite [Finite A] :
    IsBCentrallyNilpotent (fittingIdeal A) :=
  isBCentrallyNilpotent_fittingIdeal_of_noetherian isNoetherianBrace_of_finite

/-- **Lemma `\ref{idealcentralizzato}`**: if $I$ is $B$-centrally nilpotent and $J$ is a minimal
ideal of $A$, then $[J, I]^A = \bot$. -/
theorem idealCommutator_eq_bot_of_isMinimal_of_isBCentrallyNilpotent {I J : Ideal A}
    (hI : IsBCentrallyNilpotent I) (hJ : Ideal.IsMinimal J) : idealCommutator J I = ⊥ := by
  rcases hJ.eq_bot_or_eq_self (idealCommutator_le_left J I) with hbot | hself
  · exact hbot
  · exfalso
    have hiter : ∀ n : ℕ, J ≤ lowerBCentralSeries I n := fun n ↦ by
      induction n with
      | zero => exact hself ▸ idealCommutator_le_right J I
      | succ n ih => exact hself ▸ idealCommutator_mono ih le_rfl
    obtain ⟨n, hn⟩ := hI
    exact hJ.ne_bot (le_bot_iff.mp ((hiter n).trans hn.le))

private lemma strictMono_of_fin_lt_succ {m : ℕ} {φ : Fin (m + 1) → Ideal A} :
    (∀ j : Fin m, φ j.castSucc < φ j.succ) → StrictMono φ :=
  Fin.strictMono_iff_lt_succ.mpr

private lemma compositionSeries_mono (s : CompositionSeries (Ideal A)) : Monotone s :=
  Fin.monotone_iff_le_succ.mpr fun j ↦ (Ideal.isChiefStep_step s j).le

private lemma length_strictMono_le_of_compositionSeries (s : CompositionSeries (Ideal A)) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Ideal A), StrictMono f →
      s.head ≤ f 0 → f (Fin.last k) ≤ s.last → k ≤ s.length := by
  classical
  obtain ⟨len, toFun, hstep⟩ := s
  induction len with
  | zero =>
    intro k f hf h0 hlast; by_contra hk
    have hlt : f 0 < f (Fin.last k) := hf (Fin.pos_iff_ne_zero.mpr fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega)
    exact hlt.not_ge (hlast.trans h0)
  | succ n ih =>
    intro k f hf h0 hlast
    let s' : CompositionSeries (Ideal A) :=
      { length := n, toFun := fun i ↦ toFun i.succ, step := fun i ↦ hstep i.succ }
    let U : Ideal A := toFun 1
    have hchief : Ideal.IsChiefStep (toFun 0) U := hstep 0
    have hU_last : U ≤ s'.last := compositionSeries_mono s' (Fin.zero_le (Fin.last n))
    let g : Fin (k + 1) → Ideal A := fun i ↦ f i ⊔ U
    have hg_mono : Monotone g := fun _ _ h ↦ sup_le_sup_right (hf.monotone h) U
    have hinf_or : ∀ i : Fin (k + 1), f i ⊓ U = toFun 0 ∨ f i ⊓ U = U := fun i ↦
      hchief.eq_or_eq (le_inf (h0.trans (hf.monotone (Fin.zero_le i))) hchief.le) inf_le_right
    have hstrict_if : ∀ j : Fin k, f j.castSucc ⊓ U = f j.succ ⊓ U → g j.castSucc < g j.succ :=
      fun j heq ↦ lt_of_le_of_ne (hg_mono j.castSucc_le_succ) fun hsup ↦ by
        have hlt := hf (Fin.castSucc_lt_succ (i := j))
        have hmod := sup_inf_assoc_of_le (x := f j.castSucc) (z := f j.succ) U hlt.le
        rw [show f j.castSucc ⊔ U = f j.succ ⊔ U from hsup,
          inf_eq_right.mpr le_sup_left, inf_comm U (f j.succ), ← heq,
          sup_eq_left.mpr inf_le_left] at hmod
        exact hlt.ne hmod.symm
    let bad : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ g j.castSucc = g j.succ
    have hbad_card : bad.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
      have hjump : ∀ j ∈ bad, f j.castSucc ⊓ U = toFun 0 ∧ f j.succ ⊓ U = U := fun j hj ↦ by
        have hne : f j.castSucc ⊓ U ≠ f j.succ ⊓ U := fun heq ↦
          (hstrict_if j heq).ne (Finset.mem_filter.mp hj).2
        rcases hinf_or j.castSucc with h1 | h1 <;> rcases hinf_or j.succ with h2 | h2
        · exact (hne (h1.trans h2.symm)).elim
        · exact ⟨h1, h2⟩
        · have hle := inf_le_inf_right U (hf.monotone (Fin.castSucc_le_succ j))
          rw [h1, h2] at hle; exact (hchief.lt.not_ge hle).elim
        · exact (hne (h1.trans h2.symm)).elim
      have hj1 := hjump j₁ hj₁; have hj2 := hjump j₂ hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle := inf_le_inf_right U (hf.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        rw [hj1.2, hj2.1] at hle; exact hchief.lt.not_ge hle
      · have hle := inf_le_inf_right U (hf.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        rw [hj2.2, hj1.1] at hle; exact hchief.lt.not_ge hle
    change k ≤ n + 1
    by_cases hbad : bad.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hbad
      have huniq : ∀ j : Fin k, g j.castSucc = g j.succ → j = j₀ := fun j hj ↦
        Finset.card_le_one.mp hbad_card j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) j₀ hj₀
      cases k with
      | zero => exact j₀.elim0
      | succ k' =>
        let f' : Fin (k' + 1) → Ideal A := fun i ↦ if i.1 ≤ j₀.1 then g i.castSucc else g i.succ
        have hf'_strict : StrictMono f' := strictMono_of_fin_lt_succ fun i ↦ by
          dsimp only [f']
          by_cases h1 : i.1 < j₀.1
          · simp only [Fin.val_castSucc, Fin.val_succ,
              show i.1 ≤ j₀.1 by omega, show i.1 + 1 ≤ j₀.1 by omega, ↓reduceIte]
            exact lt_of_le_of_ne (hg_mono (Fin.castSucc_le_succ i.castSucc)) fun heq ↦
              (by omega : i.1 ≠ j₀.1) (congrArg Fin.val (huniq i.castSucc heq))
          · by_cases h2 : i.1 = j₀.1
            · simp only [Fin.val_castSucc, Fin.val_succ,
                show i.1 ≤ j₀.1 by omega, show ¬ (i.1 + 1 ≤ j₀.1) by omega, ↓reduceIte]
              have hEq : i.castSucc = j₀ := Fin.ext h2
              rw [show g i.castSucc.castSucc = g j₀.castSucc from
                congrArg (fun x : Fin (k' + 1) ↦ g x.castSucc) hEq,
                (Finset.mem_filter.mp hj₀).2,
                show j₀.succ = i.succ.castSucc from Fin.ext (by simp [h2])]
              refine lt_of_le_of_ne (hg_mono (Fin.castSucc_le_succ i.succ)) fun heq ↦ ?_
              have hv := congrArg Fin.val (huniq i.succ heq); rw [Fin.val_succ] at hv; omega
            · simp only [Fin.val_castSucc, Fin.val_succ,
                show ¬ (i.1 ≤ j₀.1) by omega, show ¬ (i.1 + 1 ≤ j₀.1) by omega, ↓reduceIte]
              refine lt_of_le_of_ne (hg_mono (Fin.castSucc_le_succ i.succ)) fun heq ↦ ?_
              have hv := congrArg Fin.val (huniq i.succ heq); rw [Fin.val_succ] at hv; omega
        have hle_n : k' ≤ n := ih s'.toFun s'.step k' f' hf'_strict
          (by
            dsimp only [f']
            simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
            exact le_sup_right)
          (by dsimp only [f']; split_ifs
              · exact sup_le ((hf.monotone (Fin.le_last _)).trans hlast) hU_last
              · exact sup_le hlast hU_last)
        omega
    · have hg_strict : StrictMono g := strictMono_of_fin_lt_succ fun j ↦
        lt_of_le_of_ne (hg_mono j.castSucc_le_succ) fun heq ↦
          hbad ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩⟩
      have hle_n : k ≤ n := ih s'.toFun s'.step k g hg_strict le_sup_right (sup_le hlast hU_last)
      omega

/-- Every skew left brace admitting a finite chief series is noetherian (L942, citing
Ballester-Bolinches–Esteban-Romero–Pérez-Calabuig Jordan–Hölder theorem). -/
theorem wellFoundedGT_ideal_of_isChiefSeries {s : CompositionSeries (Ideal A)}
    (hs : Ideal.IsChiefSeries s) : IsNoetherianBrace A := by
  rw [isNoetherianBrace_iff, wellFoundedGT_iff_monotone_chain_condition]
  intro a; by_contra hno; push Not at hno
  have hnext : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ a n < a m := fun n ↦ by
    obtain ⟨m, hnm, hne⟩ := hno n
    exact ⟨m, lt_of_le_of_ne hnm (fun h ↦ hne (h ▸ rfl)), lt_of_le_of_ne (a.monotone hnm) hne⟩
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hnext prev)
  have hbound := length_strictMono_le_of_compositionSeries s (s.length + 1) (fun i ↦ a (idx i.1))
    (strictMono_of_fin_lt_succ fun j ↦ (Classical.choose_spec (hnext (idx j.1))).2)
    (hs.1 ▸ bot_le) (hs.2 ▸ le_top)
  omega

/-- **Theorem `\ref{teo:Fit_centralisers}`**: if $\mathcal{S}$ is a finite chief series of $A$,
then $\mathrm{Fit}(A)$ is the intersection of the centralizers in $A$ of the factors of
$\mathcal{S}$. -/
theorem fittingIdeal_eq_iInf_factorCentralizer {s : CompositionSeries (Ideal A)}
    (hs : Ideal.IsChiefSeries s) :
    fittingIdeal A = ⨅ k : Fin s.length, Ideal.factorCentralizer (s k.succ) (s k.castSucc) := by
  let C : Ideal A := ⨅ k : Fin s.length, Ideal.factorCentralizer (s k.succ) (s k.castSucc)
  refine le_antisymm ?_ ?_
  · have hF : IsBCentrallyNilpotent (fittingIdeal A) :=
      isBCentrallyNilpotent_fittingIdeal_of_noetherian (wellFoundedGT_ideal_of_isChiefSeries hs)
    refine le_iInf fun k ↦ Ideal.le_factorCentralizer_iff.mpr ?_
    have hstep : Ideal.IsChiefStep (s k.castSucc) (s k.succ) := Ideal.isChiefStep_step s k
    have hmin : Ideal.IsMinimal ((s k.succ).map (Ideal.Quotient.mk_surjective (s k.castSucc))) :=
      (Ideal.isChiefStep_iff_isMinimal_map hstep.le).mp hstep
    have hcomm_bot := idealCommutator_eq_bot_of_isMinimal_of_isBCentrallyNilpotent
      (hF.map_quotient (s k.castSucc)).1 hmin
    rw [idealCommutator_symm,
      ← map_idealCommutator (Ideal.Quotient.mk_surjective (s k.castSucc))] at hcomm_bot
    intro a ha
    have hmem : Ideal.Quotient.mk (s k.castSucc) a ∈
        (idealCommutator (fittingIdeal A) (s k.succ)).map
          (Ideal.Quotient.mk_surjective (s k.castSucc)) := ⟨a, ha, rfl⟩
    rw [hcomm_bot, Ideal.mem_bot] at hmem
    exact (Ideal.Quotient.mk_eq_zero_iff (s k.castSucc)).mp hmem
  · refine le_fittingIdeal (isBCentrallyNilpotent_iff_exists_idealChain.mpr ?_)
    refine ⟨s.length, fun i ↦ C ⊓ s i, ?_, ?_,
      fun _ _ h ↦ inf_le_inf_left C (compositionSeries_mono s h), fun k ↦ ?_⟩
    · dsimp only; rw [show s 0 = ⊥ from hs.1, inf_bot_eq]
    · dsimp only; rw [show s (Fin.last s.length) = ⊤ from hs.2, inf_top_eq]
    · refine le_inf ((idealCommutator_le_left _ _).trans inf_le_left) ?_
      rw [idealCommutator_symm]
      exact (idealCommutator_mono (iInf_le _ k) inf_le_right).trans
        (Ideal.idealCommutator_factorCentralizer_le (s k.succ) (s k.castSucc))

/-- **Theorem `\ref{prop:Fiting_autocent_soluble}` (Part 1)**: for $F = \mathrm{Fit}(A)$ and
$C = \mathrm{C}_A(F)$, the quotient ideal $(C + F)/F$ in $A / F$ contains no nonzero solvable ideal
of $A / F$. -/
theorem centralizer_fittingIdeal_quotient_no_nonzero_solvableIdeal :
    ∀ I : Ideal (A ⧸ (fittingIdeal A).toAddSubgroup),
      I ≤ (Ideal.centralizer (fittingIdeal A) ⊔ fittingIdeal A).map
        (Ideal.Quotient.mk_surjective (fittingIdeal A)) →
      IsSolvableIdeal I → I = ⊥ := by
  let F := fittingIdeal A; let C := Ideal.centralizer F
  intro I hI_le hI_sol; by_contra hI_ne
  obtain ⟨k, hk⟩ := isSolvableIdeal_iff.mp hI_sol
  let P : Set ℕ := {n : ℕ | derivedSeries I n = ⊥}; let m : ℕ := sInf P
  have hm_bot : derivedSeries I m = ⊥ := Nat.sInf_mem (s := P) ⟨k, hk⟩
  have hm_ne0 : m ≠ 0 := fun h0 ↦ hI_ne (by rw [h0, derivedSeries_zero] at hm_bot; exact hm_bot)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
  let Jq : Ideal (A ⧸ F.toAddSubgroup) := derivedSeries I r
  have hJq_ne : Jq ≠ ⊥ := fun hbot ↦ by have := Nat.sInf_le (s := P) hbot; omega
  have hJq_le : Jq ≤ (C ⊔ F).map (Ideal.Quotient.mk_surjective F) :=
    (derivedSeries_antitone I (Nat.zero_le r)).trans (by rwa [derivedSeries_zero])
  have hJq_comm : idealCommutator Jq Jq = ⊥ := by
    rw [show idealCommutator Jq Jq = derivedSeries I (r + 1) from
      (derivedSeries_succ I r).symm, ← Nat.succ_eq_add_one, ← hr]; exact hm_bot
  let J : Ideal A := Jq.comap (Ideal.Quotient.mk F)
  have hFJ : F ≤ J := fun a ha ↦ by
    rw [Ideal.mem_comap, (Ideal.Quotient.mk_eq_zero_iff F).mpr ha]; exact zero_mem Jq
  have hJ_le_CF : J ≤ C ⊔ F := fun a ha ↦ by
    obtain ⟨b, hbCF, hEq⟩ := hJq_le ha
    have hdiff : -b + a ∈ F := QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hEq)
    exact (by simp only [add_neg_cancel_left] : a = b + (-b + a)) ▸
      (C ⊔ F).add_mem' hbCF ((le_sup_right : F ≤ C ⊔ F) hdiff)
  have hJC_comm : idealCommutator (J ⊓ C) (J ⊓ C) ≤ J ⊓ C ⊓ F := by
    refine le_inf (idealCommutator_le_left _ _) fun a ha ↦ ?_
    rw [← Ideal.Quotient.mk_eq_zero_iff F]
    have hmap : Ideal.Quotient.mk F a ∈
        (idealCommutator (J ⊓ C) (J ⊓ C)).map (Ideal.Quotient.mk_surjective F) := ⟨a, ha, rfl⟩
    rw [map_idealCommutator] at hmap
    have hleJq : (J ⊓ C).map (Ideal.Quotient.mk_surjective F) ≤ Jq := by
      rintro _ ⟨x, hx, rfl⟩; exact hx.1
    exact Ideal.mem_bot.mp (hJq_comm ▸ idealCommutator_mono hleJq hleJq hmap)
  have hJCF_comm : idealCommutator (J ⊓ C ⊓ F) (J ⊓ C) = ⊥ := by
    rw [eq_bot_iff, idealCommutator_symm]
    exact (idealCommutator_mono inf_le_right inf_le_right).trans
      (Ideal.idealCommutator_centralizer_eq_bot F).le
  have hJC_le_F : J ⊓ C ≤ F := le_fittingIdeal ⟨2, by
    rw [lowerBCentralSeries_succ, lowerBCentralSeries_succ, lowerBCentralSeries_zero]
    exact le_bot_iff.mp ((idealCommutator_mono hJC_comm le_rfl).trans hJCF_comm.le)⟩
  have hJ_eq_F : J = F := by
    refine le_antisymm ?_ hFJ
    have hmod := sup_inf_assoc_of_le (x := F) (z := J) C hFJ
    rw [sup_comm F C, inf_eq_right.mpr hJ_le_CF, sup_comm, inf_comm C J] at hmod
    rw [hmod]; exact sup_le hJC_le_F le_rfl
  exact hJq_ne (eq_bot_iff.mpr fun q hq ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective F q
    exact Ideal.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff F).mpr (hJ_eq_F ▸ hq)))

/-- **Theorem `\ref{prop:Fiting_autocent_soluble}` (Part 2a, self-centralization)**: if $A$ is
solvable, then $\mathrm{C}_A(\mathrm{Fit}(A)) \le \mathrm{Fit}(A)$. -/
theorem centralizer_fittingIdeal_le_of_isSolvable (hA : IsSolvable A) :
    Ideal.centralizer (fittingIdeal A) ≤ fittingIdeal A := by
  let F := fittingIdeal A; let C := Ideal.centralizer F
  let I : Ideal (A ⧸ F.toAddSubgroup) := (C ⊔ F).map (Ideal.Quotient.mk_surjective F)
  have hI_sol : IsSolvableIdeal I := isSolvableIdeal_iff.mpr <| by
    obtain ⟨n, hn⟩ := (isSolvable_iff (A ⧸ F.toAddSubgroup)).mp (hA.quotient F)
    exact ⟨n, le_bot_iff.mp ((derivedSeries_mono le_top n).trans hn.le)⟩
  have hI_bot : I = ⊥ :=
    centralizer_fittingIdeal_quotient_no_nonzero_solvableIdeal I le_rfl hI_sol
  intro a ha
  have hmem : Ideal.Quotient.mk F a ∈ I := ⟨a, (le_sup_left : C ≤ C ⊔ F) ha, rfl⟩
  rw [hI_bot, Ideal.mem_bot] at hmem
  exact (Ideal.Quotient.mk_eq_zero_iff F).mp hmem

/-- **Theorem `\ref{prop:Fiting_autocent_soluble}` (Part 2b, sharp Erratum 2 repair)**: if $A$ is
solvable with $F = \mathrm{Fit}(A)$, then $\mathrm{C}_A(F) = \zeta(F)_A$ (the $A$-ideal core of
$\zeta(F)$). -/
theorem centralizer_fittingIdeal_eq_idealCore_center_of_isSolvable (hA : IsSolvable A) :
    Ideal.centralizer (fittingIdeal A) =
      idealCore ((center (fittingIdeal A)).toSubbrace.map (fittingIdeal A).subtype) := by
  rw [idealCore_center_eq_inf_centralizer,
    inf_eq_right.mpr (centralizer_fittingIdeal_le_of_isSolvable hA)]

end FittingIdeal

end Papers.arxiv_2310_07474
