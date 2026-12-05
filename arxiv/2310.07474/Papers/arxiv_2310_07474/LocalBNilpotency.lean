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

public import Papers.arxiv_2310_07474.HypercentralIdeals
public import Papers.arxiv_2310_07474.TorsionDefs

/-!
# $\zeta_B$-Nilpotent Ideals, $\zeta_B$-Radical, Locally $B$-Nilpotent Ideals, and the
Hirsch–Plotkin Radical

Second half of the final part of Section 5 (`\label{sec:bnilp}`, L1124–1169) of arXiv:2310.07474:
maximal ideal chains in intervals, $\zeta_B$-nilpotent ideals and their chief-step
characterization, arbitrary joins and the $\zeta_B$-radical, characterization of the
$\zeta_B$-radical as the intersection of all chief-factor centralizers (and for ascending chief
series), Theorem L1136 on self-centralization of the $\zeta_B$-radical, locally $B$-nilpotent
ideals, Theorem `\ref{hirsch}` on arbitrary sums of locally $B$-nilpotent ideals, the
Hirsch–Plotkin radical $\mathrm{HP}(B)$, inclusion of locally $B$-nilpotent ideals in
$\zeta_B$-nilpotent ideals, and their coincidence in locally finite skew left braces.

## Main declarations

- **$\zeta_B$-nilpotency and $\zeta_B$-radical**: `IsMaxIdealChainIn`, `IsZetaBNilpotent`,
  `isZetaBNilpotent_iff_chiefStep_le`, `isZetaBNilpotent_iff_chiefStep`,
  `IsBHypercentral.isZetaBNilpotent`, `isZetaBNilpotent_sSup`, `zetaBRadical`,
  `zetaBRadical_eq_iInf_factorCentralizer`,
  `zetaBRadical_eq_iInf_factorCentralizer_of_isAscendingChiefSeries`,
  `erratum_zetaBRadical_single_chiefChain_counterexample`,
  `centralizer_zetaBRadical_le_of_ascending_zetaBNilpotent`.
- **Locally $B$-nilpotent ideals and Hirsch–Plotkin radical**: `IsLocallyBNilpotent`,
  `IsLocallyBNilpotent.isLocallyCentrallyNilpotent`, `IsLocallyBNilpotent.sup`,
  `isLocallyBNilpotent_sSup`, `hirschPlotkinRadical`, `IsLocallyBNilpotent.isZetaBNilpotent`,
  `isLocallyBNilpotent_iff_isZetaBNilpotent_of_isLocallyFinite`.

## Source correspondence

- `main.tex` (arXiv:2310.07474, Section 5, L1124–1169):
  - Definition (L1128–1130): `IsMaxIdealChainIn`, `IsZetaBNilpotent`,
    `isZetaBNilpotent_iff_chiefStep_le`, `isZetaBNilpotent_iff_chiefStep`.
  - L1134: `isZetaBNilpotent_sSup`, `zetaBRadical`, `zetaBRadical_eq_iInf_factorCentralizer`,
    `zetaBRadical_eq_iInf_factorCentralizer_of_isAscendingChiefSeries`.
  - Theorem (L1136–1141): `centralizer_zetaBRadical_le_of_ascending_zetaBNilpotent`.
  - Definition (L1150–1155), prose (L1157), Theorem `\label{hirsch}` (L1159–1164), prose
    (L1168–1169): `IsLocallyBNilpotent`, `IsLocallyBNilpotent.isLocallyCentrallyNilpotent`,
    `IsLocallyBNilpotent.sup`, `isLocallyBNilpotent_sSup`, `hirschPlotkinRadical`,
    `IsLocallyBNilpotent.isZetaBNilpotent`,
    `isLocallyBNilpotent_iff_isZetaBNilpotent_of_isLocallyFinite`.

## Formalization Notes

- **Erratum 4** (prose L1134): L1134 asserts that for a single chief series $\mathcal{S}$ of $B$,
  the largest ideal centralising all quotients of $\mathcal{S}$ is the $\zeta_B$-radical of $B$.
  While true over all chief factors (`zetaBRadical_eq_iInf_factorCentralizer`) and for any
  ascending chief series (`zetaBRadical_eq_iInf_factorCentralizer_of_isAscendingChiefSeries`), it
  fails for a single non-ascending chief chain: on the trivial skew left brace over $D_\infty =
  \mathbb{Z} \rtimes C_2$, the descending chief chain $\{0\} \cup \{2^n \mathbb{Z}\} \cup
  \{D_\infty\}$ has all consecutive factors central, yet $\mathbb{Z}/3\mathbb{Z}$ is not
  centralized (`erratum_zetaBRadical_single_chiefChain_counterexample`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

universe u

/-! ### 1. Maximal Ideal Chains, $\zeta_B$-Nilpotent Ideals, and the $\zeta_B$-Radical -/

section ZetaBNilpotent

variable {A : Type u} [SkewLeftBrace A]

/-- A set `𝒮` of ideals of $A$ is a **maximal ideal chain in $[J, I]$** if it is a chain contained
in `Set.Icc J I` that cannot be strictly enlarged within `Set.Icc J I`. -/
def IsMaxIdealChainIn (J I : SkewLeftBrace.Ideal A) (𝒮 : Set (SkewLeftBrace.Ideal A)) : Prop :=
  IsChain (· ≤ ·) 𝒮 ∧ 𝒮 ⊆ Set.Icc J I ∧
    ∀ 𝒯 : Set (SkewLeftBrace.Ideal A), IsChain (· ≤ ·) 𝒯 → 𝒯 ⊆ Set.Icc J I → 𝒮 ⊆ 𝒯 → 𝒯 = 𝒮

theorem isMaxIdealChainIn_def (J I : SkewLeftBrace.Ideal A) (𝒮 : Set (SkewLeftBrace.Ideal A)) :
    IsMaxIdealChainIn J I 𝒮 = (IsChain (· ≤ ·) 𝒮 ∧ 𝒮 ⊆ Set.Icc J I ∧
      ∀ 𝒯 : Set (SkewLeftBrace.Ideal A), IsChain (· ≤ ·) 𝒯 → 𝒯 ⊆ Set.Icc J I → 𝒮 ⊆ 𝒯 → 𝒯 = 𝒮) :=
  by rfl

@[simp, grind =]
theorem isMaxIdealChainIn_iff {J I : SkewLeftBrace.Ideal A} {𝒮 : Set (SkewLeftBrace.Ideal A)} :
    IsMaxIdealChainIn J I 𝒮 ↔ IsChain (· ≤ ·) 𝒮 ∧ 𝒮 ⊆ Set.Icc J I ∧
      ∀ 𝒯 : Set (SkewLeftBrace.Ideal A), IsChain (· ≤ ·) 𝒯 → 𝒯 ⊆ Set.Icc J I → 𝒮 ⊆ 𝒯 → 𝒯 = 𝒮 :=
  Iff.rfl

/-- An ideal in `Set.Icc J I` comparable to every element of a maximal chain `𝒮` lies in `𝒮`. -/
theorem IsMaxIdealChainIn.mem_of_comparable {J I : SkewLeftBrace.Ideal A}
    {𝒮 : Set (SkewLeftBrace.Ideal A)} (h𝒮 : IsMaxIdealChainIn J I 𝒮)
    {K : SkewLeftBrace.Ideal A} (hK : K ∈ Set.Icc J I) (hcomp : ∀ X ∈ 𝒮, X ≤ K ∨ K ≤ X) :
    K ∈ 𝒮 := by
  have heq : insert K 𝒮 = 𝒮 := h𝒮.2.2 (insert K 𝒮)
    (h𝒮.1.insert fun X hX _ ↦ (hcomp X hX).symm) (Set.insert_subset hK h𝒮.2.1)
    (Set.subset_insert K 𝒮)
  rw [← heq]; exact Set.mem_insert K 𝒮

/-- Every maximal ideal chain in $[J, I]$ (with $J \le I$) contains $J$. -/
theorem IsMaxIdealChainIn.left_mem {J I : SkewLeftBrace.Ideal A}
    {𝒮 : Set (SkewLeftBrace.Ideal A)} (h𝒮 : IsMaxIdealChainIn J I 𝒮) (hJI : J ≤ I) : J ∈ 𝒮 :=
  h𝒮.mem_of_comparable ⟨le_rfl, hJI⟩ fun _ hX ↦ Or.inr (h𝒮.2.1 hX).1

/-- Every maximal ideal chain in $[J, I]$ (with $J \le I$) contains $I$. -/
theorem IsMaxIdealChainIn.right_mem {J I : SkewLeftBrace.Ideal A}
    {𝒮 : Set (SkewLeftBrace.Ideal A)} (h𝒮 : IsMaxIdealChainIn J I 𝒮) (hJI : J ≤ I) : I ∈ 𝒮 :=
  h𝒮.mem_of_comparable ⟨hJI, le_rfl⟩ fun _ hX ↦ Or.inl (h𝒮.2.1 hX).2

/-- A maximal ideal chain in $[J, I]$ is closed under suprema of nonempty subsets. -/
theorem IsMaxIdealChainIn.sSup_mem {J I : SkewLeftBrace.Ideal A}
    {𝒮 : Set (SkewLeftBrace.Ideal A)} (h𝒮 : IsMaxIdealChainIn J I 𝒮)
    {T : Set (SkewLeftBrace.Ideal A)} (hT : T ⊆ 𝒮) (hne : T.Nonempty) : sSup T ∈ 𝒮 := by
  obtain ⟨X₀, hX₀⟩ := hne
  refine h𝒮.mem_of_comparable
    ⟨(h𝒮.2.1 (hT hX₀)).1.trans (le_sSup hX₀), sSup_le fun _ hX ↦ (h𝒮.2.1 (hT hX)).2⟩ fun Y hY ↦ ?_
  by_cases hle : ∀ X ∈ T, X ≤ Y
  · exact Or.inr (sSup_le hle)
  · push Not at hle; obtain ⟨X, hX, hXY⟩ := hle
    exact Or.inl (((h𝒮.1.total (hT hX) hY).resolve_left hXY).trans (le_sSup hX))

/-- A maximal ideal chain in $[J, I]$ is closed under infima of nonempty subsets. -/
theorem IsMaxIdealChainIn.sInf_mem {J I : SkewLeftBrace.Ideal A}
    {𝒮 : Set (SkewLeftBrace.Ideal A)} (h𝒮 : IsMaxIdealChainIn J I 𝒮)
    {T : Set (SkewLeftBrace.Ideal A)} (hT : T ⊆ 𝒮) (hne : T.Nonempty) : sInf T ∈ 𝒮 := by
  obtain ⟨X₀, hX₀⟩ := hne
  refine h𝒮.mem_of_comparable
    ⟨le_sInf fun _ hX ↦ (h𝒮.2.1 (hT hX)).1, (sInf_le hX₀).trans (h𝒮.2.1 (hT hX₀)).2⟩ fun Y hY ↦ ?_
  by_cases hle : ∀ X ∈ T, Y ≤ X
  · exact Or.inl (le_sInf hle)
  · push Not at hle; obtain ⟨X, hX, hYX⟩ := hle
    exact Or.inr ((sInf_le hX).trans ((h𝒮.1.total (hT hX) hY).resolve_right hYX))

/-- Every consecutive pair in a maximal ideal chain in $[J, I]$ is a chief step. -/
theorem IsMaxIdealChainIn.isChiefStep_of_isConsecutive {J I : SkewLeftBrace.Ideal A}
    {𝒮 : Set (SkewLeftBrace.Ideal A)} (h𝒮 : IsMaxIdealChainIn J I 𝒮)
    {K H : SkewLeftBrace.Ideal A} (hcon : IsConsecutive 𝒮 K H) :
    SkewLeftBrace.Ideal.IsChiefStep K H := by
  obtain ⟨hK, hH, hKH, hno⟩ := isConsecutive_iff.mp hcon
  rw [SkewLeftBrace.Ideal.isChiefStep_iff_lt_and_forall_le]
  refine ⟨hKH, fun M hKM hMH ↦ ?_⟩
  have hM_mem : M ∈ 𝒮 := h𝒮.mem_of_comparable
    ⟨(h𝒮.2.1 hK).1.trans hKM, hMH.trans (h𝒮.2.1 hH).2⟩ fun X hX ↦ by
      rcases h𝒮.1.total hX hK with hXK | hKX
      · exact Or.inl (hXK.trans hKM)
      · rcases h𝒮.1.total hH hX with hHX | hXH
        · exact Or.inr (hMH.trans hHX)
        · rcases eq_or_lt_of_le hKX with rfl | hKltX
          · exact Or.inl hKM
          · rcases eq_or_lt_of_le hXH with rfl | hXltH
            · exact Or.inr hMH
            · exact (hno X hX ⟨hKltX, hXltH⟩).elim
  rcases eq_or_lt_of_le hKM with rfl | hKltM
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hMH with rfl | hMltH
    · exact Or.inr rfl
    · exact (hno M hM_mem ⟨hKltM, hMltH⟩).elim

/-- By Zorn's lemma, every interval $[J, I]$ in `Ideal A` with $J \le I$ admits a maximal chain. -/
theorem exists_isMaxIdealChainIn {J I : SkewLeftBrace.Ideal A} (_ : J ≤ I) :
    ∃ 𝒮 : Set (SkewLeftBrace.Ideal A), IsMaxIdealChainIn J I 𝒮 := by
  let 𝒞 : Set (Set (SkewLeftBrace.Ideal A)) :=
    {𝒯 | IsChain (· ≤ ·) 𝒯 ∧ 𝒯 ⊆ Set.Icc J I}
  have h𝒞 : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒞, ∀ s ∈ c, s ⊆ ub := fun c hc hchain ↦ by
    refine ⟨⋃₀ c, ⟨?_, Set.sUnion_subset fun _ hs ↦ (hc hs).2⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro X ⟨s₁, hs₁, hXs₁⟩ Y ⟨s₂, hs₂, hYs₂⟩ hne
    rcases hchain.total hs₁ hs₂ with h12 | h21
    · exact (hc hs₂).1 (h12 hXs₁) hYs₂ hne
    · exact (hc hs₁).1 hXs₁ (h21 hYs₂) hne
  obtain ⟨𝒮, h𝒮𝒞, hmax⟩ := zorn_subset 𝒞 h𝒞
  exact ⟨𝒮, h𝒮𝒞.1, h𝒮𝒞.2, fun _ hTch hTsub hST ↦ (hmax ⟨hTch, hTsub⟩ hST).antisymm hST⟩

/-- **Definition (L1128–1130)**: an ideal $I \trianglelefteq A$ is **$\zeta_B$-nilpotent** if
for every ideal $J \le I$ of $A$, the interval $[J, I]$ admits a maximal chain $\mathcal{S}$ of
ideals of $A$ with $[H, I]^A \le K$ (equivalently $H/K \le \zeta(I/K)$) for all consecutive
$K < H$ in $\mathcal{S}$. -/
def IsZetaBNilpotent (I : SkewLeftBrace.Ideal A) : Prop :=
  ∀ J : SkewLeftBrace.Ideal A, J ≤ I →
    ∃ 𝒮 : Set (SkewLeftBrace.Ideal A), IsMaxIdealChainIn J I 𝒮 ∧
      ∀ K H : SkewLeftBrace.Ideal A, IsConsecutive 𝒮 K H → idealCommutator H I ≤ K

theorem isZetaBNilpotent_def (I : SkewLeftBrace.Ideal A) :
    IsZetaBNilpotent I = (∀ J : SkewLeftBrace.Ideal A, J ≤ I →
      ∃ 𝒮 : Set (SkewLeftBrace.Ideal A), IsMaxIdealChainIn J I 𝒮 ∧
        ∀ K H : SkewLeftBrace.Ideal A, IsConsecutive 𝒮 K H → idealCommutator H I ≤ K) := by rfl

@[simp, grind =]
theorem isZetaBNilpotent_iff {I : SkewLeftBrace.Ideal A} :
    IsZetaBNilpotent I ↔ ∀ J : SkewLeftBrace.Ideal A, J ≤ I →
      ∃ 𝒮 : Set (SkewLeftBrace.Ideal A), IsMaxIdealChainIn J I 𝒮 ∧
        ∀ K H : SkewLeftBrace.Ideal A, IsConsecutive 𝒮 K H → idealCommutator H I ≤ K := Iff.rfl

/-- Chief-step characterization of `IsZetaBNilpotent` (restricted to chief steps below $I$). -/
theorem isZetaBNilpotent_iff_chiefStep_le {I : SkewLeftBrace.Ideal A} :
    IsZetaBNilpotent I ↔ ∀ K H : SkewLeftBrace.Ideal A,
      SkewLeftBrace.Ideal.IsChiefStep K H → H ≤ I → idealCommutator H I ≤ K := by
  constructor
  · intro hI K H hKH hHI
    obtain ⟨𝒮, hmax, hstep⟩ := hI K (hKH.le.trans hHI)
    let 𝒮_low : Set (SkewLeftBrace.Ideal A) := {X ∈ 𝒮 | ¬ H ≤ X}
    let 𝒮_high : Set (SkewLeftBrace.Ideal A) := {X ∈ 𝒮 | H ≤ X}
    have hlow_sub : 𝒮_low ⊆ 𝒮 := fun _ h ↦ h.1
    have hhigh_sub : 𝒮_high ⊆ 𝒮 := fun _ h ↦ h.1
    have hlow_ne : 𝒮_low.Nonempty := ⟨K, hmax.left_mem (hKH.le.trans hHI), hKH.lt.not_ge⟩
    have hhigh_ne : 𝒮_high.Nonempty := ⟨I, hmax.right_mem (hKH.le.trans hHI), hHI⟩
    let U := sSup 𝒮_low; let V := sInf 𝒮_high
    have hU_mem : U ∈ 𝒮 := hmax.sSup_mem hlow_sub hlow_ne
    have hV_mem : V ∈ 𝒮 := hmax.sInf_mem hhigh_sub hhigh_ne
    have hnotHU : ¬ H ≤ U := fun hHU ↦ by
      obtain ⟨x, hxH, hxK⟩ : ∃ x ∈ H, x ∉ K := by
        by_contra hall; push Not at hall; exact hKH.lt.not_ge hall
      obtain ⟨X, hX, hxX⟩ := (mem_sSup_chain_ideal_iff (hmax.1.mono hlow_sub) hlow_ne).mp (hHU hxH)
      have hM_eq : K ⊔ (H ⊓ X) = H :=
        (hKH.eq_or_eq le_sup_left (sup_le hKH.le inf_le_left)).resolve_left fun hEq ↦
          hxK (hEq ▸ (le_sup_right : H ⊓ X ≤ _) ⟨hxH, hxX⟩)
      exact hX.2 (hM_eq ▸ sup_le (hmax.2.1 hX.1).1 inf_le_right)
    have hHV : H ≤ V := le_sInf fun _ h ↦ h.2
    have hUV : U < V := lt_of_le_of_ne
      ((hmax.1.total hU_mem hV_mem).resolve_right fun hVU ↦ hnotHU (hHV.trans hVU))
      fun hEq ↦ hnotHU (hEq ▸ hHV)
    have hconsec : IsConsecutive 𝒮 U V := isConsecutive_iff.mpr
      ⟨hU_mem, hV_mem, hUV, fun C hC ⟨hUC, hCV⟩ ↦ by
        by_cases hHC : H ≤ C
        · exact hCV.not_ge (sInf_le ⟨hC, hHC⟩)
        · exact hUC.not_ge (le_sSup ⟨hC, hHC⟩)⟩
    have hcomm_le : idealCommutator H I ≤ H ⊓ U :=
      le_inf (idealCommutator_le_left H I)
        ((idealCommutator_mono hHV le_rfl).trans (hstep U V hconsec))
    have hKU : K ≤ U := le_sSup ⟨hmax.left_mem (hKH.le.trans hHI), hKH.lt.not_ge⟩
    have hinf_eq : H ⊓ U = K :=
      (hKH.eq_or_eq (le_inf hKH.le hKU) inf_le_left).resolve_right fun hEq ↦
        hnotHU (hEq ▸ inf_le_right)
    exact hinf_eq ▸ hcomm_le
  · intro hchief J hJI
    obtain ⟨𝒮, hmax⟩ := exists_isMaxIdealChainIn hJI
    exact ⟨𝒮, hmax, fun K H hcon ↦ hchief K H (hmax.isChiefStep_of_isConsecutive hcon)
      (hmax.2.1 (isConsecutive_iff.mp hcon).2.1).2⟩

/-- Global chief-step characterization of `IsZetaBNilpotent`: $I$ is $\zeta_B$-nilpotent iff
$[H, I]^A \le K$ for every chief step $K \lessdot H$ of $A$. -/
theorem isZetaBNilpotent_iff_chiefStep {I : SkewLeftBrace.Ideal A} :
    IsZetaBNilpotent I ↔ ∀ K H : SkewLeftBrace.Ideal A,
      SkewLeftBrace.Ideal.IsChiefStep K H → idealCommutator H I ≤ K := by
  rw [isZetaBNilpotent_iff_chiefStep_le]
  refine ⟨fun hI K H hKH ↦ ?_, fun hI K H hKH _ ↦ hI K H hKH⟩
  by_cases hinf : H ⊓ I = K ⊓ I
  · exact (le_inf (idealCommutator_le_left H I) (idealCommutator_le_right H I)).trans
      (hinf.le.trans inf_le_left)
  · have hle : I ≤ SkewLeftBrace.Ideal.factorCentralizer (H ⊓ I) (K ⊓ I) := by
      rw [SkewLeftBrace.Ideal.le_factorCentralizer_iff, idealCommutator_symm]
      exact hI (K ⊓ I) (H ⊓ I) (hKH.inf_left hinf) inf_le_right
    rw [hKH.factorCentralizer_inf hinf, SkewLeftBrace.Ideal.le_factorCentralizer_iff,
      idealCommutator_symm] at hle
    exact hle

/-- The bottom ideal $\bot$ is $\zeta_B$-nilpotent. -/
theorem isZetaBNilpotent_bot : IsZetaBNilpotent (⊥ : SkewLeftBrace.Ideal A) :=
  isZetaBNilpotent_iff_chiefStep.mpr fun _ _ _ ↦ by rw [idealCommutator_bot_right]; exact bot_le

/-- Monotonicity of $\zeta_B$-nilpotency for subideals. -/
theorem IsZetaBNilpotent.mono {I J : SkewLeftBrace.Ideal A}
    (hJ : IsZetaBNilpotent J) (hIJ : I ≤ J) : IsZetaBNilpotent I :=
  isZetaBNilpotent_iff_chiefStep.mpr fun K H hKH ↦
    (idealCommutator_mono le_rfl hIJ).trans (isZetaBNilpotent_iff_chiefStep.mp hJ K H hKH)

/-- Every $B$-hypercentral ideal is $\zeta_B$-nilpotent. -/
theorem IsBHypercentral.isZetaBNilpotent {I : SkewLeftBrace.Ideal A}
    (hI : IsBHypercentral I) : IsZetaBNilpotent I :=
  isZetaBNilpotent_iff_chiefStep.mpr fun K H hKH ↦ by
    have hbot := idealCommutator_eq_bot_of_isMinimal_of_isBHypercentral
      (hI.map_quotient K).1 ((SkewLeftBrace.Ideal.isChiefStep_iff_isMinimal_map hKH.le).mp hKH)
    rw [← map_idealCommutator (SkewLeftBrace.Ideal.Quotient.mk_surjective K)] at hbot
    intro a ha
    have hmem : SkewLeftBrace.Ideal.Quotient.mk K a ∈
        (idealCommutator H I).map (SkewLeftBrace.Ideal.Quotient.mk_surjective K) := ⟨a, ha, rfl⟩
    rw [hbot, SkewLeftBrace.Ideal.mem_bot] at hmem
    exact (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff K).mp hmem

/-- **L1134**: the join of arbitrarily many $\zeta_B$-nilpotent ideals is $\zeta_B$-nilpotent. -/
theorem isZetaBNilpotent_sSup {ℱ : Set (SkewLeftBrace.Ideal A)}
    (hℱ : ∀ I ∈ ℱ, IsZetaBNilpotent I) : IsZetaBNilpotent (sSup ℱ) :=
  isZetaBNilpotent_iff_chiefStep.mpr fun K H hKH ↦ by
    rw [idealCommutator_symm, ← SkewLeftBrace.Ideal.le_factorCentralizer_iff]
    refine sSup_le fun I hI ↦ SkewLeftBrace.Ideal.le_factorCentralizer_iff.mpr ?_
    rw [idealCommutator_symm]; exact isZetaBNilpotent_iff_chiefStep.mp (hℱ I hI) K H hKH

variable (A) in
/-- **Definition (L1134)**: the **$\zeta_B$-radical** of $A$ is the supremum of all
$\zeta_B$-nilpotent ideals of $A$. -/
noncomputable def zetaBRadical : SkewLeftBrace.Ideal A := sSup {I | IsZetaBNilpotent I}

variable (A) in
theorem zetaBRadical_def : zetaBRadical A = sSup {I | IsZetaBNilpotent I} := by rfl

/-- The $\zeta_B$-radical is itself $\zeta_B$-nilpotent. -/
theorem isZetaBNilpotent_zetaBRadical : IsZetaBNilpotent (zetaBRadical A) :=
  isZetaBNilpotent_sSup fun _ hI ↦ hI

/-- An ideal $I$ lies in `zetaBRadical A` iff $I$ is $\zeta_B$-nilpotent. -/
theorem le_zetaBRadical_iff {I : SkewLeftBrace.Ideal A} :
    I ≤ zetaBRadical A ↔ IsZetaBNilpotent I :=
  ⟨fun hle ↦ isZetaBNilpotent_zetaBRadical.mono hle, fun hI ↦ le_sSup hI⟩

/-- **L1134 (repaired, all chief factors)**: `zetaBRadical A` equals the intersection of the
factor centralizers of all chief factors of $A$. -/
theorem zetaBRadical_eq_iInf_factorCentralizer :
    zetaBRadical A = ⨅ (K : SkewLeftBrace.Ideal A) (H : SkewLeftBrace.Ideal A)
      (_ : SkewLeftBrace.Ideal.IsChiefStep K H), SkewLeftBrace.Ideal.factorCentralizer H K := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun K ↦ le_iInf fun H ↦ le_iInf fun hKH ↦
      SkewLeftBrace.Ideal.le_factorCentralizer_iff.mpr ?_
    rw [idealCommutator_symm]
    exact isZetaBNilpotent_iff_chiefStep.mp isZetaBNilpotent_zetaBRadical K H hKH
  · rw [le_zetaBRadical_iff, isZetaBNilpotent_iff_chiefStep]
    intro K H hKH
    rw [idealCommutator_symm, ← SkewLeftBrace.Ideal.le_factorCentralizer_iff]
    exact ((iInf_le _ K).trans (iInf_le _ H)).trans (iInf_le _ hKH)

/-- **L1134 (ascending chief series)**: for any ascending chief series $I_0 \le \dots \le I_\mu$,
`zetaBRadical A` equals $\bigcap_{\alpha < \mu} \mathrm{C}_A(I_{\alpha+1}/I_\alpha)$. -/
theorem zetaBRadical_eq_iInf_factorCentralizer_of_isAscendingChiefSeries
    {μ : Ordinal.{u}} {I : Ordinal.{u} → SkewLeftBrace.Ideal A}
    (hI : IsAscendingChiefSeries A μ I) :
    zetaBRadical A =
      ⨅ (α : Ordinal.{u}) (_ : α < μ), SkewLeftBrace.Ideal.factorCentralizer (I (α + 1)) (I α) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun α ↦ le_iInf fun hα ↦ SkewLeftBrace.Ideal.le_factorCentralizer_iff.mpr ?_
    rw [idealCommutator_symm]
    exact isZetaBNilpotent_iff_chiefStep.mp isZetaBNilpotent_zetaBRadical _ _
      (((isAscendingChiefSeries_iff (A := A)).mp hI).2.2.2.1 α hα)
  · rw [le_zetaBRadical_iff]
    exact (exists_unique_maximal_isBHypercentral_of_isAscendingChiefSeries hI).1.isZetaBNilpotent

/-- For any chief chain $\mathcal{S}$ of $A$, `zetaBRadical A` centralizes every consecutive
factor of $\mathcal{S}$. -/
theorem zetaBRadical_le_iInf_factorCentralizer_of_isChiefChain {𝒮 : Set (SkewLeftBrace.Ideal A)}
    (h𝒮 : IsChiefChain 𝒮) :
    zetaBRadical A ≤ ⨅ (K : SkewLeftBrace.Ideal A) (H : SkewLeftBrace.Ideal A)
      (_ : IsConsecutive 𝒮 K H), SkewLeftBrace.Ideal.factorCentralizer H K := by
  refine le_iInf fun K ↦ le_iInf fun H ↦ le_iInf fun hcon ↦
    SkewLeftBrace.Ideal.le_factorCentralizer_iff.mpr ?_
  rw [idealCommutator_symm]
  exact isZetaBNilpotent_iff_chiefStep.mp isZetaBNilpotent_zetaBRadical K H
    ((isChiefChain_iff.mp h𝒮).2.2.2 K H hcon)

end ZetaBNilpotent

/-! ### 2. Erratum 4 Counterexample: Single Non-Ascending Chief Chain (L1134) -/

section Erratum4

private structure DInf where
  rot : ℤ
  refl : Bool

private def dInfMul (x y : DInf) : DInf :=
  ⟨if x.refl then x.rot - y.rot else x.rot + y.rot, xor x.refl y.refl⟩

private def dInfInv (x : DInf) : DInf := ⟨if x.refl then x.rot else -x.rot, x.refl⟩

private instance instGroupDInf : Group DInf where
  one := ⟨0, false⟩
  mul := dInfMul
  inv := dInfInv
  mul_assoc := fun ⟨_, xb⟩ ⟨_, yb⟩ ⟨_, zb⟩ ↦ by
    change dInfMul (dInfMul _ _) _ = dInfMul _ (dInfMul _ _)
    cases xb <;> cases yb <;> cases zb <;> simp [dInfMul] <;> omega
  one_mul := fun ⟨_, _⟩ ↦ by change dInfMul ⟨0, false⟩ _ = _; simp [dInfMul]
  mul_one := fun ⟨_, xb⟩ ↦ by change dInfMul _ ⟨0, false⟩ = _; cases xb <;> simp [dInfMul]
  inv_mul_cancel := fun ⟨_, xb⟩ ↦ by
    change dInfMul (dInfInv _) _ = ⟨0, false⟩; cases xb <;> simp [dInfMul, dInfInv]

private def dInfMk : DInf →* TrivialSkewLeftBrace (Additive DInf) where
  toFun g := TrivialSkewLeftBrace.ofAdd (Additive.ofMul g)
  map_one' := rfl
  map_mul' _ _ := rfl

private def dInfIdeal (d : ℤ) : SkewLeftBrace.Ideal (TrivialSkewLeftBrace (Additive DInf)) where
  carrier := {x | x.toAdd.toMul.refl = false ∧ d ∣ x.toAdd.toMul.rot}
  zero_mem' := ⟨rfl, dvd_zero d⟩
  add_mem' := fun {x y} ⟨hx, hxd⟩ ⟨hy, hyd⟩ ↦
    ⟨by change xor _ _ = false; simp [hx, hy],
     by change d ∣ (if _ then _ else _); simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact dvd_add hxd hyd⟩
  neg_mem' := fun {x} ⟨hx, hxd⟩ ↦
    ⟨hx, by change d ∣ (if _ then _ else _); simp only [hx, Bool.false_eq_true, ↓reduceIte]
            exact dvd_neg.mpr hxd⟩
  mul_mem' := fun {x y} ⟨hx, hxd⟩ ⟨hy, hyd⟩ ↦
    ⟨by change xor _ _ = false; simp [hx, hy],
     by change d ∣ (if _ then _ else _); simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact dvd_add hxd hyd⟩
  inv_mem' := fun {x} ⟨hx, hxd⟩ ↦
    ⟨hx, by change d ∣ (if _ then _ else _); simp only [hx, Bool.false_eq_true, ↓reduceIte]
            exact dvd_neg.mpr hxd⟩
  add_normal' := fun x ⟨hx, hxd⟩ g ↦ by
    change (dInfMul (dInfMul g.toAdd.toMul x.toAdd.toMul) (dInfInv g.toAdd.toMul)).refl = false ∧
      d ∣ (dInfMul (dInfMul g.toAdd.toMul x.toAdd.toMul) (dInfInv g.toAdd.toMul)).rot
    rcases hx_eq : x.toAdd.toMul with ⟨xr, xb⟩; rcases hg_eq : g.toAdd.toMul with ⟨gr, gb⟩
    rw [hx_eq] at hx hxd; simp only at hx hxd; subst hx
    cases gb
    · simp only [dInfMul, dInfInv, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      exact ⟨trivial, by simpa using hxd⟩
    · simp only [dInfMul, dInfInv, ↓reduceIte, Bool.xor_false, Bool.xor_self]
      exact ⟨trivial, by simpa [sub_sub_cancel_left] using dvd_neg.mpr hxd⟩
  lambda_mem' g x hx := by
    rwa [lambdaFun_apply, TrivialSkewLeftBrace.isTrivial g x, neg_add_cancel_left]
  star_right_mem' x _ g := by
    rw [(isTrivial_iff_star_eq_zero.mp TrivialSkewLeftBrace.isTrivial) x g]; exact ⟨rfl, dvd_zero d⟩

private lemma dInf_rot_zpow (a z : ℤ) : (DInf.mk a false) ^ z = DInf.mk (z * a) false := by
  have hnat : ∀ n : ℕ, (DInf.mk a false) ^ n = DInf.mk ((n : ℤ) * a) false := fun n ↦ by
    induction n with
    | zero => change DInf.mk 0 false = DInf.mk ((0 : ℕ) * a) false; simp
    | succ n ih =>
      rw [pow_succ, ih]; change dInfMul (DInf.mk ((n : ℤ) * a) false) (DInf.mk a false) = _
      simp only [dInfMul, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      congr 1; push_cast; ring
  rcases z with n | n
  · exact hnat n
  · change dInfInv ((DInf.mk a false) ^ (n + 1)) = _; rw [hnat (n + 1)]
    simp only [dInfInv, Bool.false_eq_true, ↓reduceIte]
    congr 1; rw [Int.negSucc_eq]; push_cast; ring

private lemma dInfIdeal_isChiefStep {d p : ℕ} (hd : 0 < d) (hp : p.Prime) :
    SkewLeftBrace.Ideal.IsChiefStep (dInfIdeal ((p * d : ℕ) : ℤ)) (dInfIdeal (d : ℤ)) := by
  rw [SkewLeftBrace.Ideal.isChiefStep_iff_lt_and_forall_le]
  refine ⟨lt_of_le_of_ne (fun _ ⟨hx, q, hq⟩ ↦ ⟨hx, p * q, by rw [hq]; push_cast; ring⟩)
      fun hEq ↦ by
        have hmem : dInfMk ⟨(d : ℤ), false⟩ ∈ dInfIdeal ((p * d : ℕ) : ℤ) :=
          hEq ▸ (⟨rfl, dvd_rfl⟩ : dInfMk _ ∈ dInfIdeal (d : ℤ))
        have hnat : p * d ∣ d := Int.ofNat_dvd.mp hmem.2
        have := Nat.le_of_dvd hd hnat; nlinarith [hp.two_le],
    fun M hlo hhi ↦ ?_⟩
  by_cases hEq : M = dInfIdeal ((p * d : ℕ) : ℤ)
  · exact Or.inl hEq
  · right; refine le_antisymm hhi fun x ⟨hx, qx, hqx⟩ ↦ ?_
    obtain ⟨y, hyM, hyNot⟩ : ∃ y ∈ M, y ∉ dInfIdeal ((p * d : ℕ) : ℤ) := by
      by_contra hall; push Not at hall; exact hEq (le_antisymm hall hlo)
    obtain ⟨hy, qy, hqy⟩ := hhi hyM
    have hpndvd : ¬ (p : ℤ) ∣ qy := fun ⟨r, hr⟩ ↦ hyNot ⟨hy, r, by rw [hqy, hr]; push_cast; ring⟩
    have hcop : Nat.Coprime p qy.natAbs :=
      hp.coprime_iff_not_dvd.mpr fun h ↦ hpndvd (Int.natCast_dvd.mpr h)
    have hgcd : (Int.gcd qy (p : ℤ) : ℤ) = 1 := by
      rw [Int.gcd, Int.natAbs_natCast, hcop.symm.gcd_eq_one]; rfl
    have hab : qy * Int.gcdA qy (p : ℤ) + (p : ℤ) * Int.gcdB qy (p : ℤ) = 1 := by
      linarith [Int.gcd_eq_gcd_ab qy (p : ℤ)]
    set a := Int.gcdA qy (p : ℤ); set b := Int.gcdB qy (p : ℤ)
    have hgen : dInfMk ⟨(d : ℤ), false⟩ ∈ M := by
      have ha : dInfMk (y.toAdd.toMul ^ a) ∈ M := by
        rw [map_zpow]; exact M.toSubgroup.zpow_mem hyM a
      have hb : dInfMk ⟨((p * d : ℕ) : ℤ) * b, false⟩ ∈ M := hlo ⟨rfl, b, rfl⟩
      have hsum : dInfMk (y.toAdd.toMul ^ a) + dInfMk ⟨((p * d : ℕ) : ℤ) * b, false⟩ =
          dInfMk ⟨(d : ℤ), false⟩ := by
        change dInfMk (dInfMul (y.toAdd.toMul ^ a) ⟨((p * d : ℕ) : ℤ) * b, false⟩) = _
        congr 1; rcases hy_eq : y.toAdd.toMul with ⟨yr, yb⟩
        rw [hy_eq] at hy hqy; simp only at hy hqy; subst hy
        rw [dInf_rot_zpow]; simp only [dInfMul, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        congr 1; rw [hqy]; push_cast; nlinarith
      exact hsum ▸ M.add_mem' ha hb
    have hx_eq : dInfMk ((DInf.mk (d : ℤ) false) ^ qx) = x := by
      rw [dInf_rot_zpow]
      have hv : (dInfMk ⟨qx * (d : ℤ), false⟩).toAdd.toMul = x.toAdd.toMul := by
        rcases hx_eq' : x.toAdd.toMul with ⟨xr, xb⟩
        rw [hx_eq'] at hx hqx; simp only at hx hqx; subst hx
        change DInf.mk (qx * (d : ℤ)) false = DInf.mk xr false
        congr 1; rw [hqx, mul_comm]
      exact TrivialSkewLeftBrace.ext (Additive.toMul.injective hv)
    rw [← hx_eq, map_zpow]; exact M.toSubgroup.zpow_mem hgen qx

/-- **Erratum 4 counterexample (L1134)**: in the trivial skew left brace over the infinite dihedral
group $D_\infty = \mathbb{Z} \rtimes C_2$, the descending chief chain
$\{0\} \cup \{2^n \mathbb{Z} \mid n \in \mathbb{N}\} \cup \{D_\infty\}$ has every consecutive
factor centralized by the whole brace, yet `zetaBRadical B < ⊤` because the chief factor
$\mathbb{Z} / 3\mathbb{Z}$ is not centralized. -/
theorem erratum_zetaBRadical_single_chiefChain_counterexample :
    ∃ (B : Type) (_ : SkewLeftBrace B) (𝒮 : Set (SkewLeftBrace.Ideal B)),
      IsChiefChain 𝒮 ∧
        zetaBRadical B <
          ⨅ (K : SkewLeftBrace.Ideal B) (H : SkewLeftBrace.Ideal B) (_ : IsConsecutive 𝒮 K H),
            SkewLeftBrace.Ideal.factorCentralizer H K := by
  let B := TrivialSkewLeftBrace (Additive DInf)
  let I_seq (n : ℕ) : SkewLeftBrace.Ideal B := dInfIdeal ((2 ^ n : ℕ) : ℤ)
  have hI_anti : Antitone I_seq := fun _ _ hnm _ ⟨hx, hxd⟩ ↦
    ⟨hx, (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hnm)).trans hxd⟩
  have hbot_lt_I (n : ℕ) : (⊥ : SkewLeftBrace.Ideal B) < I_seq n :=
    lt_of_le_of_ne bot_le fun hEq ↦ by
      have hmem : dInfMk ⟨((2 ^ n : ℕ) : ℤ), false⟩ ∈ (⊥ : SkewLeftBrace.Ideal B) :=
        hEq ▸ (⟨rfl, dvd_rfl⟩ : dInfMk _ ∈ I_seq n)
      have h0 : ((2 ^ n : ℕ) : ℤ) = 0 :=
        congrArg (fun z : B ↦ z.toAdd.toMul.rot) (SkewLeftBrace.Ideal.mem_bot.mp hmem)
      exact (Nat.pow_pos (a := 2) (n := n) (by decide)).ne' (Int.ofNat_eq_zero.mp h0)
  have hI_chief (n : ℕ) : SkewLeftBrace.Ideal.IsChiefStep (I_seq (n + 1)) (I_seq n) := by
    have h := dInfIdeal_isChiefStep (d := 2 ^ n) (p := 2) (Nat.pow_pos (by decide)) Nat.prime_two
    rwa [show 2 * 2 ^ n = 2 ^ (n + 1) by ring] at h
  have hI0_chief : SkewLeftBrace.Ideal.IsChiefStep (I_seq 0) ⊤ := by
    rw [SkewLeftBrace.Ideal.isChiefStep_iff_lt_and_forall_le]
    refine ⟨lt_of_le_of_ne le_top fun hEq ↦ by
        have hmem : dInfMk ⟨0, true⟩ ∈ I_seq 0 := hEq ▸ SkewLeftBrace.Ideal.mem_top _
        exact Bool.noConfusion hmem.1, fun M hlo _ ↦ ?_⟩
    by_cases hEq : M = I_seq 0
    · exact Or.inl hEq
    · right; refine eq_top_iff.mpr fun x _ ↦ ?_
      obtain ⟨y, hyM, hyNot⟩ : ∃ y ∈ M, y ∉ I_seq 0 := by
        by_contra hall; push Not at hall; exact hEq (le_antisymm hall hlo)
      have hy_true : y.toAdd.toMul.refl = true := by
        cases h : y.toAdd.toMul.refl
        · exact (hyNot ⟨h, one_dvd _⟩).elim
        · rfl
      cases hx : x.toAdd.toMul.refl
      · exact hlo ⟨hx, one_dvd _⟩
      · have hprod : dInfMk ⟨x.toAdd.toMul.rot - y.toAdd.toMul.rot, false⟩ + y = x := by
          apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
          change dInfMul ⟨x.toAdd.toMul.rot - y.toAdd.toMul.rot, false⟩ y.toAdd.toMul =
            x.toAdd.toMul
          rcases hx_eq : x.toAdd.toMul with ⟨xr, xb⟩; rcases hy_eq : y.toAdd.toMul with ⟨yr, yb⟩
          rw [hx_eq] at hx; rw [hy_eq] at hy_true; simp only at hx hy_true; subst hx; subst hy_true
          simp only [dInfMul, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, sub_add_cancel]
        exact hprod ▸ M.add_mem' (hlo ⟨rfl, one_dvd _⟩) hyM
  have htriv : ∀ a b : B, star a b = 0 :=
    isTrivial_iff_star_eq_zero.mp TrivialSkewLeftBrace.isTrivial
  have hI_cent (n : ℕ) : idealCommutator (I_seq n) ⊤ ≤ I_seq (n + 1) := by
    rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
    refine ⟨fun _ _ _ _ ↦ by rw [htriv]; exact zero_mem _,
      fun _ _ _ _ ↦ by rw [htriv]; exact zero_mem _, fun x ⟨hx, q, hq⟩ y _ ↦ ?_⟩
    change (dInfMul (dInfMul (dInfMul x.toAdd.toMul y.toAdd.toMul) (dInfInv x.toAdd.toMul))
        (dInfInv y.toAdd.toMul)).refl = false ∧ ((2 ^ (n + 1) : ℕ) : ℤ) ∣
      (dInfMul (dInfMul (dInfMul x.toAdd.toMul y.toAdd.toMul) (dInfInv x.toAdd.toMul))
        (dInfInv y.toAdd.toMul)).rot
    rcases hx_eq : x.toAdd.toMul with ⟨xr, xb⟩; rcases hy_eq : y.toAdd.toMul with ⟨yr, yb⟩
    rw [hx_eq] at hx hq; simp only at hx hq; subst hx; cases yb
    · simp only [dInfMul, dInfInv, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      exact ⟨trivial, by rw [show xr + yr + -xr + -yr = 0 by omega]; exact dvd_zero _⟩
    · simp only [dInfMul, dInfInv, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.xor_false,
        Bool.xor_self]
      refine ⟨trivial, q, ?_⟩; rw [hq]; push_cast [pow_succ]; ring
  have hI0_cent : idealCommutator (⊤ : SkewLeftBrace.Ideal B) ⊤ ≤ I_seq 0 := by
    rw [idealCommutator_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
    refine ⟨fun _ _ _ _ ↦ by rw [htriv]; exact zero_mem _,
      fun _ _ _ _ ↦ by rw [htriv]; exact zero_mem _, fun x _ y _ ↦ ⟨?_, one_dvd _⟩⟩
    change (dInfMul (dInfMul (dInfMul x.toAdd.toMul y.toAdd.toMul) (dInfInv x.toAdd.toMul))
      (dInfInv y.toAdd.toMul)).refl = false
    rcases x.toAdd.toMul with ⟨_, xb⟩; rcases y.toAdd.toMul with ⟨_, yb⟩
    cases xb <;> cases yb <;> rfl
  let 𝒮 : Set (SkewLeftBrace.Ideal B) := {⊥, ⊤} ∪ Set.range I_seq
  have h𝒮_chain : IsChain (· ≤ ·) 𝒮 := by
    rintro X hX Y hY _
    rcases hX with (rfl | rfl) | ⟨n, rfl⟩ <;> rcases hY with (rfl | rfl) | ⟨m, rfl⟩
    · exact Or.inl le_rfl
    · exact Or.inl bot_le
    · exact Or.inl bot_le
    · exact Or.inr bot_le
    · exact Or.inl le_rfl
    · exact Or.inr le_top
    · exact Or.inr bot_le
    · exact Or.inl le_top
    · exact (le_total n m).elim (fun h ↦ Or.inr (hI_anti h)) (fun h ↦ Or.inl (hI_anti h))
  have h𝒮_comp : IsCompleteChain 𝒮 := by
    classical
    rw [isCompleteChain_iff]; refine ⟨h𝒮_chain, fun T hT ↦ ⟨?_, ?_⟩⟩
    · by_cases htop : (⊤ : SkewLeftBrace.Ideal B) ∈ T
      · rw [le_antisymm le_top (le_sSup htop)]; exact Or.inl (Or.inr rfl)
      · by_cases hI : ∃ n, I_seq n ∈ T
        · rw [le_antisymm (sSup_le fun _ hX ↦ by
            rcases hT hX with (rfl | rfl) | ⟨n, rfl⟩
            · exact bot_le
            · exact (htop hX).elim
            · exact hI_anti (Nat.find_min' hI hX)) (le_sSup (Nat.find_spec hI))]
          exact Or.inr ⟨_, rfl⟩
        · rw [le_antisymm (sSup_le fun _ hX ↦ by
            rcases hT hX with (rfl | rfl) | ⟨n, rfl⟩
            · exact le_rfl
            · exact (htop hX).elim
            · exact (hI ⟨n, hX⟩).elim) bot_le]
          exact Or.inl (Or.inl rfl)
    · by_cases hbot : (⊥ : SkewLeftBrace.Ideal B) ∈ T
      · rw [le_antisymm (sInf_le hbot) bot_le]; exact Or.inl (Or.inl rfl)
      · by_cases hI_inf : ∀ N : ℕ, ∃ n ≥ N, I_seq n ∈ T
        · have hEq : sInf T = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
            have hx0 : x.toAdd.toMul.refl = false :=
              let ⟨_, _, hn⟩ := hI_inf 0; ((SkewLeftBrace.Ideal.mem_sInf.mp hx) _ hn).1
            have hrot0 : x.toAdd.toMul.rot = 0 := by
              by_contra hne
              obtain ⟨n, hn, hnT⟩ := hI_inf (x.toAdd.toMul.rot.natAbs + 1)
              have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
                (Int.natCast_dvd.mp ((SkewLeftBrace.Ideal.mem_sInf.mp hx) _ hnT).2)
              have hlt : x.toAdd.toMul.rot.natAbs < 2 ^ n :=
                lt_of_lt_of_le (Nat.lt_succ_self _) (hn.trans Nat.lt_two_pow_self.le)
              omega
            refine SkewLeftBrace.Ideal.mem_bot.mpr
              (TrivialSkewLeftBrace.ext (Additive.toMul.injective ?_))
            rcases hx_eq : x.toAdd.toMul with ⟨xr, xb⟩
            rw [hx_eq] at hx0 hrot0; simp only at hx0 hrot0; subst hx0; subst hrot0; rfl
          rw [hEq]; exact Or.inl (Or.inl rfl)
        · push Not at hI_inf
          by_cases hI : ∃ n, I_seq n ∈ T
          · obtain ⟨N, hN⟩ := hI_inf
            let s := (Finset.range N).filter fun n ↦ I_seq n ∈ T
            have hs_ne : s.Nonempty := let ⟨n, hn⟩ := hI
              ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge fun h ↦ hN n h hn), hn⟩⟩
            rw [le_antisymm (sInf_le (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2)
              (le_sInf fun _ hX ↦ by
                rcases hT hX with (rfl | rfl) | ⟨n, rfl⟩
                · exact (hbot hX).elim
                · exact le_top
                · exact hI_anti (Finset.le_max' s n (Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr (lt_of_not_ge fun h ↦ hN n h hX), hX⟩)))]
            exact Or.inr ⟨_, rfl⟩
          · rw [le_antisymm le_top (le_sInf fun _ hX ↦ by
              rcases hT hX with (rfl | rfl) | ⟨n, rfl⟩
              · exact (hbot hX).elim
              · exact le_rfl
              · exact (hI ⟨n, hX⟩).elim)]
            exact Or.inl (Or.inr rfl)
  have hconsec : ∀ K H, IsConsecutive 𝒮 K H →
      (∃ n, K = I_seq (n + 1) ∧ H = I_seq n) ∨ (K = I_seq 0 ∧ H = ⊤) := by
    intro K H hcon; obtain ⟨hK, hH, hlt, hno⟩ := isConsecutive_iff.mp hcon
    rcases hK with (rfl | rfl) | ⟨n, rfl⟩
    · rcases hH with (rfl | rfl) | ⟨m, rfl⟩
      · exact (lt_irrefl _ hlt).elim
      · exact (hno (I_seq 0) (Or.inr ⟨0, rfl⟩) ⟨hbot_lt_I 0, hI0_chief.lt⟩).elim
      · exact (hno (I_seq (m + 1)) (Or.inr ⟨m + 1, rfl⟩) ⟨hbot_lt_I (m + 1), (hI_chief m).lt⟩).elim
    · exact (not_lt_of_ge le_top hlt).elim
    · rcases hH with (rfl | rfl) | ⟨m, rfl⟩
      · exact (not_lt_of_ge bot_le hlt).elim
      · cases n with
        | zero => exact Or.inr ⟨rfl, rfl⟩
        | succ n => exact (hno (I_seq 0) (Or.inr ⟨0, rfl⟩)
            ⟨lt_of_le_of_lt (hI_anti (Nat.succ_le_succ (Nat.zero_le n))) (hI_chief 0).lt,
              hI0_chief.lt⟩).elim
      · have hmn : m < n := lt_of_not_ge fun h ↦ hlt.not_ge (hI_anti h)
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmn) with rfl | hmn'
        · exact Or.inl ⟨m, rfl, rfl⟩
        · exact (hno (I_seq (m + 1)) (Or.inr ⟨m + 1, rfl⟩)
            ⟨lt_of_le_of_lt (hI_anti (Nat.succ_le_of_lt hmn')) (hI_chief (m + 1)).lt,
              (hI_chief m).lt⟩).elim
  have h𝒮_chief : IsChiefChain 𝒮 := isChiefChain_iff.mpr
    ⟨h𝒮_comp, Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), fun K H hcon ↦ by
      rcases hconsec K H hcon with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hI_chief n
      · exact hI0_chief⟩
  have hiInf_top : (⨅ (K : SkewLeftBrace.Ideal B) (H : SkewLeftBrace.Ideal B)
      (_ : IsConsecutive 𝒮 K H), SkewLeftBrace.Ideal.factorCentralizer H K) = ⊤ := eq_top_iff.mpr <|
    le_iInf fun K ↦ le_iInf fun H ↦ le_iInf fun hcon ↦
      SkewLeftBrace.Ideal.le_factorCentralizer_iff.mpr <| by
        rw [idealCommutator_symm]
        rcases hconsec K H hcon with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hI_cent n
        · exact hI0_cent
  have hK3_chief : SkewLeftBrace.Ideal.IsChiefStep (dInfIdeal 3) (I_seq 0) :=
    dInfIdeal_isChiefStep (d := 1) (p := 3) Nat.one_pos (by decide)
  have hrad_lt_top : zetaBRadical B < ⊤ := lt_of_le_of_ne le_top fun hEq ↦ by
    have hcomm : idealCommutator (I_seq 0) ⊤ ≤ dInfIdeal 3 :=
      hEq ▸ isZetaBNilpotent_iff_chiefStep.mp isZetaBNilpotent_zetaBRadical _ _ hK3_chief
    have hmem : dInfMk ⟨1, false⟩ + dInfMk ⟨0, true⟩ - dInfMk ⟨1, false⟩ - dInfMk ⟨0, true⟩ ∈
        dInfIdeal 3 := hcomm (addComm_mem_idealCommutator ⟨rfl, one_dvd 1⟩
          (SkewLeftBrace.Ideal.mem_top _))
    have hrot : (dInfMk ⟨1, false⟩ + dInfMk ⟨0, true⟩ - dInfMk ⟨1, false⟩ -
        dInfMk ⟨0, true⟩).toAdd.toMul.rot = 2 := rfl
    have hdvd : (3 : ℤ) ∣ 2 := hrot ▸ hmem.2
    omega
  exact ⟨B, inferInstance, 𝒮, h𝒮_chief, hiInf_top ▸ hrad_lt_top⟩

end Erratum4

/-! ### 3. Theorem (L1136–1141): Self-Centralization of the $\zeta_B$-Radical -/

section SelfCentralization

variable {A : Type u} [SkewLeftBrace A]

private lemma isChiefStep_map_quotient {N K L : SkewLeftBrace.Ideal A} (hNK : N ≤ K)
    (hKL : SkewLeftBrace.Ideal.IsChiefStep K L) :
    SkewLeftBrace.Ideal.IsChiefStep (K.map (SkewLeftBrace.Ideal.Quotient.mk_surjective N))
      (L.map (SkewLeftBrace.Ideal.Quotient.mk_surjective N)) := by
  let q := SkewLeftBrace.Ideal.Quotient.mk N; let hq := SkewLeftBrace.Ideal.Quotient.mk_surjective N
  have hmem_iff : ∀ (M : SkewLeftBrace.Ideal A), N ≤ M → ∀ a : A, q a ∈ M.map hq ↔ a ∈ M :=
    fun M hNM a ↦ ⟨fun ⟨b, hb, hEq⟩ ↦
      (by simp only [add_neg_cancel_left] : a = b + (-b + a)) ▸
        M.add_mem' hb (hNM (QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hEq))),
      fun ha ↦ ⟨a, ha, rfl⟩⟩
  rw [SkewLeftBrace.Ideal.isChiefStep_iff_lt_and_forall_le]
  refine ⟨lt_of_le_of_ne (fun _ ⟨a, ha, hEq⟩ ↦ ⟨a, hKL.le ha, hEq⟩) fun hEq ↦
      hKL.lt.not_ge fun a ha ↦ (hmem_iff K hNK a).mp (hEq ▸ ⟨a, ha, rfl⟩), fun M' hKM' hM'L ↦ ?_⟩
  let M : SkewLeftBrace.Ideal A := M'.comap q
  have hKM : K ≤ M := fun a ha ↦ hKM' ⟨a, ha, rfl⟩
  have hML : M ≤ L := fun a ha ↦ (hmem_iff L (hNK.trans hKL.le) a).mp (hM'L ha)
  have hM'_eq : M.map hq = M' := le_antisymm (fun _ ⟨_, ha, hEq⟩ ↦ hEq ▸ ha) fun y hy ↦
    let ⟨a, ha⟩ := hq y; ⟨a, by change q a ∈ M'; rwa [ha], ha⟩
  rcases hKL.eq_or_eq hKM hML with h1 | h2
  · exact Or.inl (hM'_eq.symm.trans (congrArg (·.map hq) h1))
  · exact Or.inr (hM'_eq.symm.trans (congrArg (·.map hq) h2))

/-- **Theorem (L1136–1141)**: if $A$ admits an ascending chain of ideals
$0 = B_0 \le B_1 \le \dots \le B_\mu = A$ (continuous at limit ordinals) such that
$B_{\beta+1} / B_\beta$ is a $\zeta_{A/B_\beta}$-nilpotent ideal of $A / B_\beta$ for all
$\beta < \mu$, then $\mathrm{C}_A(H) \le H$, where $H$ is the $\zeta_B$-radical of $A$. -/
theorem centralizer_zetaBRadical_le_of_ascending_zetaBNilpotent
    {μ : Ordinal.{u}} {B : Ordinal.{u} → SkewLeftBrace.Ideal A}
    (hmono : Monotone B) (h0 : B 0 = ⊥) (hμ : B μ = ⊤)
    (hlim : ∀ o ≤ μ, Order.IsSuccLimit o → B o = ⨆ α < o, B α)
    (hstep : ∀ β < μ,
      IsZetaBNilpotent ((B (β + 1)).map (SkewLeftBrace.Ideal.Quotient.mk_surjective (B β)))) :
    Ideal.centralizer (zetaBRadical A) ≤ zetaBRadical A := by
  let H := zetaBRadical A; let C := Ideal.centralizer H
  by_contra hnot
  let S : Set Ordinal.{u} := {γ : Ordinal.{u} | γ ≤ μ ∧ ¬ B γ ⊓ C ≤ H}
  let γ : Ordinal.{u} := sInf S
  have hγ : γ ∈ S := csInf_mem ⟨μ, le_rfl, by rwa [hμ, top_inf_eq]⟩
  obtain ⟨β, hβ_eq⟩ : ∃ β : Ordinal.{u}, γ = β + 1 := by
    rcases ordinal_zero_or_succ_or_limit γ with hγ0 | hsucc | hγlim
    · exact (hγ.2 (by rw [hγ0, h0, bot_inf_eq]; exact bot_le)).elim
    · exact hsucc
    · exfalso; apply hγ.2; intro x ⟨hxB, hxC⟩
      have hsup_eq : (⨆ α < γ, B α) = sSup {K : SkewLeftBrace.Ideal A | ∃ α < γ, K = B α} :=
        le_antisymm (iSup₂_le fun α hα ↦ le_sSup ⟨α, hα, rfl⟩)
          (sSup_le fun _ ⟨α, hα, hEq⟩ ↦ hEq ▸ le_iSup₂ (f := fun α _ ↦ B α) α hα)
      obtain ⟨α, hα, hxα⟩ := (mem_sSup_limit_ideal_iff hmono hγlim).mp
        (hsup_eq ▸ hlim γ hγ.1 hγlim ▸ hxB)
      have hα_le : B α ⊓ C ≤ H := by
        by_contra hα_not; exact hα.not_ge (csInf_le' (s := S) ⟨hα.le.trans hγ.1, hα_not⟩)
      exact hα_le ⟨hxα, hxC⟩
  have hβ_lt : β < γ := hβ_eq ▸ (Order.succ_eq_add_one β ▸ Order.lt_succ β)
  have hBβC_le : B β ⊓ C ≤ H := by
    by_contra hnotβ; exact hβ_lt.not_ge (csInf_le' (s := S) ⟨hβ_lt.le.trans hγ.1, hnotβ⟩)
  let E : SkewLeftBrace.Ideal A := B (β + 1) ⊓ C
  have hE_zeta : IsZetaBNilpotent E := isZetaBNilpotent_iff_chiefStep_le.mpr fun K L hKL hLE ↦ by
    by_cases hinf : L ⊓ B β ≤ K
    · have hinf_eq : L ⊓ B β = K ⊓ B β := le_antisymm (le_inf hinf inf_le_right)
        (inf_le_inf_right (B β) hKL.le)
      let hq := SkewLeftBrace.Ideal.Quotient.mk_surjective (B β)
      have hchief_q := isChiefStep_map_quotient le_sup_right
        (hKL.sup_left ((hKL.sup_ne_iff_inf_eq (B β)).mpr hinf_eq))
      have hLsup_le : L ⊔ B β ≤ B (β + 1) :=
        sup_le (hLE.trans inf_le_left) (hmono (Order.le_succ β))
      have hcomm_q : idealCommutator ((L ⊔ B β).map hq) ((B (β + 1)).map hq) ≤ (K ⊔ B β).map hq :=
        isZetaBNilpotent_iff_chiefStep_le.mp (hstep β (lt_of_lt_of_le hβ_lt hγ.1)) _ _ hchief_q
          (fun _ ⟨a, ha, hEq⟩ ↦ ⟨a, hLsup_le ha, hEq⟩)
      have hcomm_sup : idealCommutator (L ⊔ B β) (B (β + 1)) ≤ K ⊔ B β := fun a ha ↦ by
        obtain ⟨b, hb, hEq⟩ := (map_idealCommutator hq (L ⊔ B β) (B (β + 1)) ▸ hcomm_q) ⟨a, ha, rfl⟩
        exact (by simp only [add_neg_cancel_left] : a = b + (-b + a)) ▸
          (K ⊔ B β).add_mem' hb ((le_sup_right : B β ≤ K ⊔ B β)
            (QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hEq)))
      have hmod : L ⊓ (K ⊔ B β) = K := by
        calc L ⊓ (K ⊔ B β) = (K ⊔ B β) ⊓ L := inf_comm _ _
          _ = K ⊔ (B β ⊓ L) := sup_inf_assoc_of_le (B β) hKL.le
          _ = K ⊔ (L ⊓ B β) := by rw [inf_comm]
          _ = K := sup_eq_left.mpr hinf
      exact hmod ▸ le_inf (idealCommutator_le_left L E)
        ((idealCommutator_mono le_sup_left inf_le_left).trans hcomm_sup)
    · have hL_eq : K ⊔ (L ⊓ B β) = L :=
        (hKL.eq_or_eq le_sup_left (sup_le hKL.le inf_le_left)).resolve_left fun hEq ↦
          hinf (le_sup_right.trans hEq.le)
      have hLB_le_H : L ⊓ B β ≤ H :=
        (le_inf inf_le_right (inf_le_left.trans (hLE.trans inf_le_right))).trans hBβC_le
      have hcomm_bot : idealCommutator (L ⊓ B β) E = ⊥ := eq_bot_iff.mpr <| by
        rw [idealCommutator_symm]
        exact (idealCommutator_mono inf_le_right hLB_le_H).trans
          (SkewLeftBrace.Ideal.idealCommutator_centralizer_eq_bot H).le
      rw [← hL_eq, idealCommutator_sup_left, hcomm_bot, sup_bot_eq]
      exact idealCommutator_le_left K E
  exact hγ.2 (hβ_eq ▸ le_zetaBRadical_iff.mpr hE_zeta)

end SelfCentralization

/-! ### 4. Locally $B$-Nilpotent Ideals, Theorem `\ref{hirsch}`, and Hirsch–Plotkin Radical -/

section LocallyBNilpotent

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- **Definition (L1150–1155)**: an ideal $I \trianglelefteq A$ is **locally $B$-nilpotent** if
for every finitely generated subbrace $F$ of $A$, every finitely generated subbrace $E$ of
$I \cap F$ is contained in an $F$-centrally nilpotent ideal of $F$. -/
def IsLocallyBNilpotent (I : SkewLeftBrace.Ideal A) : Prop :=
  ∀ F : Subbrace A, IsFGSubbrace F →
    ∀ E : Subbrace F, IsFGSubbrace E → E ≤ (I.comap F.subtype).toSubbrace →
      ∃ K : SkewLeftBrace.Ideal F, IsBCentrallyNilpotent K ∧ E ≤ K.toSubbrace

theorem isLocallyBNilpotent_def (I : SkewLeftBrace.Ideal A) :
    IsLocallyBNilpotent I = (∀ F : Subbrace A, IsFGSubbrace F →
      ∀ E : Subbrace F, IsFGSubbrace E → E ≤ (I.comap F.subtype).toSubbrace →
        ∃ K : SkewLeftBrace.Ideal F, IsBCentrallyNilpotent K ∧ E ≤ K.toSubbrace) := by rfl

@[simp, grind =]
theorem isLocallyBNilpotent_iff {I : SkewLeftBrace.Ideal A} :
    IsLocallyBNilpotent I ↔ ∀ F : Subbrace A, IsFGSubbrace F →
      ∀ E : Subbrace F, IsFGSubbrace E → E ≤ (I.comap F.subtype).toSubbrace →
        ∃ K : SkewLeftBrace.Ideal F, IsBCentrallyNilpotent K ∧ E ≤ K.toSubbrace := Iff.rfl

/-- The bottom ideal $\bot$ is locally $B$-nilpotent. -/
theorem isLocallyBNilpotent_bot : IsLocallyBNilpotent (⊥ : SkewLeftBrace.Ideal A) :=
  fun _ _ _ _ hE ↦ ⟨⊥, isBCentrallyNilpotent_bot, fun _ hx ↦
    Subbrace.mem_bot.mpr (Subtype.ext (SkewLeftBrace.Ideal.mem_bot.mp (hE hx)))⟩

/-- Monotonicity of local $B$-nilpotency for subideals. -/
theorem IsLocallyBNilpotent.mono {I J : SkewLeftBrace.Ideal A}
    (hJ : IsLocallyBNilpotent J) (hIJ : I ≤ J) : IsLocallyBNilpotent I :=
  fun F hF E hE hEI ↦ hJ F hF E hE (hEI.trans fun _ hx ↦ hIJ hx)

/-- Every $B$-centrally nilpotent ideal is locally $B$-nilpotent. -/
theorem IsBCentrallyNilpotent.isLocallyBNilpotent {I : SkewLeftBrace.Ideal A}
    (hI : IsBCentrallyNilpotent I) : IsLocallyBNilpotent I :=
  fun F _ _ _ hE ↦ ⟨I.comap F.subtype, (hI.inf_subbrace F).1, hE⟩

private lemma isFGSubbrace_top_of_isFGSubbrace {F : Subbrace A} (hF : IsFGSubbrace F) :
    IsFGSubbrace (⊤ : Subbrace F) := by
  classical
  obtain ⟨s, rfl⟩ := isFGSubbrace_iff.mp hF
  let s' : Finset (Subbrace.closure (s : Set A)) :=
    s.attach.map ⟨fun x : {a // a ∈ s} ↦ ⟨x.1, Subbrace.subset_closure x.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Subbrace.closure (s : Set A) → A) h)⟩
  refine isFGSubbrace_iff.mpr ⟨s', eq_top_iff.mpr fun x _ ↦ ?_⟩
  have himg : (Subbrace.closure (s : Set A)).subtype '' (s' : Set _) = (s : Set A) := by
    ext a; simp only [s', Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subbrace.subtype_apply, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨a', ha', rfl⟩, hEq⟩ ↦ hEq ▸ ha',
      fun ha ↦ ⟨a, Subbrace.subset_closure ha, ⟨a, ha, rfl⟩, rfl⟩⟩
  have hmap : (Subbrace.closure (s' : Set _)).map (Subbrace.closure (s : Set A)).subtype =
      Subbrace.closure (s : Set A) := by rw [map_subbrace_closure, himg]
  have hx_map :
      x.1 ∈ (Subbrace.closure (s' : Set _)).map (Subbrace.closure (s : Set A)).subtype := by
    rw [hmap]; exact x.2
  obtain ⟨y, hy, hEq⟩ := (Subbrace.mem_map).mp hx_map
  exact (Subtype.ext hEq : y = x) ▸ hy

/-- **L1157**: every locally $B$-nilpotent ideal is locally centrally nilpotent as an independent
skew left brace. -/
theorem IsLocallyBNilpotent.isLocallyCentrallyNilpotent {I : SkewLeftBrace.Ideal A}
    (hI : IsLocallyBNilpotent I) : IsLocallyCentrallyNilpotent I := by
  rw [isLocallyCentrallyNilpotent_iff]
  intro S hS
  let F : Subbrace A := S.map I.subtype
  have hF : IsFGSubbrace F := hS.map I.subtype
  have hle : (⊤ : Subbrace F) ≤ (I.comap F.subtype).toSubbrace := fun x _ ↦ by
    obtain ⟨y, _, hEq⟩ := (Subbrace.mem_map).mp x.2; change x.1 ∈ I; rw [← hEq]; exact y.2
  obtain ⟨K, hK, htop⟩ := hI F hF ⊤ (isFGSubbrace_top_of_isFGSubbrace hF) hle
  have hK_top : K = ⊤ := eq_top_iff.mpr fun x _ ↦ htop (Subbrace.mem_top x)
  have hF_nil : IsCentrallyNilpotent F := isBCentrallyNilpotent_top_iff.mp (hK_top ▸ hK)
  let e : SkewLeftBraceEquiv S F := SkewLeftBraceEquiv.ofBijective
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : F → A) h)),
     fun ⟨_, u, hu, hEq⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hEq⟩⟩
  exact (isCentrallyNilpotent_congr e).mpr hF_nil

private lemma isBCentrallyNilpotent_comap_injective {C D : Type*} [SkewLeftBrace C]
    [SkewLeftBrace D] {φ : SkewLeftBraceHom C D} (hφ : Function.Injective φ)
    {K : SkewLeftBrace.Ideal D} (hK : IsBCentrallyNilpotent K) :
    IsBCentrallyNilpotent (K.comap φ) := by
  have hle : ∀ n : ℕ, lowerBCentralSeries (K.comap φ) n ≤ (lowerBCentralSeries K n).comap φ := by
    intro n; induction n with
    | zero => rw [lowerBCentralSeries_zero, lowerBCentralSeries_zero]
    | succ n ih =>
      rw [lowerBCentralSeries_succ, idealCommutator_le_iff, starSubgroup_le_iff,
        starSubgroup_le_iff, addCommSubgroup_le_iff]
      refine ⟨fun x hx y hy ↦ ?_, fun y hy x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
      · change φ (star x y) ∈ lowerBCentralSeries K (n + 1)
        rw [φ.map_star, lowerBCentralSeries_succ]; exact star_mem_idealCommutator_left (ih hx) hy
      · change φ (star y x) ∈ lowerBCentralSeries K (n + 1)
        rw [φ.map_star, lowerBCentralSeries_succ]; exact star_mem_idealCommutator_right (ih hx) hy
      · change φ (x + y - x - y) ∈ lowerBCentralSeries K (n + 1)
        rw [φ.map_sub, φ.map_sub, φ.map_add, lowerBCentralSeries_succ]
        exact addComm_mem_idealCommutator (ih hx) hy
  obtain ⟨n, hn⟩ := isBCentrallyNilpotent_iff.mp hK
  refine isBCentrallyNilpotent_iff.mpr ⟨n, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmem : φ x ∈ lowerBCentralSeries K n := hle n hx
  rw [hn, SkewLeftBrace.Ideal.mem_bot] at hmem
  exact SkewLeftBrace.Ideal.mem_bot.mpr (hφ (hmem.trans φ.map_zero.symm))

private lemma isBCentrallyNilpotent_map_surjective {C D : Type*} [SkewLeftBrace C]
    [SkewLeftBrace D] {φ : SkewLeftBraceHom C D} (hφ : Function.Surjective φ)
    {K : SkewLeftBrace.Ideal C} (hK : IsBCentrallyNilpotent K) :
    IsBCentrallyNilpotent (K.map hφ) := by
  obtain ⟨n, hn⟩ := isBCentrallyNilpotent_iff.mp hK
  refine isBCentrallyNilpotent_iff.mpr ⟨n, ?_⟩
  rw [← map_lowerBCentralSeries hφ, hn]
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [SkewLeftBrace.Ideal.mem_bot.mp ha, φ.map_zero]; exact SkewLeftBrace.Ideal.mem_bot.mpr rfl

/-- **Theorem `\ref{hirsch}` (binary case)**: the join $I + J$ of two locally $B$-nilpotent
ideals is locally $B$-nilpotent. -/
theorem IsLocallyBNilpotent.sup {I J : SkewLeftBrace.Ideal A}
    (hI : IsLocallyBNilpotent I) (hJ : IsLocallyBNilpotent J) :
    IsLocallyBNilpotent (I ⊔ J) := by
  classical
  intro F hF E hE hE_le
  obtain ⟨t, rfl⟩ := isFGSubbrace_iff.mp hE
  have hdecomp : ∀ e : F, e ∈ t → ∃ a ∈ I, ∃ b ∈ J, a + b = e.1 := fun e he ↦
    Set.mem_add.mp (SkewLeftBrace.Ideal.coe_sup_add I J ▸ hE_le (Subbrace.subset_closure he))
  let a : F → A := fun e ↦ if he : e ∈ t then (hdecomp e he).choose else 0
  let b : F → A := fun e ↦ if he : e ∈ t then (hdecomp e he).choose_spec.2.choose else 0
  have ha_mem : ∀ e ∈ t, a e ∈ I := fun e he ↦ by
    dsimp only [a]; rw [dite_eq_left he]; exact (hdecomp e he).choose_spec.1
  have hb_mem : ∀ e ∈ t, b e ∈ J := fun e he ↦ by
    dsimp only [b]; rw [dite_eq_left he]; exact (hdecomp e he).choose_spec.2.choose_spec.1
  have hab_eq : ∀ e ∈ t, a e + b e = e.1 := fun e he ↦ by
    dsimp only [a, b]; rw [dite_eq_left he, dite_eq_left he]
    exact (hdecomp e he).choose_spec.2.choose_spec.2
  let F' : Subbrace A := F ⊔ Subbrace.closure ((t.image a : Finset A) : Set A) ⊔
    Subbrace.closure ((t.image b : Finset A) : Set A)
  have hF'_fg : IsFGSubbrace F' :=
    (hF.sup (isFGSubbrace_iff.mpr ⟨t.image a, rfl⟩)).sup (isFGSubbrace_iff.mpr ⟨t.image b, rfl⟩)
  have haF' : ∀ e ∈ t, a e ∈ F' := fun e he ↦
    (le_sup_right.trans le_sup_left : Subbrace.closure ((t.image a : Finset A) : Set A) ≤ F')
      (Subbrace.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem a he)))
  have hbF' : ∀ e ∈ t, b e ∈ F' := fun e he ↦
    (le_sup_right : Subbrace.closure ((t.image b : Finset A) : Set A) ≤ F')
      (Subbrace.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem b he)))
  let ta : Finset F' := t.attach.image fun e ↦ ⟨a e.1, haF' e.1 e.2⟩
  let tb : Finset F' := t.attach.image fun e ↦ ⟨b e.1, hbF' e.1 e.2⟩
  obtain ⟨K₁, hK₁, hE₁K₁⟩ := hI F' hF'_fg (Subbrace.closure (ta : Set F'))
    (isFGSubbrace_iff.mpr ⟨ta, rfl⟩) (Subbrace.closure_le.mpr fun _ hx ↦ by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact ha_mem e.1 e.2)
  obtain ⟨K₂, hK₂, hE₂K₂⟩ := hJ F' hF'_fg (Subbrace.closure (tb : Set F'))
    (isFGSubbrace_iff.mpr ⟨tb, rfl⟩) (Subbrace.closure_le.mpr fun _ hx ↦ by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hb_mem e.1 e.2)
  let ι : SkewLeftBraceHom F F' :=
    { toFun := fun x ↦ ⟨x.1, (le_sup_left.trans le_sup_left : F ≤ F') x.2⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : F' → A) h)
  refine ⟨(K₁ ⊔ K₂).comap ι, isBCentrallyNilpotent_comap_injective hι_inj (hK₁.sup hK₂),
    Subbrace.closure_le.mpr fun e he ↦ ?_⟩
  have h1 : (⟨a e, haF' e he⟩ : F') ∈ K₁ := hE₁K₁ (Subbrace.subset_closure (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach t ⟨e, he⟩, rfl⟩)))
  have h2 : (⟨b e, hbF' e he⟩ : F') ∈ K₂ := hE₂K₂ (Subbrace.subset_closure (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach t ⟨e, he⟩, rfl⟩)))
  change ι e ∈ K₁ ⊔ K₂
  rw [show ι e = ⟨a e, haF' e he⟩ + ⟨b e, hbF' e he⟩ from Subtype.ext (hab_eq e he).symm]
  exact add_mem ((le_sup_left : K₁ ≤ K₁ ⊔ K₂) h1) ((le_sup_right : K₂ ≤ K₁ ⊔ K₂) h2)

private lemma mem_sSup_ideal_iff_exists_finset {ℱ : Set (SkewLeftBrace.Ideal A)} {x : A} :
    x ∈ sSup ℱ ↔ ∃ u : Finset (SkewLeftBrace.Ideal A),
      (u : Set (SkewLeftBrace.Ideal A)) ⊆ ℱ ∧ x ∈ u.sup id := by
  classical
  have hEq : sSup ℱ = sSup {K : SkewLeftBrace.Ideal A |
      ∃ u : {u : Finset (SkewLeftBrace.Ideal A) // (u : Set (SkewLeftBrace.Ideal A)) ⊆ ℱ},
        K = u.1.sup id} := le_antisymm
    (sSup_le fun I hI ↦ le_sSup ⟨⟨{I}, by simpa⟩, by simp⟩)
    (sSup_le fun _ ⟨⟨u, hu⟩, hK⟩ ↦ hK ▸ Finset.sup_le fun I hI ↦ le_sSup (hu hI))
  rw [hEq, mem_sSup_directed_ideal_iff
    (fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨⟨u₁ ∪ u₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂⟩,
      Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩)
    ⟨⟨∅, by simp⟩⟩]
  exact ⟨fun ⟨⟨u, hu⟩, hx⟩ ↦ ⟨u, hu, hx⟩, fun ⟨u, hu, hx⟩ ↦ ⟨⟨u, hu⟩, hx⟩⟩

/-- **Theorem `\ref{hirsch}`**: the join (sum) of arbitrarily many locally $B$-nilpotent ideals
of $A$ is locally $B$-nilpotent. -/
theorem isLocallyBNilpotent_sSup {ℱ : Set (SkewLeftBrace.Ideal A)}
    (hℱ : ∀ I ∈ ℱ, IsLocallyBNilpotent I) : IsLocallyBNilpotent (sSup ℱ) := by
  classical
  have hfin : ∀ u : Finset (SkewLeftBrace.Ideal A), (u : Set (SkewLeftBrace.Ideal A)) ⊆ ℱ →
      IsLocallyBNilpotent (u.sup id) := fun u ↦ by
    induction u using Finset.induction_on with
    | empty => intro _; simpa using isLocallyBNilpotent_bot (A := A)
    | @insert I u _ ih =>
      intro hu; rw [Finset.sup_insert]
      exact (hℱ I (hu (Finset.mem_coe.mpr (Finset.mem_insert_self I u)))).sup
        (ih ((Finset.coe_subset.mpr (Finset.subset_insert I u)).trans hu))
  intro F hF E hE hE_le
  obtain ⟨t, rfl⟩ := isFGSubbrace_iff.mp hE
  have hex : ∀ e : F, e ∈ t → ∃ u : Finset (SkewLeftBrace.Ideal A),
      (u : Set (SkewLeftBrace.Ideal A)) ⊆ ℱ ∧ e.1 ∈ u.sup id :=
    fun e he ↦ mem_sSup_ideal_iff_exists_finset.mp (hE_le (Subbrace.subset_closure he))
  let uOf : F → Finset (SkewLeftBrace.Ideal A) :=
    fun e ↦ if he : e ∈ t then (hex e he).choose else ∅
  let U : Finset (SkewLeftBrace.Ideal A) := t.biUnion uOf
  have hU_sub : (U : Set (SkewLeftBrace.Ideal A)) ⊆ ℱ := fun I hI ↦ by
    obtain ⟨e, he, hIe⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hI)
    dsimp only [uOf] at hIe; rw [dite_eq_left he] at hIe
    exact (hex e he).choose_spec.1 (Finset.mem_coe.mpr hIe)
  refine hfin U hU_sub F hF (Subbrace.closure (t : Set F)) (isFGSubbrace_iff.mpr ⟨t, rfl⟩)
    (Subbrace.closure_le.mpr fun e he ↦ ?_)
  have he' : e ∈ t := Finset.mem_coe.mp he
  have hmem : e.1 ∈ (uOf e).sup id := by
    dsimp only [uOf]; rw [dite_eq_left he']; exact (hex e he').choose_spec.2
  exact (Finset.sup_mono (Finset.subset_biUnion_of_mem uOf he') : (uOf e).sup id ≤ U.sup id) hmem

variable (A) in
/-- **Definition (L1168)**: the **Hirsch–Plotkin radical** $\mathrm{HP}(A)$ is the unique
maximal locally $B$-nilpotent ideal of $A$. -/
noncomputable def hirschPlotkinRadical : SkewLeftBrace.Ideal A := sSup {I | IsLocallyBNilpotent I}

variable (A) in
theorem hirschPlotkinRadical_def :
    hirschPlotkinRadical A = sSup {I | IsLocallyBNilpotent I} := by rfl

/-- The Hirsch–Plotkin radical is locally $B$-nilpotent. -/
theorem isLocallyBNilpotent_hirschPlotkinRadical :
    IsLocallyBNilpotent (hirschPlotkinRadical A) :=
  isLocallyBNilpotent_sSup fun _ hI ↦ hI

/-- An ideal $I$ lies in `hirschPlotkinRadical A` iff $I$ is locally $B$-nilpotent. -/
theorem le_hirschPlotkinRadical_iff {I : SkewLeftBrace.Ideal A} :
    I ≤ hirschPlotkinRadical A ↔ IsLocallyBNilpotent I :=
  ⟨fun hle ↦ isLocallyBNilpotent_hirschPlotkinRadical.mono hle, fun hI ↦ le_sSup hI⟩

/-- Surjective skew left brace homomorphisms preserve local $B$-nilpotency of ideals. -/
theorem IsLocallyBNilpotent.of_surjective {I : SkewLeftBrace.Ideal A} (hI : IsLocallyBNilpotent I)
    {φ : SkewLeftBraceHom A B} (hφ : Function.Surjective φ) :
    IsLocallyBNilpotent (I.map hφ) := by
  classical
  intro Fq hFq Eq hEq hEq_le
  obtain ⟨sq, rfl⟩ := isFGSubbrace_iff.mp hFq; obtain ⟨tq, rfl⟩ := isFGSubbrace_iff.mp hEq
  let liftS : B → A := Function.surjInv hφ
  have hliftI : ∀ e : Subbrace.closure (sq : Set B), e ∈ tq → ∃ a ∈ I, φ a = e.1 := fun e he ↦
    hEq_le (Subbrace.subset_closure he)
  let liftT : Subbrace.closure (sq : Set B) → A :=
    fun e ↦ if he : e ∈ tq then (hliftI e he).choose else 0
  let gens : Finset A := sq.image liftS ∪ tq.image liftT
  let F : Subbrace A := Subbrace.closure (gens : Set A)
  have hF_map : F.map φ = Subbrace.closure (sq : Set B) := by
    rw [map_subbrace_closure]
    refine le_antisymm (Subbrace.closure_le.mpr ?_) (Subbrace.closure_mono ?_)
    · rintro _ ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with hs | ht
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        rw [Function.surjInv_eq hφ b]; exact Subbrace.subset_closure hb
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
        dsimp only [liftT]; rw [dite_eq_left he, (hliftI e he).choose_spec.2]; exact e.2
    · intro b hb
      exact ⟨liftS b, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)),
        Function.surjInv_eq hφ b⟩
  let ψ : SkewLeftBraceHom F (Subbrace.closure (sq : Set B)) :=
    { toFun := fun x ↦ ⟨φ x.1, hF_map ▸ ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext φ.map_zero, map_add' := fun x y ↦ Subtype.ext (φ.map_add x.1 y.1)
      map_one' := Subtype.ext φ.map_one, map_mul' := fun x y ↦ Subtype.ext (φ.map_mul x.1 y.1) }
  have hψ_surj : Function.Surjective ψ := fun ⟨_, hb⟩ ↦ by
    obtain ⟨a, ha, rfl⟩ := (Subbrace.mem_map).mp (hF_map.symm ▸ hb); exact ⟨⟨a, ha⟩, rfl⟩
  let t : Finset F := tq.attach.image fun e ↦
    ⟨liftT e.1, Subbrace.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem liftT e.2)))⟩
  obtain ⟨K, hK, hEK⟩ := hI F (isFGSubbrace_iff.mpr ⟨gens, rfl⟩) (Subbrace.closure (t : Set F))
    (isFGSubbrace_iff.mpr ⟨t, rfl⟩) (Subbrace.closure_le.mpr fun _ hx ↦ by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      change liftT e.1 ∈ I; dsimp only [liftT]; rw [dite_eq_left e.2]
      exact (hliftI e.1 e.2).choose_spec.1)
  refine ⟨K.map hψ_surj, isBCentrallyNilpotent_map_surjective hψ_surj hK,
    Subbrace.closure_le.mpr fun e he ↦ ?_⟩
  have he' : e ∈ tq := Finset.mem_coe.mp he
  let x : F := ⟨liftT e, Subbrace.subset_closure (Finset.mem_coe.mpr
    (Finset.mem_union_right _ (Finset.mem_image_of_mem liftT he')))⟩
  have hxK : x ∈ K := hEK (Subbrace.subset_closure (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨⟨e, he'⟩, Finset.mem_attach tq ⟨e, he'⟩, rfl⟩)))
  refine ⟨x, hxK, Subtype.ext ?_⟩
  change φ (liftT e) = e.1; dsimp only [liftT]; rw [dite_eq_left he']
  exact (hliftI e he').choose_spec.2

/-- Quotient preservation of locally $B$-nilpotent ideals. -/
theorem IsLocallyBNilpotent.map_quotient {I : SkewLeftBrace.Ideal A}
    (hI : IsLocallyBNilpotent I) (J : SkewLeftBrace.Ideal A) :
    IsLocallyBNilpotent (I.map (SkewLeftBrace.Ideal.Quotient.mk_surjective J)) :=
  hI.of_surjective (SkewLeftBrace.Ideal.Quotient.mk_surjective J)

private def comm3 {C : Type*} [SkewLeftBrace C] : Fin 3 → C → C → C
  | ⟨0, _⟩, u, v => star u v
  | ⟨1, _⟩, u, v => star v u
  | ⟨2, _⟩, u, v => u + v - u - v

private lemma comm3_zero_left {C : Type*} [SkewLeftBrace C] (op : Fin 3) (v : C) :
    comm3 op 0 v = 0 := by fin_cases op <;> simp [comm3]

private lemma comm3_subtype {C : Type*} [SkewLeftBrace C] (S : Subbrace C) (op : Fin 3)
    (u v : S) : (comm3 op u v).1 = comm3 op u.1 v.1 := by fin_cases op <;> rfl

private lemma comm3_mem_idealCommutator {C : Type*} [SkewLeftBrace C]
    {K L : SkewLeftBrace.Ideal C} (op : Fin 3) {u v : C} (hu : u ∈ K) (hv : v ∈ L) :
    comm3 op u v ∈ idealCommutator K L := by
  fin_cases op
  · exact star_mem_idealCommutator_left hu hv
  · exact star_mem_idealCommutator_right hu hv
  · exact addComm_mem_idealCommutator hu hv

private lemma comm3_mem_subbrace {C : Type*} [SkewLeftBrace C] (F : Subbrace C) (op : Fin 3)
    {u v : C} (hu : u ∈ F) (hv : v ∈ F) : comm3 op u v ∈ F := by
  fin_cases op
  · exact F.star_mem hu hv
  · exact F.star_mem hv hu
  · exact sub_mem (sub_mem (add_mem hu hv) hu) hv

private lemma idealCommutator_eq_bot_of_isMinimal_of_isLocallyBNilpotent {Q : Type*}
    [SkewLeftBrace Q] {H I : SkewLeftBrace.Ideal Q} (hI : IsLocallyBNilpotent I)
    (hH : Ideal.IsMinimal H) (hHI : H ≤ I) : idealCommutator H I = ⊥ := by
  classical
  by_contra hcomm_ne
  obtain ⟨x, hxH, y, hyI, op, hc_ne⟩ : ∃ x ∈ H, ∃ y ∈ I, ∃ op : Fin 3, comm3 op x y ≠ 0 := by
    by_contra hall; push Not at hall
    apply hcomm_ne; rw [eq_bot_iff, idealCommutator_le_iff, starSubgroup_le_iff,
      starSubgroup_le_iff, addCommSubgroup_le_iff]
    exact ⟨fun x hx y hy ↦ SkewLeftBrace.Ideal.mem_bot.mpr (hall x hx y hy 0),
      fun y hy x hx ↦ SkewLeftBrace.Ideal.mem_bot.mpr (hall x hx y hy 1),
      fun x hx y hy ↦ SkewLeftBrace.Ideal.mem_bot.mpr (hall x hx y hy 2)⟩
  let c : Q := comm3 op x y
  have hcH : c ∈ H := idealCommutator_le_left H I (comm3_mem_idealCommutator op hxH hyI)
  have hcl_eq : SkewLeftBrace.Ideal.closure ({c} : Set Q) = H := by
    refine (hH.eq_bot_or_eq_self (SkewLeftBrace.Ideal.closure_le.mpr
      (Set.singleton_subset_iff.mpr hcH))).resolve_left fun hbot ↦ ?_
    have hc_mem : c ∈ SkewLeftBrace.Ideal.closure ({c} : Set Q) :=
      SkewLeftBrace.Ideal.subset_closure rfl
    rw [hbot, SkewLeftBrace.Ideal.mem_bot] at hc_mem
    exact hc_ne hc_mem
  have hx_clQ : x ∈ SkewLeftBrace.Ideal.closure ({c} : Set Q) := by rw [hcl_eq]; exact hxH
  obtain ⟨t, F₀, hx₀, ht_sub, _, hF₀fg, hx_cl⟩ := mem_ideal_closure_iff_exists_fg hx_clQ
  obtain ⟨F, hF0, hxF, hyF, hFfg⟩ : ∃ F : Subbrace Q,
      F₀ ≤ F ∧ x ∈ F ∧ y ∈ F ∧ IsFGSubbrace F := by
    let S := Subbrace.closure (({x, y} : Finset Q) : Set Q)
    refine ⟨F₀ ⊔ S, le_sup_left,
      (le_sup_right : S ≤ F₀ ⊔ S) (Subbrace.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_insert_self x {y}))),
      (le_sup_right : S ≤ F₀ ⊔ S) (Subbrace.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))),
      hF₀fg.sup (isFGSubbrace_iff.mpr ⟨{x, y}, rfl⟩)⟩
  have hcF : c ∈ F := comm3_mem_subbrace F op hxF hyF
  let ι : SkewLeftBraceHom F₀ F :=
    { toFun := fun z ↦ ⟨z.1, hF0 z.2⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hx_clF : (⟨x, hxF⟩ : F) ∈ SkewLeftBrace.Ideal.closure ({⟨c, hcF⟩} : Set F) :=
    (SkewLeftBrace.Ideal.closure_le.mpr fun _ hz ↦ SkewLeftBrace.Ideal.subset_closure
      (Subtype.ext (Set.mem_singleton_iff.mp (ht_sub hz))) :
        SkewLeftBrace.Ideal.closure ({z : F₀ | z.1 ∈ t} : Set F₀) ≤
          (SkewLeftBrace.Ideal.closure ({⟨c, hcF⟩} : Set F)).comap ι) hx_cl
  let xF : F := ⟨x, hxF⟩
  let yF : F := ⟨y, hyF⟩
  let E : Subbrace F := Subbrace.closure (({xF, yF} : Finset F) : Set F)
  have hE_fg : IsFGSubbrace E := isFGSubbrace_iff.mpr ⟨{xF, yF}, rfl⟩
  have hE_le : E ≤ (I.comap F.subtype).toSubbrace := Subbrace.closure_le.mpr fun z hz ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
    · exact hHI hxH
    · rw [Finset.mem_singleton.mp hz']; exact hyI
  obtain ⟨M, hM, hEM⟩ := hI F hFfg E hE_fg hE_le
  have hxM : xF ∈ M := hEM (Subbrace.subset_closure
    (Finset.mem_coe.mpr (Finset.mem_insert_self xF {yF})))
  have hyM : yF ∈ M := hEM (Subbrace.subset_closure
    (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self yF))))
  have hc_eq : (⟨c, hcF⟩ : F) = comm3 op xF yF :=
    Subtype.ext (comm3_subtype F op xF yF).symm
  have hx_all : ∀ n : ℕ, xF ∈ lowerBCentralSeries M n := fun n ↦ by
    induction n with
    | zero => rw [lowerBCentralSeries_zero]; exact hxM
    | succ n ih =>
      have hc_mem' : (⟨c, hcF⟩ : F) ∈ lowerBCentralSeries M (n + 1) := by
        rw [lowerBCentralSeries_succ, hc_eq]; exact comm3_mem_idealCommutator op ih hyM
      exact (SkewLeftBrace.Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr hc_mem')) hx_clF
  obtain ⟨n, hn⟩ := isBCentrallyNilpotent_iff.mp hM
  have hxn : xF ∈ lowerBCentralSeries M n := hx_all n
  rw [hn, SkewLeftBrace.Ideal.mem_bot] at hxn
  have hx0 : x = 0 := congrArg Subtype.val hxn
  exact hc_ne (show comm3 op x y = 0 by rw [hx0, comm3_zero_left])

/-- **L1168**: every locally $B$-nilpotent ideal is $\zeta_B$-nilpotent. -/
theorem IsLocallyBNilpotent.isZetaBNilpotent {I : SkewLeftBrace.Ideal A}
    (hI : IsLocallyBNilpotent I) : IsZetaBNilpotent I :=
  isZetaBNilpotent_iff_chiefStep_le.mpr fun K H hKH hHI ↦ by
    have hbot := idealCommutator_eq_bot_of_isMinimal_of_isLocallyBNilpotent (hI.map_quotient K)
      ((SkewLeftBrace.Ideal.isChiefStep_iff_isMinimal_map hKH.le).mp hKH)
      (fun _ ⟨a, ha, hEq⟩ ↦ ⟨a, hHI ha, hEq⟩)
    rw [← map_idealCommutator (SkewLeftBrace.Ideal.Quotient.mk_surjective K)] at hbot
    intro a ha
    have hmem : SkewLeftBrace.Ideal.Quotient.mk K a ∈
        (idealCommutator H I).map (SkewLeftBrace.Ideal.Quotient.mk_surjective K) := ⟨a, ha, rfl⟩
    rw [hbot, SkewLeftBrace.Ideal.mem_bot] at hmem
    exact (SkewLeftBrace.Ideal.Quotient.mk_eq_zero_iff K).mp hmem

/-- `hirschPlotkinRadical A ≤ zetaBRadical A`. -/
theorem hirschPlotkinRadical_le_zetaBRadical : hirschPlotkinRadical A ≤ zetaBRadical A :=
  le_zetaBRadical_iff.mpr isLocallyBNilpotent_hirschPlotkinRadical.isZetaBNilpotent

private lemma exists_max_of_finset_chain {α : Type*} [PartialOrder α] {s : Finset α}
    (hne : s.Nonempty) (hch : IsChain (· ≤ ·) (s : Set α)) : ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx).le⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs_ne (hch.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
      rcases hch.total (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)) with ham | hma
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ ham) (hmax x)⟩
      · exact ⟨a, Finset.mem_insert_self a s, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hmax x h).trans hma⟩

/-- **L1168**: in a locally finite skew left brace $A$, an ideal is locally $B$-nilpotent if and
only if it is $\zeta_B$-nilpotent. -/
theorem isLocallyBNilpotent_iff_isZetaBNilpotent_of_isLocallyFinite (hA : IsLocallyFinite A)
    (I : SkewLeftBrace.Ideal A) : IsLocallyBNilpotent I ↔ IsZetaBNilpotent I := by
  classical
  refine ⟨fun h ↦ h.isZetaBNilpotent, fun hI F hF _ _ hE ↦ ?_⟩
  have : Finite F := (isLocallyFinite_iff A).mp hA F hF
  have : Finite (SkewLeftBrace.Ideal F) := SkewLeftBrace.Ideal.instFiniteIdeal
  refine ⟨I.comap F.subtype, ?_, hE⟩
  obtain ⟨𝒮, hmax, hstep⟩ := hI ⊥ bot_le
  let f : SkewLeftBrace.Ideal A → SkewLeftBrace.Ideal F := fun X ↦ X.comap F.subtype
  have hf_mono : Monotone f := fun _ _ h _ hx ↦ h hx
  have hf_bot : f ⊥ = ⊥ := SkewLeftBrace.Ideal.ext fun _ ↦ by
    simp only [f, SkewLeftBrace.Ideal.mem_comap, Subbrace.subtype_apply,
      SkewLeftBrace.Ideal.mem_bot, Subtype.ext_iff]; rfl
  let 𝒯 : Set (SkewLeftBrace.Ideal F) := f '' 𝒮
  have h𝒯_chain : IsChain (· ≤ ·) 𝒯 := by
    rintro _ ⟨_, h₁, rfl⟩ _ ⟨_, h₂, rfl⟩ _; exact (hmax.1.total h₁ h₂).imp (hf_mono ·) (hf_mono ·)
  have h𝒯_fin : 𝒯.Finite := Set.toFinite 𝒯
  let Tfin : Finset (SkewLeftBrace.Ideal F) := h𝒯_fin.toFinset
  have hmem_Tfin : ∀ J, J ∈ Tfin ↔ J ∈ 𝒯 := fun _ ↦ h𝒯_fin.mem_toFinset
  have hbot_mem : (⊥ : SkewLeftBrace.Ideal F) ∈ Tfin :=
    (hmem_Tfin ⊥).mpr ⟨⊥, hmax.left_mem bot_le, hf_bot⟩
  have hI_mem : f I ∈ Tfin := (hmem_Tfin (f I)).mpr ⟨I, hmax.right_mem bot_le, rfl⟩
  have hind : ∀ k : ℕ, ∀ M ∈ Tfin, (Tfin.filter (· < M)).card = k →
      ∃ (n : ℕ) (J : Fin (n + 1) → SkewLeftBrace.Ideal F),
        J 0 = ⊥ ∧ J (Fin.last n) = M ∧ Monotone J ∧
          ∀ i : Fin n, idealCommutator (J i.succ) (f I) ≤ J i.castSucc := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro M hM hcard
      by_cases hemp : (Tfin.filter (· < M)) = ∅
      · have hM_bot : M = ⊥ := le_bot_iff.mp <| by
          by_contra hnot
          have hmem : (⊥ : SkewLeftBrace.Ideal F) ∈ Tfin.filter (· < M) :=
            Finset.mem_filter.mpr ⟨hbot_mem, lt_of_le_of_ne bot_le fun h ↦ hnot h.symm.le⟩
          rw [hemp] at hmem; exact Finset.notMem_empty ⊥ hmem
        exact ⟨0, fun _ ↦ ⊥, rfl, hM_bot.symm, fun _ _ _ ↦ le_rfl, fun i ↦ i.elim0⟩
      · obtain ⟨M', hM'_mem, hM'_max⟩ := exists_max_of_finset_chain
          (Finset.nonempty_iff_ne_empty.mpr hemp)
          (h𝒯_chain.mono fun X hX ↦
            (hmem_Tfin X).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hX)).1)
        have hM'_T : M' ∈ Tfin := (Finset.mem_filter.mp hM'_mem).1
        have hM'_lt : M' < M := (Finset.mem_filter.mp hM'_mem).2
        have hsub_lt : Tfin.filter (· < M') ⊂ Tfin.filter (· < M) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨fun _ hX ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2.trans hM'_lt⟩,
             fun hEq ↦ by
               have hmem : M' ∈ Tfin.filter (· < M') := hEq ▸ hM'_mem
               exact (lt_irrefl M') (Finset.mem_filter.mp hmem).2⟩
        obtain ⟨n, J, hJ0, hJlast, hJmono, hJstep⟩ :=
          ih _ (hcard ▸ Finset.card_lt_card hsub_lt) M' hM'_T rfl
        let 𝒮_low : Set (SkewLeftBrace.Ideal A) := {X ∈ 𝒮 | f X ≤ M'}
        let 𝒮_high : Set (SkewLeftBrace.Ideal A) := {X ∈ 𝒮 | M ≤ f X}
        have hlow_sub : 𝒮_low ⊆ 𝒮 := fun _ h ↦ h.1
        have hhigh_sub : 𝒮_high ⊆ 𝒮 := fun _ h ↦ h.1
        have hlow_ne : 𝒮_low.Nonempty := ⟨⊥, hmax.left_mem bot_le, hf_bot.symm ▸ bot_le⟩
        obtain ⟨XM, hXM, rfl⟩ := (hmem_Tfin M).mp hM
        have hhigh_ne : 𝒮_high.Nonempty := ⟨I, hmax.right_mem bot_le, hf_mono (hmax.2.1 hXM).2⟩
        let U := sSup 𝒮_low; let V := sInf 𝒮_high
        have hU_mem : U ∈ 𝒮 := hmax.sSup_mem hlow_sub hlow_ne
        have hV_mem : V ∈ 𝒮 := hmax.sInf_mem hhigh_sub hhigh_ne
        have hfU_le : f U ≤ M' := fun _ hx ↦ by
          obtain ⟨_, hX, hxX⟩ := (mem_sSup_chain_ideal_iff (hmax.1.mono hlow_sub) hlow_ne).mp hx
          exact hX.2 hxX
        have hM_le_fV : f XM ≤ f V := fun _ hx ↦ SkewLeftBrace.Ideal.mem_sInf.mpr fun _ hX ↦ hX.2 hx
        have hUV : U < V := lt_of_le_of_ne
          ((hmax.1.total hU_mem hV_mem).resolve_right fun hVU ↦
            hM'_lt.not_ge (hM_le_fV.trans ((hf_mono hVU).trans hfU_le)))
          fun hEq ↦ hM'_lt.not_ge (hM_le_fV.trans (hEq ▸ hfU_le))
        have hconsec : IsConsecutive 𝒮 U V := isConsecutive_iff.mpr
          ⟨hU_mem, hV_mem, hUV, fun C hC ⟨hUC, hCV⟩ ↦ by
            rcases h𝒯_chain.total ⟨C, hC, rfl⟩ ⟨XM, hXM, rfl⟩ with hle | hge
            · rcases eq_or_lt_of_le hle with hEq | hlt
              · exact hCV.not_ge (sInf_le ⟨hC, hEq.symm.le⟩)
              · exact hUC.not_ge (le_sSup ⟨hC, hM'_max (f C)
                  (Finset.mem_filter.mpr ⟨(hmem_Tfin (f C)).mpr ⟨C, hC, rfl⟩, hlt⟩)⟩)
            · exact hCV.not_ge (sInf_le ⟨hC, hge⟩)⟩
        have hcomm_M : idealCommutator (f XM) (f I) ≤ M' := by
          have hcom : idealCommutator V I ≤ U := hstep U V hconsec
          have hle_f : idealCommutator (f V) (f I) ≤ f U := by
            rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff,
              addCommSubgroup_le_iff]
            exact ⟨fun _ hx _ hy ↦ hcom (star_mem_idealCommutator_left hx hy),
              fun _ hy _ hx ↦ hcom (star_mem_idealCommutator_right hx hy),
              fun _ hx _ hy ↦ hcom (addComm_mem_idealCommutator hx hy)⟩
          exact (idealCommutator_mono hM_le_fV le_rfl).trans (hle_f.trans hfU_le)
        let J' : Fin (n + 2) → SkewLeftBrace.Ideal F := fun i ↦
          if h : i.val ≤ n then J ⟨i.val, Nat.lt_succ_of_le h⟩ else f XM
        refine ⟨n + 1, J', ?_, ?_, ?_, fun i ↦ ?_⟩
        · simp only [J', Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hJ0
        · simp only [J', Fin.val_last, Nat.not_succ_le_self, ↓reduceDIte]
        · intro i j hij
          simp only [J']
          split_ifs with hi hj hj
          · exact hJmono (Fin.mk_le_mk.mpr hij)
          · exact (hJmono (Fin.le_last _)).trans (hJlast.le.trans hM'_lt.le)
          · omega
          · exact le_rfl
        · simp only [J', Fin.val_succ, Fin.val_castSucc]
          split_ifs with h1 h2 h2
          · exact hJstep ⟨i.val, by omega⟩
          · omega
          · have hi_eq : i.val = n := by omega
            have hJeq : J ⟨i.val, Nat.lt_succ_of_le h2⟩ = M' := by
              rw [← hJlast]; congr 1; exact Fin.ext hi_eq
            rw [hJeq]; exact hcomm_M
          · omega
  exact isBCentrallyNilpotent_iff_exists_idealChain.mpr (hind _ (f I) hI_mem rfl)

/-- **L1168 (radical coincidence)**: in a locally finite skew left brace $A$, the Hirsch–Plotkin
radical equals the $\zeta_B$-radical. -/
theorem hirschPlotkinRadical_eq_zetaBRadical_of_isLocallyFinite (hA : IsLocallyFinite A) :
    hirschPlotkinRadical A = zetaBRadical A :=
  le_antisymm hirschPlotkinRadical_le_zetaBRadical
    (le_hirschPlotkinRadical_iff.mpr
      ((isLocallyBNilpotent_iff_isZetaBNilpotent_of_isLocallyFinite hA _).mpr
        isZetaBNilpotent_zetaBRadical))

end LocallyBNilpotent

end Papers.arxiv_2310_07474
