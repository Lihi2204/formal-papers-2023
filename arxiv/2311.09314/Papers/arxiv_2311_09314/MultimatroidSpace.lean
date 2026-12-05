module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.MultimatroidBasic
public import Papers.arxiv_2311_09314.MultimatroidPolytope
public import Papers.arxiv_2311_09314.ColoredNormalComplex
public import Papers.arxiv_2311_09314.ColoredCubical
public import Papers.arxiv_2311_09314.HallRadoMixedVolume

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Space of `ℝ`-Multimatroids, Cubicality, and `C_{Σ^π,*}(D_M) = IPC(M)`

Formalizes Sections 4 and 5.1 of Clader, Damiolini, Eur, Huang, and Li, *Multimatroids and
Rational Curves with Cyclic Action* (`arXiv:2311.09314`, compiled source `CDEHLV2.tex`):
- **Sec. 4.1 (`sec:scM`)**: `realMultimatroidSpace` (convex, closed, connected).
- **Sec. 4.2 (`sec:IPC`)**: `ipNpi`, `ipcNpi`, `injOn_toNpi_indepPolytope`, `coordT` charts,
  `ipNpi_inter`, `ipcNpi_eq_biUnion_max`, `volIPCNpi_eq_volIPCComb`, Examples `ex:IPC1`, `ex:IPC2`.
- **Sec. 4.3 (`sec:DM`)**: `isChainConcaveMono_booleanRank`, `exM12bar12_pseudoCubical_not_cubical`,
  `exCubicalDM_isCubical`, `isRealMultimatroid_of_isChainConcaveMono`, `cubicalMultimatroidSpace`.
- **Sec. 5.1**: `conePolytope_eq_coneOf_inter_ipNpi` (`lem:(2.9)`), `normalComplex_eq_ipcNpi`,
  `volPi_eq_volIPCNpi`, `coloredDeg_eq_volIPCNpi_of_isChainConcaveMono`, `exCubicalIPC_fin3`,
  and `remark54_nonPseudoCubical_separation`.
-/

@[expose] public section

namespace Papers.arxiv_2311_09314

open MeasureTheory Multimatroid SimplicialFan
open scoped InnerProductSpace Pointwise

/-! ### 1. The Topological Space of `ℝ`-Multimatroids (`sec:scM`, Def. 4.5) -/

section RealMultimatroidSpace
variable {E ι : Type*}

private lemma cExt_eq_of_bot {π : E → ι} {rk : ColoredFinset π → ℝ} (hbot : rk ⊥ = 0)
    (S : ColoredFinset π) : cExt (fun U : NonemptyColored π ↦ rk U.1) S = rk S := by
  by_cases hS : S.1.Nonempty; · exact cExt_of_nonempty _ ⟨S, hS⟩
  · obtain rfl : S = ⊥ := ColoredFinset.ext (Finset.not_nonempty_iff_eq_empty.mp hS); simp [hbot]

private lemma cExt_comb {π : E → ι} (a b : ℝ) (c₁ c₂ : NonemptyColored π → ℝ)
    (S : ColoredFinset π) : cExt (a • c₁ + b • c₂) S = a * cExt c₁ S + b * cExt c₂ S := by
  by_cases hS : S.1.Nonempty; · simp [cExt_of_nonempty _ ⟨S, hS⟩]
  · obtain rfl : S = ⊥ := ColoredFinset.ext (Finset.not_nonempty_iff_eq_empty.mp hS); simp

private lemma cExt_continuous {π : E → ι} (S : ColoredFinset π) :
    Continuous (fun c : NonemptyColored π → ℝ ↦ cExt c S) := by
  by_cases hS : S.1.Nonempty
  · simp_rw [show ∀ c, cExt c S = c ⟨S, hS⟩ from fun c ↦ cExt_of_nonempty c ⟨S, hS⟩]
    exact continuous_apply _
  · obtain rfl : S = ⊥ := ColoredFinset.ext (Finset.not_nonempty_iff_eq_empty.mp hS)
    simp_rw [cExt_bot]; exact continuous_const

variable [DecidableEq E]

/-- The space `ℳ = ℳ_{(E, π)} ⊆ ℝ^{R_π^×}` of `ℝ`-multimatroids (`sec:scM`, Definition 4.5). -/
def realMultimatroidSpace (π : E → ι) : Set (NonemptyColored π → ℝ) :=
  {c | IsRealMultimatroid π (cExt c)}

@[simp] theorem mem_realMultimatroidSpace_iff {π : E → ι} {c : NonemptyColored π → ℝ} :
    c ∈ realMultimatroidSpace π ↔ IsRealMultimatroid π (cExt c) := Iff.rfl

/-- `realMultimatroidSpace π` is convex over `ℝ`. -/
theorem convex_realMultimatroidSpace (π : E → ι) : Convex ℝ (realMultimatroidSpace π) := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb _; rw [mem_realMultimatroidSpace_iff, isRealMultimatroid_iff] at *
  refine ⟨cExt_bot _, fun _ _ hST ↦ ?_, fun S T hST ↦ ?_⟩
  · simp only [cExt_comb]; exact add_le_add
      (mul_le_mul_of_nonneg_left (hc₁.2.1 hST) ha) (mul_le_mul_of_nonneg_left (hc₂.2.1 hST) hb)
  · simp only [cExt_comb]; linarith [mul_le_mul_of_nonneg_left (hc₁.2.2 S T hST) ha,
      mul_le_mul_of_nonneg_left (hc₂.2.2 S T hST) hb]

/-- `realMultimatroidSpace π` is closed in `NonemptyColored π → ℝ`. -/
theorem isClosed_realMultimatroidSpace (π : E → ι) : IsClosed (realMultimatroidSpace π) := by
  have heq : realMultimatroidSpace π =
      (⋂ S, ⋂ T, ⋂ (_ : S ≤ T), {c : NonemptyColored π → ℝ | cExt c S ≤ cExt c T}) ∩
      (⋂ S, ⋂ T, ⋂ hST : IsColored π (S.1 ∪ T.1), {c : NonemptyColored π → ℝ |
        cExt c ⟨S.1 ∪ T.1, hST⟩ + cExt c (S ⊓ T) ≤ cExt c S + cExt c T}) := by
    ext c; simp only [mem_realMultimatroidSpace_iff, isRealMultimatroid_iff, cExt_bot, true_and,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [heq]; exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (cExt_continuous _) (cExt_continuous _)).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun hST ↦ isClosed_le
      ((cExt_continuous ⟨_, hST⟩).add (cExt_continuous _))
      ((cExt_continuous _).add (cExt_continuous _)))

/-- `0` lies in `realMultimatroidSpace π`. -/
theorem zero_mem_realMultimatroidSpace (π : E → ι) :
    (0 : NonemptyColored π → ℝ) ∈ realMultimatroidSpace π := by
  have h0 (S) : cExt (0 : NonemptyColored π → ℝ) S = 0 := cExt_eq_of_bot (rk := 0) rfl S
  rw [mem_realMultimatroidSpace_iff, isRealMultimatroid_iff]
  exact ⟨cExt_bot _, fun _ _ _ ↦ by simp [h0], fun _ _ _ ↦ by simp [h0]⟩

/-- `realMultimatroidSpace π` is connected (and nonempty). -/
theorem isConnected_realMultimatroidSpace (π : E → ι) : IsConnected (realMultimatroidSpace π) :=
  ⟨⟨0, zero_mem_realMultimatroidSpace π⟩, (convex_realMultimatroidSpace π).isPreconnected⟩

end RealMultimatroidSpace

/-! ### 2. Independence Polytopes & Complexes in `NpiSpace π hfib` (`sec:IPC`) -/

section IPCInNpi

section NpiDefs
variable {E ι : Type*} [Fintype E] [DecidableEq ι]

/-- The independence polytope `IP(M(S)) ⊆ N^π_ℝ` (`eq:IP-ABD`). -/
noncomputable def ipNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) : Set (NpiSpace π hfib) :=
  toNpi π hfib '' Multimatroid.indepPolytope rk S

theorem ipNpi_def (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (rk : ColoredFinset π → ℝ)
    (S : ColoredFinset π) :
    ipNpi π hfib rk S = toNpi π hfib '' Multimatroid.indepPolytope rk S := rfl

@[simp] theorem mem_ipNpi_iff (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) (m : NpiSpace π hfib) :
    m ∈ ipNpi π hfib rk S ↔ ∃ x ∈ Multimatroid.indepPolytope rk S, toNpi π hfib x = m := Iff.rfl

/-- The independence polytopal complex `IPC(M) ⊆ N^π_ℝ` (Definition 4.8). -/
noncomputable def ipcNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) : Set (NpiSpace π hfib) :=
  toNpi π hfib '' Multimatroid.indepComplex rk

theorem ipcNpi_def (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (rk : ColoredFinset π → ℝ) :
    ipcNpi π hfib rk = toNpi π hfib '' Multimatroid.indepComplex rk := rfl

@[simp] theorem mem_ipcNpi_iff (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) (m : NpiSpace π hfib) :
    m ∈ ipcNpi π hfib rk ↔ ∃ x ∈ Multimatroid.indepComplex rk, toNpi π hfib x = m := Iff.rfl

private lemma inner_toNpi_eBar_eq_of_mem [DecidableEq E] [Fintype ι] (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {S : ColoredFinset π} {x : E → ℝ}
    (hxsupp : ∀ e ∉ S.1, x e = 0) {e : E} (he : e ∈ S.1) :
    ⟪toNpi π hfib x, eBar π hfib e⟫_ℝ = x e := by
  change ⟪toNpi π hfib x, toNpi π hfib (Pi.single e (1 : ℝ))⟫_ℝ = x e
  rw [inner_toNpi_of_colored π hfib S x (Pi.single e 1) hxsupp
      (fun a ha ↦ by simp [show a ≠ e from fun h ↦ ha (h ▸ he)]),
    Finset.sum_eq_single e (fun a _ hne ↦ by simp [hne]) (fun h ↦ absurd he h),
    Pi.single_eq_same, mul_one]

private lemma inner_toNpi_eBar_nonpos_of_notMem [DecidableEq E] [Fintype ι] (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {S : ColoredFinset π} {x : E → ℝ}
    (hx0 : ∀ a, 0 ≤ x a) (hxsupp : ∀ a ∉ S.1, x a = 0) {e : E} (he : e ∉ S.1) :
    ⟪toNpi π hfib x, eBar π hfib e⟫_ℝ ≤ 0 := by
  rw [toNpi_eq_sum_eBar, sum_inner]; refine Finset.sum_nonpos fun a _ ↦ ?_
  rw [real_inner_smul_left]; by_cases ha : a ∈ S.1
  · by_cases hπ : π a = π e
    · rw [inner_eBar_of_same_color π hfib hπ fun h ↦ he (h ▸ ha)]
      have hcard : (2 : ℝ) ≤ (fiber π (π a)).card := by exact_mod_cast hfib (π a)
      exact mul_nonpos_of_nonneg_of_nonpos (hx0 a)
        (neg_nonpos.mpr (one_div_nonneg.mpr (by linarith)))
    · rw [inner_eBar_of_ne_color π hfib hπ, mul_zero]
  · rw [hxsupp a ha, zero_mul]

private lemma mem_of_inner_eBar_pos [DecidableEq E] [Fintype ι] (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {rk : ColoredFinset π → ℝ} {S : ColoredFinset π}
    {x : E → ℝ} (hx : x ∈ Multimatroid.indepPolytope rk S) {e : E}
    (hpos : 0 < ⟪toNpi π hfib x, eBar π hfib e⟫_ℝ) :
    e ∈ S.1 ∧ x e = ⟪toNpi π hfib x, eBar π hfib e⟫_ℝ := by
  obtain ⟨hx0, hxsupp, _⟩ := (mem_indepPolytope_iff).mp hx
  have he : e ∈ S.1 := by_contra fun hnot ↦
    absurd hpos (not_lt_of_ge (inner_toNpi_eBar_nonpos_of_notMem π hfib hx0 hxsupp hnot))
  exact ⟨he, (inner_toNpi_eBar_eq_of_mem π hfib hxsupp he).symm⟩

/-- Injectivity of `toNpi` across all independence polytopes `Multimatroid.indepPolytope rk S`. -/
theorem injOn_toNpi_indepPolytope (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) {S₁ S₂ : ColoredFinset π} {x₁ x₂ : E → ℝ}
    (hx₁ : x₁ ∈ Multimatroid.indepPolytope rk S₁) (hx₂ : x₂ ∈ Multimatroid.indepPolytope rk S₂)
    (heq : toNpi π hfib x₁ = toNpi π hfib x₂) : x₁ = x₂ := by
  classical
  let _ := Finite.of_surjective π (surjective_of_two_le_card_fiber hfib)
  let _ := Fintype.ofFinite ι
  obtain ⟨h10, h1s, _⟩ := (mem_indepPolytope_iff).mp hx₁
  obtain ⟨h20, h2s, _⟩ := (mem_indepPolytope_iff).mp hx₂
  ext e; by_cases h1 : e ∈ S₁.1 <;> by_cases h2 : e ∈ S₂.1
  · rw [← inner_toNpi_eBar_eq_of_mem π hfib h1s h1, ← inner_toNpi_eBar_eq_of_mem π hfib h2s h2, heq]
  · have hle := inner_toNpi_eBar_nonpos_of_notMem π hfib h20 h2s h2
    rw [← heq, inner_toNpi_eBar_eq_of_mem π hfib h1s h1] at hle; linarith [h10 e, h2s e h2]
  · have hle := inner_toNpi_eBar_nonpos_of_notMem π hfib h10 h1s h1
    rw [heq, inner_toNpi_eBar_eq_of_mem π hfib h2s h2] at hle; linarith [h20 e, h1s e h1]
  · rw [h1s e h1, h2s e h2]

/-- Injectivity of `toNpi` on the entire independence complex `Multimatroid.indepComplex rk`. -/
theorem injOn_toNpi_indepComplex (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) : Set.InjOn (toNpi π hfib) (Multimatroid.indepComplex rk) := by
  rintro x₁ hx₁ x₂ hx₂ heq
  obtain ⟨_, h₁⟩ := (mem_indepComplex_iff).mp hx₁; obtain ⟨_, h₂⟩ := (mem_indepComplex_iff).mp hx₂
  exact injOn_toNpi_indepPolytope π hfib rk h₁ h₂ heq

end NpiDefs

section NpiInter
variable {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]

/-- Intersection compatibility of independence polytopes in `NpiSpace π hfib` (`rmk:IPCM-pc`). -/
theorem ipNpi_inter (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) (S₁ S₂ : ColoredFinset π) :
    ipNpi π hfib rk S₁ ∩ ipNpi π hfib rk S₂ = ipNpi π hfib rk (S₁ ⊓ S₂) := by
  ext m; simp only [Set.mem_inter_iff, mem_ipNpi_iff]; constructor
  · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
    obtain rfl := injOn_toNpi_indepPolytope π hfib rk hx₂ hx₁ heq
    exact ⟨x₂, (indepPolytope_inter hrk S₁ S₂).symm ▸ ⟨hx₁, hx₂⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← indepPolytope_inter hrk S₁ S₂] at hx; exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩

/-- Chamber covering of `ipcNpi π hfib rk` by maximally colored sets (`eq:IPCmax`). -/
theorem ipcNpi_eq_biUnion_max (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) :
    ipcNpi π hfib rk = ⋃ T ∈ maxColoredFinset π, ipNpi π hfib rk T := by
  rw [ipcNpi_def, indepComplex_eq_biUnion_isMaxColored (surjective_of_two_le_card_fiber hfib) hrk,
    Set.image_iUnion₂]; ext m; simp only [Set.mem_iUnion, mem_maxColoredFinset_iff, ipNpi_def]

end NpiInter

section NpiCoords
variable {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- Applying `coordT S` to `toNpi x` for `x ∈ indepPolytope rk S` recovers `x` on `↥S.1`. -/
theorem coordT_toNpi_of_mem_indepPolytope (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {rk : ColoredFinset π → ℝ} {S : ColoredFinset π} {x : E → ℝ}
    (hx : x ∈ Multimatroid.indepPolytope rk S) :
    coordT π hfib S (toNpi π hfib x) = fun e : ↥S.1 ↦ x e.1 := by
  ext e
  rw [coordT_apply, inner_toNpi_eBar_eq_of_mem π hfib ((mem_indepPolytope_iff).mp hx).2.1 e.2]

private lemma coordT_toNpi_zeroExtendLM (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (T : ColoredFinset π) (y : ↥T.1 → ℝ) :
    coordT π hfib T (toNpi π hfib (zeroExtendLM T.1 y)) = y := by
  ext e; rw [coordT_apply, inner_toNpi_eBar_eq_of_mem π hfib
    (fun _ ha ↦ zeroExtendLM_apply_notMem y ha) e.2, zeroExtendLM_apply_mem y e.2]

/-- Orthonormal coordinate image of `ipNpi π hfib rk T` equals `polymatroid (restrictRank rk T)`. -/
theorem coordT_image_ipNpi_eq_polymatroid (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) (T : ColoredFinset π) :
    coordT π hfib T '' ipNpi π hfib rk T = polymatroid (restrictRank rk T) := by
  rw [ipNpi_def, indepPolytope_eq_image_polymatroid, ← Set.image_comp, ← Set.image_comp]
  ext z; simp only [Set.mem_image, Function.comp_apply, coordT_toNpi_zeroExtendLM, exists_eq_right]

/-- On `barSpan π hfib S`, `toNpi ∘ zeroExtendLM S.1 ∘ coordT S` is the identity. -/
theorem toNpi_coordT_of_mem_barSpan (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {S : ColoredFinset π} {m : NpiSpace π hfib} (hm : m ∈ barSpan π hfib S) :
    toNpi π hfib (zeroExtendLM S.1 (coordT π hfib S m)) = m := by
  change m ∈ Submodule.span ℝ (Set.range fun e : ↥S.1 ↦ eBar π hfib e.1) at hm
  refine Submodule.span_induction (s := Set.range fun e : ↥S.1 ↦ eBar π hfib e.1)
    (p := fun v _ ↦ toNpi π hfib (zeroExtendLM S.1 (coordT π hfib S v)) = v) (fun _ ⟨e, he⟩ ↦ ?_)
    (by simp) (fun _ _ _ _ hu hv ↦ by simp only [map_add, hu, hv])
    (fun _ _ _ hu ↦ by simp only [map_smul, hu]) hm
  rw [← he, coordT_eBar π hfib S e]
  have hsingle : zeroExtendLM S.1 (Pi.single e (1 : ℝ)) = Pi.single e.1 (1 : ℝ) := by
    ext a; by_cases ha : a ∈ S.1
    · rw [zeroExtendLM_apply_mem _ ha]; simp [Pi.single_apply, Subtype.ext_iff]
    · rw [zeroExtendLM_apply_notMem _ ha, Pi.single_eq_of_ne (by rintro rfl; exact ha e.2)]
  rw [hsingle]; rfl

/-- Coordinate characterization of `ipNpi` inside `NpiSpace π hfib` (`eq:IP-ABD`). -/
theorem mem_ipNpi_iff_coordT (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) (m : NpiSpace π hfib) :
    m ∈ ipNpi π hfib rk S ↔
      m ∈ barSpan π hfib S ∧ coordT π hfib S m ∈ polymatroid (restrictRank rk S) := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [indepPolytope_eq_image_polymatroid] at hx; obtain ⟨y, _, rfl⟩ := hx
    refine ⟨?_, by rwa [coordT_toNpi_zeroExtendLM]⟩
    rw [toNpi_eq_sum_eBar]; refine Submodule.sum_mem _ fun a _ ↦ ?_
    by_cases ha : a ∈ S.1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    · rw [zeroExtendLM_apply_notMem y ha, zero_smul]; exact Submodule.zero_mem _
  · rintro ⟨hm_span, hm_poly⟩
    refine ⟨zeroExtendLM S.1 (coordT π hfib S m), ?_, toNpi_coordT_of_mem_barSpan π hfib hm_span⟩
    rw [indepPolytope_eq_image_polymatroid]; exact ⟨coordT π hfib S m, hm_poly, rfl⟩

/-- Total normalized volume `vol(IPC(M))` in `NpiSpace π hfib` (`eq:volIPC`). -/
noncomputable def volIPCNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) : ℝ := ∑ T ∈ maxColoredFinset π, volT π hfib T (ipNpi π hfib rk T)

theorem volIPCNpi_def (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) :
    volIPCNpi π hfib rk = ∑ T ∈ maxColoredFinset π, volT π hfib T (ipNpi π hfib rk T) := rfl

/-- Identification `volIPCNpi π hfib rk = volIPCComb π rk`. -/
theorem volIPCNpi_eq_volIPCComb (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) : volIPCNpi π hfib rk = volIPCComb π rk := by
  rw [volIPCNpi_def]; change _ = ∑ T ∈ maxColoredFinset π, volPolymatroid π rk T
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  change (T.1.card.factorial : ℝ) * volume.real (coordT π hfib T '' ipNpi π hfib rk T) =
    (T.1.card.factorial : ℝ) * volume.real (polymatroid (restrictRank rk T))
  rw [coordT_image_ipNpi_eq_polymatroid]

end NpiCoords

section IPCExamples

private lemma bool_fin_hfib (n : ℕ) (i : Fin n) :
    2 ≤ (fiber (Prod.snd : Bool × Fin n → Fin n) i).card := by
  have hsub : ({(true, i), (false, i)} : Finset (Bool × Fin n)) ⊆
      fiber (Prod.snd : Bool × Fin n → Fin n) i := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact (Finset.card_pair (by simp : (true, i) ≠ (false, i))).symm.le.trans
    (Finset.card_le_card hsub)

/-- Every color fiber of `Prod.snd : Bool × Fin 2 → Fin 2` has cardinality `2`. -/
theorem fin2_hfib : ∀ i : Fin 2, 2 ≤ (fiber (Prod.snd : Bool × Fin 2 → Fin 2) i).card :=
  bool_fin_hfib 2

private def fin2Pair (b₀ b₁ : Bool) : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2) :=
  ⟨{(b₀, 0), (b₁, 1)}, by
    simp only [isColored_iff_forall, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) b (rfl | rfl) h <;> simp_all⟩

private def fin2Equiv (b₀ b₁ : Bool) : Fin 2 ≃ ↥(fin2Pair b₀ b₁).1 where
  toFun j := if j = 0 then ⟨(b₀, 0), Finset.mem_insert_self _ _⟩
    else ⟨(b₁, 1), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  invFun t := t.1.2
  left_inv j := by fin_cases j <;> rfl
  right_inv t := Subtype.ext (by rcases Finset.mem_insert.mp t.2 with ht | ht <;> simp_all)

private lemma fin2_restrictRank {rk : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2) → ℝ}
    {b₀ b₁ : Bool} {f : Finset (Fin 2) → ℝ} (h0 : rk ⊥ = f ∅)
    (h1 : rk (ColoredFinset.singleton _ (b₀, 0)) = f {0})
    (h2 : rk (ColoredFinset.singleton _ (b₁, 1)) = f {1}) (h12 : rk (fin2Pair b₀ b₁) = f {0, 1})
    (A : Finset (Fin 2)) : restrictRank rk (fin2Pair b₀ b₁) (A.image (fin2Equiv b₀ b₁)) = f A := by
  rw [restrictRank_apply]; by_cases ha : (0 : Fin 2) ∈ A <;> by_cases hb : (1 : Fin 2) ∈ A
  · obtain rfl : A = {0, 1} := by ext j; fin_cases j <;> simp [ha, hb]
    rwa [show ColoredFinset.ofSubtype (fin2Pair b₀ b₁) (({0, 1} : Finset (Fin 2)).image
        (fin2Equiv b₀ b₁)) = fin2Pair b₀ b₁ from ColoredFinset.ext (Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2)
      (by rw [ColoredFinset.card_ofSubtype, Finset.card_image_of_injective _
            (fin2Equiv b₀ b₁).injective, Finset.card_pair (by decide)]
          exact (Finset.card_pair (by simp : (b₀, (0 : Fin 2)) ≠ (b₁, 1))).le))]
  · obtain rfl : A = {0} := by ext j; fin_cases j <;> simp [ha, hb]
    convert h1 using 2; ext ⟨_, _⟩; simp [fin2Equiv]
  · obtain rfl : A = {1} := by ext j; fin_cases j <;> simp [ha, hb]
    convert h2 using 2; ext ⟨_, _⟩; simp [fin2Equiv]
  · obtain rfl : A = ∅ := by ext j; fin_cases j <;> simp [ha, hb]
    convert h0 using 2; ext ⟨_, _⟩; simp

private lemma sum_maxColoredFinset_fin2 (g : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2) → ℝ) :
    ∑ T ∈ maxColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2), g T =
      ∑ p : Bool × Bool, g (fin2Pair p.1 p.2) := by
  have hinj : Function.Injective (fun p : Bool × Bool ↦ fin2Pair p.1 p.2) := by
    rintro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ h; dsimp only at h
    have h0 : (a₀, (0 : Fin 2)) ∈ (fin2Pair b₀ b₁).1 := h ▸ Finset.mem_insert_self _ _
    have h1 : (a₁, (1 : Fin 2)) ∈ (fin2Pair b₀ b₁).1 :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [fin2Pair, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h0 h1
    rcases h0 with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases h1 with ⟨_, _⟩ | ⟨rfl, _⟩ <;> simp_all
  have heq : maxColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2) =
      (Finset.univ : Finset (Bool × Bool)).image (fun p ↦ fin2Pair p.1 p.2) := by
    ext T; rw [mem_maxColoredFinset_iff, Finset.mem_image]; constructor
    · intro hT; obtain ⟨⟨b₀, _⟩, ⟨hm0, hp0⟩, _⟩ := hT.exists_unique_mem 0
      obtain ⟨⟨b₁, _⟩, ⟨hm1, hp1⟩, _⟩ := hT.exists_unique_mem 1; subst hp0; subst hp1
      have hT' : T.1 = {(b₀, (0 : Fin 2)), (b₁, 1)} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hm0, Finset.singleton_subset_iff.mpr hm1⟩)
        (by rw [Finset.card_pair (by simp), hT.card_eq]; decide)).symm
      exact ⟨(b₀, b₁), Finset.mem_univ _, ColoredFinset.ext hT'.symm⟩
    · rintro ⟨p, _, rfl⟩; exact isMaxColored_iff_isColored_and_card_eq.mpr
        ⟨(fin2Pair p.1 p.2).isColored, by change ({(p.1, (0 : Fin 2)), (p.2, 1)} :
          Finset (Bool × Fin 2)).card = _; rw [Finset.card_pair (by simp)]; decide⟩
  rw [heq, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

private lemma volPolymatroid_eq_of_equiv {E ι α : Type*} [DecidableEq E] [Fintype α]
    {π : E → ι} {rk : ColoredFinset π → ℝ} {T : ColoredFinset π} (e : α ≃ ↥T.1)
    {f : Finset α → ℝ} (hf : ∀ A : Finset α, restrictRank rk T (A.image e) = f A) :
    volPolymatroid π rk T = (T.1.card.factorial : ℝ) * volume.real (polymatroid f) := by
  classical
  let me : (↥T.1 → ℝ) ≃ᵐ (α → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e.symm
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : α ↦ ℝ) e.symm
  have hme x j : me x j = x (e j) := by
    change (Equiv.piCongrLeft (fun _ : α ↦ ℝ) e.symm x) j = x (e j)
    simpa using Equiv.piCongrLeft_apply_apply (fun _ : α ↦ ℝ) e.symm x (e j)
  have himg : me '' polymatroid (restrictRank rk T) = polymatroid f := by
    ext y; simp only [Set.mem_image, mem_polymatroid_iff]; constructor
    · rintro ⟨x, ⟨hx0, hxle⟩, rfl⟩; refine ⟨fun j ↦ by rw [hme]; exact hx0 _, fun A ↦ ?_⟩
      rw [show ∑ j ∈ A, me x j = ∑ t ∈ A.image e, x t by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
        exact Finset.sum_congr rfl fun j _ ↦ hme x j, ← hf A]; exact hxle (A.image e)
    · rintro ⟨hy0, hyle⟩; refine ⟨fun t ↦ y (e.symm t), ⟨fun _ ↦ hy0 _, fun B ↦ ?_⟩,
        funext fun j ↦ by rw [hme, e.symm_apply_apply]⟩
      have hBeq : B = (B.image e.symm).image e := by
        ext t; simp only [Finset.mem_image]
        exact ⟨fun ht ↦ ⟨_, ⟨t, ht, rfl⟩, e.apply_symm_apply t⟩,
          fun ⟨_, ⟨_, ht, rfl⟩, h⟩ ↦ h ▸ (e.apply_symm_apply _).symm ▸ ht⟩
      rw [show ∑ t ∈ B, y (e.symm t) = ∑ j ∈ B.image e.symm, y j from
        (Finset.sum_image fun _ _ _ _ h ↦ e.symm.injective h).symm,
        show restrictRank rk T B = f (B.image e.symm) by conv_lhs => rw [hBeq, hf]]
      exact hyle (B.image e.symm)
  change (T.1.card.factorial : ℝ) * volume.real _ = _
  rw [← himg, measureReal_def, measureReal_def, ← hmp.map_eq, me.measurableEmbedding.map_apply,
    Set.preimage_image_eq _ me.injective]

/-- Example `ex:IPC1` witness: on `Bool × Fin 2 → Fin 2`, `crossingRank` has `volIPCNpi = 6`,
`ē_{(true,0)} + ē_{(true,1)} ∈ ipcNpi`, and `ē_{(true,0)} + ē_{(false,1)} ∉ ipcNpi`. -/
theorem exIPC1_crossingRank_witness :
    let π : Bool × Fin 2 → Fin 2 := Prod.snd
    let rk : ColoredFinset π → ℝ := fun S ↦ (crossingRank S : ℝ)
    volIPCNpi π fin2_hfib rk = 6 ∧
      (eBar π fin2_hfib (true, 0) + eBar π fin2_hfib (true, 1) ∈ ipcNpi π fin2_hfib rk) ∧
      (eBar π fin2_hfib (true, 0) + eBar π fin2_hfib (false, 1) ∉ ipcNpi π fin2_hfib rk) := by
  intro π rk
  have hvol : volIPCNpi π fin2_hfib rk = 6 := by
    rw [volIPCNpi_eq_volIPCComb]; change ∑ T ∈ maxColoredFinset π, volPolymatroid π rk T = 6
    have hterm (b₀ b₁ : Bool) : volPolymatroid π rk (fin2Pair b₀ b₁) =
        if b₀ = b₁ then 2 else 1 := by
      let g : Finset (Fin 2) → ℝ :=
        fun A ↦ if b₀ = b₁ then (A.card : ℝ) else simplexRank Finset.univ A
      have hfn := fin2_restrictRank (rk := rk) (b₀ := b₀) (b₁ := b₁) (f := g)
        (by simp [g, rk, simplexRank_apply])
        (by simp [g, rk, crossingRank_apply, simplexRank_apply])
        (by simp [g, rk, crossingRank_apply, simplexRank_apply])
        (by simp only [rk, fin2Pair]; rw [crossingRank_pair]
            by_cases hb : b₀ = b₁ <;> simp [g, hb, simplexRank_apply])
      rw [volPolymatroid_eq_of_equiv (fin2Equiv b₀ b₁) hfn,
        show (fin2Pair b₀ b₁).1.card = 2 from Finset.card_pair (by simp)]
      by_cases hb : b₀ = b₁
      · have hbox : polymatroid g = Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
          ext x; rw [mem_polymatroid_iff, Set.mem_univ_pi]
          exact ⟨fun ⟨hx0, hxle⟩ j ↦ ⟨hx0 j, by simpa [g, hb] using hxle {j}⟩, fun hj ↦
            ⟨fun j ↦ (hj j).1, fun A ↦ by simp only [g, hb, ↓reduceIte]; exact
              (Finset.sum_le_sum fun j _ ↦ (hj j).2).trans (by simp)⟩⟩
        have hv : volume (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) = 1 := by
          change Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = 1
          rw [Measure.pi_pi]; simp [Real.volume_Icc]
        rw [hbox, measureReal_def, hv]; simp only [hb, ↓reduceIte]; norm_num
      · have heq : polymatroid g = unitSimplex Finset.univ := by
          rw [unitSimplex_eq_polymatroid]; congr 1; ext A; simp [g, hb]
        rw [heq, unitSimplex_def, Finset.coe_univ, Set.image_univ]; simp only [hb, ↓reduceIte]
        simpa using factorial_mul_volume_stdSimplex (α := Fin 2)
    rw [sum_maxColoredFinset_fin2]; simp_rw [hterm]; simp [Fintype.sum_prod_type]; norm_num
  refine ⟨hvol, ⟨_, crossingRank_indepComplex_witness.1, by rw [map_add]; rfl⟩, ?_⟩
  rintro ⟨x, hx, heq⟩; obtain ⟨S, hxS⟩ := (mem_indepComplex_iff).mp hx
  have hin (e : Bool × Fin 2) (he : e = (true, 0) ∨ e = (false, 1)) :
      ⟪toNpi π fin2_hfib x, eBar π fin2_hfib e⟫_ℝ = 1 := by
    rcases he with rfl | rfl <;> rw [heq, inner_add_left]
    · rw [inner_eBar_self, inner_eBar_of_ne_color π fin2_hfib (by decide), add_zero]
    · rw [inner_eBar_of_ne_color π fin2_hfib (by decide), inner_eBar_self, zero_add]
  obtain ⟨hm0, hx0⟩ := mem_of_inner_eBar_pos π fin2_hfib hxS (e := (true, 0))
    (by linarith [hin (true, 0) (Or.inl rfl)])
  obtain ⟨hm1, hx1⟩ := mem_of_inner_eBar_pos π fin2_hfib hxS (e := (false, 1))
    (by linarith [hin (false, 1) (Or.inr rfl)])
  have hsub : ({(true, (0 : Fin 2)), (false, 1)} : Finset (Bool × Fin 2)) ⊆ S.1 :=
    Finset.insert_subset_iff.mpr ⟨hm0, Finset.singleton_subset_iff.mpr hm1⟩
  have hle := ((mem_indepPolytope_iff).mp hxS).2.2 _ hsub
  rw [Finset.sum_pair (by decide), hx0, hx1, hin _ (Or.inl rfl), hin _ (Or.inr rfl)] at hle
  linarith [show rk ⟨{(true, 0), (false, 1)}, S.isColored.subset hsub⟩ = 1 by simp [rk]]

/-- Example `ex:IPC2` witness: on `Bool × Fin 2 → Fin 2`, `cubicalFiveFourSix` has
`volIPCNpi = 124` and `5 • ē_{(true,0)} ∈ ipcNpi`. -/
theorem exIPC2_cubicalFiveFourSix_witness :
    let π : Bool × Fin 2 → Fin 2 := Prod.snd
    volIPCNpi π fin2_hfib cubicalFiveFourSix = 124 ∧
      ((5 : ℝ) • eBar π fin2_hfib (true, 0) ∈ ipcNpi π fin2_hfib cubicalFiveFourSix) := by
  intro π
  have hvol : volIPCNpi π fin2_hfib cubicalFiveFourSix = 124 := by
    rw [volIPCNpi_eq_volIPCComb]
    change ∑ T ∈ maxColoredFinset π, volPolymatroid π cubicalFiveFourSix T = 124
    let f : Finset (Fin 2) → ℝ := fun S ↦
      if S = ∅ then 0 else if S = {0} then 5 else if S = {1} then 4 else 6
    have hf_poly : ((2 : ℕ).factorial : ℝ) * volume.real (polymatroid f) = 31 := by
      have hw := fiveFourSix_simplexCoeff_witness; dsimp only at hw; rw [hw.2.2.2.2]
      let eLp : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
      let S3 : Fin 3 → Finset (Fin 2) := ![({0} : Finset (Fin 2)), {1}, {0, 1}]
      let K : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun i ↦ euclideanSimplexBody (S3 i)
      let c : Fin 3 → ℝ := ![2, 1, 3]
      have hK_img (U : Finset (Fin 2)) : eLp '' unitSimplex U = euclideanSimplex U := by
        rw [unitSimplex_def, euclideanSimplex_def]; change eLp.toLinearMap '' _ = _
        rw [LinearMap.image_convexHull]; congr 1; ext v
        simp only [Set.mem_image, Set.mem_insert_iff, Finset.mem_coe, LinearEquiv.coe_coe]
        exact ⟨by rintro ⟨_, rfl | ⟨i, hi, rfl⟩, rfl⟩; · exact Or.inl (map_zero eLp)
                  · exact Or.inr ⟨i, hi, by ext j; rw [PiLp.ofLp_single]; rfl⟩,
          by rintro (rfl | ⟨i, hi, rfl⟩); · exact ⟨0, Or.inl rfl, map_zero eLp⟩
             · exact ⟨Pi.single i 1, Or.inr ⟨i, hi, rfl⟩, by ext j; rw [PiLp.ofLp_single]; rfl⟩⟩
      have hadd (A B : Set (Fin 2 → ℝ)) : eLp '' (A + B) = eLp '' A + eLp '' B := Set.ext fun _ ↦
        ⟨by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
            exact ⟨eLp x, ⟨x, hx, rfl⟩, eLp y, ⟨y, hy, rfl⟩, (map_add eLp x y).symm⟩,
          by rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
             exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, map_add eLp x y⟩⟩
      have hsmul (r : ℝ) (A : Set (Fin 2 → ℝ)) : eLp '' (r • A) = r • (eLp '' A) := Set.ext fun _ ↦
        ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨eLp x, ⟨x, hx, rfl⟩, (map_smul eLp r x).symm⟩,
          by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r • x, ⟨x, hx, rfl⟩, map_smul eLp r x⟩⟩
      let Pset : Set (Fin 2 → ℝ) :=
        (2 : ℝ) • unitSimplex {0} + (1 : ℝ) • unitSimplex {1} + (3 : ℝ) • unitSimplex {0, 1}
      have himg_sum : eLp '' Pset = ((∑ i : Fin 3, c i • K i :
          ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
        dsimp only [Pset]; rw [hadd, hadd, hsmul, hsmul, hsmul, hK_img, hK_img, hK_img,
          Convex.coe_finset_sum_convexBody, Fin.sum_univ_three]
        simp [c, K, S3, ConvexBody.coe_smul]
      have hvol_eq : volume.real Pset = volume.real ((∑ i : Fin 3,
          c i • K i : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
        let m : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
        let hvp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
        rw [← himg_sum, measureReal_def, measureReal_def,
          show eLp '' Pset = m.symm ⁻¹' Pset from m.toEquiv.image_eq_preimage_symm _,
          hvp.measure_preimage_equiv]
      change ((2 : ℕ).factorial : ℝ) * volume.real Pset = 31
      rw [hvol_eq, volumeReal_sum_smul_eq_sum_mixedVolume_fintype K
        (fun i ↦ by fin_cases i <;> norm_num [c]), Finset.mul_sum]
      let e2 : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 := ⟨fun g ↦ (g 0, g 1), fun p ↦ ![p.1, p.2],
        fun g ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
      have hmv (a b : Fin 3) : ((2 : ℕ).factorial : ℝ) * ((∏ j : Fin 2, c (![a, b] j)) *
            Convex.mixedVolume (fun j ↦ (K (![a, b] j) : Set (EuclideanSpace ℝ (Fin 2))))) =
          (c a * c b) * if a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 1 then 0 else 1 := by
        simp only [K, coe_euclideanSimplexBody, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [show ((2 : ℕ).factorial : ℝ) * (c a * c b * Convex.mixedVolume (fun j ↦
            euclideanSimplex (S3 (![a, b] j)))) = (c a * c b) * (((2 : ℕ).factorial : ℝ) *
            Convex.mixedVolume (fun j ↦ euclideanSimplex (S3 (![a, b] j)))) from by ring,
          mixedVolume_euclideanSimplex]
        split_ifs with h1 h2 h2
        · exfalso; obtain ⟨φ, hφ⟩ := h1; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd
            (φ.injective ((Finset.mem_singleton.mp (hφ 0)).trans
              (Finset.mem_singleton.mp (hφ 1)).symm)) (by decide)
        · simp
        · simp
        · exfalso; apply h1; fin_cases a <;> fin_cases b <;>
            first
            | exact absurd (by decide) h2
            | (refine ⟨Equiv.refl _, fun j ↦ ?_⟩; fin_cases j <;> decide)
            | (refine ⟨Equiv.swap 0 1, fun j ↦ ?_⟩; fin_cases j <;> decide)
      simp_rw [e2, Equiv.coe_fn_symm_mk, hmv, Fin.sum_univ_three]; simp [c]; norm_num
    have hterm (b₀ b₁ : Bool) : volPolymatroid π cubicalFiveFourSix (fin2Pair b₀ b₁) = 31 := by
      have himg2 : (fin2Pair b₀ b₁).1.image Prod.snd = Finset.univ := by
        dsimp only [fin2Pair]; cases b₀ <;> cases b₁ <;> decide
      have hcard : (fin2Pair b₀ b₁).1.card = 2 := Finset.card_pair (by simp)
      have hfn := fin2_restrictRank (rk := cubicalFiveFourSix) (b₀ := b₀) (b₁ := b₁) (f := f)
        (by simp [f, cubicalFiveFourSix_apply]) (by simp [f, cubicalFiveFourSix_apply])
        (by simp [f, cubicalFiveFourSix_apply])
        (by have hne : ({0, 1} : Finset (Fin 2)) ≠ ∅ ∧ ({0, 1} : Finset (Fin 2)) ≠ {0} ∧
              ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
            rw [cubicalFiveFourSix_apply, himg2, hcard]
            simp [f, hne.1, hne.2.1, hne.2.2]; norm_num [Fin.sum_univ_two])
      rw [volPolymatroid_eq_of_equiv (fin2Equiv b₀ b₁) hfn, hcard, hf_poly]
    rw [sum_maxColoredFinset_fin2]; simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]; norm_num
  refine ⟨hvol, (5 : ℝ) • Pi.single (true, (0 : Fin 2)) (1 : ℝ), ?_, by rw [map_smul]; rfl⟩
  refine mem_indepComplex_iff.mpr ⟨ColoredFinset.singleton π (true, 0), ?_⟩
  rw [mem_indepPolytope_iff]; refine ⟨fun e ↦ by by_cases he : e = (true, 0) <;> simp [he],
    fun e he ↦ by simp only [ColoredFinset.coe_singleton, Finset.mem_singleton] at he; simp [he],
    fun A hA ↦ ?_⟩
  rw [ColoredFinset.coe_singleton, Finset.subset_singleton_iff] at hA
  rcases hA with rfl | rfl <;> simp [cubicalFiveFourSix_apply]

end IPCExamples

end IPCInNpi

/-! ### 3. Divisor `D_M`, Pseudo-Cubicality Implies `ℝ`-Multimatroid, and `ℳ^c` (`sec:DM`) -/

section DivisorDMAndSpace

/-- The Boolean multimatroid `S ↦ |S|` satisfies `IsChainConcaveMono` for every `(E, π)`. -/
theorem isChainConcaveMono_booleanRank {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) : IsChainConcaveMono π (fun S ↦ (booleanRank π S.1 : ℝ)) := by
  have hval S : cExt (fun U : NonemptyColored π ↦ (booleanRank π U.1 : ℝ)) S = S.1.card :=
    (cExt_eq_of_bot (rk := fun S ↦ (booleanRank π S : ℝ)) (by simp) S).trans
      (by simp [booleanRank_apply])
  intro σ hσ; refine ⟨fun i hi1 hi2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
  · rw [hval, hval, hval, chainSet_card hσ (by omega), chainSet_card hσ hi2,
      chainSet_card hσ (by omega)]; exact_mod_cast (by omega : (i - 1 : ℕ) + (i + 1) ≤ 2 * i)
  · rw [hval, hval, chainSet_card hσ (by omega), chainSet_card hσ hj2]
    exact Nat.cast_le.mpr (by omega)

/-- Example `ex:M12bar12-DM`: on `Bool × Fin 2 → Fin 2`, `crossingRank` is pseudo-cubical
(`IsChainConcaveMono`) but not cubical (`¬ IsStrictChainConcaveMono`). -/
theorem exM12bar12_pseudoCubical_not_cubical :
    let π : Bool × Fin 2 → Fin 2 := Prod.snd
    let c : NonemptyColored π → ℝ := fun S ↦ (crossingRank S.1 : ℝ)
    IsChainConcaveMono π c ∧ ¬ IsStrictChainConcaveMono π c := by
  intro π c; have hsurj := surjective_of_two_le_card_fiber fin2_hfib
  have hval S : cExt c S = (crossingRank S : ℝ) :=
    cExt_eq_of_bot (rk := fun S ↦ (crossingRank S : ℝ)) (by simp) S
  refine ⟨(isChainConcaveMono_iff_steps hsurj c).mpr ⟨fun S₀ S₁ S₂ _ _ hc1 hc2 ↦ ?_,
      fun _ _ h01 _ ↦ by rw [hval, hval]; exact isRealMultimatroid_crossingRank.mono h01⟩,
    fun hs ↦ ?_⟩
  · have hle2 : S₂.1.card ≤ 2 := by simpa using S₂.isColored.card_le
    have h0 : S₀ = ⊥ := ColoredFinset.ext (Finset.card_eq_zero.mp (by omega))
    obtain ⟨_, he⟩ := Finset.card_eq_one.mp (by omega : S₁.1.card = 1)
    have h2 : (crossingRank S₂ : ℝ) ≤ 2 :=
      by exact_mod_cast (isMultimatroid_crossingRank.card_le S₂).trans hle2
    rw [hval, hval, hval, h0, show (crossingRank ⊥ : ℝ) = 0 by simp,
      show (crossingRank S₁ : ℝ) = 1 by simp [crossingRank_apply, he]]; linarith
  · have hc := ((isStrictChainConcaveMono_iff_steps hsurj c).mp hs).1 ⊥
      (ColoredFinset.singleton π (true, 0)) (fin2Pair true true) bot_le
      (fun _ h ↦ Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))
      (by decide) (by decide)
    have h2 : crossingRank (fin2Pair true true) = 2 := by
      rw [crossingRank_apply]; dsimp only [fin2Pair]; decide
    rw [hval, hval, hval, show (crossingRank ⊥ : ℝ) = 0 by simp,
      show (crossingRank (ColoredFinset.singleton π (true, 0)) : ℝ) = 1 by
        simp [crossingRank_apply], h2] at hc; norm_num at hc

/-- Example `ex:cubicalDM`: `cubicalFiveFourSix` satisfies `IsStrictChainConcaveMono`. -/
theorem exCubicalDM_isCubical :
    IsStrictChainConcaveMono (Prod.snd : Bool × Fin 2 → Fin 2)
      (fun S ↦ cubicalFiveFourSix S.1) := by
  have hsurj := surjective_of_two_le_card_fiber fin2_hfib
  have hval (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) :
      cExt (fun U ↦ cubicalFiveFourSix U.1) S = cubicalFiveFourSix S :=
    cExt_eq_of_bot (by simp [cubicalFiveFourSix_apply]) S
  have h1 (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) (hS : S.1.card = 1) :
      cubicalFiveFourSix S = 4 ∨ cubicalFiveFourSix S = 5 := by
    obtain ⟨⟨_, i⟩, hi⟩ := Finset.card_eq_one.mp hS
    fin_cases i <;> [right; left] <;> simp [cubicalFiveFourSix_apply, hi]
  have h2 (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) (hS : S.1.card = 2) :
      cubicalFiveFourSix S = 6 := by
    have himg : S.1.image Prod.snd = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn S.isColored, hS]; decide)
    simp only [cubicalFiveFourSix_apply, himg, hS, ↓reduceIte]; norm_num [Fin.sum_univ_two]
  refine (isStrictChainConcaveMono_iff_steps hsurj _).mpr ⟨fun S₀ S₁ S₂ _ _ hc1 hc2 ↦ ?_,
      fun S₀ S₁ _ hc1 ↦ ?_⟩
  · have hle2 : S₂.1.card ≤ 2 := by simpa using S₂.isColored.card_le
    rw [hval, hval, hval, show S₀ = ⊥ from ColoredFinset.ext (Finset.card_eq_zero.mp (by omega)),
      isRealMultimatroid_cubicalFiveFourSix.map_bot, h2 S₂ (by omega)]
    rcases h1 S₁ (by omega) with h | h <;> linarith
  · have hle1 : S₁.1.card ≤ 2 := by simpa using S₁.isColored.card_le
    rw [hval, hval]; rcases (by omega : S₀.1.card = 0 ∨ S₀.1.card = 1) with h0 | h1'
    · rw [show S₀ = ⊥ from ColoredFinset.ext (Finset.card_eq_zero.mp h0),
        isRealMultimatroid_cubicalFiveFourSix.map_bot]
      rcases h1 S₁ (by omega) with h | h <;> linarith
    · rw [h2 S₁ (by omega)]; rcases h1 S₀ h1' with h | h <;> linarith

/-- **Lemma 4.13 (`lem:PCimpliesRM`)**: any function `c : NonemptyColored π → ℝ` satisfying
`IsChainConcaveMono π c` extends via `cExt c` to an `ℝ`-multimatroid when `π` is surjective. -/
theorem isRealMultimatroid_of_isChainConcaveMono {E ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι] {π : E → ι} (hπ : Function.Surjective π) (c : NonemptyColored π → ℝ)
    (hcm : IsChainConcaveMono π c) : IsRealMultimatroid π (cExt c) := by
  obtain ⟨hconc, hstep⟩ := (isChainConcaveMono_iff_steps hπ c).mp hcm
  have hmono : Monotone (cExt c) := fun S T hST ↦ by
    suffices h : ∀ d (S T : ColoredFinset π), S ≤ T → T.1.card - S.1.card = d →
        cExt c S ≤ cExt c T from h _ S T hST rfl
    intro d; induction d with
    | zero => intro S T hST hd; have := Finset.card_le_card hST
              rw [ColoredFinset.ext (Finset.eq_of_subset_of_card_le hST (by omega))]
    | succ d ih =>
      intro S T hST hd
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hST]; omega)
      obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.mp hx
      let S' : ColoredFinset π := ⟨insert x S.1, T.isColored.subset (Finset.insert_subset hxT hST)⟩
      have hc' : S'.1.card = S.1.card + 1 := Finset.card_insert_of_notMem hxS
      have hcST : S'.1.card ≤ T.1.card := Finset.card_le_card (Finset.insert_subset hxT hST)
      exact (hstep S S' (Finset.subset_insert x S.1) hc').trans
        (ih S' T (Finset.insert_subset hxT hST) (by omega))
  refine isRealMultimatroid_of_local_submodular (cExt_bot c) hmono
    fun I x y hxI hyI hxy hx hy hxy_col ↦ ?_
  let Sx : ColoredFinset π := ⟨insert x I.1, hx⟩; let Sy : ColoredFinset π := ⟨insert y I.1, hy⟩
  let Sxy : ColoredFinset π := ⟨insert x (insert y I.1), hxy_col⟩
  have hcx : Sx.1.card = I.1.card + 1 := Finset.card_insert_of_notMem hxI
  have hcy : Sy.1.card = I.1.card + 1 := Finset.card_insert_of_notMem hyI
  have hcxy : Sxy.1.card = I.1.card + 2 := by
    change (insert x (insert y I.1)).card = I.1.card + 2
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim hxy hxI),
      Finset.card_insert_of_notMem hyI, Nat.add_assoc]
  have h1 := hconc I Sx Sxy (Finset.subset_insert x I.1)
    (Finset.insert_subset_insert x (Finset.subset_insert y I.1)) hcx (by omega)
  have h2 := hconc I Sy Sxy (Finset.subset_insert y I.1)
    (Finset.subset_insert x (insert y I.1)) hcy (by omega)
  linarith

/-- Corollary of `lem:PCimpliesRM`: any pseudo-cubical divisor on `coloredRealizedFan π hfib`
defines an `ℝ`-multimatroid via `cExt c`. -/
theorem isRealMultimatroid_of_isPseudoCubical {E ι : Type} [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (c : NonemptyColored π → ℝ) (hpc : (coloredRealizedFan π hfib).IsPseudoCubical c) :
    IsRealMultimatroid π (cExt c) :=
  isRealMultimatroid_of_isChainConcaveMono (surjective_of_two_le_card_fiber hfib) c
    ((isPseudoCubical_coloredRealizedFan_iff π hfib c).mp hpc)

/-- Every strictly chain-concave-monotone function is chain-concave-monotone. -/
theorem IsStrictChainConcaveMono.isChainConcaveMono {E ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι] {π : E → ι} {c : NonemptyColored π → ℝ}
    (h : IsStrictChainConcaveMono π c) : IsChainConcaveMono π c :=
  fun σ hσ ↦ ⟨fun i hi1 hi2 ↦ ((h σ hσ).1 i hi1 hi2).le, fun j hj1 hj2 ↦ ((h σ hσ).2 j hj1 hj2).le⟩

/-- The subspace `ℳ^c ⊆ ℝ^{R_π^×}` of cubical rank functions (`sec:DM`). -/
def cubicalMultimatroidSpace {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) : Set (NonemptyColored π → ℝ) := {c | IsStrictChainConcaveMono π c}

@[simp] theorem mem_cubicalMultimatroidSpace_iff {E ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι] {π : E → ι} {c : NonemptyColored π → ℝ} :
    c ∈ cubicalMultimatroidSpace π ↔ IsStrictChainConcaveMono π c := Iff.rfl

/-- When `π` is surjective, `cubicalMultimatroidSpace π ⊆ realMultimatroidSpace π`. -/
theorem cubicalMultimatroidSpace_subset_realMultimatroidSpace {E ι : Type*} [Fintype E]
    [DecidableEq E] [Fintype ι] {π : E → ι} (hπ : Function.Surjective π) :
    cubicalMultimatroidSpace π ⊆ realMultimatroidSpace π :=
  fun c hc ↦ isRealMultimatroid_of_isChainConcaveMono hπ c hc.isChainConcaveMono

/-- **Lemma 4.14 (`lem:non-empty`)**: `cubicalCardRank π ∈ cubicalMultimatroidSpace π`. -/
theorem cubicalCardRank_mem_cubicalMultimatroidSpace {E ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι] (π : E → ι) :
    (fun S : NonemptyColored π ↦ cubicalCardRank π S.1) ∈ cubicalMultimatroidSpace π := by
  have hval S : cExt (fun U : NonemptyColored π ↦ cubicalCardRank π U.1) S =
      cubicalCardRank π S := cExt_eq_of_bot (by simp [cubicalCardRank_apply]) S
  intro σ hσ; refine ⟨fun i hi1 hi2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
  · rw [hval, hval, hval, cubicalCardRank_apply, cubicalCardRank_apply, cubicalCardRank_apply,
      chainSet_card hσ (by omega), chainSet_card hσ hi2, chainSet_card hσ (by omega)]
    have hle : (i : ℝ) + 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hi2
    rw [Nat.cast_sub hi1, Nat.cast_one]; push_cast; nlinarith
  · rw [hval, hval, cubicalCardRank_apply, cubicalCardRank_apply,
      chainSet_card hσ (by omega), chainSet_card hσ hj2]
    have hle : (j : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hj2
    rw [Nat.cast_sub hj1, Nat.cast_one]; nlinarith

/-- **Lemma 4.14 (`cor:cubical-open`)**: `cubicalMultimatroidSpace π` is open. -/
theorem isOpen_cubicalMultimatroidSpace {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    (π : E → ι) : IsOpen (cubicalMultimatroidSpace π) := by
  let n := Fintype.card ι
  have heq : cubicalMultimatroidSpace π =
      (⋂ σ, ⋂ hσ : σ ∈ maxChains π, ⋂ i : Fin n, ⋂ (_ : 1 ≤ i.1),
        {c : NonemptyColored π → ℝ | cExt c (chainSet hσ (i.1 - 1)) +
          cExt c (chainSet hσ (i.1 + 1)) < 2 * cExt c (chainSet hσ i.1)}) ∩
      (⋂ σ, ⋂ hσ : σ ∈ maxChains π, ⋂ j : Fin (n + 1), ⋂ (_ : 1 ≤ j.1),
        {c | cExt c (chainSet hσ (j.1 - 1)) < cExt c (chainSet hσ j.1)}) := by
    ext c; simp only [mem_cubicalMultimatroidSpace_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun hc ↦ ⟨fun σ hσ i hi1 ↦ (hc σ hσ).1 i.1 hi1 i.2,
        fun σ hσ j hj1 ↦ (hc σ hσ).2 j.1 hj1 (Nat.lt_succ_iff.mp j.2)⟩,
      fun ⟨h1, h2⟩ σ hσ ↦ ⟨fun i hi1 hi2 ↦ h1 σ hσ ⟨i, hi2⟩ hi1,
        fun j hj1 hj2 ↦ h2 σ hσ ⟨j, Nat.lt_succ_of_le hj2⟩ hj1⟩⟩
  rw [heq]; exact (isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_lt
      ((cExt_continuous _).add (cExt_continuous _))
      (continuous_const.mul (cExt_continuous _))).inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite
      fun _ ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_lt (cExt_continuous _) (cExt_continuous _))

/-- When `π` is surjective, `realMultimatroidSpace π` has nonempty interior (`cor:cubical-open`). -/
theorem nonempty_interior_realMultimatroidSpace {E ι : Type*} [Finite E] [DecidableEq E]
    [Finite ι] {π : E → ι} (hπ : Function.Surjective π) :
    (interior (realMultimatroidSpace π)).Nonempty := by
  let _ := Fintype.ofFinite E; let _ := Fintype.ofFinite ι
  exact ⟨_, interior_maximal (cubicalMultimatroidSpace_subset_realMultimatroidSpace hπ)
    (isOpen_cubicalMultimatroidSpace π) (cubicalCardRank_mem_cubicalMultimatroidSpace π)⟩

/-- **Remark 4.16**: when `3 ≤ Fintype.card ι` and `π` is surjective, no Bouchet multimatroid
`rk : ColoredFinset π → ℕ` can be cubical. -/
theorem not_isCubical_of_isMultimatroid {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    {π : E → ι} (hn : 3 ≤ Fintype.card ι) (hπ : Function.Surjective π)
    {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk) :
    ¬ IsStrictChainConcaveMono π (fun S ↦ (rk S.1 : ℝ)) := by
  intro hstrict; obtain ⟨σ, hch, _, hcard⟩ := (isColoredChain_empty π).exists_maxChain hπ
  have hσ : σ ∈ maxChains π := mem_maxChains_iff.mpr ⟨hch, hcard⟩
  have hval S : cExt (fun U : NonemptyColored π ↦ (rk U.1 : ℝ)) S = (rk S : ℝ) :=
    cExt_eq_of_bot (rk := fun S ↦ (rk S : ℝ)) (by simp [hM.map_bot]) S
  have hstep (k : Fin (Fintype.card ι)) : rk (chainSet hσ k.1) ≤ rk (chainSet hσ (k.1 + 1)) ∧
      rk (chainSet hσ (k.1 + 1)) ≤ rk (chainSet hσ k.1) + 1 := by
    have hcol : IsColored π (insert (chainElem hσ k) (chainSet hσ k.1).1) :=
      (chainSet_succ_eq_insert hσ k) ▸ (chainSet hσ (k.1 + 1)).isColored
    have heq : (⟨insert (chainElem hσ k) (chainSet hσ k.1).1, hcol⟩ : ColoredFinset π) =
        chainSet hσ (k.1 + 1) := ColoredFinset.ext (chainSet_succ_eq_insert hσ k).symm
    exact ⟨heq ▸ hM.mono_insert _ _ hcol, heq ▸ hM.insert_le _ _ hcol⟩
  obtain ⟨h01a, h01b⟩ := hstep ⟨0, by omega⟩; obtain ⟨h12a, h12b⟩ := hstep ⟨1, by omega⟩
  obtain ⟨h23a, h23b⟩ := hstep ⟨2, by omega⟩
  simp only [chainSet_zero, hM.map_bot] at h01a h01b; norm_num at h01a h01b h12a h12b h23a h23b
  have hc1 : rk (chainSet hσ 0) + rk (chainSet hσ 2) < 2 * rk (chainSet hσ 1) := by
    have h := (hstrict σ hσ).1 1 le_rfl (by omega); rw [hval, hval, hval] at h; exact_mod_cast h
  have hc2 : rk (chainSet hσ 1) + rk (chainSet hσ 3) < 2 * rk (chainSet hσ 2) := by
    have h := (hstrict σ hσ).1 2 (by omega) hn; rw [hval, hval, hval] at h; exact_mod_cast h
  rw [chainSet_zero, hM.map_bot] at hc1; omega

end DivisorDMAndSpace

/-! ### 4. Normal Complex = Independence Complex (`lem:(2.9)`, `lem:C(DM)=IPC(M)`, Sec. 5.1) -/

section NormalComplexEqIPC

private lemma sum_le_of_antitone_prefix_concave {n : ℕ} {z : Fin n → ℝ} {f : Finset (Fin n) → ℝ}
    (hf0 : f ∅ = 0) (hz_anti : ∀ i j : Fin n, i ≤ j → z j ≤ z i)
    (hpref : ∀ k : Fin n,
      ∑ i : Fin n with i.1 ≤ k.1, z i ≤ f (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ k.1))
    (hconc : ∀ S₀ S₁ S₂ : Finset (Fin n), S₀ ⊆ S₁ → S₁ ⊆ S₂ →
      S₁.card = S₀.card + 1 → S₂.card = S₁.card + 1 → f S₀ + f S₂ ≤ 2 * f S₁)
    (A : Finset (Fin n)) : ∑ i ∈ A, z i ≤ f A := by
  classical
  have hlt_pref (m : ℕ) (hm : m ≤ n) : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), z i ≤
      f (Finset.univ.filter fun i : Fin n ↦ i.1 < m) := by
    cases m with
    | zero => simp [hf0]
    | succ k =>
      have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
          Finset.univ.filter fun i : Fin n ↦ i.1 ≤ (⟨k, hm⟩ : Fin n).1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq]; exact hpref ⟨k, hm⟩
  let gap (S : Finset (Fin n)) : ℕ := if h : Sᶜ.Nonempty then n - (Sᶜ.min' h).1 else 0
  let weight (S : Finset (Fin n)) : ℕ := gap S * (n + 1) + S.card
  suffices h : ∀ m (A : Finset (Fin n)), weight A = m → ∑ i ∈ A, z i ≤ f A from h (weight A) A rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A hm; by_cases hAc : Aᶜ.Nonempty
    · let a : Fin n := Aᶜ.min' hAc
      have ha_not : a ∉ A := Finset.mem_compl.mp (Finset.min'_mem Aᶜ hAc)
      have hgapA : gap A = n - a.1 := by dsimp only [gap]; split_ifs; rfl
      by_cases hgt : (A.filter fun b : Fin n ↦ a < b).Nonempty
      · obtain ⟨b, hb⟩ := hgt; obtain ⟨hbA, hab⟩ := Finset.mem_filter.mp hb
        have hgap_ins : gap (insert a A) < gap A := by
          rw [hgapA]; dsimp only [gap]; split_ifs with hAc'
          · let a' := (insert a A)ᶜ.min' hAc'
            have ha' : a' ∉ insert a A := Finset.mem_compl.mp (Finset.min'_mem _ hAc')
            exact Nat.sub_lt_sub_left a.2 (lt_of_le_of_ne (Finset.min'_le Aᶜ a'
              (Finset.mem_compl.mpr fun h ↦ ha' (Finset.mem_insert_of_mem h)))
              fun h ↦ ha' (Fin.ext h ▸ Finset.mem_insert_self a A))
          · exact Nat.sub_pos_of_lt a.2
        have hw_ins : weight (insert a A) < m := by
          have hcn : A.card < n := by
            simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ A, fun h ↦ ha_not (h.symm ▸ Finset.mem_univ a)⟩)
          have hmul : gap (insert a A) * (n + 1) + (n + 1) ≤ gap A * (n + 1) := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n + 1) hgap_ins
          have := Finset.card_insert_of_notMem ha_not; rw [← hm]; dsimp only [weight]; omega
        have hgap_er : gap (A.erase b) = gap A := by
          have hmin : ∀ h : (A.erase b)ᶜ.Nonempty, (A.erase b)ᶜ.min' h = a := fun _ ↦ le_antisymm
            (Finset.min'_le _ a (Finset.mem_compl.mpr fun h' ↦ ha_not (Finset.mem_of_mem_erase h')))
            (Finset.le_min' _ _ _ fun x hx ↦ (eq_or_ne x b).elim (fun h' ↦ h' ▸ hab.le)
              fun hxb ↦ Finset.min'_le Aᶜ x (Finset.mem_compl.mpr fun hxA ↦
                Finset.mem_compl.mp hx (Finset.mem_erase.mpr ⟨hxb, hxA⟩)))
          dsimp only [gap]; split_ifs with h1
          · rw [hmin h1, ← hgapA]
          · exact absurd ⟨a, Finset.mem_compl.mpr fun h ↦ ha_not (Finset.mem_of_mem_erase h)⟩ h1
        have hw_er : weight (A.erase b) < m := by
          have := Finset.card_erase_add_one hbA; rw [← hm]; dsimp only [weight]; rw [hgap_er]; omega
        have h1 := ih _ hw_ins (insert a A) rfl; rw [Finset.sum_insert ha_not] at h1
        have h2 := ih _ hw_er (A.erase b) rfl
        have hsum_er : z b + ∑ i ∈ A.erase b, z i = ∑ i ∈ A, z i := Finset.add_sum_erase A z hbA
        have hsub := hconc (A.erase b) A (insert a A) (Finset.erase_subset b A)
          (Finset.subset_insert a A) (Finset.card_erase_add_one hbA).symm
          (Finset.card_insert_of_notMem ha_not)
        linarith [hz_anti a b hab.le]
      · have hAeq : A = Finset.univ.filter fun i : Fin n ↦ i.1 < a.1 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hiA ↦ by_contra fun hnot ↦ ?_, fun hi ↦ by_contra fun hnot ↦
            not_lt_of_ge (Finset.min'_le Aᶜ i (Finset.mem_compl.mpr hnot)) hi⟩
          push Not at hnot
          rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp hnot) with heq | hlt
          · exact ha_not (Fin.ext heq ▸ hiA)
          · exact hgt ⟨i, Finset.mem_filter.mpr ⟨hiA, hlt⟩⟩
        rw [hAeq]; exact hlt_pref a.1 a.2.le
    · have hAeq : A = Finset.univ.filter fun i : Fin n ↦ i.1 < n := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.2, iff_true]
        exact by_contra fun hnot ↦ hAc ⟨i, Finset.mem_compl.mpr hnot⟩
      rw [hAeq]; exact hlt_pref n le_rfl

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- **Lemma 5.2 (`lem:(2.9)`)**:
`conePolytope σ (fun S ↦ rk S.1) = coneOf σ ∩ ipNpi π hfib rk T`. -/
theorem conePolytope_eq_coneOf_inter_ipNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {rk : ColoredFinset π → ℝ} (hbot : rk ⊥ = 0) (hcm : IsChainConcaveMono π (fun S ↦ rk S.1))
    {T : ColoredFinset π} (hTmem : T ∈ maxColoredFinset π)
    {σ : Finset (NonemptyColored π)} (hσT : σ ∈ maxChainsWithTop π T) :
    (coloredRealizedFan π hfib).conePolytope σ (fun S ↦ rk S.1) =
      (coloredRealizedFan π hfib).coneOf σ ∩ ipNpi π hfib rk T := by
  have hT := mem_maxColoredFinset_iff.mp hTmem; have hσ := (mem_maxChainsWithTop_iff.mp hσT).1
  have hval S : cExt (fun U : NonemptyColored π ↦ rk U.1) S = rk S := cExt_eq_of_bot hbot S
  ext m; constructor
  · intro hm; change m ∈ (coloredRealizedFan π hfib).coneOf σ ∧
      ∀ S ∈ σ, ⟪m, (coloredRealizedFan π hfib).ray S⟫_ℝ ≤ rk S.1 at hm
    refine ⟨hm.1, (mem_ipNpi_iff_coordT π hfib rk T m).mpr ⟨(coneSpan_eq_barSpan π hfib hT hσT) ▸
      (coloredRealizedFan π hfib).coneOf_subset_coneSpan σ hm.1, ?_⟩⟩
    have hym : coordT π hfib T m ∈ coordT π hfib T ''
        (coloredRealizedFan π hfib).conePolytope σ (fun S ↦ rk S.1) := ⟨m, hm, rfl⟩
    rw [coordT_image_conePolytope_eq π hfib hT hσT] at hym
    obtain ⟨hnn, hanti, hbd⟩ := hym; let eT := chainElemEquiv hT hσT; rw [mem_polymatroid_iff]
    refine ⟨fun t ↦ by have ht := hnn (eT.symm t); rwa [Equiv.apply_symm_apply] at ht, fun B ↦ ?_⟩
    let A : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun i ↦ eT i ∈ B
    have hAB : A.image eT = B := by
      ext t; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun ht ↦ ⟨eT.symm t, by simpa using ht, by simp⟩⟩
    rw [← hAB, Finset.sum_image (fun _ _ _ _ h ↦ eT.injective h), restrictRank_apply]
    let f : Finset (Fin (Fintype.card ι)) → ℝ :=
      fun C ↦ rk (ColoredFinset.ofSubtype T (C.image eT))
    change _ ≤ f A; refine sum_le_of_antitone_prefix_concave (by simp [f, hbot]) hanti (fun k ↦ ?_)
      (fun S₀ S₁ S₂ h01 h12 hc1 hc2 ↦ ?_) A
    · have hsub : ColoredFinset.ofSubtype T ((Finset.univ.filter fun i ↦ i.1 ≤ k.1).image eT) =
          (chainMem hσ k).1 := ColoredFinset.ext (by rw [ColoredFinset.coe_ofSubtype,
        chainMem_eq_image_chainElem hσ k, Finset.map_eq_image, Finset.image_image]; congr 1)
      dsimp only [f]; rw [hsub]; exact hbd k
    · have hstep := ((isChainConcaveMono_iff_steps (surjective_of_two_le_card_fiber hfib)
        (fun S ↦ rk S.1)).mp hcm).1 (ColoredFinset.ofSubtype T (S₀.image eT))
        (ColoredFinset.ofSubtype T (S₁.image eT)) (ColoredFinset.ofSubtype T (S₂.image eT))
        (ColoredFinset.ofSubtype_mono _ (Finset.image_subset_image h01))
        (ColoredFinset.ofSubtype_mono _ (Finset.image_subset_image h12))
        (by simp [Finset.card_image_of_injective _ eT.injective, hc1])
        (by simp [Finset.card_image_of_injective _ eT.injective, hc2])
      rwa [hval, hval, hval] at hstep
  · rintro ⟨hm_cone, hm_ip⟩; change m ∈ (coloredRealizedFan π hfib).coneOf σ ∧
      ∀ S ∈ σ, ⟪m, (coloredRealizedFan π hfib).ray S⟫_ℝ ≤ rk S.1
    refine ⟨hm_cone, fun S hS ↦ ?_⟩
    obtain ⟨_, hm_poly⟩ := (mem_ipNpi_iff_coordT π hfib rk T m).mp hm_ip
    have hST : S.1 ≤ T := (mem_maxChainsWithTop_iff.mp hσT).2 S hS
    let B : Finset ↥T.1 := Finset.univ.filter fun t : ↥T.1 ↦ t.1 ∈ S.1.1
    have hB_of : ColoredFinset.ofSubtype T B = S.1 := ColoredFinset.ext (by
      ext e; simp only [B, ColoredFinset.coe_ofSubtype, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, heS⟩ ↦ heS, fun heS ↦ ⟨hST heS, heS⟩⟩)
    have hinner : ⟪m, (coloredRealizedFan π hfib).ray S⟫_ℝ = ∑ t ∈ B, coordT π hfib T m t := by
      change ⟪m, eBarSet π hfib S.1.1⟫_ℝ = _
      rw [← hB_of, ColoredFinset.coe_ofSubtype, eBarSet_eq_sum, Finset.sum_map, inner_sum]
      exact Finset.sum_congr rfl fun t _ ↦ (coordT_apply π hfib T m t).symm
    rw [hinner]
    exact ((mem_polymatroid_iff.mp hm_poly).2 B).trans_eq (by rw [restrictRank_apply, hB_of])

private lemma biUnion_conePolytope_eq_ipNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {rk : ColoredFinset π → ℝ} (hbot : rk ⊥ = 0) (hcm : IsChainConcaveMono π (fun S ↦ rk S.1))
    {T : ColoredFinset π} (hTmem : T ∈ maxColoredFinset π) :
    (⋃ σ ∈ maxChainsWithTop π T,
        (coloredRealizedFan π hfib).conePolytope σ (fun S ↦ rk S.1)) = ipNpi π hfib rk T := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun σ hσT ↦
      (conePolytope_eq_coneOf_inter_ipNpi π hfib hbot hcm hTmem hσT).symm ▸
        Set.inter_subset_right) ?_
  intro m hm; have hT := mem_maxColoredFinset_iff.mp hTmem
  obtain ⟨hm_span, hm_poly⟩ := (mem_ipNpi_iff_coordT π hfib rk T m).mp hm
  obtain ⟨e₀, he₀⟩ := exists_equiv_antitone (coordT π hfib T m)
  let hcardT : Fintype.card ι = Fintype.card ↥T.1 := by rw [Fintype.card_coe, hT.card_eq]
  let e : Fin (Fintype.card ι) ≃ ↥T.1 := (Fin.castOrderIso hcardT).toEquiv.trans e₀
  have hanti : Antitone (fun k ↦ coordT π hfib T m (e k)) :=
    he₀.comp_monotone (Fin.castOrderIso hcardT).monotone
  let Sset (k : ℕ) : ColoredFinset π :=
    ColoredFinset.ofSubtype T ((Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ i.1 < k).image e)
  have hS_card (k : ℕ) (hk : k ≤ Fintype.card ι) : (Sset k).1.card = k := by
    rw [ColoredFinset.card_ofSubtype, Finset.card_image_of_injective _ e.injective]
    exact (Finset.card_bij (fun i _ ↦ i.1) (fun _ h ↦ Finset.mem_range.mpr
      (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m,
        (Finset.mem_range.mp hm).trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mp hm⟩, rfl⟩).trans (Finset.card_range k)
  let Smem (k : Fin (Fintype.card ι)) : NonemptyColored π :=
    ⟨Sset (k.1 + 1), Finset.card_pos.mp (by rw [hS_card _ k.2]; exact Nat.succ_pos _)⟩
  let σ : Finset (NonemptyColored π) := Finset.univ.image Smem
  have hSmem_inj : Function.Injective Smem := fun i j hij ↦ Fin.ext (by
    have h := congrArg (fun S : NonemptyColored π ↦ S.1.1.card) hij
    dsimp only [Smem] at h; rw [hS_card _ i.2, hS_card _ j.2] at h; omega)
  have hσT : σ ∈ maxChainsWithTop π T := by
    rw [mem_maxChainsWithTop_iff, mem_maxChains_iff]
    refine ⟨⟨fun A hA B hB ↦ ?_, by rw [Finset.card_image_of_injective _ hSmem_inj,
        Finset.card_univ, Fintype.card_fin]⟩, fun S hS ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hS; exact ColoredFinset.ofSubtype_le T _⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    rcases le_total i j with hij | hij <;> [left; right] <;>
      exact ColoredFinset.ofSubtype_mono T (Finset.image_subset_image fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hr).2 (Nat.succ_le_succ hij)⟩)
  have hσ := (mem_maxChainsWithTop_iff.mp hσT).1
  have hchain (k : Fin (Fintype.card ι)) : chainMem hσ k = Smem k :=
    (chainMem_unique hσ (Finset.mem_image_of_mem Smem (Finset.mem_univ k))
      (hS_card (k.1 + 1) k.2)).symm
  have he_eq : chainElemEquiv hT hσT = e := by
    ext k; have hk_not : (e k).1 ∉ (chainSet hσ k.1).1 := by
      cases hk : k.1 with
      | zero => rw [chainSet_zero, ColoredFinset.coe_bot]; exact Finset.notMem_empty _
      | succ m =>
        by_contra hk_mem; rw [chainSet_succ hσ ⟨m, by omega⟩, hchain ⟨m, by omega⟩] at hk_mem
        simp only [Smem, Sset, ColoredFinset.coe_ofSubtype, Finset.mem_map, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype] at hk_mem
        obtain ⟨_, ⟨i, hi, rfl⟩, heq⟩ := hk_mem; have := e.injective (Subtype.ext heq); omega
    have hk_mem : (e k).1 ∈ (chainSet hσ (k.1 + 1)).1 := by
      rw [chainSet_succ hσ k, hchain k]; exact Finset.mem_map.mpr ⟨e k, Finset.mem_image_of_mem e
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩), rfl⟩
    have hmem := Finset.mem_sdiff.mpr ⟨hk_mem, hk_not⟩
    rw [chainSet_sdiff_eq_singleton hσ k, Finset.mem_singleton] at hmem; exact hmem.symm
  have hy_mem : coordT π hfib T m ∈
      coordT π hfib T '' (coloredRealizedFan π hfib).conePolytope σ (fun S ↦ rk S.1) := by
    rw [coordT_image_conePolytope_eq π hfib hT hσT, Set.mem_ofPred_eq, he_eq]
    refine ⟨fun k ↦ (mem_polymatroid_iff.mp hm_poly).1 (e k), fun i j hij ↦ hanti hij, fun k ↦ ?_⟩
    let B : Finset ↥T.1 := (Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ i ≤ k).image e
    have hB_eq : ColoredFinset.ofSubtype T B = (chainMem hσ k).1 := by
      rw [hchain k]; refine ColoredFinset.ext ?_; ext x
      simp only [B, Smem, Sset, ColoredFinset.coe_ofSubtype, Finset.mem_map, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype,
        Fin.le_iff_val_le_val, Nat.lt_succ_iff]
    rw [← (Finset.sum_image (fun _ _ _ _ h ↦ e.injective h))]
    exact ((mem_polymatroid_iff.mp hm_poly).2 B).trans_eq (by rw [restrictRank_apply, hB_eq])
  obtain ⟨m', hm', hcoord⟩ := hy_mem
  have hm'_span : m' ∈ barSpan π hfib T :=
    (coneSpan_eq_barSpan π hfib hT hσT) ▸ (coloredRealizedFan π hfib).coneOf_subset_coneSpan σ hm'.1
  rw [(by rw [← toNpi_coordT_of_mem_barSpan π hfib hm'_span, hcoord,
    toNpi_coordT_of_mem_barSpan π hfib hm_span] : m' = m)] at hm'
  exact Set.mem_iUnion₂.mpr ⟨σ, hσT, hm'⟩

/-- **Lemma 5.1 (`lem:C(DM)=IPC(M)`, set equality)**: `normalComplex = ipcNpi` (`eq:NC=IPC`). -/
theorem normalComplex_eq_ipcNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) (hbot : rk ⊥ = 0) (hcm : IsChainConcaveMono π (fun S ↦ rk S.1)) :
    (coloredRealizedFan π hfib).normalComplex (fun S ↦ rk S.1) = ipcNpi π hfib rk := by
  have hrk : IsRealMultimatroid π rk := (funext (cExt_eq_of_bot hbot) :
    (fun S : ColoredFinset π ↦ cExt (fun U : NonemptyColored π ↦ rk U.1) S) = rk) ▸
      isRealMultimatroid_of_isChainConcaveMono (surjective_of_two_le_card_fiber hfib) _ hcm
  rw [normalComplex_coloredRealizedFan_eq_biUnion, ipcNpi_eq_biUnion_max π hfib hrk]
  exact Set.iUnion₂_congr fun T hT ↦ biUnion_conePolytope_eq_ipNpi π hfib hbot hcm hT

/-- **Lemma 5.1 (`lem:C(DM)=IPC(M)`, volume equality)**: `volPi = volIPCNpi` (`eq:VolC=VolIPC`). -/
theorem volPi_eq_volIPCNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (rk : ColoredFinset π → ℝ) (hbot : rk ⊥ = 0) (hcm : IsChainConcaveMono π (fun S ↦ rk S.1)) :
    volPi π hfib (fun S ↦ rk S.1) = volIPCNpi π hfib rk := by
  change ∑ T ∈ maxColoredFinset π, volT π hfib T
      (⋃ σ ∈ maxChainsWithTop π T, (coloredRealizedFan π hfib).conePolytope σ (fun S ↦ rk S.1)) =
    ∑ T ∈ maxColoredFinset π, volT π hfib T (ipNpi π hfib rk T)
  exact Finset.sum_congr rfl fun T hT ↦
    congrArg (volT π hfib T) (biUnion_conePolytope_eq_ipNpi π hfib hbot hcm hT)

/-- **Theorem 1.2 / 5.1 (pseudo-cubical case, Npi volume)**: `∫_{Σ^π} (D_M)^n = volIPCNpi`. -/
theorem coloredDeg_eq_volIPCNpi_of_isChainConcaveMono (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (rk : ColoredFinset π → ℝ) (hbot : rk ⊥ = 0)
    (hcm : IsChainConcaveMono π (fun S ↦ rk S.1)) :
    coloredDeg π hfib
        ⟨((coloredRealizedFan π hfib).divisorClass (fun S ↦ rk S.1)) ^ Fintype.card ι,
          (coloredRealizedFan π hfib).divisorClass_pow_mem_piece _ (Fintype.card ι)⟩ =
      volIPCNpi π hfib rk := by
  rw [coloredDeg_divisorClass_pow_eq_volPi_of_isChainConcaveMono π hfib _ hcm,
    volPi_eq_volIPCNpi π hfib rk hbot hcm]

/-- **Theorem 1.2 / 5.1 (pseudo-cubical case, combinatorial volume)**:
`∫_{Σ^π} (D_M)^n = volIPCComb`. -/
theorem coloredDeg_eq_volIPCComb_of_isChainConcaveMono (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (rk : ColoredFinset π → ℝ) (hbot : rk ⊥ = 0)
    (hcm : IsChainConcaveMono π (fun S ↦ rk S.1)) :
    coloredDeg π hfib
        ⟨((coloredRealizedFan π hfib).divisorClass (fun S ↦ rk S.1)) ^ Fintype.card ι,
          (coloredRealizedFan π hfib).divisorClass_pow_mem_piece _ (Fintype.card ι)⟩ =
      volIPCComb π rk := by
  rw [coloredDeg_eq_volIPCNpi_of_isChainConcaveMono π hfib rk hbot hcm, volIPCNpi_eq_volIPCComb]

/-- Every color fiber of `Prod.snd : Bool × Fin 3 → Fin 3` has cardinality `2`. -/
theorem fin3_hfib : ∀ i : Fin 3, 2 ≤ (fiber (Prod.snd : Bool × Fin 3 → Fin 3) i).card :=
  bool_fin_hfib 3

/-- **Figure `fig:cubicalIPC` (`n = 3` cubical witness)**: `cubicalCardRank` is cubical and
satisfies `∫_{Σ^π} D_M^3 = volIPCNpi` and `normalComplex = ipcNpi`. -/
theorem exCubicalIPC_fin3 :
    let π : Bool × Fin 3 → Fin 3 := Prod.snd
    let c : NonemptyColored π → ℝ := fun S ↦ cubicalCardRank π S.1
    IsStrictChainConcaveMono π c ∧ (coloredRealizedFan π fin3_hfib).IsCubical c ∧
      coloredDeg π fin3_hfib
          ⟨((coloredRealizedFan π fin3_hfib).divisorClass c) ^ Fintype.card (Fin 3),
            (coloredRealizedFan π fin3_hfib).divisorClass_pow_mem_piece c _⟩ =
        volIPCNpi π fin3_hfib (cubicalCardRank π) ∧
      (coloredRealizedFan π fin3_hfib).normalComplex c =
        ipcNpi π fin3_hfib (cubicalCardRank π) := by
  intro π c
  have hstrict : IsStrictChainConcaveMono π c := cubicalCardRank_mem_cubicalMultimatroidSpace π
  have hbot : cubicalCardRank π ⊥ = 0 := by simp [cubicalCardRank_apply]
  exact ⟨hstrict, (isCubical_coloredRealizedFan_iff π fin3_hfib c).mpr hstrict,
    coloredDeg_eq_volIPCNpi_of_isChainConcaveMono π fin3_hfib _ hbot hstrict.isChainConcaveMono,
    normalComplex_eq_ipcNpi π fin3_hfib _ hbot hstrict.isChainConcaveMono⟩

/-- **Remark 5.4 counterexample**: on `Bool × Fin 2 → Fin 2`, `rk` taking `2` on color `0`, `1`
on color `1`, and `3` on colored pairs is an `ℝ`-multimatroid failing pseudo-cubicality, and
`m = (3/2) ē_{(true,0)} + (3/2) ē_{(true,1)} ∈ normalComplex \ ipcNpi`. -/
theorem remark54_nonPseudoCubical_separation :
    let π : Bool × Fin 2 → Fin 2 := Prod.snd
    let rk : ColoredFinset π → ℝ := fun S ↦ ∑ e ∈ S.1, if e.2 = 0 then (2 : ℝ) else 1
    let m : NpiSpace π fin2_hfib :=
      (3 / 2 : ℝ) • eBar π fin2_hfib (true, 0) + (3 / 2 : ℝ) • eBar π fin2_hfib (true, 1)
    IsRealMultimatroid π rk ∧ ¬ IsChainConcaveMono π (fun S ↦ rk S.1) ∧
      m ∈ (coloredRealizedFan π fin2_hfib).normalComplex (fun S ↦ rk S.1) ∧
      m ∉ ipcNpi π fin2_hfib rk := by
  intro π rk m
  have hrm : IsRealMultimatroid π rk := ⟨by simp [rk],
    fun _ _ hST ↦ Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ by split_ifs <;> norm_num,
    fun S T _ ↦ by simp only [rk, ColoredFinset.coe_inf]; exact (Finset.sum_union_inter
      (f := fun e : Bool × Fin 2 ↦ if e.2 = 0 then (2 : ℝ) else 1)).le⟩
  have hnconc : ¬ IsChainConcaveMono π (fun S ↦ rk S.1) := by
    intro hcm; have hval := cExt_eq_of_bot (rk := rk) (by simp [rk])
    have hconc := ((isChainConcaveMono_iff_steps (surjective_of_two_le_card_fiber fin2_hfib)
      (fun S ↦ rk S.1)).mp hcm).1 ⊥ (ColoredFinset.singleton π (true, 1)) (fin2Pair true true)
      bot_le (fun _ h ↦ Finset.mem_insert.mpr (Or.inr h)) (by decide) (by decide)
    rw [hval, hval, hval, show rk ⊥ = 0 by simp [rk],
      show rk (ColoredFinset.singleton π (true, 1)) = 1 by simp [rk],
      show rk (fin2Pair true true) = 3 by
        simp only [rk, fin2Pair]; rw [Finset.sum_pair (by decide)]; norm_num] at hconc; linarith
  have hmem_nc : m ∈ (coloredRealizedFan π fin2_hfib).normalComplex (fun S ↦ rk S.1) := by
    let S₁ : NonemptyColored π := NonemptyColored.singleton π (true, 0)
    let S₂ : NonemptyColored π := ⟨fin2Pair true true, Finset.insert_nonempty _ _⟩
    let σ : Finset (NonemptyColored π) := {S₁, S₂}
    have hS12 : S₁ ≠ S₂ := fun h ↦ by
      have := congrArg (fun S : NonemptyColored π ↦ S.1.1.card) h; simp [S₁, S₂, fin2Pair] at this
    have h12 : S₁.1.1 ⊆ S₂.1.1 := fun _ h ↦
      Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))
    have hσ_max : σ ∈ (coloredRealizedFan π fin2_hfib).maxCones := by
      rw [RealizedFan.mem_maxCones_iff, coloredRealizedFan_fan, mem_coloredFan_cones_iff,
        coloredFan_dim]
      refine ⟨fun A hA B hB ↦ ?_, by rw [Finset.card_pair hS12]; decide⟩
      simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp [h12]
    rw [RealizedFan.normalComplex_def]; refine Set.mem_biUnion hσ_max ⟨⟨fun S ↦
        if S.1 = S₂ then (3 / 2 : ℝ) else 0, fun _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩,
      fun S hS ↦ ?_⟩
    · rw [Finset.univ_eq_attach, Finset.sum_attach σ (fun S ↦
          (if S = S₂ then (3 / 2 : ℝ) else 0) • (coloredRealizedFan π fin2_hfib).ray S),
        Finset.sum_pair hS12]
      simp only [hS12, ↓reduceIte, zero_smul, zero_add, coloredRealizedFan_ray, eBarSet_eq_sum]
      simp only [S₂, fin2Pair]; rw [Finset.sum_pair (by decide), smul_add]
    · simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hS
      have h01 : ⟪eBar π fin2_hfib (true, 0), eBar π fin2_hfib (true, 1)⟫_ℝ = 0 :=
        inner_eBar_of_ne_color π fin2_hfib (by decide)
      have h10 : ⟪eBar π fin2_hfib (true, 1), eBar π fin2_hfib (true, 0)⟫_ℝ = 0 :=
        inner_eBar_of_ne_color π fin2_hfib (by decide)
      rcases hS with rfl | rfl
      · rw [coloredRealizedFan_ray, NonemptyColored.coe_singleton, eBarSet_eq_sum,
          Finset.sum_singleton]; dsimp only [m]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_eBar_self, h10]
        simp [S₁, rk]; norm_num
      · rw [coloredRealizedFan_ray, eBarSet_eq_sum]; simp only [S₂, fin2Pair]
        rw [Finset.sum_pair (by decide), inner_add_right, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          inner_eBar_self, inner_eBar_self, h01, h10]; simp [rk]; norm_num
  have hnot_ipc : m ∉ ipcNpi π fin2_hfib rk := by
    rintro ⟨x, hx, heq⟩; obtain ⟨S, hxS⟩ := (mem_indepComplex_iff).mp hx
    have hin : ⟪toNpi π fin2_hfib x, eBar π fin2_hfib (true, 1)⟫_ℝ = 3 / 2 := by
      rw [heq]; dsimp only [m]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_eBar_of_ne_color π fin2_hfib (by decide), inner_eBar_self]; norm_num
    obtain ⟨hm1, hx1⟩ := mem_of_inner_eBar_pos π fin2_hfib hxS (e := (true, 1)) (by linarith)
    have hle := ((mem_indepPolytope_iff).mp hxS).2.2 {(true, 1)}
      (Finset.singleton_subset_iff.mpr hm1)
    rw [Finset.sum_singleton, hx1, hin] at hle
    linarith [show rk ⟨{(true, 1)}, S.isColored.subset (Finset.singleton_subset_iff.mpr hm1)⟩ = 1
      by simp [rk]]
  exact ⟨hrm, hnconc, hmem_nc, hnot_ipc⟩

end NormalComplexEqIPC

end Papers.arxiv_2311_09314
