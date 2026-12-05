module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.PropTwoSine
import Mathlib.Basic.Real.Basic

/-!
# Multi-Scale Cluster Decomposition for Proposition 2 (Lemma 6)

Cluster trigonometric polynomial `prop2ClusterPoly` and Lemma 6 (`s_lambdadecolem`,
`main.tex:646-675`) partitioning the heavy frequencies `Λ₁Heavy(N) ∪ Λ₂Heavy(N)` into well-separated
clusters of bounded frequency diameter `O(pMax(N))` for Benjamin Bedert, *"On the zeros of
reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`), proved under standard Lean axioms.

## Main declarations

- `prop2ClusterPoly`: cluster polynomial `C_k^{(N)}(t)` with frequencies shifted by `nBase`.
- `cluster_mul_exp_im`: formula for `Im(prop2ClusterPoly ... * exp(i nBase t))`.
- `s_lambdadecolem`: Lemma 6 (`main.tex:646-675`) decomposing `s_Λ^{(N)}` along an infinite
  subsequence `𝓝₂ ⊆ 𝓝₁` into `L ≤ 2 C` separated clusters.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Complex Real Set Finset Filter

private lemma fin_subseq_bdd_or_top :
    ∀ (M : ℕ) {S : Set ℕ}, S.Infinite → ∀ (g : Fin M → ℕ → ℝ),
      ∃ S' ⊆ S, S'.Infinite ∧ ∀ i : Fin M,
        (∃ B : ℝ, 0 ≤ B ∧ ∀ n ∈ S', g i n ≤ B) ∨
          Filter.Tendsto (g i) (Filter.atTop ⊓ Filter.principal S') Filter.atTop
  | 0, S, hS, _ => ⟨S, Set.Subset.rfl, hS, fun i ↦ Fin.elim0 i⟩
  | M + 1, S, hS, g => by
      rcases fin_subseq_bdd_or_top M hS (fun i ↦ g i.castSucc) with ⟨S₁, hS₁S, hS₁, ih⟩
      have h1 : ∃ S₂ ⊆ S₁, S₂.Infinite ∧ ((∃ B : ℝ, 0 ≤ B ∧ ∀ n ∈ S₂, g (Fin.last M) n ≤ B) ∨
          Filter.Tendsto (g (Fin.last M)) (Filter.atTop ⊓ Filter.principal S₂) Filter.atTop) := by
        by_cases h : ∃ B : ℕ, {n ∈ S₁ | g (Fin.last M) n ≤ (B : ℝ)}.Infinite
        · rcases h with ⟨B, hB⟩
          exact ⟨_, Set.sep_subset _ _, hB, Or.inl ⟨B, Nat.cast_nonneg B, fun _ hn ↦ hn.2⟩⟩
        · push Not at h; refine ⟨S₁, Set.Subset.rfl, hS₁, Or.inr (Filter.tendsto_atTop.mpr ?_)⟩
          intro b; rcases exists_nat_ge b with ⟨B, hBb⟩
          have hfin := h B; refine Filter.eventually_inf_principal.mpr ?_
          filter_upwards [Filter.eventually_ge_atTop ((hfin.toFinset.sup id) + 1)] with n hn hnS
          by_contra hlt; push Not at hlt
          have hle := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨hnS, le_trans hlt.le hBb⟩)
          dsimp at hle; omega
      rcases h1 with ⟨S₂, hS₂S₁, hS₂, hlast⟩
      refine ⟨S₂, hS₂S₁.trans hS₁S, hS₂, Fin.lastCases hlast fun i ↦ ?_⟩
      exact (ih i).imp (fun ⟨B, hB0, hB⟩ ↦ ⟨B, hB0, fun n hn ↦ hB n (hS₂S₁ hn)⟩)
        fun hlim ↦ hlim.mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr hS₂S₁))

private def tagCode : Fin 2 × ℕ ≃ ℕ where
  toFun jm := 2 * jm.2 + jm.1.val
  invFun x := (⟨x % 2, Nat.mod_lt x (by omega)⟩, x / 2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> dsimp <;> omega
  right_inv _ := by dsimp; omega

public section

/-- Cluster trigonometric polynomial `C_k^{(N)}(t)` associated to a set of tagged frequencies
`(j, m) ∈ cluster` (`j : Fin 2`) and base frequency `nBase : ℤ`. -/
noncomputable def prop2ClusterPoly (D : ℕ) (ε : ℕ → ℤ) (p₁ p₂ : ℕ → ℕ)
    (cluster : Finset (Fin 2 × ℕ)) (nBase : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-(nBase : ℂ) * (t : ℂ) * Complex.I) *
    ∑ jm ∈ cluster, ((-2 * ε (jm.2 % D) : ℤ) : ℂ) *
      (Complex.exp ((jm.2 : ℂ) * (t : ℂ) * Complex.I) -
        Complex.exp ((((jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D : ℤ) : ℂ) *
            (t : ℂ) * Complex.I))

theorem prop2ClusterPoly_def (D : ℕ) (ε : ℕ → ℤ) (p₁ p₂ : ℕ → ℕ)
    (cluster : Finset (Fin 2 × ℕ)) (nBase : ℤ) :
    prop2ClusterPoly D ε p₁ p₂ cluster nBase = fun (t : ℝ) ↦
      Complex.exp (-(nBase : ℂ) * (t : ℂ) * Complex.I) *
        ∑ jm ∈ cluster, ((-2 * ε (jm.2 % D) : ℤ) : ℂ) *
          (Complex.exp ((jm.2 : ℂ) * (t : ℂ) * Complex.I) -
            Complex.exp ((((jm.2 : ℤ) -
              ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D : ℤ) : ℂ) *
                (t : ℂ) * Complex.I)) := by
  rfl

@[simp]
theorem prop2ClusterPoly_apply (D : ℕ) (ε : ℕ → ℤ) (p₁ p₂ : ℕ → ℕ)
    (cluster : Finset (Fin 2 × ℕ)) (nBase : ℤ) (t : ℝ) :
    prop2ClusterPoly D ε p₁ p₂ cluster nBase t =
      Complex.exp (-(nBase : ℂ) * (t : ℂ) * Complex.I) *
        ∑ jm ∈ cluster, ((-2 * ε (jm.2 % D) : ℤ) : ℂ) *
          (Complex.exp ((jm.2 : ℂ) * (t : ℂ) * Complex.I) -
            Complex.exp ((((jm.2 : ℤ) -
              ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D : ℤ) : ℂ) *
                (t : ℂ) * Complex.I)) := by
  rfl

/-- Imaginary part of `prop2ClusterPoly ... * exp(i nBase t)` as a raw sine-difference sum. -/
theorem cluster_mul_exp_im (D : ℕ) (ε : ℕ → ℤ) (p₁ p₂ : ℕ → ℕ)
    (cluster : Finset (Fin 2 × ℕ)) (nBase : ℤ) (t : ℝ) :
    (prop2ClusterPoly D ε p₁ p₂ cluster nBase t *
        Complex.exp ((nBase : ℂ) * (t : ℂ) * Complex.I)).im =
      ∑ jm ∈ cluster, ((-2 * ε (jm.2 % D) : ℤ) : ℝ) *
        (Real.sin (jm.2 * t) - Real.sin (((jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D) * t)) := by
  rw [prop2ClusterPoly_apply, mul_right_comm, ← Complex.exp_add,
    show -(nBase : ℂ) * (t : ℂ) * Complex.I + (nBase : ℂ) * (t : ℂ) * Complex.I = 0 by ring,
    Complex.exp_zero, one_mul, Complex.im_sum]
  refine Finset.sum_congr rfl fun jm _ ↦ ?_
  rw [show (jm.2 : ℂ) * (t : ℂ) * Complex.I = (((jm.2 : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show (((jm.2 : ℤ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D : ℤ) : ℂ) *
      (t : ℂ) * Complex.I = (((((jm.2 : ℤ) -
        ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D) * t : ℝ) : ℂ) * Complex.I) by
      split_ifs <;> (push_cast; ring),
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
    Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]

private lemma exists_cut_owner {M : ℕ} (hMp : 1 ≤ M) (isCut : Fin M → Prop)
    (h0c : isCut ⟨0, hMp⟩) :
    ∃ (L : ℕ) (cutE : Fin L ↪o Fin M) (owner : Fin M → Fin L),
      1 ≤ L ∧ L ≤ M ∧
      (∀ k : Fin L, isCut (cutE k)) ∧
      (∀ k : Fin L, k.val = 0 → cutE k = ⟨0, hMp⟩) ∧
      (∀ i : Fin M, cutE (owner i) ≤ i) ∧
      (∀ k : Fin L, owner (cutE k) = k) ∧
      (∀ i (j : Fin M), cutE (owner i) < j → j ≤ i → ¬ isCut j) := by
  classical
  let cuts : Finset (Fin M) := Finset.univ.filter isCut
  have h0_mem : (⟨0, hMp⟩ : Fin M) ∈ cuts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0c⟩
  have hLp_raw : 1 ≤ cuts.card := Finset.card_pos.mpr ⟨_, h0_mem⟩
  have hLM_raw : cuts.card ≤ M := le_trans (Finset.card_filter_le _ _) (by simp)
  obtain ⟨L, hLp, hLM, cutE, hcut_mem, hcut_rng⟩ : ∃ (L : ℕ), 1 ≤ L ∧ L ≤ M ∧
      ∃ (cutE : Fin L ↪o Fin M), (∀ k, cutE k ∈ cuts) ∧ Set.range cutE = (cuts : Set (Fin M)) :=
    ⟨cuts.card, hLp_raw, hLM_raw, cuts.orderEmbOfFin rfl,
      fun k ↦ cuts.orderEmbOfFin_mem rfl k, cuts.range_orderEmbOfFin rfl⟩
  have hcut0 : cutE ⟨0, hLp⟩ = ⟨0, hMp⟩ := le_antisymm (by
    obtain ⟨k₀, hk₀⟩ : (⟨0, hMp⟩ : Fin M) ∈ Set.range cutE := by rw [hcut_rng]; exact h0_mem
    rw [← hk₀]; exact cutE.monotone (Fin.le_def.mpr (Nat.zero_le _)))
    (Fin.le_def.mpr (Nat.zero_le _))
  let ownSet : Fin M → Finset (Fin L) := fun i ↦ Finset.univ.filter fun k ↦ cutE k ≤ i
  have hown_ne : ∀ i, (ownSet i).Nonempty := fun i ↦
    ⟨(⟨0, hLp⟩ : Fin L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hcut0]; exact Fin.le_def.mpr (Nat.zero_le _)⟩⟩
  let owner : Fin M → Fin L := fun i ↦ (ownSet i).max' (hown_ne i)
  refine ⟨L, cutE, owner, hLp, hLM,
    fun k ↦ (Finset.mem_filter.mp (hcut_mem k)).2,
    fun k hk ↦ by rw [show k = ⟨0, hLp⟩ from Fin.ext hk, hcut0],
    fun i ↦ (Finset.mem_filter.mp (Finset.max'_mem (ownSet i) (hown_ne i))).2,
    fun k ↦ le_antisymm
      (Finset.max'_le (ownSet (cutE k)) (hown_ne (cutE k)) k
        fun k' hk' ↦ cutE.le_iff_le.mp (Finset.mem_filter.mp hk').2)
      (Finset.le_max' (ownSet (cutE k)) k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)),
    fun i j hij hji hcut ↦ by
      obtain ⟨k', hk'⟩ : j ∈ Set.range cutE := by
        rw [hcut_rng]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩
      have hle1 := Finset.le_max' (ownSet i) k'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.symm ▸ hji⟩)
      have hle2 : cutE k' ≤ cutE (owner i) := cutE.monotone hle1
      rw [hk'] at hle2; exact absurd (lt_of_lt_of_le hij hle2) (lt_irrefl _)⟩

private lemma s_lambdadecolem_cuts {M : ℕ} (hMp : 1 ≤ M) {S₁ : Set ℕ} (hS₁ : S₁.Infinite)
    (T : ℕ → Finset (Fin 2 × ℕ)) (elem : ℕ → Fin M → Fin 2 × ℕ)
    (heMono : ∀ N ∈ S₁, ∀ i₁ i₂ : Fin M, i₁ ≤ i₂ → (elem N i₁).2 ≤ (elem N i₂).2)
    (heInj : ∀ N ∈ S₁, Function.Injective (elem N))
    (heImg : ∀ N ∈ S₁, (Finset.univ : Finset (Fin M)).image (elem N) = T N)
    (pMax : ℕ → ℕ) (hpMax : ∀ N ∈ S₁, 1 ≤ pMax N) :
    ∃ (𝓝₂ : Set ℕ) (L : ℕ) (clusters : ℕ → Fin L → Finset (Fin 2 × ℕ))
        (mStar : ℕ → Fin L → ℕ) (Btot : ℝ),
      𝓝₂ ⊆ S₁ ∧ 𝓝₂.Infinite ∧ 1 ≤ L ∧ L ≤ M ∧ 0 ≤ Btot ∧
      (∀ N ∈ 𝓝₂, ∀ k : Fin L, (clusters N k).Nonempty ∧ (clusters N k).card ≤ M ∧
        ∀ jm ∈ clusters N k, jm ∈ T N ∧ mStar N k ≤ jm.2 ∧
          (jm.2 : ℝ) - (mStar N k : ℝ) ≤ Btot * (pMax N : ℝ)) ∧
      (∀ N ∈ 𝓝₂, ∀ f : Fin 2 × ℕ → ℝ,
        ∑ k : Fin L, ∑ jm ∈ clusters N k, f jm = ∑ jm ∈ T N, f jm) ∧
      (∀ k : Fin L, (hk : k.val + 1 < L) →
        Filter.Tendsto
          (fun N ↦ ((mStar N ⟨k.val + 1, hk⟩ : ℝ) - (mStar N k : ℝ)) / (pMax N : ℝ))
          (Filter.atTop ⊓ Filter.principal 𝓝₂) Filter.atTop) := by
  classical
  let gap : Fin M → ℕ → ℝ := fun i N ↦ if _ : i.val = 0 then ((elem N i).2 : ℝ) / (pMax N : ℝ)
    else (((elem N i).2 - (elem N ⟨i.val - 1, by omega⟩).2 : ℕ) : ℝ) / (pMax N : ℝ)
  rcases fin_subseq_bdd_or_top M hS₁ gap with ⟨𝓝₂, h𝓝₂S₁, h𝓝₂inf, hgap⟩
  let isCut : Fin M → Prop := fun i ↦
    i.val = 0 ∨ Filter.Tendsto (gap i) (Filter.atTop ⊓ Filter.principal 𝓝₂) Filter.atTop
  rcases exists_cut_owner hMp isCut (Or.inl rfl) with
    ⟨L, cutE, owner, hLp, hLM, hcut_is, hcut0, hown_le, hown_cut, hnot_cut⟩
  let idxB : Fin L → Finset (Fin M) := fun k ↦ Finset.univ.filter (fun i ↦ owner i = k)
  let clusters : ℕ → Fin L → Finset (Fin 2 × ℕ) := fun N k ↦ (idxB k).image (elem N)
  let mStar : ℕ → Fin L → ℕ := fun N k ↦ (elem N (cutE k)).2
  obtain ⟨Bgap, hBg0, hBg⟩ : ∃ Bgap : Fin M → ℝ,
      (∀ i, 0 ≤ Bgap i) ∧ (∀ i, ¬ isCut i → ∀ N ∈ 𝓝₂, gap i N ≤ Bgap i) := by
    have hex : ∀ i : Fin M, ∃ B : ℝ, 0 ≤ B ∧ (¬ isCut i → ∀ N ∈ 𝓝₂, gap i N ≤ B) := fun i ↦ by
      by_cases hic : isCut i
      · exact ⟨0, le_rfl, fun h ↦ absurd hic h⟩
      · rcases hgap i with ⟨B, hB0, hB⟩ | hlim
        · exact ⟨B, hB0, fun _ ↦ hB⟩
        · exact absurd (Or.inr hlim) hic
    choose f hf0 hf using hex; exact ⟨f, hf0, hf⟩
  let Btot : ℝ := ∑ i : Fin M, Bgap i
  have hintra : ∀ N ∈ 𝓝₂, ∀ k : Fin L, ∀ i ∈ idxB k,
      ((elem N i).2 : ℝ) - (mStar N k : ℝ) ≤ Btot * (pMax N : ℝ) := by
    intro N hN k i hi; have hok : owner i = k := (Finset.mem_filter.mp hi).2
    have hkl : cutE k ≤ i := hok ▸ hown_le i
    have hstep : ∀ d : ℕ, (hd : (cutE k).val + d ≤ i.val) →
        ((elem N ⟨(cutE k).val + d, by omega⟩).2 : ℝ) - (mStar N k : ℝ) ≤
          (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦
            (cutE k).val < j.val ∧ j.val ≤ (cutE k).val + d), Bgap j) * (pMax N : ℝ) := fun d ↦ by
      induction d with
      | zero =>
        intro _; simp only [add_zero, Fin.eta, mStar, sub_self]
        exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hBg0 j) (Nat.cast_nonneg _)
      | succ d ih =>
        intro hd
        let idxS : Fin M := ⟨(cutE k).val + (d + 1), by omega⟩
        let idxP : Fin M := ⟨(cutE k).val + d, by omega⟩
        have hnc : ¬ isCut idxS := hnot_cut i idxS
          (by rw [hok, Fin.lt_def]; dsimp [idxS]; omega) (Fin.le_def.mpr hd)
        have hgl := hBg idxS hnc N hN; have hpos : idxS.val ≠ 0 := by dsimp [idxS]; omega
        have hpeq : (⟨idxS.val - 1, by omega⟩ : Fin M) = idxP := by ext; dsimp [idxS, idxP]
        have hP : (0 : ℝ) < pMax N := by have := hpMax N (h𝓝₂S₁ hN); positivity
        simp only [gap, hpos, ↓reduceDIte, hpeq] at hgl
        rw [div_le_iff₀ hP, Nat.cast_sub (heMono N (h𝓝₂S₁ hN) idxP idxS
          (by simp [Fin.le_def, idxP, idxS]))] at hgl
        have hfeq : Finset.univ.filter (fun j : Fin M ↦
            (cutE k).val < j.val ∧ j.val ≤ (cutE k).val + (d + 1)) =
            insert idxS (Finset.univ.filter (fun j : Fin M ↦
              (cutE k).val < j.val ∧ j.val ≤ (cutE k).val + d)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idxS]; omega
        rw [hfeq, Finset.sum_insert (by simp [idxS]), add_mul]; linarith [ih (by omega)]
    have hsi := hstep (i.val - (cutE k).val) (by rw [Fin.le_def] at hkl; omega)
    rw [show (⟨(cutE k).val + (i.val - (cutE k).val), by rw [Fin.le_def] at hkl; omega⟩ : Fin M)
      = i from Fin.ext (Nat.add_sub_of_le (Fin.le_def.mp hkl))] at hsi
    exact le_trans hsi (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hBg0 j)
      (Nat.cast_nonneg _))
  refine ⟨𝓝₂, L, clusters, mStar, Btot, h𝓝₂S₁, h𝓝₂inf, hLp, hLM,
    Finset.sum_nonneg fun _ _ ↦ hBg0 _, ?_, ?_, ?_⟩
  · intro N hN k
    refine ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hown_cut k⟩)⟩,
      le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) (by simp)),
      fun jm hjm ↦ ?_⟩
    rcases Finset.mem_image.mp hjm with ⟨i, hi, rfl⟩
    refine ⟨?_, heMono N (h𝓝₂S₁ hN) (cutE k) i ((Finset.mem_filter.mp hi).2 ▸ hown_le i),
      hintra N hN k i hi⟩
    rw [← heImg N (h𝓝₂S₁ hN)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · intro N hN f; have hinj := heInj N (h𝓝₂S₁ hN)
    calc ∑ k : Fin L, ∑ jm ∈ clusters N k, f jm
        = ∑ k : Fin L, ∑ i ∈ idxB k, f (elem N i) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ h ↦ hinj h
      _ = ∑ i : Fin M, f (elem N i) := by
            dsimp only [idxB]
            exact Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
              (t := (Finset.univ : Finset (Fin L)))
              (fun i _ ↦ Finset.mem_univ (owner i)) (fun i ↦ f (elem N i))
      _ = ∑ jm ∈ T N, f jm := by
            rw [← heImg N (h𝓝₂S₁ hN)]; exact (Finset.sum_image fun _ _ _ _ h ↦ hinj h).symm
  · intro k hk; let kn : Fin L := ⟨k.val + 1, hk⟩
    have hpos_c : (cutE kn).val ≠ 0 := by
      have hgt := cutE.strictMono (show (⟨0, hLp⟩ : Fin L) < kn by simp [Fin.lt_def, kn])
      rw [hcut0 ⟨0, hLp⟩ rfl] at hgt; exact ne_of_gt hgt
    have hlim : Filter.Tendsto (gap (cutE kn))
        (Filter.atTop ⊓ Filter.principal 𝓝₂) Filter.atTop :=
      (hcut_is kn).resolve_left hpos_c
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [hlim.eventually_ge_atTop b, Filter.eventually_inf_principal.mpr
      (Filter.Eventually.of_forall fun N (hN : N ∈ 𝓝₂) ↦ hN)] with N hgapN hN
    have hP : (0 : ℝ) < (pMax N : ℝ) := by have := hpMax N (h𝓝₂S₁ hN); positivity
    simp only [gap, hpos_c, ↓reduceDIte] at hgapN
    let prev : Fin M := ⟨(cutE kn).val - 1, by omega⟩
    have hprev_ge : cutE k ≤ prev := by
      have := cutE.strictMono (show k < kn by simp [Fin.lt_def, kn])
      rw [Fin.le_def]; dsimp [prev]; omega
    have hprev_le : prev ≤ cutE kn := by rw [Fin.le_def]; dsimp [prev]; omega
    have hm_prev : (mStar N k : ℝ) ≤ ((elem N prev).2 : ℝ) :=
      Nat.cast_le.mpr (heMono N (h𝓝₂S₁ hN) (cutE k) prev hprev_ge)
    rw [le_div_iff₀ hP, Nat.cast_sub (heMono N (h𝓝₂S₁ hN) prev (cutE kn) hprev_le)] at hgapN
    rw [le_div_iff₀ hP]; change _ ≤ ((elem N (cutE kn)).2 : ℝ) - (mStar N k : ℝ); linarith

/-- Lemma 6 (`main.tex:646-675`): multi-scale cluster decomposition of the heavy sine-difference
sum `s_Λ^{(N)}(t) = s_{1,Λ}^{(N)}(t) + s_{2,Λ}^{(N)}(t)` along an infinite subsequence
`𝓝₂ ⊆ 𝓝₁`. -/
theorem s_lambdadecolem {𝓝₁ : Set ℕ} (h𝓝₁ : 𝓝₁.Infinite) {D C : ℕ} (hD : 2 ≤ D) (ε : ℕ → ℤ)
    {Λ₁Heavy Λ₂Heavy : ℕ → Finset ℕ} {p₁ p₂ : ℕ → ℕ → ℕ} {pMax : ℕ → ℕ}
    (hcard₁ : ∀ N ∈ 𝓝₁, (Λ₁Heavy N).card ≤ C) (hcard₂ : ∀ N ∈ 𝓝₁, (Λ₂Heavy N).card ≤ C)
    (hne : ∀ N ∈ 𝓝₁, (Λ₁Heavy N ∪ Λ₂Heavy N).Nonempty)
    (hpMax : ∀ N ∈ 𝓝₁, 1 ≤ pMax N)
    (hp₁ : ∀ N ∈ 𝓝₁, ∀ m ∈ Λ₁Heavy N, p₁ N m ≤ pMax N)
    (hp₂ : ∀ N ∈ 𝓝₁, ∀ m ∈ Λ₂Heavy N, p₂ N m ≤ pMax N) :
    ∃ (𝓝₂ : Set ℕ) (L : ℕ) (clusters : ℕ → Fin L → Finset (Fin 2 × ℕ))
        (mStar : ℕ → Fin L → ℕ) (nBase : ℕ → Fin L → ℤ) (K₁ K₂ : ℝ),
      𝓝₂ ⊆ 𝓝₁ ∧ 𝓝₂.Infinite ∧ 1 ≤ L ∧ L ≤ 2 * C ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ N ∈ 𝓝₂, ∀ t : ℝ,
        prop2ShiftSine D ε (Λ₁Heavy N) (p₁ N) t + prop2ShiftSine D ε (Λ₂Heavy N) (p₂ N) t =
          (∑ k : Fin L,
            prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N k) (nBase N k) t *
              Complex.exp ((nBase N k : ℂ) * (t : ℂ) * Complex.I)).im) ∧
      (∀ N ∈ 𝓝₂, ∀ k : Fin L,
        (clusters N k).Nonempty ∧ (D : ℤ) ∣ nBase N k ∧
        (∀ jm ∈ clusters N k,
          (if jm.1 = 0 then jm.2 ∈ Λ₁Heavy N else jm.2 ∈ Λ₂Heavy N) ∧ mStar N k ≤ jm.2)) ∧
      (∀ N ∈ 𝓝₂, ∀ k : Fin L,
        0 ≤ ((mStar N k : ℤ) - (pMax N : ℤ) * (D : ℤ)) - nBase N k ∧
        ((mStar N k : ℤ) - (pMax N : ℤ) * (D : ℤ)) - nBase N k < (D : ℤ) ∧
        ∀ jm ∈ clusters N k, |(jm.2 : ℝ) - (nBase N k : ℝ)| ≤ K₁ * (pMax N : ℝ)) ∧
      (∀ N ∈ 𝓝₂, ∀ k : Fin L,
        (clusters N k).card ≤ 2 * C ∧
        ∀ jm ∈ clusters N k,
          |(jm.2 : ℝ) - (nBase N k : ℝ)| ≤ K₂ * (pMax N : ℝ) ∧
          |((jm.2 : ℝ) -
              ((if jm.1 = 0 then p₁ N jm.2 else p₂ N jm.2 : ℕ) : ℝ) * (D : ℝ)) -
            (nBase N k : ℝ)| ≤ K₂ * (pMax N : ℝ)) ∧
      (∀ k : Fin L, (hk : k.val + 1 < L) →
        Filter.Tendsto
          (fun N ↦ ((nBase N ⟨k.val + 1, hk⟩ : ℝ) - (nBase N k : ℝ)) / (pMax N : ℝ))
          (Filter.atTop ⊓ Filter.principal 𝓝₂) Filter.atTop) := by
  classical
  let t0 : ℕ ↪ Fin 2 × ℕ := ⟨fun m ↦ (0, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let t1 : ℕ ↪ Fin 2 × ℕ := ⟨fun m ↦ (1, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let T : ℕ → Finset (Fin 2 × ℕ) := fun N ↦ (Λ₁Heavy N).map t0 ∪ (Λ₂Heavy N).map t1
  have hTd : ∀ N, Disjoint ((Λ₁Heavy N).map t0) ((Λ₂Heavy N).map t1) := fun N ↦ by
    rw [Finset.disjoint_left]; intro _ h0 h1
    rcases Finset.mem_map.mp h0 with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp h1 with ⟨_, _, h⟩
    exact absurd (Prod.mk.inj h).1 (by decide)
  have hTc : ∀ N ∈ 𝓝₁, (T N).card ∈ Finset.Icc 1 (2 * C) := fun N hN ↦ by
    rw [Finset.mem_Icc, Finset.card_union_of_disjoint (hTd N), Finset.card_map, Finset.card_map]
    rcases hne N hN with ⟨m, hm⟩
    rcases Finset.mem_union.mp hm with h | h <;>
      [have := Finset.card_pos.mpr ⟨m, h⟩; have := Finset.card_pos.mpr ⟨m, h⟩] <;>
      (have := hcard₁ N hN; have := hcard₂ N hN; omega)
  have hfib : ∃ M ∈ Finset.Icc 1 (2 * C), {N ∈ 𝓝₁ | (T N).card = M}.Infinite := by
    by_contra h; push Not at h
    exact h𝓝₁ (((Finset.Icc 1 (2 * C)).finite_toSet.biUnion fun a ha ↦ h a ha).subset fun N hN ↦
      Set.mem_biUnion (hTc N hN) ⟨hN, rfl⟩)
  rcases hfib with ⟨M, hMm, hS₁⟩; rcases Finset.mem_Icc.mp hMm with ⟨hMp, hMle⟩
  let S₁ : Set ℕ := {N ∈ 𝓝₁ | (T N).card = M}
  let Sc : ℕ → Finset ℕ := fun N ↦ (T N).map tagCode.toEmbedding
  let elem : ℕ → Fin M → Fin 2 × ℕ := fun N i ↦ if hN : N ∈ S₁ then
    tagCode.symm (((Sc N).orderEmbOfFin (by rw [Finset.card_map, hN.2])) i) else (0, 0)
  have heMono : ∀ N ∈ S₁, ∀ i₁ i₂ : Fin M, i₁ ≤ i₂ → (elem N i₁).2 ≤ (elem N i₂).2 :=
    fun N hN i₁ i₂ hi ↦ by
      simp only [elem, hN, ↓reduceDIte]
      have := OrderEmbedding.monotone ((Sc N).orderEmbOfFin (by rw [Finset.card_map, hN.2])) hi
      dsimp [tagCode]; omega
  have heInj : ∀ N ∈ S₁, Function.Injective (elem N) := fun N hN _ _ heq ↦ by
    simp only [elem, hN, ↓reduceDIte] at heq
    exact ((Sc N).orderEmbOfFin _).injective (tagCode.symm.injective heq)
  have heImg : ∀ N ∈ S₁, (Finset.univ : Finset (Fin M)).image (elem N) = T N := fun N hN ↦ by
    ext jm; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨i, rfl⟩; simp only [elem, hN, ↓reduceDIte]
      rcases Finset.mem_map.mp (Finset.orderEmbOfFin_mem (Sc N)
        (by rw [Finset.card_map, hN.2]) i) with ⟨jm', hjm', heq⟩
      simpa [← heq] using hjm'
    · intro hjm
      obtain ⟨i, hi⟩ : tagCode jm ∈ Set.range ((Sc N).orderEmbOfFin
          (by rw [Finset.card_map, hN.2])) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_map.mpr ⟨jm, hjm, rfl⟩
      exact ⟨i, by simp [elem, hN, hi]⟩
  rcases s_lambdadecolem_cuts hMp hS₁ T elem heMono heInj heImg pMax
      (fun N hN ↦ hpMax N hN.1) with
    ⟨𝓝₂, L, clusters, mStar, Btot, h𝓝₂S₁, h𝓝₂inf, hLp, hLM, hB0, hclus, hsumF, htend⟩
  have h𝓝₂𝓝₁ : 𝓝₂ ⊆ 𝓝₁ := fun _ hN ↦ (h𝓝₂S₁ hN).1
  let nBase : ℕ → Fin L → ℤ := fun N k ↦
    ((mStar N k : ℤ) - (pMax N : ℤ) * (D : ℤ)) -
      ((mStar N k : ℤ) - (pMax N : ℤ) * (D : ℤ)) % (D : ℤ)
  let K₁ : ℝ := Btot + 2 * (D : ℝ); let K₂ : ℝ := K₁ + D
  have hnRem : ∀ N k, 0 ≤ ((mStar N k : ℤ) - (pMax N : ℤ) * (D : ℤ)) - nBase N k ∧
      ((mStar N k : ℤ) - (pMax N : ℤ) * (D : ℤ)) - nBase N k < (D : ℤ) ∧ (D : ℤ) ∣ nBase N k := by
    intro N k; let x : ℤ := (mStar N k : ℤ) - (pMax N : ℤ) * (D : ℤ)
    rw [show x - nBase N k = x % (D : ℤ) by dsimp [nBase, x]; ring]
    exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega),
      ⟨x / (D : ℤ), by dsimp [nBase, x]; linarith [Int.mul_ediv_add_emod x (D : ℤ)]⟩⟩
  have hfreq₁ : ∀ N ∈ 𝓝₂, ∀ k : Fin L, ∀ jm ∈ clusters N k,
      |(jm.2 : ℝ) - (nBase N k : ℝ)| ≤ K₁ * (pMax N : ℝ) := fun N hN k jm hjm ↦ by
    rcases (hclus N hN k).2.2 jm hjm with ⟨_, hm_geN, hm_le⟩
    have hm_ge : (mStar N k : ℝ) ≤ (jm.2 : ℝ) := Nat.cast_le.mpr hm_geN
    rcases hnRem N k with ⟨hr0, hrD, _⟩
    have hr0' : (0 : ℝ) ≤ ((mStar N k : ℝ) - (pMax N : ℝ) * (D : ℝ)) - (nBase N k : ℝ) := by
      exact_mod_cast hr0
    have hrD' : ((mStar N k : ℝ) - (pMax N : ℝ) * (D : ℝ)) - (nBase N k : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast hrD.le
    have hP1 : (1 : ℝ) ≤ (pMax N : ℝ) := Nat.one_le_cast.mpr (hpMax N (h𝓝₂𝓝₁ hN))
    rw [abs_le]; dsimp [K₁]; constructor <;> nlinarith
  refine ⟨𝓝₂, L, clusters, mStar, nBase, K₁, K₂, h𝓝₂𝓝₁, h𝓝₂inf, hLp, le_trans hLM hMle,
    by dsimp [K₁]; positivity, by dsimp [K₂, K₁]; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN t
    let fT : Fin 2 × ℕ → ℝ := fun jm ↦ ((-2 * ε (jm.2 % D) : ℤ) : ℝ) *
      (Real.sin (jm.2 * t) - Real.sin (((jm.2 : ℤ) -
        ((if jm.1 = 0 then p₁ N jm.2 else p₂ N jm.2 : ℕ) : ℤ) * D) * t))
    have hLHS : prop2ShiftSine D ε (Λ₁Heavy N) (p₁ N) t +
        prop2ShiftSine D ε (Λ₂Heavy N) (p₂ N) t = ∑ jm ∈ T N, fT jm := by
      dsimp only [T]
      rw [Finset.sum_union (hTd N), Finset.sum_map, Finset.sum_map,
        prop2ShiftSine_apply, prop2ShiftSine_apply]
      have ht0 : ∀ m, t0 m = (0, m) := fun _ ↦ rfl
      have ht1 : ∀ m, t1 m = (1, m) := fun _ ↦ rfl
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
        (Finset.sum_congr rfl fun m _ ↦ ?_)
      · dsimp only [fT]; rw [ht0]; simp
      · dsimp only [fT]; rw [ht1]; simp
    have hRHS : (∑ k : Fin L,
        prop2ClusterPoly D ε (p₁ N) (p₂ N) (clusters N k) (nBase N k) t *
          Complex.exp ((nBase N k : ℂ) * (t : ℂ) * Complex.I)).im =
        ∑ k : Fin L, ∑ jm ∈ clusters N k, fT jm := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ ↦ cluster_mul_exp_im D ε (p₁ N) (p₂ N)
        (clusters N k) (nBase N k) t
    exact hLHS.trans ((hsumF N hN fT).symm.trans hRHS.symm)
  · intro N hN k
    refine ⟨(hclus N hN k).1, (hnRem N k).2.2, fun jm hjm ↦ ?_⟩
    rcases (hclus N hN k).2.2 jm hjm with ⟨hmemT, hm_ge, _⟩
    refine ⟨?_, hm_ge⟩
    rcases Finset.mem_union.mp hmemT with h | h <;>
      rcases Finset.mem_map.mp h with ⟨m, hm, heq⟩ <;> [rw [← heq]; rw [← heq]] <;> exact hm
  · exact fun N hN k ↦ ⟨(hnRem N k).1, (hnRem N k).2.1, hfreq₁ N hN k⟩
  · intro N hN k
    refine ⟨le_trans (hclus N hN k).2.1 hMle, fun jm hjm ↦ ?_⟩
    have hf1 := hfreq₁ N hN k jm hjm; have hmemT := ((hclus N hN k).2.2 jm hjm).1
    have hp_le : (if jm.1 = 0 then p₁ N jm.2 else p₂ N jm.2) ≤ pMax N := by
      rcases Finset.mem_union.mp hmemT with h | h <;>
        rcases Finset.mem_map.mp h with ⟨m, hm, heq⟩ <;> rw [← heq]
      · exact hp₁ N (h𝓝₂𝓝₁ hN) m hm
      · exact hp₂ N (h𝓝₂𝓝₁ hN) m hm
    have hpD : ((if jm.1 = 0 then p₁ N jm.2 else p₂ N jm.2 : ℕ) : ℝ) * (D : ℝ) ≤
        (D : ℝ) * (pMax N : ℝ) := by
      have : ((if jm.1 = 0 then p₁ N jm.2 else p₂ N jm.2 : ℕ) : ℝ) ≤ (pMax N : ℝ) :=
        Nat.cast_le.mpr hp_le
      nlinarith [show (0 : ℝ) ≤ D by positivity]
    refine ⟨by dsimp [K₂]; nlinarith [show (0 : ℝ) ≤ (D : ℝ) * (pMax N : ℝ) by positivity], ?_⟩
    rw [abs_le] at hf1 ⊢; dsimp [K₂]
    constructor <;> nlinarith [show (0 : ℝ) ≤
      ((if jm.1 = 0 then p₁ N jm.2 else p₂ N jm.2 : ℕ) : ℝ) * D by positivity]
  · intro k hk; let kn : Fin L := ⟨k.val + 1, hk⟩
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [(htend k hk).eventually_ge_atTop (b + (D : ℝ)),
      Filter.eventually_inf_principal.mpr
        (Filter.Eventually.of_forall fun N (hN : N ∈ 𝓝₂) ↦ hN)] with N hgapN hN
    have hP : (0 : ℝ) < (pMax N : ℝ) := by have := hpMax N (h𝓝₂𝓝₁ hN); positivity
    rw [le_div_iff₀ hP] at hgapN ⊢
    have hrk0 : (0 : ℝ) ≤ ((mStar N k : ℝ) - (pMax N : ℝ) * (D : ℝ)) - (nBase N k : ℝ) := by
      exact_mod_cast (hnRem N k).1
    have hrnD : ((mStar N kn : ℝ) - (pMax N : ℝ) * (D : ℝ)) - (nBase N kn : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (hnRem N kn).2.1.le
    have hP1 : (1 : ℝ) ≤ (pMax N : ℝ) := Nat.one_le_cast.mpr (hpMax N (h𝓝₂𝓝₁ hN))
    nlinarith

end

end Papers.arxiv_2312_04454
