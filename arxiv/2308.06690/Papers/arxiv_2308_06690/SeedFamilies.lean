module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Adrish Banerjee, Udaya
   Parampalli, "Two-Dimensional Z-Complementary Array Quads with Low Column Sequence PMEPRs",
   arXiv:2308.06690 (v1), https://arxiv.org/abs/2308.06690. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06690.ColumnPMEPR

/-!
# Parametric Infinite-Family Constructions of Seed 1D-GCPs and 1D-ZCPs

This module proves parametric infinite-family existence (non-vacuity across all parameter values)
for the seed Golay complementary pairs and seed $Z$-complementary pairs used in Theorem 1 and
Propositions 1–3 of Shibsankar Das, Adrish Banerjee, and Udaya Parampalli, *"Two-Dimensional
$Z$-Complementary Array Quads with Low Column Sequence PMEPRs"* (`arXiv:2308.06690v1`):

1. **Binary length-$2^n$ 1D-GCPs** (`exists_binary_golayComplementaryPair_two_pow`) via the
   standard concatenation recursion $(\mathbf{u}, \mathbf{v}) \mapsto
   (\mathbf{u} \Vert \mathbf{v}, \mathbf{u} \Vert (-\mathbf{v}))$.
2. **Liu–Parampalli–Guan [9, Th. 3] (`2014Liu_Z_CCS`)** (`exists_isLiuParampalliGuanZCP`): for
   every $n \in \mathbb{N}$, explicit binary $(2^{n+1} + 2^n, 2^{n+1})$-ZCPs satisfying
   `IsLiuParampalliGuanZCP n`, yielding an unconditional infinite family of binary 2D-ZCAQs with
   column sequence PMEPR $\le 2 + 4/3$ (`exists_prop_pmepr_3_33_zcaq`).
3. **Adhikary–Majhi–Liu–Guan [14] (`2018AvikSPL`)** (`exists_isAdhikaryEtAlZCP_of_binary_gcp`,
   `exists_isAdhikaryEtAlZCP_two_pow`): from any binary length-$M$ 1D-GCP (in particular for every
   $M = 2^k$), explicit binary $(4M + 2, 3M + 1)$-ZCPs satisfying `IsAdhikaryEtAlZCP M`, yielding
   an unconditional infinite family of binary 2D-ZCAQs with column sequence PMEPR $< 4$
   (`exists_prop_pmepr_4_zcaq`).
4. **Xie–Sun [13, Th. 1] (`2018Xie`)** (`exists_isXieSunZCP`): for every $n \in \mathbb{N}$,
   explicit binary $(2^{n+3} + 2^{n+2} + 2^{n+1}, 2^{n+3})$-ZCPs obtained by iterated interleaving
   from the Example 1 binary $(7, 4)$-ZCP, satisfying `IsXieSunZCP n` and yielding an unconditional
   infinite family of binary 2D-ZCAQs with column sequence PMEPR $\le 2 + 12/7$
   (`exists_prop_pmepr_3_714_zcaq`).

## Main declarations

- `Papers.arxiv_2308_06690.seqAppend`, `Papers.arxiv_2308_06690.seqInterleave`,
  `Papers.arxiv_2308_06690.seqReindex`: sequence concatenation, interleaving, and length
  reindexing operators with exact 1D-AACF identities.
- `Papers.arxiv_2308_06690.exists_binary_golayComplementaryPair_two_pow`: binary 1D-GCPs of
  every length $2^n$.
- `Papers.arxiv_2308_06690.exists_isLiuParampalliGuanZCP`,
  `Papers.arxiv_2308_06690.exists_prop_pmepr_3_33_zcaq`: parametric family for Proposition 1.
- `Papers.arxiv_2308_06690.exists_isAdhikaryEtAlZCP_of_binary_gcp`,
  `Papers.arxiv_2308_06690.exists_isAdhikaryEtAlZCP_two_pow`,
  `Papers.arxiv_2308_06690.exists_prop_pmepr_4_zcaq`: parametric family for Proposition 2.
- `Papers.arxiv_2308_06690.exists_isXieSunZCP`,
  `Papers.arxiv_2308_06690.exists_prop_pmepr_3_714_zcaq`: parametric family for Proposition 3.

## Source correspondence

- `2D-ZCAQ.tex`:
  - Section IV, Proposition 1 (`\label{prop:pmepr:3.33}`, citing `[2014Liu_Z_CCS]`):
    `exists_isLiuParampalliGuanZCP`, `exists_prop_pmepr_3_33_zcaq`.
  - Section IV, Proposition 2 (`\label{prop:pmepr:4}`, citing `[2018AvikSPL]`):
    `exists_isAdhikaryEtAlZCP_of_binary_gcp`, `exists_isAdhikaryEtAlZCP_two_pow`,
    `exists_prop_pmepr_4_zcaq`.
  - Section IV, Proposition 3 (lines 392–410, citing `[2018Xie]`):
    `exists_isXieSunZCP`, `exists_prop_pmepr_3_714_zcaq`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2308_06690

/-! ### Sequence Concatenation, Interleaving, and Length Reindexing -/

section SequenceOperators

/-- Reindex a sequence across an equality of lengths `L₁ = L₂`. -/
def seqReindex {L₁ L₂ : ℕ} (h : L₁ = L₂) (x : Fin L₁ → ℂ) : Fin L₂ → ℂ :=
  fun i ↦ x ⟨i.val, h ▸ i.isLt⟩

/-- Evaluation of `seqReindex`. -/
@[simp]
theorem seqReindex_apply {L₁ L₂ : ℕ} (h : L₁ = L₂) (x : Fin L₁ → ℂ) (i : Fin L₂) :
    seqReindex h x i = x ⟨i.val, h ▸ i.isLt⟩ := by rfl

/-- Length reindexing preserves 1D aperiodic cross-correlation. -/
theorem aperiodicCrossCorr_seqReindex {L₁ L₂ : ℕ} (h : L₁ = L₂) (x y : Fin L₁ → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (seqReindex h x) (seqReindex h y) τ = aperiodicCrossCorr x y τ := by
  subst h
  rfl

/-- Length reindexing preserves 1D aperiodic autocorrelation. -/
theorem aperiodicAutoCorr_seqReindex {L₁ L₂ : ℕ} (h : L₁ = L₂) (x : Fin L₁ → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (seqReindex h x) τ = aperiodicAutoCorr x τ := by
  subst h
  rfl

/-- Length reindexing preserves unimodularity. -/
theorem isConstantUnitNorm_seqReindex {L₁ L₂ : ℕ} (h : L₁ = L₂) {x : Fin L₁ → ℂ}
    (hx : IsConstantUnitNorm x) : IsConstantUnitNorm (seqReindex h x) := by
  subst h
  exact hx

/-- Length reindexing preserves $q$-ary sequence membership. -/
theorem isQarySequence_seqReindex {q L₁ L₂ : ℕ} (h : L₁ = L₂) {x : Fin L₁ → ℂ}
    (hx : IsQarySequence q L₁ x) : IsQarySequence q L₂ (seqReindex h x) := by
  subst h
  exact hx

/-- Concatenation $\mathbf{u} \Vert \mathbf{v}$ of two complex sequences of lengths $M$ and $N$. -/
def seqAppend {M N : ℕ} (u : Fin M → ℂ) (v : Fin N → ℂ) : Fin (M + N) → ℂ :=
  fun i ↦ if h : i.val < M then u ⟨i.val, h⟩ else v ⟨i.val - M, by omega⟩

/-- Evaluation of `seqAppend` on the left block `Fin.castAdd N i`. -/
@[simp]
theorem seqAppend_castAdd {M N : ℕ} (u : Fin M → ℂ) (v : Fin N → ℂ) (i : Fin M) :
    seqAppend u v (Fin.castAdd N i) = u i := by
  change (if h : (Fin.castAdd N i).val < M then u ⟨_, h⟩ else v _) = u i
  simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]

/-- Evaluation of `seqAppend` on the right block `Fin.natAdd M j`. -/
@[simp]
theorem seqAppend_natAdd {M N : ℕ} (u : Fin M → ℂ) (v : Fin N → ℂ) (j : Fin N) :
    seqAppend u v (Fin.natAdd M j) = v j := by
  change (if h : (Fin.natAdd M j).val < M then u ⟨_, h⟩ else v _) = v j
  have hnot : ¬ (M + j.val < M) := by omega
  simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1
  ext
  dsimp
  omega

/-- Concatenation preserves unimodularity. -/
theorem isConstantUnitNorm_seqAppend {M N : ℕ} {u : Fin M → ℂ} {v : Fin N → ℂ}
    (hu : IsConstantUnitNorm u) (hv : IsConstantUnitNorm v) :
    IsConstantUnitNorm (seqAppend u v) := by
  intro i
  change ‖if h : i.val < M then u ⟨i.val, h⟩ else v ⟨i.val - M, by omega⟩‖ = 1
  split_ifs with h
  · exact hu ⟨i.val, h⟩
  · exact hv ⟨i.val - M, by omega⟩

/-- Concatenation preserves $q$-ary sequence membership for $q \ge 1$. -/
theorem isQarySequence_seqAppend {q M N : ℕ} (hq : 1 ≤ q) {u : Fin M → ℂ} {v : Fin N → ℂ}
    (hu : IsQarySequence q M u) (hv : IsQarySequence q N v) :
    IsQarySequence q (M + N) (seqAppend u v) := by
  rw [isQarySequence_iff_pow_eq_one hq] at hu hv ⊢
  intro i
  change (if h : i.val < M then u ⟨i.val, h⟩ else v ⟨i.val - M, by omega⟩) ^ q = 1
  split_ifs with h
  · exact hu ⟨i.val, h⟩
  · exact hv ⟨i.val - M, by omega⟩

/-- Binary ($\pm 1$) sequences satisfy `IsQarySequence 2` iff every entry is $\pm 1$. -/
theorem isQarySequence_two_iff_pm_one {L : ℕ} (x : Fin L → ℂ) :
    IsQarySequence 2 L x ↔ ∀ i : Fin L, x i = 1 ∨ x i = -1 := by
  rw [isQarySequence_iff_pow_eq_one (by omega)]
  constructor
  · intro h i
    exact sq_eq_one_iff.mp (h i)
  · intro h i
    rcases h i with hi | hi <;> simp [hi]

/-- Negating a binary sequence preserves `IsQarySequence 2`. -/
private theorem isQarySequence_two_neg {L : ℕ} {x : Fin L → ℂ} (hx : IsQarySequence 2 L x) :
    IsQarySequence 2 L (fun j ↦ -x j) := by
  rw [isQarySequence_two_iff_pm_one] at hx ⊢
  intro j
  rcases hx j with h | h
  · right; simp [h]
  · left; simp [h]

/-- Every binary sequence is real-valued, i.e., invariant under complex conjugation. -/
theorem star_eq_self_of_isQarySequence_two {L : ℕ} {x : Fin L → ℂ}
    (hx : IsQarySequence 2 L x) (i : Fin L) :
    star (x i) = x i := by
  rcases (isQarySequence_two_iff_pm_one x).mp hx i with h | h <;> simp [h]

/-- Negating the left sequence negates 1D aperiodic cross-correlation. -/
private theorem aperiodicCrossCorr_neg_left {M : ℕ} (u v : Fin M → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (fun j ↦ -u j) v τ = -aperiodicCrossCorr u v τ := by
  have hu : (fun j ↦ -u j) = (fun j ↦ (-1 : ℂ) * u j) := by funext j; ring
  have hv : v = (fun j ↦ (1 : ℂ) * v j) := by funext j; ring
  conv_lhs => rw [hu, hv]
  rw [aperiodicCrossCorr_smul]
  simp only [star_one, mul_one, neg_mul, one_mul]

/-- Negating the right sequence negates 1D aperiodic cross-correlation. -/
private theorem aperiodicCrossCorr_neg_right {M : ℕ} (u v : Fin M → ℂ) (τ : ℤ) :
    aperiodicCrossCorr u (fun j ↦ -v j) τ = -aperiodicCrossCorr u v τ := by
  have hu : u = (fun j ↦ (1 : ℂ) * u j) := by funext j; ring
  have hv : (fun j ↦ -v j) = (fun j ↦ (-1 : ℂ) * v j) := by funext j; ring
  conv_lhs => rw [hu, hv]
  rw [aperiodicCrossCorr_smul]
  simp only [star_neg, star_one, one_mul, neg_mul]

/-- Equal-length concatenation cross-correlation decomposition:
$\rho_{\mathbf{u}_1 \Vert \mathbf{v}_1, \mathbf{u}_2 \Vert \mathbf{v}_2}(\tau) =
\rho_{\mathbf{u}_1, \mathbf{u}_2}(\tau) + \rho_{\mathbf{v}_1, \mathbf{v}_2}(\tau) +
\rho_{\mathbf{u}_1, \mathbf{v}_2}(\tau - M) + \rho_{\mathbf{v}_1, \mathbf{u}_2}(\tau + M)$. -/
theorem aperiodicCrossCorr_seqAppend_same {M : ℕ}
    (u₁ v₁ u₂ v₂ : Fin M → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (seqAppend u₁ v₁) (seqAppend u₂ v₂) τ =
      aperiodicCrossCorr u₁ u₂ τ + aperiodicCrossCorr v₁ v₂ τ +
        aperiodicCrossCorr u₁ v₂ (τ - (M : ℤ)) +
        aperiodicCrossCorr v₁ u₂ (τ + (M : ℤ)) := by
  simp only [aperiodicCrossCorr_eq_sum_ite]
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, seqAppend_castAdd,
    seqAppend_natAdd, Finset.sum_add_distrib]
  have h12 :
      (∑ i : Fin M, ∑ j : Fin M,
        if ((M + j.val : ℕ) : ℤ) - (i.val : ℤ) = τ then u₁ i * star (v₂ j) else 0) =
      ∑ i : Fin M, ∑ j : Fin M,
        if (j.val : ℤ) - (i.val : ℤ) = τ - (M : ℤ) then u₁ i * star (v₂ j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : ((M + j.val : ℕ) : ℤ) - (i.val : ℤ) = τ ↔
        (j.val : ℤ) - (i.val : ℤ) = τ - (M : ℤ) := by
      push_cast; omega
    simp only [hiff]
  have h21 :
      (∑ i : Fin M, ∑ j : Fin M,
        if (j.val : ℤ) - ((M + i.val : ℕ) : ℤ) = τ then v₁ i * star (u₂ j) else 0) =
      ∑ i : Fin M, ∑ j : Fin M,
        if (j.val : ℤ) - (i.val : ℤ) = τ + (M : ℤ) then v₁ i * star (u₂ j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (j.val : ℤ) - ((M + i.val : ℕ) : ℤ) = τ ↔
        (j.val : ℤ) - (i.val : ℤ) = τ + (M : ℤ) := by
      push_cast; omega
    simp only [hiff]
  have h22 :
      (∑ i : Fin M, ∑ j : Fin M,
        if ((M + j.val : ℕ) : ℤ) - ((M + i.val : ℕ) : ℤ) = τ then v₁ i * star (v₂ j) else 0) =
      ∑ i : Fin M, ∑ j : Fin M,
        if (j.val : ℤ) - (i.val : ℤ) = τ then v₁ i * star (v₂ j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : ((M + j.val : ℕ) : ℤ) - ((M + i.val : ℕ) : ℤ) = τ ↔
        (j.val : ℤ) - (i.val : ℤ) = τ := by
      push_cast; omega
    simp only [hiff]
  rw [h12, h21, h22]
  ring

/-- Equal-length concatenation autocorrelation formula. -/
theorem aperiodicAutoCorr_seqAppend_same {M : ℕ} (u v : Fin M → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (seqAppend u v) τ =
      aperiodicAutoCorr u τ + aperiodicAutoCorr v τ +
        aperiodicCrossCorr u v (τ - (M : ℤ)) +
        aperiodicCrossCorr v u (τ + (M : ℤ)) := by
  simp only [aperiodicAutoCorr_apply]
  exact aperiodicCrossCorr_seqAppend_same u v u v τ

/-- Conjugate-reversal cross-correlation symmetry:
$\rho_{\mathbf{u}, \tilde{\mathbf{v}}}(\sigma) = \rho_{\mathbf{v}, \tilde{\mathbf{u}}}(\sigma)$. -/
theorem aperiodicCrossCorr_conjRev_right {M : ℕ} (u v : Fin M → ℂ) (σ : ℤ) :
    aperiodicCrossCorr u (conjRev v) σ = aperiodicCrossCorr v (conjRev u) σ := by
  simp only [aperiodicCrossCorr_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_bij (fun j _ ↦ Fin.rev j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun i _ ↦ ⟨Fin.rev i, Finset.mem_univ _, Fin.rev_rev i⟩) (fun j _ ↦ ?_)
  refine Finset.sum_bij (fun i _ ↦ Fin.rev i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k _ ↦ ⟨Fin.rev k, Finset.mem_univ _, Fin.rev_rev k⟩) (fun i _ ↦ ?_)
  have hiff : (j.val : ℤ) - (i.val : ℤ) = σ ↔
      ((Fin.rev i).val : ℤ) - ((Fin.rev j).val : ℤ) = σ := by
    simp only [Fin.val_rev]
    omega
  have hterm : u i * star (conjRev v j) = v (Fin.rev j) * star (conjRev u (Fin.rev i)) := by
    simp only [conjRev_apply, star_star]
    have hfinI : (⟨M - 1 - (Fin.rev i).val, by omega⟩ : Fin M) = i := by
      ext; simp only [Fin.val_rev]; omega
    have hfinJ : (⟨M - 1 - j.val, by omega⟩ : Fin M) = Fin.rev j := by
      ext; simp only [Fin.val_rev]; omega
    rw [hfinI, hfinJ, mul_comm]
  simp only [hiff, hterm]

/-- Conjugate-reversal cross-correlation symmetry on the left:
$\rho_{\tilde{\mathbf{v}}, \mathbf{u}}(\sigma) = \rho_{\tilde{\mathbf{u}}, \mathbf{v}}(\sigma)$. -/
theorem aperiodicCrossCorr_conjRev_left {M : ℕ} (u v : Fin M → ℂ) (σ : ℤ) :
    aperiodicCrossCorr (conjRev v) u σ = aperiodicCrossCorr (conjRev u) v σ := by
  have h := aperiodicCrossCorr_conjRev_right (conjRev v) (conjRev u) σ
  simpa [conjRev_conjRev] using h

/-- Conjugate-reversal on both arguments flips the order:
$\rho_{\tilde{\mathbf{v}}, \tilde{\mathbf{u}}}(\sigma) = \rho_{\mathbf{u}, \mathbf{v}}(\sigma)$. -/
theorem aperiodicCrossCorr_conjRev_both {M : ℕ} (u v : Fin M → ℂ) (σ : ℤ) :
    aperiodicCrossCorr (conjRev v) (conjRev u) σ = aperiodicCrossCorr u v σ := by
  have h := aperiodicCrossCorr_conjRev_right (conjRev v) u σ
  simpa [conjRev_conjRev] using h

/-- Interleaving operator sending $(\mathbf{c}, \mathbf{d}) \in \mathbb{C}^K \times \mathbb{C}^K$
to the length-$2K$ sequence $[c_0, d_0, c_1, d_1, \dots, c_{K-1}, d_{K-1}]$. -/
def seqInterleave {K : ℕ} (c d : Fin K → ℂ) : Fin (2 * K) → ℂ :=
  fun i ↦ if i.val % 2 = 0 then c ⟨i.val / 2, by omega⟩ else d ⟨i.val / 2, by omega⟩

/-- Evaluation of `seqInterleave` at an even index $2k$. -/
@[simp]
theorem seqInterleave_even {K : ℕ} (c d : Fin K → ℂ) (k : Fin K) :
    seqInterleave c d ⟨2 * k.val, by omega⟩ = c k := by
  change (if (2 * k.val) % 2 = 0 then c ⟨(2 * k.val) / 2, _⟩ else d _) = c k
  have hmod : (2 * k.val) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte]
  congr 1
  ext
  dsimp
  omega

/-- Evaluation of `seqInterleave` at an odd index $2k + 1$. -/
@[simp]
theorem seqInterleave_odd {K : ℕ} (c d : Fin K → ℂ) (k : Fin K) :
    seqInterleave c d ⟨2 * k.val + 1, by omega⟩ = d k := by
  change (if (2 * k.val + 1) % 2 = 0 then c _ else d ⟨(2 * k.val + 1) / 2, _⟩) = d k
  have hmod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
  simp only [hmod, ↓reduceIte]
  congr 1
  ext
  dsimp
  omega

/-- Interleaving preserves unimodularity. -/
theorem isConstantUnitNorm_seqInterleave {K : ℕ} {c d : Fin K → ℂ}
    (hc : IsConstantUnitNorm c) (hd : IsConstantUnitNorm d) :
    IsConstantUnitNorm (seqInterleave c d) := by
  intro i
  change ‖if i.val % 2 = 0 then c ⟨i.val / 2, by omega⟩ else d ⟨i.val / 2, by omega⟩‖ = 1
  split_ifs
  · exact hc ⟨i.val / 2, by omega⟩
  · exact hd ⟨i.val / 2, by omega⟩

/-- Interleaving preserves $q$-ary sequence membership for $q \ge 1$. -/
theorem isQarySequence_seqInterleave {q K : ℕ} (hq : 1 ≤ q) {c d : Fin K → ℂ}
    (hc : IsQarySequence q K c) (hd : IsQarySequence q K d) :
    IsQarySequence q (2 * K) (seqInterleave c d) := by
  rw [isQarySequence_iff_pow_eq_one hq] at hc hd ⊢
  intro i
  change (if i.val % 2 = 0 then c ⟨i.val / 2, by omega⟩ else d ⟨i.val / 2, by omega⟩) ^ q = 1
  split_ifs
  · exact hc ⟨i.val / 2, by omega⟩
  · exact hd ⟨i.val / 2, by omega⟩

/-- Split a sum over `Fin (2 * K)` into even indices $2k$ and odd indices $2k + 1$. -/
private theorem sum_fin_two_mul {K : ℕ} (f : Fin (2 * K) → ℂ) :
    (∑ i : Fin (2 * K), f i) =
      (∑ k : Fin K, f ⟨2 * k.val, by omega⟩) + (∑ k : Fin K, f ⟨2 * k.val + 1, by omega⟩) := by
  let e : Fin K ⊕ Fin K ≃ Fin (2 * K) :=
    { toFun := fun s ↦ match s with
        | Sum.inl k => ⟨2 * k.val, by omega⟩
        | Sum.inr k => ⟨2 * k.val + 1, by omega⟩
      invFun := fun i ↦ if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
        else Sum.inr ⟨i.val / 2, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl k =>
          have h : (2 * k.val) % 2 = 0 := by omega
          simp only [h, ↓reduceIte]
          congr 1; ext; dsimp; omega
        | inr k =>
          have h : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
          simp only [h, ↓reduceIte]
          congr 1; ext; dsimp; omega
      right_inv := fun i ↦ by
        by_cases h : i.val % 2 = 0
        · simp only [h, ↓reduceIte]; ext; dsimp; omega
        · simp only [h, ↓reduceIte]; ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

/-- Autocorrelation sum identity for the interleaved pair
$(\mathbf{c} \otimes \mathbf{d}, \mathbf{c} \otimes (-\mathbf{d}))$:
it vanishes at every odd shift $\tau$, and equals
$2 (\rho_{\mathbf{c}}(\tau / 2) + \rho_{\mathbf{d}}(\tau / 2))$ at every even shift $\tau$. -/
theorem aperiodicAutoCorr_seqInterleave_add {K : ℕ} (c d : Fin K → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (seqInterleave c d) τ +
      aperiodicAutoCorr (seqInterleave c (fun k ↦ -d k)) τ =
    if τ % 2 = 0 then
      2 * (aperiodicAutoCorr c (τ / 2) + aperiodicAutoCorr d (τ / 2))
    else 0 := by
  simp only [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite]
  rw [← Finset.sum_add_distrib]
  have hcombine :
      (∑ i : Fin (2 * K),
        ((∑ j : Fin (2 * K),
          if (j.val : ℤ) - (i.val : ℤ) = τ then
            seqInterleave c d i * star (seqInterleave c d j) else 0) +
        (∑ j : Fin (2 * K),
          if (j.val : ℤ) - (i.val : ℤ) = τ then
            seqInterleave c (fun k ↦ -d k) i * star (seqInterleave c (fun k ↦ -d k) j) else 0))) =
      ∑ i : Fin (2 * K), ∑ j : Fin (2 * K),
        if (j.val : ℤ) - (i.val : ℤ) = τ then
          seqInterleave c d i * star (seqInterleave c d j) +
            seqInterleave c (fun k ↦ -d k) i * star (seqInterleave c (fun k ↦ -d k) j)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hcombine, sum_fin_two_mul]
  simp only [sum_fin_two_mul, seqInterleave_even, seqInterleave_odd, star_neg, mul_neg, neg_mul,
    neg_neg, add_neg_cancel, ite_self, Finset.sum_const_zero, add_zero, zero_add, ← two_mul]
  split_ifs with heven
  · have hev : ∀ k l : Fin K,
        (((2 * l.val : ℕ) : ℤ) - ((2 * k.val : ℕ) : ℤ) = τ ↔
          (l.val : ℤ) - (k.val : ℤ) = τ / 2) := by
      intro k l; push_cast; omega
    have hodd : ∀ k l : Fin K,
        (((2 * l.val + 1 : ℕ) : ℤ) - ((2 * k.val + 1 : ℕ) : ℤ) = τ ↔
          (l.val : ℤ) - (k.val : ℤ) = τ / 2) := by
      intro k l; push_cast; omega
    have h1 :
        (∑ k : Fin K, ∑ l : Fin K,
          if ((2 * l.val : ℕ) : ℤ) - ((2 * k.val : ℕ) : ℤ) = τ then 2 * (c k * star (c l))
          else 0) =
        2 * ∑ k : Fin K, ∑ l : Fin K,
          if (l.val : ℤ) - (k.val : ℤ) = τ / 2 then c k * star (c l) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [hev k l, mul_ite, mul_zero]
    have h2 :
        (∑ k : Fin K, ∑ l : Fin K,
          if ((2 * l.val + 1 : ℕ) : ℤ) - ((2 * k.val + 1 : ℕ) : ℤ) = τ then
            2 * (d k * star (d l))
          else 0) =
        2 * ∑ k : Fin K, ∑ l : Fin K,
          if (l.val : ℤ) - (k.val : ℤ) = τ / 2 then d k * star (d l) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [hodd k l, mul_ite, mul_zero]
    rw [h1, h2, ← mul_add]
  · have hno1 : ∀ k l : Fin K, ¬ (((2 * l.val : ℕ) : ℤ) - ((2 * k.val : ℕ) : ℤ) = τ) := by
      intro k l; push_cast; omega
    have hno2 : ∀ k l : Fin K,
        ¬ (((2 * l.val + 1 : ℕ) : ℤ) - ((2 * k.val + 1 : ℕ) : ℤ) = τ) := by
      intro k l; push_cast; omega
    simp only [hno1, hno2, ↓reduceIte, Finset.sum_const_zero, add_zero]

end SequenceOperators

/-! ### Family 1: Binary Length-$2^n$ Golay Complementary Pairs -/

section BinaryGCPFamily

/-- Standard Golay doubling step: if $(\mathbf{u}, \mathbf{v})$ is a length-$M$ 1D-GCP, then
$(\mathbf{u} \Vert \mathbf{v}, \mathbf{u} \Vert (-\mathbf{v}))$ is a length-$2M$ 1D-GCP. -/
theorem isGolayComplementaryPair_double {M : ℕ} {u v : Fin M → ℂ}
    (huv : IsGolayComplementaryPair u v) :
    IsGolayComplementaryPair (seqAppend u v) (seqAppend u (fun j ↦ -v j)) := by
  intro τ hτ
  rw [aperiodicAutoCorr_seqAppend_same, aperiodicAutoCorr_seqAppend_same,
    aperiodicAutoCorr_neg_seq, aperiodicCrossCorr_neg_right, aperiodicCrossCorr_neg_left]
  have hzero := huv τ hτ
  linear_combination 2 * hzero

/-- Parametric infinite family of binary ($2$-phase) 1D-GCPs of every power-of-two length $2^n$. -/
theorem exists_binary_golayComplementaryPair_two_pow (n : ℕ) :
    ∃ x y : Fin (2 ^ n) → ℂ,
      IsQarySequence 2 (2 ^ n) x ∧ IsQarySequence 2 (2 ^ n) y ∧
        IsGolayComplementaryPair x y := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_⟩
    · rw [isQarySequence_two_iff_pm_one]; intro _; left; rfl
    · rw [isQarySequence_two_iff_pm_one]; intro _; left; rfl
    · intro τ hτ
      have hge : ((2 ^ 0 : ℕ) : ℤ) ≤ |τ| := by
        have hpos : (1 : ℤ) ≤ |τ| := Int.one_le_abs hτ
        simpa using hpos
      rw [aperiodicAutoCorr_apply,
        aperiodicCrossCorr_eq_zero_of_abs_le _ _ hge, add_zero]
  | succ k ih =>
    rcases ih with ⟨u, v, hu, hv, huv⟩
    have hlen : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    refine ⟨seqReindex hlen (seqAppend u v),
      seqReindex hlen (seqAppend u (fun j ↦ -v j)),
      isQarySequence_seqReindex hlen (isQarySequence_seqAppend (by omega) hu hv),
      isQarySequence_seqReindex hlen
        (isQarySequence_seqAppend (by omega) hu (isQarySequence_two_neg hv)), ?_⟩
    intro τ hτ
    rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex]
    exact isGolayComplementaryPair_double huv τ hτ

end BinaryGCPFamily

/-! ### Family 2: Liu–Parampalli–Guan [9, Th. 3] Parametric Seed ZCPs (Proposition 1) -/

section LiuParampalliGuanFamily

/-- Three-block concatenation autocorrelation formula for blocks of equal length $M$:
$(\mathbf{x}_1 \Vert \mathbf{x}_2) \Vert \mathbf{x}_3$. -/
private theorem aperiodicAutoCorr_threeBlock {M : ℕ} (x₁ x₂ x₃ : Fin M → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (seqAppend (seqAppend x₁ x₂) x₃) τ =
      aperiodicAutoCorr x₁ τ + aperiodicAutoCorr x₂ τ + aperiodicAutoCorr x₃ τ +
      aperiodicCrossCorr x₁ x₂ (τ - (M : ℤ)) + aperiodicCrossCorr x₂ x₃ (τ - (M : ℤ)) +
      aperiodicCrossCorr x₂ x₁ (τ + (M : ℤ)) + aperiodicCrossCorr x₃ x₂ (τ + (M : ℤ)) +
      aperiodicCrossCorr x₁ x₃ (τ - 2 * (M : ℤ)) +
      aperiodicCrossCorr x₃ x₁ (τ + 2 * (M : ℤ)) := by
  simp only [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite]
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, seqAppend_castAdd,
    seqAppend_natAdd, Finset.sum_add_distrib]
  have hrew : ∀ (c : ℤ) (p q : Fin M → ℂ) (a b : ℕ),
      ((b : ℤ) - (a : ℤ) = c) →
      (∑ i : Fin M, ∑ j : Fin M,
        if ((b + j.val : ℕ) : ℤ) - ((a + i.val : ℕ) : ℤ) = τ then p i * star (q j) else 0) =
      ∑ i : Fin M, ∑ j : Fin M,
        if (j.val : ℤ) - (i.val : ℤ) = τ - c then p i * star (q j) else 0 := by
    intro c p q a b hab
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : ((b + j.val : ℕ) : ℤ) - ((a + i.val : ℕ) : ℤ) = τ ↔
        (j.val : ℤ) - (i.val : ℤ) = τ - c := by
      push_cast; omega
    simp only [hiff]
  have h12 := hrew (M : ℤ) x₁ x₂ 0 M (by omega)
  have h13 := hrew (2 * (M : ℤ)) x₁ x₃ 0 (M + M) (by push_cast; omega)
  have h21 := hrew (-(M : ℤ)) x₂ x₁ M 0 (by omega)
  have h22 := hrew 0 x₂ x₂ M M (by omega)
  have h23 := hrew (M : ℤ) x₂ x₃ M (M + M) (by push_cast; omega)
  have h31 := hrew (-(2 * (M : ℤ))) x₃ x₁ (M + M) 0 (by push_cast; omega)
  have h32 := hrew (-(M : ℤ)) x₃ x₂ (M + M) M (by push_cast; omega)
  have h33 := hrew 0 x₃ x₃ (M + M) (M + M) (by push_cast; omega)
  simp only [zero_add, sub_zero, sub_neg_eq_add] at h12 h13 h21 h22 h23 h31 h32 h33
  rw [h12, h13, h21, h22, h23, h31, h32, h33]
  ring

/-- Liu–Parampalli–Guan [9, Th. 3] construction from any length-$2^n$ unimodular
1D-GCP $(\mathbf{u}, \mathbf{v})$: setting
$\mathbf{a} = \mathbf{u} \Vert \tilde{\mathbf{v}} \Vert \mathbf{u}$ and
$\mathbf{b} = \mathbf{v} \Vert (-\tilde{\mathbf{u}}) \Vert \mathbf{v}$ yields a
$(2^{n+1} + 2^n, 2^{n+1})$-ZCP satisfying `IsLiuParampalliGuanZCP n`. -/
theorem isLiuParampalliGuanZCP_of_gcp {n : ℕ} {u v : Fin (2 ^ n) → ℂ}
    (hu : IsConstantUnitNorm u) (hv : IsConstantUnitNorm v)
    (huv : IsGolayComplementaryPair u v) :
    have hlen : (2 ^ n + 2 ^ n) + 2 ^ n = 2 ^ (n + 1) + 2 ^ n := by ring
    IsLiuParampalliGuanZCP n
      (seqReindex hlen (seqAppend (seqAppend u (conjRev v)) u))
      (seqReindex hlen (seqAppend (seqAppend v (fun j ↦ -conjRev u j)) v)) := by
  intro hlen
  have hcu : IsConstantUnitNorm (conjRev u) := isConstantUnitNorm_conjRev hu
  have hcv : IsConstantUnitNorm (conjRev v) := isConstantUnitNorm_conjRev hv
  have hnegcu : IsConstantUnitNorm (fun j ↦ -conjRev u j) := fun j ↦ by
    rw [norm_neg]
    exact hcu j
  have hsum : ∀ τ : ℤ,
      aperiodicAutoCorr (seqAppend (seqAppend u (conjRev v)) u) τ +
        aperiodicAutoCorr (seqAppend (seqAppend v (fun j ↦ -conjRev u j)) v) τ =
      3 * (aperiodicAutoCorr u τ + aperiodicAutoCorr v τ) +
        (aperiodicAutoCorr u (τ - 2 * ((2 ^ n : ℕ) : ℤ)) +
          aperiodicAutoCorr v (τ - 2 * ((2 ^ n : ℕ) : ℤ))) +
        (aperiodicAutoCorr u (τ + 2 * ((2 ^ n : ℕ) : ℤ)) +
          aperiodicAutoCorr v (τ + 2 * ((2 ^ n : ℕ) : ℤ))) := by
    intro τ
    rw [aperiodicAutoCorr_threeBlock, aperiodicAutoCorr_threeBlock,
      aperiodicAutoCorr_neg_seq, aperiodicAutoCorr_conjRev, aperiodicAutoCorr_conjRev,
      aperiodicCrossCorr_neg_right, aperiodicCrossCorr_neg_right,
      aperiodicCrossCorr_neg_left, aperiodicCrossCorr_neg_left,
      aperiodicCrossCorr_conjRev_right u v, aperiodicCrossCorr_conjRev_right u v,
      aperiodicCrossCorr_conjRev_left u v, aperiodicCrossCorr_conjRev_left u v]
    simp only [aperiodicAutoCorr_apply]
    ring
  have h2n_pos : 0 < ((2 ^ n : ℕ) : ℤ) := by positivity
  have h21 : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 * ((2 ^ n : ℕ) : ℤ) := by push_cast; ring
  rw [isLiuParampalliGuanZCP_iff]
  refine ⟨isConstantUnitNorm_seqReindex hlen (isConstantUnitNorm_seqAppend
      (isConstantUnitNorm_seqAppend hu hcv) hu),
    isConstantUnitNorm_seqReindex hlen (isConstantUnitNorm_seqAppend
      (isConstantUnitNorm_seqAppend hv hnegcu) hv), ?_, ?_, ?_⟩
  · rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex, hsum,
      hu.aperiodicAutoCorr_zero, hv.aperiodicAutoCorr_zero,
      huv (0 - 2 * ((2 ^ n : ℕ) : ℤ)) (by omega),
      huv (0 + 2 * ((2 ^ n : ℕ) : ℤ)) (by omega)]
    push_cast
    ring
  · intro τ hτ
    rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex, hsum]
    left
    have hcases : τ = 2 * ((2 ^ n : ℕ) : ℤ) ∨ τ = -(2 * ((2 ^ n : ℕ) : ℤ)) := by
      rw [h21] at hτ
      exact abs_eq (by omega) |>.mp hτ
    rcases hcases with rfl | rfl
    · rw [huv (2 * ((2 ^ n : ℕ) : ℤ)) (by omega), sub_self,
        hu.aperiodicAutoCorr_zero, hv.aperiodicAutoCorr_zero,
        huv (2 * ((2 ^ n : ℕ) : ℤ) + 2 * ((2 ^ n : ℕ) : ℤ)) (by omega)]
      push_cast
      ring
    · rw [huv (-(2 * ((2 ^ n : ℕ) : ℤ))) (by omega), neg_add_cancel,
        hu.aperiodicAutoCorr_zero, hv.aperiodicAutoCorr_zero,
        huv (-(2 * ((2 ^ n : ℕ) : ℤ)) - 2 * ((2 ^ n : ℕ) : ℤ)) (by omega)]
      push_cast
      ring
  · intro τ h0 hne
    rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex, hsum, huv τ h0]
    have hsub : τ - 2 * ((2 ^ n : ℕ) : ℤ) ≠ 0 := by
      intro h; apply hne; rw [h21]; have : τ = 2 * ((2 ^ n : ℕ) : ℤ) := by omega
      rw [this, abs_of_pos (by omega)]
    have hadd : τ + 2 * ((2 ^ n : ℕ) : ℤ) ≠ 0 := by
      intro h; apply hne; rw [h21]; have : τ = -(2 * ((2 ^ n : ℕ) : ℤ)) := by omega
      rw [this, abs_neg, abs_of_pos (by omega)]
    rw [huv _ hsub, huv _ hadd]
    ring

/-- Parametric infinite-family existence for Proposition 1:
for every $n \in \mathbb{N}$, there exists a binary ($2$-phase) $(2^{n+1}+2^n, 2^{n+1})$-ZCP
satisfying `IsLiuParampalliGuanZCP n`. -/
theorem exists_isLiuParampalliGuanZCP (n : ℕ) :
    ∃ a b : Fin (2 ^ (n + 1) + 2 ^ n) → ℂ,
      IsQarySequence 2 (2 ^ (n + 1) + 2 ^ n) a ∧
        IsQarySequence 2 (2 ^ (n + 1) + 2 ^ n) b ∧
        IsLiuParampalliGuanZCP n a b := by
  rcases exists_binary_golayComplementaryPair_two_pow n with ⟨u, v, hu, hv, huv⟩
  have hlen : (2 ^ n + 2 ^ n) + 2 ^ n = 2 ^ (n + 1) + 2 ^ n := by ring
  have hcu : IsQarySequence 2 (2 ^ n) (conjRev u) := isQarySequence_conjRev (by omega) hu
  have hcv : IsQarySequence 2 (2 ^ n) (conjRev v) := isQarySequence_conjRev (by omega) hv
  refine ⟨seqReindex hlen (seqAppend (seqAppend u (conjRev v)) u),
    seqReindex hlen (seqAppend (seqAppend v (fun j ↦ -conjRev u j)) v),
    isQarySequence_seqReindex hlen (isQarySequence_seqAppend (by omega)
      (isQarySequence_seqAppend (by omega) hu hcv) hu),
    isQarySequence_seqReindex hlen (isQarySequence_seqAppend (by omega)
      (isQarySequence_seqAppend (by omega) hv (isQarySequence_two_neg hcu)) hv),
    isLiuParampalliGuanZCP_of_gcp hu.isConstantUnitNorm hv.isConstantUnitNorm huv⟩

/-- Unconditional parametric instantiation of Theorem 1 and Proposition 1: for all $n, k \in
\mathbb{N}$ and all $(f_0, \Delta f)$, there exist four binary $(2^{n+1}+2^n) \times 2^k$ arrays
forming a 2D-ZCAQ with 2D-ZCZ width $2^{n+1} \times 2^k$ whose every column has PMEPR
$\le 2 + 4/3$. -/
theorem exists_prop_pmepr_3_33_zcaq (n k : ℕ) (f₀ df : ℝ) :
    ∃ X₁ X₂ X₃ X₄ : Matrix (Fin (2 ^ (n + 1) + 2 ^ n)) (Fin (2 ^ k)) ℂ,
      Is2DZCAQ (2 ^ (n + 1) + 2 ^ n) (2 ^ k) (2 ^ (n + 1)) (2 ^ k) X₁ X₂ X₃ X₄ ∧
      (∀ j : Fin (2 ^ k),
        pmepr f₀ df (colSeq X₁ j) ≤ 2 + 4 / 3 ∧
        pmepr f₀ df (colSeq X₂ j) ≤ 2 + 4 / 3 ∧
        pmepr f₀ df (colSeq X₃ j) ≤ 2 + 4 / 3 ∧
        pmepr f₀ df (colSeq X₄ j) ≤ 2 + 4 / 3) := by
  rcases exists_isLiuParampalliGuanZCP n with ⟨a, b, _, _, hab⟩
  rcases exists_binary_golayComplementaryPair_two_pow k with ⟨x, y, hx, hy, hxy⟩
  have hxu := hx.isConstantUnitNorm
  have hyu := hy.isConstantUnitNorm
  have hab' := (isLiuParampalliGuanZCP_iff n a b).mp hab
  refine ⟨constructedArray1 a x, constructedArray2 b y,
    constructedArray3 a y, constructedArray4 b x,
    theore_2_2D_ZCAQ (Nat.le_add_right _ _) hxu hyu hab'.1 hab'.2.1 hxy hab.isZCP,
    fun j ↦ prop_pmepr_3_33 f₀ df hxu hyu hab j⟩

end LiuParampalliGuanFamily

/-! ### Family 3: Adhikary–Majhi–Liu–Guan [14] Parametric Seed ZCPs (Proposition 2) -/

section AdhikaryEtAlFamily

/-- Border a length-$K$ sequence $\mathbf{w}$ by scalar endpoints $\alpha, \beta \in \mathbb{C}$,
producing $[\alpha] \Vert \mathbf{w} \Vert [\beta]$ of length $K + 2$. -/
private def seqBorder {K : ℕ} (α : ℂ) (w : Fin K → ℂ) (β : ℂ) : Fin (K + 2) → ℂ :=
  fun i ↦
    if h0 : i.val = 0 then α
    else if h : i.val ≤ K then w ⟨i.val - 1, by omega⟩
    else β

/-- Evaluation of `seqBorder` at index $0$. -/
private theorem seqBorder_zero {K : ℕ} (α : ℂ) (w : Fin K → ℂ) (β : ℂ) :
    seqBorder α w β ⟨0, by omega⟩ = α := by
  simp only [seqBorder, ↓reduceDIte]

/-- Evaluation of `seqBorder` at an interior index $k + 1$ ($k < K$). -/
private theorem seqBorder_succ {K : ℕ} (α : ℂ) (w : Fin K → ℂ) (β : ℂ) (k : Fin K) :
    seqBorder α w β ⟨k.val + 1, by omega⟩ = w k := by
  have h1 : ¬ (k.val + 1 = 0) := by omega
  have h2 : k.val + 1 ≤ K := by omega
  simp only [seqBorder, h1, h2, ↓reduceDIte]
  congr 1

/-- Evaluation of `seqBorder` at the last index $K + 1$. -/
private theorem seqBorder_last {K : ℕ} (α : ℂ) (w : Fin K → ℂ) (β : ℂ) :
    seqBorder α w β ⟨K + 1, by omega⟩ = β := by
  have h1 : ¬ (K + 1 = 0) := by omega
  have h2 : ¬ (K + 1 ≤ K) := by omega
  simp only [seqBorder, h1, h2, ↓reduceDIte]

/-- Bordering preserves binary ($2$-phase) sequences when $\alpha, \beta \in \{\pm 1\}$. -/
private theorem isQarySequence_two_seqBorder {K : ℕ} {α β : ℂ} {w : Fin K → ℂ}
    (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) (hw : IsQarySequence 2 K w) :
    IsQarySequence 2 (K + 2) (seqBorder α w β) := by
  rw [isQarySequence_two_iff_pm_one] at hw ⊢
  intro i
  simp only [seqBorder]
  split_ifs with h0 hk
  · exact hα
  · exact hw ⟨i.val - 1, by omega⟩
  · exact hβ

/-- Sum split on `Fin (K + 2)` into index $0$, interior indices $k + 1$, and last index $K + 1$. -/
private theorem sum_fin_add_two {K : ℕ} (f : Fin (K + 2) → ℂ) :
    (∑ i : Fin (K + 2), f i) =
      f ⟨0, by omega⟩ + (∑ k : Fin K, f ⟨k.val + 1, by omega⟩) + f ⟨K + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : Fin.castSucc (0 : Fin (K + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
  have hlast : Fin.last (K + 1) = ⟨K + 1, by omega⟩ := Fin.ext rfl
  have hmid :
      (∑ k : Fin K, f (Fin.castSucc k.succ)) = ∑ k : Fin K, f ⟨k.val + 1, by omega⟩ :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1
  rw [h0, hlast, hmid]

/-- 1D-AACF of a bordered sequence $[\alpha] \Vert \mathbf{w} \Vert [\beta]$ at positive shift
$1 \le \tau \le K$:
$\rho(\tau) = \rho_{\mathbf{w}}(\tau) + \alpha \overline{w_{\tau - 1}} +
w_{K - \tau} \overline{\beta}$. -/
private theorem aperiodicAutoCorr_seqBorder_inner {K : ℕ} (α : ℂ) (w : Fin K → ℂ) (β : ℂ)
    {τ : ℕ} (h1 : 1 ≤ τ) (hK : τ ≤ K) :
    aperiodicAutoCorr (seqBorder α w β) (τ : ℤ) =
      aperiodicAutoCorr w (τ : ℤ) +
        α * star (w ⟨τ - 1, by omega⟩) +
        w ⟨K - τ, by omega⟩ * star β := by
  simp only [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite]
  rw [sum_fin_add_two]
  simp only [sum_fin_add_two, seqBorder_zero, seqBorder_succ, seqBorder_last]
  have h00 : ¬ ((0 : ℤ) - (0 : ℤ) = (τ : ℤ)) := by omega
  have h0L : ¬ (((K + 1 : ℕ) : ℤ) - (0 : ℤ) = (τ : ℤ)) := by omega
  have hL0 : ¬ ((0 : ℤ) - ((K + 1 : ℕ) : ℤ) = (τ : ℤ)) := by omega
  have hLL : ¬ (((K + 1 : ℕ) : ℤ) - ((K + 1 : ℕ) : ℤ) = (τ : ℤ)) := by omega
  have h0mid :
      (∑ k : Fin K,
        if ((k.val + 1 : ℕ) : ℤ) - (0 : ℤ) = (τ : ℤ) then α * star (w k) else 0) =
      α * star (w ⟨τ - 1, by omega⟩) := by
    rw [Finset.sum_eq_single ⟨τ - 1, by omega⟩]
    · have heq : (((τ - 1) + 1 : ℕ) : ℤ) - (0 : ℤ) = (τ : ℤ) := by omega
      simp only [heq, ↓reduceIte]
    · intro k _ hne
      have hne' : ¬ (((k.val + 1 : ℕ) : ℤ) - (0 : ℤ) = (τ : ℤ)) := by
        intro h; apply hne; ext; dsimp; omega
      simp only [hne', ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmid0 : ∀ k : Fin K, ¬ ((0 : ℤ) - ((k.val + 1 : ℕ) : ℤ) = (τ : ℤ)) := by
    intro k; omega
  have hLmid : ∀ k : Fin K,
      ¬ (((k.val + 1 : ℕ) : ℤ) - ((K + 1 : ℕ) : ℤ) = (τ : ℤ)) := by
    intro k; omega
  have hmidL :
      (∑ k : Fin K,
        if ((K + 1 : ℕ) : ℤ) - ((k.val + 1 : ℕ) : ℤ) = (τ : ℤ) then w k * star β else 0) =
      w ⟨K - τ, by omega⟩ * star β := by
    rw [Finset.sum_eq_single ⟨K - τ, by omega⟩]
    · have heq : ((K + 1 : ℕ) : ℤ) - (((K - τ) + 1 : ℕ) : ℤ) = (τ : ℤ) := by omega
      simp only [heq, ↓reduceIte]
    · intro k _ hne
      have hne' : ¬ (((K + 1 : ℕ) : ℤ) - ((k.val + 1 : ℕ) : ℤ) = (τ : ℤ)) := by
        intro h; apply hne; ext; dsimp; omega
      simp only [hne', ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmidmid :
      (∑ k : Fin K, ∑ l : Fin K,
        if ((l.val + 1 : ℕ) : ℤ) - ((k.val + 1 : ℕ) : ℤ) = (τ : ℤ) then w k * star (w l)
        else 0) =
      ∑ k : Fin K, ∑ l : Fin K,
        if (l.val : ℤ) - (k.val : ℤ) = (τ : ℤ) then w k * star (w l) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hiff : ((l.val + 1 : ℕ) : ℤ) - ((k.val + 1 : ℕ) : ℤ) = (τ : ℤ) ↔
        (l.val : ℤ) - (k.val : ℤ) = (τ : ℤ) := by
      push_cast; omega
    simp only [hiff]
  simp only [Nat.cast_zero, h00, h0L, hL0, hLL, hmid0, hLmid, ↓reduceIte, zero_add, add_zero,
    Finset.sum_add_distrib, Finset.sum_const_zero]
  rw [h0mid, hmidL, hmidmid]
  ring

/-- 1D-AACF of a bordered sequence $[\alpha] \Vert \mathbf{w} \Vert [\beta]$ at maximum shift
$\tau = K + 1$ equals $\alpha \overline{\beta}$. -/
private theorem aperiodicAutoCorr_seqBorder_max {K : ℕ} (α : ℂ) (w : Fin K → ℂ) (β : ℂ) :
    aperiodicAutoCorr (seqBorder α w β) ((K + 1 : ℕ) : ℤ) = α * star β := by
  simp only [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite]
  rw [sum_fin_add_two]
  simp only [sum_fin_add_two, seqBorder_zero, seqBorder_succ, seqBorder_last]
  have h00 : ¬ ((0 : ℤ) - (0 : ℤ) = ((K + 1 : ℕ) : ℤ)) := by omega
  have h0L : ((K + 1 : ℕ) : ℤ) - (0 : ℤ) = ((K + 1 : ℕ) : ℤ) := by omega
  have hL0 : ¬ ((0 : ℤ) - ((K + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ)) := by omega
  have hLL : ¬ (((K + 1 : ℕ) : ℤ) - ((K + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ)) := by omega
  have h0mid : ∀ k : Fin K, ¬ (((k.val + 1 : ℕ) : ℤ) - (0 : ℤ) = ((K + 1 : ℕ) : ℤ)) := by
    intro k; omega
  have hmid0 : ∀ k : Fin K, ¬ ((0 : ℤ) - ((k.val + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ)) := by
    intro k; omega
  have hmidL : ∀ k : Fin K,
      ¬ (((K + 1 : ℕ) : ℤ) - ((k.val + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ)) := by
    intro k; omega
  have hLmid : ∀ k : Fin K,
      ¬ (((k.val + 1 : ℕ) : ℤ) - ((K + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ)) := by
    intro k; omega
  have hmidmid : ∀ k l : Fin K,
      ¬ (((l.val + 1 : ℕ) : ℤ) - ((k.val + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ)) := by
    intro k l; omega
  simp only [Nat.cast_zero, h00, h0L, hL0, hLL, h0mid, hmid0, hmidL, hLmid, hmidmid, ↓reduceIte,
    Finset.sum_const_zero, add_zero, zero_add]

/-- From any length-$M$ 1D-GCP $(\mathbf{u}, \mathbf{v})$, the pair
$(\mathbf{u} \Vert \mathbf{v}, (-\tilde{\mathbf{v}}) \Vert \tilde{\mathbf{u}})$ is a length-$2M$
1D-GCP. -/
private theorem isGolayComplementaryPair_revMate {M : ℕ} {u v : Fin M → ℂ}
    (huv : IsGolayComplementaryPair u v) :
    IsGolayComplementaryPair (seqAppend u v) (seqAppend (fun j ↦ -conjRev v j) (conjRev u)) := by
  intro τ hτ
  rw [aperiodicAutoCorr_seqAppend_same, aperiodicAutoCorr_seqAppend_same,
    aperiodicAutoCorr_neg_seq, aperiodicAutoCorr_conjRev, aperiodicAutoCorr_conjRev,
    aperiodicCrossCorr_neg_left, aperiodicCrossCorr_neg_right,
    aperiodicCrossCorr_conjRev_both, aperiodicCrossCorr_conjRev_both]
  have hzero := huv τ hτ
  linear_combination 2 * hzero

/-- Adhikary–Majhi–Liu–Guan [14] (`2018AvikSPL`) parametric construction:
from any binary ($2$-phase) length-$M$ 1D-GCP $(\mathbf{u}, \mathbf{v})$, setting
$\mathbf{r} = \mathbf{u} \Vert \mathbf{v}$,
$\mathbf{s} = (-\tilde{\mathbf{v}}) \Vert \tilde{\mathbf{u}}$,
$\mathbf{p} = \mathbf{r} \Vert \mathbf{s}$, $\mathbf{q} = \mathbf{r} \Vert (-\mathbf{s})$, and
$\mathbf{a} = [-1] \Vert \mathbf{p} \Vert [-1]$,
$\mathbf{b} = [+1] \Vert \mathbf{q} \Vert [-1]$ produces a binary $(4M + 2, 3M + 1)$-ZCP
satisfying `IsAdhikaryEtAlZCP M`. -/
theorem exists_isAdhikaryEtAlZCP_of_binary_gcp {M : ℕ} {u v : Fin M → ℂ}
    (hu : IsQarySequence 2 M u) (hv : IsQarySequence 2 M v)
    (huv : IsGolayComplementaryPair u v) :
    ∃ a b : Fin (4 * M + 2) → ℂ,
      IsQarySequence 2 (4 * M + 2) a ∧
        IsQarySequence 2 (4 * M + 2) b ∧
        IsAdhikaryEtAlZCP M a b := by
  let r : Fin (M + M) → ℂ := seqAppend u v
  let s : Fin (M + M) → ℂ := seqAppend (fun j ↦ -conjRev v j) (conjRev u)
  have hrs : IsGolayComplementaryPair r s := isGolayComplementaryPair_revMate huv
  have hlen4 : (M + M) + (M + M) = 4 * M := by ring
  let p : Fin (4 * M) → ℂ := seqReindex hlen4 (seqAppend r s)
  let q : Fin (4 * M) → ℂ := seqReindex hlen4 (seqAppend r (fun j ↦ -s j))
  have hpq : IsGolayComplementaryPair p q := by
    intro τ hτ
    rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex]
    exact isGolayComplementaryPair_double hrs τ hτ
  have hcu : IsQarySequence 2 M (conjRev u) := isQarySequence_conjRev (by omega) hu
  have hcv : IsQarySequence 2 M (conjRev v) := isQarySequence_conjRev (by omega) hv
  have hr2 : IsQarySequence 2 (M + M) r := isQarySequence_seqAppend (by omega) hu hv
  have hs2 : IsQarySequence 2 (M + M) s :=
    isQarySequence_seqAppend (by omega) (isQarySequence_two_neg hcv) hcu
  have hp2 : IsQarySequence 2 (4 * M) p :=
    isQarySequence_seqReindex hlen4 (isQarySequence_seqAppend (by omega) hr2 hs2)
  have hq2 : IsQarySequence 2 (4 * M) q :=
    isQarySequence_seqReindex hlen4
      (isQarySequence_seqAppend (by omega) hr2 (isQarySequence_two_neg hs2))
  let a : Fin (4 * M + 2) → ℂ := seqBorder (-1) p (-1)
  let b : Fin (4 * M + 2) → ℂ := seqBorder 1 q (-1)
  have ha2 : IsQarySequence 2 (4 * M + 2) a :=
    isQarySequence_two_seqBorder (Or.inr rfl) (Or.inr rfl) hp2
  have hb2 : IsQarySequence 2 (4 * M + 2) b :=
    isQarySequence_two_seqBorder (Or.inl rfl) (Or.inr rfl) hq2
  have hp_eval : ∀ (k : Fin (4 * M)),
      p k = if h1 : k.val < M then u ⟨k.val, h1⟩
        else if h2 : k.val < 2 * M then v ⟨k.val - M, by omega⟩
        else if h3 : k.val < 3 * M then -v ⟨3 * M - 1 - k.val, by omega⟩
        else u ⟨4 * M - 1 - k.val, by omega⟩ := by
    intro k
    change (if h : k.val < M + M then r ⟨k.val, h⟩ else s ⟨k.val - (M + M), by omega⟩) = _
    by_cases h1 : k.val < M
    · have h12 : k.val < M + M := by omega
      simp only [h12, h1, ↓reduceDIte]
      change (if h : k.val < M then u ⟨k.val, h⟩ else v _) = _
      simp only [h1, ↓reduceDIte]
    · by_cases h2 : k.val < 2 * M
      · have h12 : k.val < M + M := by omega
        simp only [h12, h1, h2, ↓reduceDIte]
        change (if h : k.val < M then u ⟨k.val, h⟩ else v ⟨k.val - M, by omega⟩) = _
        simp only [h1, ↓reduceDIte]
      · have hnot12 : ¬ (k.val < M + M) := by omega
        simp only [hnot12, h1, h2, ↓reduceDIte]
        by_cases h3 : k.val < 3 * M
        · have hsub : k.val - (M + M) < M := by omega
          simp only [h3, ↓reduceDIte]
          change (if h : k.val - (M + M) < M then -conjRev v ⟨k.val - (M + M), h⟩ else _) = _
          simp only [hsub, ↓reduceDIte, conjRev_apply, star_eq_self_of_isQarySequence_two hv]
          congr 2; ext; dsimp; omega
        · have hsub : ¬ (k.val - (M + M) < M) := by omega
          simp only [h3, ↓reduceDIte]
          change (if h : k.val - (M + M) < M then _ else
            conjRev u ⟨k.val - (M + M) - M, by omega⟩) = _
          simp only [hsub, ↓reduceDIte, conjRev_apply, star_eq_self_of_isQarySequence_two hu]
          congr 1; ext; dsimp; omega
  have hq_eval : ∀ (k : Fin (4 * M)),
      q k = if h1 : k.val < M then u ⟨k.val, h1⟩
        else if h2 : k.val < 2 * M then v ⟨k.val - M, by omega⟩
        else if h3 : k.val < 3 * M then v ⟨3 * M - 1 - k.val, by omega⟩
        else -u ⟨4 * M - 1 - k.val, by omega⟩ := by
    intro k
    change (if h : k.val < M + M then r ⟨k.val, h⟩ else -s ⟨k.val - (M + M), by omega⟩) = _
    by_cases h1 : k.val < M
    · have h12 : k.val < M + M := by omega
      simp only [h12, h1, ↓reduceDIte]
      change (if h : k.val < M then u ⟨k.val, h⟩ else v _) = _
      simp only [h1, ↓reduceDIte]
    · by_cases h2 : k.val < 2 * M
      · have h12 : k.val < M + M := by omega
        simp only [h12, h1, h2, ↓reduceDIte]
        change (if h : k.val < M then u ⟨k.val, h⟩ else v ⟨k.val - M, by omega⟩) = _
        simp only [h1, ↓reduceDIte]
      · have hnot12 : ¬ (k.val < M + M) := by omega
        simp only [hnot12, h1, h2, ↓reduceDIte]
        by_cases h3 : k.val < 3 * M
        · have hsub : k.val - (M + M) < M := by omega
          simp only [h3, ↓reduceDIte]
          change -(if h : k.val - (M + M) < M then -conjRev v ⟨k.val - (M + M), h⟩ else _) = _
          simp only [hsub, ↓reduceDIte, neg_neg, conjRev_apply,
            star_eq_self_of_isQarySequence_two hv]
          congr 1; ext; dsimp; omega
        · have hsub : ¬ (k.val - (M + M) < M) := by omega
          simp only [h3, ↓reduceDIte]
          change -(if h : k.val - (M + M) < M then _ else
            conjRev u ⟨k.val - (M + M) - M, by omega⟩) = _
          simp only [hsub, ↓reduceDIte, conjRev_apply, star_eq_self_of_isQarySequence_two hu]
          congr 2; ext; dsimp; omega
  have hinner : ∀ (τ : ℕ) (_ : 1 ≤ τ) (_ : τ ≤ 4 * M),
      aperiodicAutoCorr a (τ : ℤ) + aperiodicAutoCorr b (τ : ℤ) =
        (q ⟨τ - 1, by omega⟩ - p ⟨τ - 1, by omega⟩) -
          (p ⟨4 * M - τ, by omega⟩ + q ⟨4 * M - τ, by omega⟩) := by
    intro τ h1 hle
    rw [aperiodicAutoCorr_seqBorder_inner (-1) p (-1) h1 hle,
      aperiodicAutoCorr_seqBorder_inner 1 q (-1) h1 hle,
      star_eq_self_of_isQarySequence_two hp2, star_eq_self_of_isQarySequence_two hq2]
    have hzero : aperiodicAutoCorr p (τ : ℤ) + aperiodicAutoCorr q (τ : ℤ) = 0 :=
      hpq (τ : ℤ) (by omega)
    have hsneg : star (-1 : ℂ) = -1 := by simp
    rw [hsneg]
    linear_combination hzero
  refine ⟨a, b, ha2, hb2, ?_⟩
  rw [isAdhikaryEtAlZCP_iff]
  refine ⟨ha2.isConstantUnitNorm, hb2.isConstantUnitNorm, ?_, ?_, ?_⟩
  · intro τ h0 hle
    lift τ to ℕ using (by omega)
    have h1 : 1 ≤ τ := by omega
    have hle4 : τ ≤ 4 * M := by omega
    rw [hinner τ h1 hle4, hp_eval, hq_eval, hp_eval, hq_eval]
    by_cases hA : τ - 1 < M
    · have hB1 : ¬ (4 * M - τ < M) := by omega
      have hB2 : ¬ (4 * M - τ < 2 * M) := by omega
      have hB3 : ¬ (4 * M - τ < 3 * M) := by omega
      simp only [hA, hB1, hB2, hB3, ↓reduceDIte]
      ring
    · by_cases hB : τ - 1 < 2 * M
      · have hC1 : ¬ (4 * M - τ < M) := by omega
        have hC2 : ¬ (4 * M - τ < 2 * M) := by omega
        have hC3 : 4 * M - τ < 3 * M := by omega
        simp only [hA, hB, hC1, hC2, hC3, ↓reduceDIte]
        ring
      · have hC : τ - 1 < 3 * M := by omega
        have hD1 : ¬ (4 * M - τ < M) := by omega
        have hD2 : 4 * M - τ < 2 * M := by omega
        simp only [hA, hB, hC, hD1, hD2, ↓reduceDIte]
        have hidx : (⟨3 * M - 1 - (τ - 1), by omega⟩ : Fin M) =
            ⟨4 * M - τ - M, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        ring
  · intro τ hgt hle
    lift τ to ℕ using (by omega)
    have h1 : 1 ≤ τ := by omega
    have hle4 : τ ≤ 4 * M := by omega
    rw [hinner τ h1 hle4, hp_eval, hq_eval, hp_eval, hq_eval]
    have hA1 : ¬ (τ - 1 < M) := by omega
    have hA2 : ¬ (τ - 1 < 2 * M) := by omega
    have hA3 : ¬ (τ - 1 < 3 * M) := by omega
    have hB1 : 4 * M - τ < M := by omega
    simp only [hA1, hA2, hA3, hB1, ↓reduceDIte]
    have hidx : (⟨4 * M - 1 - (τ - 1), by omega⟩ : Fin M) =
        ⟨4 * M - τ, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    rcases (isQarySequence_two_iff_pm_one u).mp hu ⟨4 * M - τ, by omega⟩ with hval | hval
    · right; rw [hval]; ring
    · left; rw [hval]; ring
  · have hcast : 4 * (M : ℤ) + 1 = ((4 * M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, aperiodicAutoCorr_seqBorder_max (-1) p (-1),
      aperiodicAutoCorr_seqBorder_max 1 q (-1)]
    simp

/-- Parametric infinite-family existence for Proposition 2:
for every $k \in \mathbb{N}$ (taking $M = 2^k$, $N_0 = 2^{k+1}$), there exists a binary ($2$-phase)
$(4 \cdot 2^k + 2, 3 \cdot 2^k + 1)$-ZCP satisfying `IsAdhikaryEtAlZCP (2 ^ k)`. -/
theorem exists_isAdhikaryEtAlZCP_two_pow (k : ℕ) :
    ∃ a b : Fin (4 * 2 ^ k + 2) → ℂ,
      IsQarySequence 2 (4 * 2 ^ k + 2) a ∧
        IsQarySequence 2 (4 * 2 ^ k + 2) b ∧
        IsAdhikaryEtAlZCP (2 ^ k) a b := by
  rcases exists_binary_golayComplementaryPair_two_pow k with ⟨u, v, hu, hv, huv⟩
  exact exists_isAdhikaryEtAlZCP_of_binary_gcp hu hv huv

/-- Unconditional parametric instantiation of Theorem 1 and Proposition 2: for all $k, m \in
\mathbb{N}$ and all $(f_0, \Delta f)$, there exist four binary $(4 \cdot 2^k + 2) \times 2^m$
arrays forming a 2D-ZCAQ with 2D-ZCZ width $(3 \cdot 2^k + 1) \times 2^m$ whose every column has
PMEPR strictly less than $4$. -/
theorem exists_prop_pmepr_4_zcaq (k m : ℕ) (f₀ df : ℝ) :
    ∃ X₁ X₂ X₃ X₄ : Matrix (Fin (4 * 2 ^ k + 2)) (Fin (2 ^ m)) ℂ,
      Is2DZCAQ (4 * 2 ^ k + 2) (2 ^ m) (3 * 2 ^ k + 1) (2 ^ m) X₁ X₂ X₃ X₄ ∧
      (∀ j : Fin (2 ^ m),
        pmepr f₀ df (colSeq X₁ j) < 4 ∧
        pmepr f₀ df (colSeq X₂ j) < 4 ∧
        pmepr f₀ df (colSeq X₃ j) < 4 ∧
        pmepr f₀ df (colSeq X₄ j) < 4) := by
  rcases exists_isAdhikaryEtAlZCP_two_pow k with ⟨a, b, _, _, hab⟩
  rcases exists_binary_golayComplementaryPair_two_pow m with ⟨x, y, hx, hy, hxy⟩
  have hxu := hx.isConstantUnitNorm
  have hyu := hy.isConstantUnitNorm
  have hab' := (isAdhikaryEtAlZCP_iff (2 ^ k) a b).mp hab
  refine ⟨constructedArray1 a x, constructedArray2 b y,
    constructedArray3 a y, constructedArray4 b x,
    theore_2_2D_ZCAQ (by omega) hxu hyu hab'.1 hab'.2.1 hxy hab.isZCP,
    fun j ↦ prop_pmepr_4 f₀ df hxu hyu hab j⟩

end AdhikaryEtAlFamily

/-! ### Family 4: Xie–Sun [13, Th. 1] Parametric Seed ZCPs (Proposition 3) -/

section XieSunFamily

/-- If $|\tau| = 2 m$, then $\tau$ is even. -/
private theorem emod_two_eq_zero_of_abs_eq_two_mul {τ m : ℤ} (h : |τ| = 2 * m) :
    τ % 2 = 0 := by
  rcases le_total 0 τ with h0 | h0
  · rw [abs_of_nonneg h0] at h; omega
  · rw [abs_of_nonpos h0] at h; omega

/-- If $\tau$ is even, then $|\tau| = 2 |\tau / 2|$. -/
private theorem abs_eq_two_mul_abs_ediv {τ : ℤ} (h : τ % 2 = 0) :
    |τ| = 2 * |τ / 2| := by
  have hτ : τ = 2 * (τ / 2) := by omega
  conv_lhs => rw [hτ]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]

/-- Complete 1D-AACF sum characterization of the Example 1 binary $(7, 4)$-ZCP
`(example1A, example1B)` across all shifts $\tau \in \mathbb{Z}$. -/
private theorem example1AB_aperiodicAutoCorr_all (τ : ℤ) :
    (τ = 0 → aperiodicAutoCorr example1A τ + aperiodicAutoCorr example1B τ = 14) ∧
    ((|τ| = 4 ∨ |τ| = 5 ∨ |τ| = 6) →
      aperiodicAutoCorr example1A τ + aperiodicAutoCorr example1B τ = 2 ∨
        aperiodicAutoCorr example1A τ + aperiodicAutoCorr example1B τ = -2) ∧
    (τ ≠ 0 → |τ| ≠ 4 → |τ| ≠ 5 → |τ| ≠ 6 →
      aperiodicAutoCorr example1A τ + aperiodicAutoCorr example1B τ = 0) := by
  have hA := isQarySequence_example1A.isConstantUnitNorm
  have hB := isQarySequence_example1B.isConstantUnitNorm
  have hpos := example1AB_aperiodicAutoCorr_add
  have hsym : ∀ s : ℤ,
      aperiodicAutoCorr example1A (-s) + aperiodicAutoCorr example1B (-s) =
        star (aperiodicAutoCorr example1A s + aperiodicAutoCorr example1B s) := by
    intro s
    rw [star_add, aperiodicAutoCorr_neg, aperiodicAutoCorr_neg]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [hA.aperiodicAutoCorr_zero, hB.aperiodicAutoCorr_zero]
    norm_num
  · intro h
    rcases h with h4 | h5 | h6
    · right
      rcases abs_eq (by norm_num) |>.mp h4 with rfl | rfl
      · exact hpos.2.2.2.1
      · rw [hsym 4, hpos.2.2.2.1]; simp
    · left
      rcases abs_eq (by norm_num) |>.mp h5 with rfl | rfl
      · exact hpos.2.2.2.2.1
      · rw [hsym 5, hpos.2.2.2.2.1]; simp
    · left
      rcases abs_eq (by norm_num) |>.mp h6 with rfl | rfl
      · exact hpos.2.2.2.2.2
      · rw [hsym 6, hpos.2.2.2.2.2]; simp
  · intro h0 h4 h5 h6
    by_cases hlt : |τ| < 7
    · have habs_pos : 0 < |τ| := abs_pos.mpr h0
      have hcases : |τ| = 1 ∨ |τ| = 2 ∨ |τ| = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · rcases abs_eq (by norm_num) |>.mp h1 with rfl | rfl
        · exact hpos.1
        · rw [hsym 1, hpos.1]; simp
      · rcases abs_eq (by norm_num) |>.mp h2 with rfl | rfl
        · exact hpos.2.1
        · rw [hsym 2, hpos.2.1]; simp
      · rcases abs_eq (by norm_num) |>.mp h3 with rfl | rfl
        · exact hpos.2.2.1
        · rw [hsym 3, hpos.2.2.1]; simp
    · have hge : (7 : ℤ) ≤ |τ| := by omega
      rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
        aperiodicCrossCorr_eq_zero_of_abs_le _ _ hge,
        aperiodicCrossCorr_eq_zero_of_abs_le _ _ hge, add_zero]

/-- Base step $n = 0$ of Xie–Sun [13, Th. 1]: interleaving `(example1A, example1B)` yields a
binary $(14, 8)$-ZCP satisfying `IsXieSunZCP 0`. -/
private theorem isXieSunZCP_base :
    have hlen : 2 * 7 = 2 ^ (0 + 3) + 2 ^ (0 + 2) + 2 ^ (0 + 1) := by norm_num
    IsQarySequence 2 _ (seqReindex hlen (seqInterleave example1A example1B)) ∧
    IsQarySequence 2 _ (seqReindex hlen (seqInterleave example1A (fun k ↦ -example1B k))) ∧
    IsXieSunZCP 0
      (seqReindex hlen (seqInterleave example1A example1B))
      (seqReindex hlen (seqInterleave example1A (fun k ↦ -example1B k))) := by
  intro hlen
  have ha2 : IsQarySequence 2 _ (seqReindex hlen (seqInterleave example1A example1B)) :=
    isQarySequence_seqReindex hlen
      (isQarySequence_seqInterleave (by omega) isQarySequence_example1A isQarySequence_example1B)
  have hb2 :
      IsQarySequence 2 _ (seqReindex hlen (seqInterleave example1A (fun k ↦ -example1B k))) :=
    isQarySequence_seqReindex hlen
      (isQarySequence_seqInterleave (by omega) isQarySequence_example1A
        (isQarySequence_two_neg isQarySequence_example1B))
  refine ⟨ha2, hb2, ?_⟩
  rw [isXieSunZCP_iff]
  refine ⟨ha2.isConstantUnitNorm, hb2.isConstantUnitNorm, ?_, ?_, ?_⟩
  · rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex,
      aperiodicAutoCorr_seqInterleave_add]
    simp only [Int.zero_emod, ↓reduceIte, Int.zero_ediv, (example1AB_aperiodicAutoCorr_all 0).1 rfl]
    norm_num
  · intro τ hτ
    rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex,
      aperiodicAutoCorr_seqInterleave_add]
    have hτ' : |τ| = 2 * 4 ∨ |τ| = 2 * 5 ∨ |τ| = 2 * 6 := by
      simpa using hτ
    have hev : τ % 2 = 0 := by
      rcases hτ' with h8 | h10 | h12
      · exact emod_two_eq_zero_of_abs_eq_two_mul h8
      · exact emod_two_eq_zero_of_abs_eq_two_mul h10
      · exact emod_two_eq_zero_of_abs_eq_two_mul h12
    have habs := abs_eq_two_mul_abs_ediv hev
    simp only [hev, ↓reduceIte]
    have hhalf : |τ / 2| = 4 ∨ |τ / 2| = 5 ∨ |τ / 2| = 6 := by
      rcases hτ' with h8 | h10 | h12
      · left; omega
      · right; left; omega
      · right; right; omega
    rcases (example1AB_aperiodicAutoCorr_all (τ / 2)).2.1 hhalf with hpos | hneg
    · left; rw [hpos]; norm_num
    · right; rw [hneg]; norm_num
  · intro τ h0 h8 h10 h12
    rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex,
      aperiodicAutoCorr_seqInterleave_add]
    split_ifs with hev
    · have habs := abs_eq_two_mul_abs_ediv hev
      have h8' : |τ| ≠ 8 := by simpa using h8
      have h10' : |τ| ≠ 10 := by simpa using h10
      have h12' : |τ| ≠ 12 := by simpa using h12
      have hh0 : τ / 2 ≠ 0 := by omega
      have hh4 : |τ / 2| ≠ 4 := by omega
      have hh5 : |τ / 2| ≠ 5 := by omega
      have hh6 : |τ / 2| ≠ 6 := by omega
      rw [(example1AB_aperiodicAutoCorr_all (τ / 2)).2.2 hh0 hh4 hh5 hh6, mul_zero]
    · rfl

/-- Inductive step of Xie–Sun [13, Th. 1]: interleaving a pair satisfying `IsXieSunZCP n` yields
a pair satisfying `IsXieSunZCP (n + 1)`. -/
private theorem isXieSunZCP_step {n : ℕ}
    {a b : Fin (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) → ℂ}
    (ha : IsQarySequence 2 _ a) (hb : IsQarySequence 2 _ b) (hab : IsXieSunZCP n a b) :
    have hlen : 2 * (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) =
        2 ^ ((n + 1) + 3) + 2 ^ ((n + 1) + 2) + 2 ^ ((n + 1) + 1) := by ring
    IsQarySequence 2 _ (seqReindex hlen (seqInterleave a b)) ∧
    IsQarySequence 2 _ (seqReindex hlen (seqInterleave a (fun k ↦ -b k))) ∧
    IsXieSunZCP (n + 1)
      (seqReindex hlen (seqInterleave a b))
      (seqReindex hlen (seqInterleave a (fun k ↦ -b k))) := by
  intro hlen
  have ha' : IsQarySequence 2 _ (seqReindex hlen (seqInterleave a b)) :=
    isQarySequence_seqReindex hlen (isQarySequence_seqInterleave (by omega) ha hb)
  have hb' : IsQarySequence 2 _ (seqReindex hlen (seqInterleave a (fun k ↦ -b k))) :=
    isQarySequence_seqReindex hlen
      (isQarySequence_seqInterleave (by omega) ha (isQarySequence_two_neg hb))
  have hab' := (isXieSunZCP_iff n a b).mp hab
  have h23 : ((2 ^ ((n + 1) + 3) : ℕ) : ℤ) = 2 * ((2 ^ (n + 3) : ℕ) : ℤ) := by push_cast; ring
  refine ⟨ha', hb', ?_⟩
  rw [isXieSunZCP_iff]
  refine ⟨ha'.isConstantUnitNorm, hb'.isConstantUnitNorm, ?_, ?_, ?_⟩
  · rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex,
      aperiodicAutoCorr_seqInterleave_add]
    simp only [Int.zero_emod, ↓reduceIte, Int.zero_ediv, hab'.2.2.1]
    push_cast
    ring
  · intro τ hτ
    rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex,
      aperiodicAutoCorr_seqInterleave_add]
    have hτ' : |τ| = 2 * ((2 ^ (n + 3) : ℕ) : ℤ) ∨
        |τ| = 2 * ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ) ∨
        |τ| = 2 * ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ) := by
      push_cast at hτ ⊢
      rcases hτ with h0 | h1 | h2
      · left; linarith [show (2 : ℤ) ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) by ring]
      · right; left
        linarith [show (2 : ℤ) ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) by ring,
          show (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring]
      · right; right
        linarith [show (2 : ℤ) ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) by ring,
          show (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring]
    have hev : τ % 2 = 0 := by
      rcases hτ' with h0 | h1 | h2
      · exact emod_two_eq_zero_of_abs_eq_two_mul h0
      · exact emod_two_eq_zero_of_abs_eq_two_mul h1
      · exact emod_two_eq_zero_of_abs_eq_two_mul h2
    have habs := abs_eq_two_mul_abs_ediv hev
    simp only [hev, ↓reduceIte]
    have hhalf : |τ / 2| = ((2 ^ (n + 3) : ℕ) : ℤ) ∨
        |τ / 2| = ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ) ∨
        |τ / 2| = ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ) := by
      rcases hτ' with h0 | h1 | h2
      · left; omega
      · right; left; omega
      · right; right; omega
    rcases hab'.2.2.2.1 (τ / 2) hhalf with hpos | hneg
    · left; rw [hpos]; push_cast; ring
    · right; rw [hneg]; push_cast; ring
  · intro τ h0 h1 h2 h3
    rw [aperiodicAutoCorr_seqReindex, aperiodicAutoCorr_seqReindex,
      aperiodicAutoCorr_seqInterleave_add]
    split_ifs with hev
    · have habs := abs_eq_two_mul_abs_ediv hev
      have hh0 : τ / 2 ≠ 0 := by omega
      have h1' : |τ| ≠ 2 * ((2 ^ (n + 3) : ℕ) : ℤ) := by
        intro h; apply h1; rw [h, h23]
      have h2' : |τ| ≠ 2 * ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ) := by
        intro h; apply h2; push_cast at h ⊢
        linarith [show (2 : ℤ) ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) by ring,
          show (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring]
      have h3' : |τ| ≠ 2 * ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ) := by
        intro h; apply h3; push_cast at h ⊢
        linarith [show (2 : ℤ) ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) by ring,
          show (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring]
      have hh1 : |τ / 2| ≠ ((2 ^ (n + 3) : ℕ) : ℤ) := by omega
      have hh2 : |τ / 2| ≠ ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ) := by omega
      have hh3 : |τ / 2| ≠ ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ) := by omega
      rw [hab'.2.2.2.2 (τ / 2) hh0 hh1 hh2 hh3, mul_zero]
    · rfl

/-- Parametric infinite-family existence for Proposition 3 (lines 392–410, Xie–Sun [13, Th. 1]):
for every $n \in \mathbb{N}$, there exists a binary ($2$-phase)
$(2^{n+3} + 2^{n+2} + 2^{n+1}, 2^{n+3})$-ZCP satisfying `IsXieSunZCP n`. -/
theorem exists_isXieSunZCP (n : ℕ) :
    ∃ a b : Fin (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) → ℂ,
      IsQarySequence 2 (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) a ∧
        IsQarySequence 2 (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) b ∧
        IsXieSunZCP n a b := by
  induction n with
  | zero =>
    exact ⟨_, _, isXieSunZCP_base⟩
  | succ k ih =>
    rcases ih with ⟨a, b, ha, hb, hab⟩
    exact ⟨_, _, isXieSunZCP_step ha hb hab⟩

/-- Unconditional parametric instantiation of Theorem 1 and Proposition 3: for all $n, k \in
\mathbb{N}$ and all $(f_0, \Delta f)$, there exist four binary
$(2^{n+3} + 2^{n+2} + 2^{n+1}) \times 2^k$ arrays forming a 2D-ZCAQ with 2D-ZCZ width
$2^{n+3} \times 2^k$ whose every column has PMEPR $\le 2 + 12/7$. -/
theorem exists_prop_pmepr_3_714_zcaq (n k : ℕ) (f₀ df : ℝ) :
    ∃ X₁ X₂ X₃ X₄ : Matrix (Fin (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1))) (Fin (2 ^ k)) ℂ,
      Is2DZCAQ (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) (2 ^ k) (2 ^ (n + 3)) (2 ^ k)
        X₁ X₂ X₃ X₄ ∧
      (∀ j : Fin (2 ^ k),
        pmepr f₀ df (colSeq X₁ j) ≤ 2 + 12 / 7 ∧
        pmepr f₀ df (colSeq X₂ j) ≤ 2 + 12 / 7 ∧
        pmepr f₀ df (colSeq X₃ j) ≤ 2 + 12 / 7 ∧
        pmepr f₀ df (colSeq X₄ j) ≤ 2 + 12 / 7) := by
  rcases exists_isXieSunZCP n with ⟨a, b, _, _, hab⟩
  rcases exists_binary_golayComplementaryPair_two_pow k with ⟨x, y, hx, hy, hxy⟩
  have hxu := hx.isConstantUnitNorm
  have hyu := hy.isConstantUnitNorm
  have hab' := (isXieSunZCP_iff n a b).mp hab
  refine ⟨constructedArray1 a x, constructedArray2 b y,
    constructedArray3 a y, constructedArray4 b x,
    theore_2_2D_ZCAQ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      hxu hyu hab'.1 hab'.2.1 hxy hab.isZCP,
    fun j ↦ prop_pmepr_3_714 f₀ df hxu hyu hab j⟩

end XieSunFamily

end Papers.arxiv_2308_06690
