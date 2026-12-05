module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.LabelUpperBounds

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2310_06826.CriticalEdges

/-!
# Finite-Label Critical-Edge Lower Bounds and Theorem `\label{thm:l-labels}`

Formalization under standard Lean axioms of the finite-label lower bounds on `γ'(ℓ)` and `γ(ℓ)`
for `ℓ = 2, 3, 4` and Theorem `\label{thm:l-labels}` (lines 448–465 and 693–762 of
`ECs_AP_cliques.tex`) in Endre Csóka and András Pongrácz,
*Finding cliques and dense subgraphs using edge queries* (`arXiv:2310.06826`).

## Main declarations

- `Papers.arxiv_2310_06826.tendsto_gammaPrimeAt_two`, `tendsto_gammaAt_two`,
  `gammaPrime_two`, `gamma_two`, `thm_l_labels_two`: exact limits `γ'(2) = γ(2) = 1 / 4`.
- `Papers.arxiv_2310_06826.tendsto_gammaPrimeAt_three`, `tendsto_gammaAt_three`,
  `gammaPrime_three`, `gamma_three`, `thm_l_labels_three`:
  exact limits `γ'(3) = γ(3) = 3 / 8`.
- `Papers.arxiv_2310_06826.thm_l_labels`:
  Theorem `\label{thm:l-labels}` combining `ℓ = 2, 3` and `ℓ ≥ 4`.
- `Papers.arxiv_2310_06826.gammaPrime_four_ge`, `gamma_four_ge`:
  lower bound `5 / 12 ≤ γ'(4) ≤ γ(4)`.
-/

public section

namespace Papers.arxiv_2310_06826

open SimpleGraph Filter

/-! ### Lower-Bound Constructions (`ℓ = 2`, `ℓ = 3`, `ℓ = 4`) -/

private theorem cast_two_mul_choose_two_prod {M : ℕ} (hM : 1 ≤ M) :
    (((2 * M).choose 2 : ℕ) : ℝ) = (M : ℝ) * (2 * (M : ℝ) - 1) := by
  rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * M)]; push_cast; rfl

private theorem tendsto_add_div_two_mul_sub_one (B C : ℝ) :
    Tendsto (fun M : ℕ ↦ B + C / (2 * (M : ℝ) - 1)) atTop (nhds B) := by
  have hlin : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) - 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
  simpa [div_eq_mul_inv, sub_eq_add_neg] using
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlin))

private theorem le_gammaPrimeAt_of_labeling {ℓ M : ℕ} (hM : 1 ≤ M)
    (lam : VertexPair (2 * M) → ℕ) (hlam : ∀ e, lam e < ℓ) {L : ℝ}
    (hcrit : ∀ μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph, μ.IsPerfectMatching →
      L ≤ ({e : VertexPair (2 * M) | IsCriticalEdge lam μ e}.ncard : ℝ)) :
    L / (((2 * M).choose 2 : ℕ) : ℝ) ≤ gammaPrimeAt (ℓ : ℕ∞) M := by
  rw [gammaPrimeAt_def]
  have hchoosePos : (0 : ℝ) < (((2 * M).choose 2 : ℕ) : ℝ) := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [cast_two_mul_choose_two_prod hM]
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨μ₀, hμ₀, hcard₀⟩ := exists_isMatching_card_eq (le_rfl : 2 * M ≤ 2 * M)
  have hle : L / (((2 * M).choose 2 : ℕ) : ℝ) ≤ minCriticalRatioPrime (2 * M) lam := by
    rw [minCriticalRatioPrime_def]
    refine le_csInf ⟨_, μ₀, (isPerfectMatching_iff_isMatching_card μ₀).mpr ⟨hμ₀, hcard₀⟩, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩; rw [criticalRatioPrime_apply]
    exact div_le_div_of_nonneg_right (hcrit μ hμ) hchoosePos.le
  have hbdd : BddAbove (minCriticalRatioPrime (2 * M) ''
      {lam : VertexPair (2 * M) → ℕ | ∀ e, (lam e : ℕ∞) < (ℓ : ℕ∞)}) := by
    refine ⟨1 / 2, ?_⟩; rintro _ ⟨lam', _, rfl⟩
    rw [minCriticalRatioPrime_two_mul_eq, minCriticalRatio_def]
    obtain ⟨μ₁, hμ₁, hcard₁, _, _, hcrit₁⟩ :=
      exists_matching_no_outward_critical_card_le (le_rfl : 2 * M ≤ 2 * M) lam'
    refine csInf_le_of_le ⟨0, by rintro _ ⟨_, _, rfl⟩; rw [criticalRatio_apply]; positivity⟩
      ⟨μ₁, ⟨hμ₁, hcard₁⟩, rfl⟩ ?_
    rw [criticalRatio_apply, div_le_div_iff₀ hchoosePos (by norm_num)]
    have : ({e : VertexPair (2 * M) | IsCriticalEdge lam' μ₁ e}.ncard : ℝ) * 2 ≤
        (((2 * M).choose 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : _ * 2 ≤ (2 * M).choose 2)
    linarith
  exact hle.trans (le_csSup hbdd ⟨lam, fun e ↦ ENat.natCast_lt_natCast.mpr (hlam e), rfl⟩)

private theorem ncard_Ico_fin {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    {v : Fin N | a ≤ v.val ∧ v.val < b}.ncard = b - a := by
  classical
  rw [show {v : Fin N | a ≤ v.val ∧ v.val < b} =
      (fun i : Fin (b - a) ↦ (⟨a + i.val, by omega⟩ : Fin N)) '' Set.univ by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨v.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨i, hi⟩ ↦ by rw [← hi]; exact ⟨by dsimp; omega, by dsimp; have := i.isLt; omega⟩⟩,
    Set.ncard_image_of_injective _ (fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem ncard_pairs_within_le_sq_div_two {N : ℕ} (S : Set (Fin N)) :
    ({e : VertexPair N | ∀ v ∈ (e : Sym2 (Fin N)), v ∈ S}.ncard : ℝ) ≤ (S.ncard : ℝ) ^ 2 / 2 := by
  classical
  let T := {e : VertexPair N | ∀ v ∈ (e : Sym2 (Fin N)), v ∈ S}
  have himg : Subtype.val '' T =
      ((S.toFinset.offDiag.image Sym2.mk.uncurry : Finset (Sym2 (Fin N))) :
        Set (Sym2 (Fin N))) := by
    ext s; induction s using Sym2.ind with | _ a b =>
      simp only [T, Set.mem_image, Subtype.exists, Finset.coe_image, Finset.coe_offDiag,
        Set.mem_offDiag, Set.coe_toFinset]
      refine ⟨fun ⟨_, hs, h, heq⟩ ↦ ?_, fun ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, heq⟩ ↦ ?_⟩
      · subst heq; exact ⟨(a, b), ⟨h a (Sym2.mem_mk_left _ _), h b (Sym2.mem_mk_right _ _),
          Sym2.mk_isDiag_iff.not.mp hs⟩, rfl⟩
      · refine ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy, fun v hv ↦ ?_, heq⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  have hle : T.ncard ≤ S.ncard.choose 2 := by
    rw [← Set.ncard_image_of_injective T Subtype.val_injective, himg, Set.ncard_coe_finset,
      Sym2.card_image_offDiag, Set.ncard_eq_toFinset_card']
  have h2 : 2 * S.ncard.choose 2 ≤ S.ncard * S.ncard := by
    rw [Nat.choose_two_right]
    have := Nat.div_mul_le_self (S.ncard * (S.ncard - 1)) 2
    have := Nat.mul_le_mul_left S.ncard (Nat.sub_le S.ncard 1); omega
  have : (T.ncard : ℝ) ≤ (S.ncard.choose 2 : ℝ) := by exact_mod_cast hle
  have : (2 : ℝ) * (S.ncard.choose 2 : ℝ) ≤ (S.ncard : ℝ) * (S.ncard : ℝ) := by exact_mod_cast h2
  linarith

private theorem ncard_pairs_between_eq {N : ℕ} {A B : Set (Fin N)} (hdisj : Disjoint A B) :
    {e : VertexPair N | ∃ u ∈ A, ∃ v ∈ B, (e : Sym2 (Fin N)) = s(u, v)}.ncard =
      A.ncard * B.ncard := by
  rw [← Set.ncard_prod]; symm
  refine Set.ncard_congr (fun p hp ↦ mkVertexPair p.1 p.2 (hdisj.ne_of_mem hp.1 hp.2))
    (fun p hp ↦ ⟨p.1, hp.1, p.2, hp.2, coe_mkVertexPair _ _ _⟩) (fun p₁ p₂ hp₁ hp₂ h ↦ ?_)
    (fun _ ⟨u, hu, v, hv, he⟩ ↦ ⟨(u, v), ⟨hu, hv⟩,
      Subtype.ext ((coe_mkVertexPair _ _ _).trans he.symm)⟩)
  exact (Sym2.eq_iff.mp ((coe_mkVertexPair _ _ _).symm.trans
    ((congrArg Subtype.val h).trans (coe_mkVertexPair _ _ _)))).elim
    (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2) (fun ⟨h1, _⟩ ↦ (hdisj.ne_of_mem hp₁.1 hp₂.2 h1).elim)

private theorem ncard_mate_mem_eq {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsPerfectMatching) (S T : Set (Fin N)) :
    {v ∈ S | matchedNeighbor hμ.1 (hμ.2 v) ∈ T}.ncard =
      {v ∈ T | matchedNeighbor hμ.1 (hμ.2 v) ∈ S}.ncard :=
  Set.ncard_congr (fun v _ ↦ matchedNeighbor hμ.1 (hμ.2 v))
    (fun _ ⟨hvS, hvT⟩ ↦ ⟨hvT, by simpa using hvS⟩)
    (fun _ _ _ _ hab ↦ by simpa using congrArg (fun z ↦ matchedNeighbor hμ.1 (hμ.2 z)) hab)
    (fun w ⟨hwT, hwS⟩ ↦ ⟨matchedNeighbor hμ.1 (hμ.2 w), ⟨hwS, by simpa using hwT⟩, by simp⟩)

private theorem not_isCriticalEdge_le {N : ℕ} {lam : VertexPair N → ℕ}
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsPerfectMatching)
    {u v : Fin N} {hs : ¬ s(u, v).IsDiag} (hnc : ¬ IsCriticalEdge lam μ ⟨s(u, v), hs⟩) :
    let huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
    lam (matchedEdge hμ u) ≤ lam (mkVertexPair u v huv) ∧
      lam (matchedEdge hμ v) ≤ lam (mkVertexPair u v huv) := by
  intro huv
  rw [show (⟨s(u, v), hs⟩ : VertexPair N) = mkVertexPair u v huv from
      Subtype.ext (coe_mkVertexPair u v huv).symm,
    isCriticalEdge_iff_lt_max_of_isPerfectMatching lam hμ huv] at hnc
  omega

private theorem ncard_crit_add_nonCrit (N : ℕ) (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) :
    ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) +
      ({e : VertexPair N | ¬ IsCriticalEdge lam μ e}.ncard : ℝ) = ((N.choose 2 : ℕ) : ℝ) := by
  have hs := Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ h1 h2 ↦ h2 h1) :
      Disjoint {e : VertexPair N | IsCriticalEdge lam μ e}
        {e : VertexPair N | ¬ IsCriticalEdge lam μ e}) (Set.toFinite _) (Set.toFinite _)
  rw [show {e : VertexPair N | IsCriticalEdge lam μ e} ∪
      {e : VertexPair N | ¬ IsCriticalEdge lam μ e} = Set.univ from
      Set.ext fun e ↦ ⟨fun _ ↦ trivial, fun _ ↦ em _⟩,
    Set.ncard_univ, Nat.card_eq_fintype_card, card_vertexPair] at hs
  exact_mod_cast hs.symm

private theorem disjoint_fibers {α β : Type*} (f : α → β) {i j : β} (hij : i ≠ j) :
    Disjoint {v | f v = i} {v | f v = j} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)

private theorem disjoint_mate_fibers {N : ℕ} (mate : Fin N → Fin N) {S A B : Set (Fin N)}
    (hAB : Disjoint A B) : Disjoint {v ∈ S | mate v ∈ A} {v ∈ S | mate v ∈ B} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hAB h1.2 h2.2

private theorem ncard_sub_sdiff_eq {α : Type*} [Finite α] {S T : Set α} (hTS : T ⊆ S) :
    T.ncard = S.ncard - (S \ T).ncard := by
  have h := Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite T) (Set.toFinite (S \ T))
  rw [Set.union_sdiff_cancel hTS] at h; omega

private theorem not_isCriticalEdge_ordered {N k : ℕ} {lam : VertexPair N → ℕ}
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsPerfectMatching)
    (cls : Fin N → Fin k) (pairLab : Fin k → Fin k → ℕ)
    (hsymm : ∀ a b, pairLab a b = pairLab b a)
    (hlam : ∀ x y (hxy : x ≠ y), lam (mkVertexPair x y hxy) = pairLab (cls x) (cls y))
    {S : Set (VertexPair N)}
    (hord : ∀ u v : Fin N, cls u ≤ cls v → u ≠ v →
      lam (matchedEdge hμ u) ≤ pairLab (cls u) (cls v) →
      lam (matchedEdge hμ v) ≤ pairLab (cls u) (cls v) →
      ∀ hs : ¬ s(u, v).IsDiag, (⟨s(u, v), hs⟩ : VertexPair N) ∈ S) :
    {e : VertexPair N | ¬ IsCriticalEdge lam μ e} ⊆ S := by
  rintro ⟨s, hs⟩ hnc
  induction s using Sym2.ind with | _ u v =>
    obtain ⟨huL, hvL⟩ := not_isCriticalEdge_le hμ hnc; rw [hlam] at huL hvL
    rcases le_total (cls u) (cls v) with hle | hle
    · exact hord u v hle (Sym2.mk_isDiag_iff.not.mp hs) huL hvL hs
    · rw [hsymm] at huL hvL
      have hmem := hord v u hle (Ne.symm (Sym2.mk_isDiag_iff.not.mp hs)) hvL huL
        (Sym2.eq_swap ▸ hs)
      rwa [show (⟨s(v, u), Sym2.eq_swap ▸ hs⟩ : VertexPair N) = ⟨s(u, v), hs⟩ from
        Subtype.ext Sym2.eq_swap] at hmem

private theorem ncard_mate_union2_le {N : ℕ} (mate : Fin N → Fin N) {S T₁ T₂ : Set (Fin N)}
    (hT : Disjoint T₁ T₂) :
    {v ∈ S | mate v ∈ T₁}.ncard + {v ∈ S | mate v ∈ T₂}.ncard ≤ S.ncard := by
  rw [← Set.ncard_union_eq (disjoint_mate_fibers mate hT) (Set.toFinite _) (Set.toFinite _)]
  exact Set.ncard_le_ncard (Set.union_subset (Set.sep_subset _ _) (Set.sep_subset _ _))
    (Set.toFinite _)

private theorem ncard_mate_union2_eq {N : ℕ} {μ : (⊤ : SimpleGraph (Fin N)).Subgraph}
    (hμ : μ.IsPerfectMatching) {S A₀ A₁ C : Set (Fin N)} (hdisj : Disjoint A₀ A₁)
    (hC : C = {v ∈ S | matchedNeighbor hμ.1 (hμ.2 v) ∈ A₀} ∪
      {v ∈ S | matchedNeighbor hμ.1 (hμ.2 v) ∈ A₁}) :
    C.ncard = {v ∈ A₀ | matchedNeighbor hμ.1 (hμ.2 v) ∈ S}.ncard +
      {v ∈ A₁ | matchedNeighbor hμ.1 (hμ.2 v) ∈ S}.ncard := by
  rw [hC, Set.ncard_union_eq (disjoint_mate_fibers _ hdisj) (Set.toFinite _) (Set.toFinite _),
    ncard_mate_mem_eq hμ S A₀, ncard_mate_mem_eq hμ S A₁]

private theorem ncard_union_le_add {α : Type*} {A B : Set α} {m n : ℕ}
    (hA : A.ncard ≤ m) (hB : B.ncard ≤ n) : (A ∪ B).ncard ≤ m + n :=
  (Set.ncard_union_le A B).trans (Nat.add_le_add hA hB)

private theorem div_choose_two_mul_ge {M : ℕ} (hM : 1 ≤ M) {A B L : ℝ}
    (hL : A * (M : ℝ) ^ 2 - B * (M : ℝ) ≤ L) :
    A / 2 - (B - A / 2) / (2 * (M : ℝ) - 1) ≤ L / (((2 * M).choose 2 : ℕ) : ℝ) := by
  have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2M : (0 : ℝ) < 2 * (M : ℝ) - 1 := by linarith
  have hch := cast_two_mul_choose_two_prod hM
  rw [le_div_iff₀ (by rw [hch]; positivity), hch]
  have hid : (A / 2 - (B - A / 2) / (2 * (M : ℝ) - 1)) * ((M : ℝ) * (2 * (M : ℝ) - 1)) =
      A * (M : ℝ) ^ 2 - B * (M : ℝ) := by
    have hne : 2 * (M : ℝ) - 1 ≠ 0 := h2M.ne'; field_simp; ring
  linarith

private theorem tendsto_sub_div_two_mul_sub_one (B C : ℝ) :
    Tendsto (fun M : ℕ ↦ B - C / (2 * (M : ℝ) - 1)) atTop (nhds B) := by
  refine (tendsto_add_div_two_mul_sub_one B (-C)).congr fun M ↦ ?_; ring

/-! #### Lower Bound for `ℓ = 2` (`γ'(2) = γ(2) = 1 / 4`) -/

private def lamTwo (M : ℕ) (e : VertexPair (2 * M)) : ℕ :=
  Sym2.lift ⟨fun u v : Fin (2 * M) ↦ if M / 2 ≤ u.val ∧ M / 2 ≤ v.val then 1 else 0,
    fun _ _ ↦ by simp only [and_comm]⟩ (e : Sym2 (Fin (2 * M)))

private theorem lamTwo_lt {M : ℕ} (e : VertexPair (2 * M)) : lamTwo M e < 2 := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ u v =>
    change (if M / 2 ≤ u.val ∧ M / 2 ≤ v.val then 1 else 0) < 2; split_ifs <;> omega

private theorem lamTwo_critical_ge {M : ℕ} {μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph}
    (hμ : μ.IsPerfectMatching) :
    ((M / 2 * M : ℕ) : ℝ) ≤
      ({e : VertexPair (2 * M) | IsCriticalEdge (lamTwo M) μ e}.ncard : ℝ) := by
  let U₁ : Set (Fin (2 * M)) := {v | 0 ≤ v.val ∧ v.val < M / 2}
  let U₂ : Set (Fin (2 * M)) := {v | M / 2 ≤ v.val ∧ v.val < 2 * M}
  let W₂ : Set (Fin (2 * M)) := {v ∈ U₂ | matchedNeighbor hμ.1 (hμ.2 v) ∈ U₂}
  have hU₁ : U₁.ncard = M / 2 := ncard_Ico_fin (N := 2 * M) (Nat.zero_le _) (by omega)
  have hU₂ : U₂.ncard = 2 * M - M / 2 := ncard_Ico_fin (N := 2 * M) (by omega) le_rfl
  have hW₂ : M ≤ W₂.ncard := by
    have hdiff : U₂ \ W₂ = {v ∈ U₂ | matchedNeighbor hμ.1 (hμ.2 v) ∈ U₁} := by
      ext v; simp only [Set.mem_sdiff, W₂, U₁, U₂, Set.mem_ofPred_eq]; omega
    have hle : (U₂ \ W₂).ncard ≤ M / 2 := by
      rw [hdiff, ncard_mate_mem_eq hμ, ← hU₁]
      exact Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
    have hsub := ncard_sub_sdiff_eq (S := U₂) (T := W₂) fun _ h ↦ h.1; rw [hU₂] at hsub; omega
  have hdisj : Disjoint U₁ W₂ :=
    Set.disjoint_left.mpr fun v h1 h2 ↦ by have := h1.2; have := h2.1.1; omega
  have hsub : {e : VertexPair (2 * M) | ∃ u ∈ U₁, ∃ v ∈ W₂, (e : Sym2 (Fin (2 * M))) = s(u, v)} ⊆
      {e : VertexPair (2 * M) | IsCriticalEdge (lamTwo M) μ e} := by
    rintro ⟨s, hs⟩ ⟨u, hu, v, hv, he⟩
    have huv : u ≠ v := hdisj.ne_of_mem hu hv
    change IsCriticalEdge (lamTwo M) μ ⟨s, hs⟩
    rw [show (⟨s, hs⟩ : VertexPair (2 * M)) = mkVertexPair u v huv from
        Subtype.ext (he.trans (coe_mkVertexPair _ _ _).symm),
      isCriticalEdge_iff_lt_max_of_isPerfectMatching (lamTwo M) hμ huv]
    have hl0 : lamTwo M (mkVertexPair u v huv) = 0 := by
      change Sym2.lift _ (mkVertexPair u v huv : Sym2 (Fin (2 * M))) = 0; rw [coe_mkVertexPair]
      change (if M / 2 ≤ u.val ∧ M / 2 ≤ v.val then 1 else 0) = 0
      have := hu.2; split_ifs <;> omega
    have hl1 : lamTwo M (matchedEdge hμ v) = 1 := by
      change Sym2.lift _ (matchedEdge hμ v : Sym2 (Fin (2 * M))) = 1; rw [coe_matchedEdge]
      change (if M / 2 ≤ v.val ∧ M / 2 ≤ (matchedNeighbor hμ.1 (hμ.2 v)).val then 1 else 0) = 1
      have := hv.1.1; have := hv.2.1; split_ifs <;> omega
    rw [hl0, hl1]; exact lt_of_lt_of_le (by omega) (le_max_right _ _)
  have hnc := (ncard_pairs_between_eq hdisj).symm.trans_le
    (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hmul : M / 2 * M ≤ U₁.ncard * W₂.ncard := by
    rw [hU₁]; exact Nat.mul_le_mul_left _ hW₂
  exact_mod_cast hmul.trans hnc

/-- Convergence `gammaPrimeAt 2 M → 1 / 4` as `M → ∞`. -/
theorem tendsto_gammaPrimeAt_two : Tendsto (gammaPrimeAt 2) atTop (nhds (1 / 4)) := by
  obtain ⟨C, _, hC⟩ := gammaAt_two_le
  have hlower : ∀ M : ℕ, 1 ≤ M →
      (1 / 4 : ℝ) - (1 / 4 : ℝ) / (2 * (M : ℝ) - 1) ≤ gammaPrimeAt 2 M := fun M hM ↦ by
    have hMdiv : (M : ℝ) - 1 ≤ 2 * ((M / 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_sub hM]; exact_mod_cast (by omega : M - 1 ≤ 2 * (M / 2))
    have hL : (1 / 2 : ℝ) * (M : ℝ) ^ 2 - (1 / 2 : ℝ) * (M : ℝ) ≤ ((M / 2 * M : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have hdiv := div_choose_two_mul_ge hM hL
    have hdiv' : (1 / 4 : ℝ) - (1 / 4 : ℝ) / (2 * (M : ℝ) - 1) ≤
        ((M / 2 * M : ℕ) : ℝ) / (((2 * M).choose 2 : ℕ) : ℝ) := by linarith
    exact hdiv'.trans (le_gammaPrimeAt_of_labeling hM (lamTwo M) lamTwo_lt
      fun _ hμ ↦ lamTwo_critical_ge hμ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_sub_div_two_mul_sub_one (1 / 4) (1 / 4))
    (tendsto_add_div_two_mul_sub_one (1 / 4) C) (eventually_atTop.mpr ⟨1, hlower⟩)
    (eventually_atTop.mpr ⟨1, fun M hM ↦ (gammaPrimeAt_le_gammaAt 2 M).trans (hC M hM)⟩)

/-- Convergence `gammaAt 2 M → 1 / 4` as `M → ∞`. -/
theorem tendsto_gammaAt_two : Tendsto (gammaAt 2) atTop (nhds (1 / 4)) := by
  obtain ⟨C, _, hC⟩ := gammaAt_two_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_gammaPrimeAt_two
    (tendsto_add_div_two_mul_sub_one (1 / 4) C)
    (Eventually.of_forall (gammaPrimeAt_le_gammaAt 2)) (eventually_atTop.mpr ⟨1, hC⟩)

/-- Exact value `γ'(2) = 1 / 4`. -/
theorem gammaPrime_two : gammaPrime 2 = 1 / 4 := by
  rw [gammaPrime_of_one_le (by norm_num)]; exact tendsto_gammaPrimeAt_two.limsup_eq

/-- Exact value `γ(2) = 1 / 4`. -/
theorem gamma_two : gamma 2 = 1 / 4 := by
  rw [gamma_of_one_le (by norm_num)]; exact tendsto_gammaAt_two.limsup_eq

/-- Exact `ℓ = 2` case of Theorem `\label{thm:l-labels}`: `γ'(2) = 1 / 4 ∧ γ(2) = 1 / 4`. -/
theorem thm_l_labels_two : gammaPrime 2 = 1 / 4 ∧ gamma 2 = 1 / 4 := ⟨gammaPrime_two, gamma_two⟩

/-! #### Lower Bound for `ℓ = 3` (`γ'(3) = γ(3) = 3 / 8`) -/

private def clsThree (M : ℕ) (v : Fin (2 * M)) : Fin 3 :=
  if v.val < M / 4 then 0 else if v.val < M / 4 + M / 2 then 1 else 2

private def pairLabelThree : Fin 3 → Fin 3 → ℕ
  | 2, 2 => 2
  | 1, 2 => 1
  | 2, 1 => 1
  | _, _ => 0

private theorem pairLabelThree_symm (a b : Fin 3) :
    pairLabelThree a b = pairLabelThree b a := by fin_cases a <;> fin_cases b <;> rfl
private theorem pairLabelThree_lt (a b : Fin 3) : pairLabelThree a b < 3 := by
  fin_cases a <;> fin_cases b <;> decide
private theorem pairLabelThree_0_eq (b : Fin 3) : pairLabelThree 0 b = 0 := by fin_cases b <;> rfl
private theorem pairLabelThree_1_eq_zero_iff (b : Fin 3) : pairLabelThree 1 b = 0 ↔ b ≠ 2 := by
  fin_cases b <;> decide
private theorem pairLabelThree_2_eq_zero_iff (b : Fin 3) : pairLabelThree 2 b = 0 ↔ b = 0 := by
  fin_cases b <;> decide
private theorem pairLabelThree_2_eq_one_iff (b : Fin 3) : pairLabelThree 2 b = 1 ↔ b = 1 := by
  fin_cases b <;> decide

private def lamThree (M : ℕ) (e : VertexPair (2 * M)) : ℕ :=
  Sym2.lift ⟨fun u v : Fin (2 * M) ↦ pairLabelThree (clsThree M u) (clsThree M v),
    fun _ _ ↦ pairLabelThree_symm _ _⟩ (e : Sym2 (Fin (2 * M)))

private theorem lamThree_lt {M : ℕ} (e : VertexPair (2 * M)) : lamThree M e < 3 := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ u v =>
    exact pairLabelThree_lt _ _

private theorem opt_ineq_three {a b c x₁₃ x₂₃ M : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ M / 4) (hb : b ≤ M / 2)
    (haGe : M / 4 - 1 ≤ a) (hbGe : M / 2 - 1 ≤ b) (hb2a : b ≤ 2 * a + 1)
    (hc : a + b + c = 2 * M) (hx₁₃ : 0 ≤ x₁₃ ∧ x₁₃ ≤ a) (hx₂₃ : 0 ≤ x₂₃ ∧ x₂₃ ≤ b) :
    c ^ 2 / 2 + b * (x₁₃ + x₂₃) + (a + b - x₂₃) ^ 2 / 2 + a * x₁₃ ≤
      5 / 4 * M ^ 2 + 5 / 4 * M + 4 := by
  have hxTerm : (a + b) * x₁₃ ≤ (a + b) * a := by nlinarith
  have hid : b * x₂₃ + (a + b - x₂₃) ^ 2 / 2 - (a + b) ^ 2 / 2 =
      x₂₃ * (x₂₃ - 2 * a) / 2 := by ring
  have h1 : x₂₃ * (x₂₃ - 2 * a) ≤ x₂₃ * 1 := by nlinarith
  have hMnn : 0 ≤ M := by linarith
  have haba : (a + b) * a ≤ 3 / 16 * M ^ 2 := by nlinarith
  let s := 3 / 4 * M - (a + b)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs2 : s ≤ 2 := by dsimp [s]; linarith
  have hsumSq : c ^ 2 / 2 + (a + b) ^ 2 / 2 = 17 / 16 * M ^ 2 + M * s / 2 + s ^ 2 := by
    rw [show c = 5 / 4 * M + s by dsimp [s]; linarith,
      show a + b = 3 / 4 * M - s by dsimp [s]; linarith]; ring
  nlinarith

private theorem lamThree_critical_ge {M : ℕ} (hM : 1 ≤ M)
    {μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph} (hμ : μ.IsPerfectMatching) :
    (3 / 4 : ℝ) * (M : ℝ) ^ 2 - 7 * (M : ℝ) ≤
      ({e : VertexPair (2 * M) | IsCriticalEdge (lamThree M) μ e}.ncard : ℝ) := by
  classical
  let a := M / 4; let b := M / 2; let c := 2 * M - a - b
  let U : Fin 3 → Set (Fin (2 * M)) := fun i ↦ {v | clsThree M v = i}
  have hUdisj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (U i) (U j) :=
    fun hij ↦ disjoint_fibers (clsThree M) hij
  have hU₀ : (U 0).ncard = a := by
    rw [show U 0 = {v : Fin (2 * M) | 0 ≤ v.val ∧ v.val < a} by
      ext v; simp only [U, clsThree, Set.mem_ofPred_eq]; split_ifs <;> omega]
    exact ncard_Ico_fin (Nat.zero_le _) (by omega)
  have hU₁ : (U 1).ncard = b := by
    rw [show U 1 = {v : Fin (2 * M) | a ≤ v.val ∧ v.val < a + b} by
      ext v; simp only [U, clsThree, Set.mem_ofPred_eq]; split_ifs <;>
        first | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩ | omega,
      ncard_Ico_fin (by omega) (by omega : a + b ≤ 2 * M)]; omega
  have hU₂ : (U 2).ncard = c := by
    rw [show U 2 = {v : Fin (2 * M) | a + b ≤ v.val ∧ v.val < 2 * M} by
      ext v; simp only [U, clsThree, Set.mem_ofPred_eq]; split_ifs <;>
        first | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩ |
          exact ⟨fun _ ↦ ⟨by omega, v.isLt⟩, fun _ ↦ rfl⟩,
      ncard_Ico_fin (by omega) (le_rfl : 2 * M ≤ 2 * M)]; omega
  let mate : Fin (2 * M) → Fin (2 * M) := fun v ↦ matchedNeighbor hμ.1 (hμ.2 v)
  let C₁₀ : Set (Fin (2 * M)) := {v ∈ U 0 | lamThree M (matchedEdge hμ v) = 0}
  let C₂₀ : Set (Fin (2 * M)) := {v ∈ U 1 | lamThree M (matchedEdge hμ v) = 0}
  let C₃₀ : Set (Fin (2 * M)) := {v ∈ U 2 | lamThree M (matchedEdge hμ v) = 0}
  let C₃₁ : Set (Fin (2 * M)) := {v ∈ U 2 | lamThree M (matchedEdge hμ v) = 1}
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hmateLab : ∀ v : Fin (2 * M),
      lamThree M (matchedEdge hμ v) = pairLabelThree (clsThree M v) (clsThree M (mate v)) :=
    fun v ↦ by
      change Sym2.lift _ (matchedEdge hμ v : Sym2 (Fin (2 * M))) = _; rw [coe_matchedEdge]; rfl
  have hC₁₀Eq : C₁₀ = U 0 := Set.Subset.antisymm (fun _ h ↦ h.1) fun v hv ↦
    ⟨hv, by rw [hmateLab v, hv, pairLabelThree_0_eq]⟩
  have hC₃₀Eq : C₃₀ = {v ∈ U 2 | mate v ∈ U 0} := by
    ext v; exact ⟨fun ⟨hv, hl⟩ ↦ ⟨hv, by
        rw [hmateLab v, hv, pairLabelThree_2_eq_zero_iff] at hl; exact hl⟩,
      fun ⟨hv, hm⟩ ↦ ⟨hv, by rw [hmateLab v, hv, hm]; rfl⟩⟩
  have hC₃₁Eq : C₃₁ = {v ∈ U 2 | mate v ∈ U 1} := by
    ext v; exact ⟨fun ⟨hv, hl⟩ ↦ ⟨hv, by
        rw [hmateLab v, hv, pairLabelThree_2_eq_one_iff] at hl; exact hl⟩,
      fun ⟨hv, hm⟩ ↦ ⟨hv, by rw [hmateLab v, hv, hm]; rfl⟩⟩
  let X₁₃ := C₃₀.ncard; let X₂₃ := C₃₁.ncard
  have hX₁₃Le : X₁₃ ≤ a := by
    rw [← hU₀]; dsimp [X₁₃]; rw [hC₃₀Eq, ncard_mate_mem_eq hμ]
    exact Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)
  have hX₂₃Le : X₂₃ ≤ b := by
    rw [← hU₁]; dsimp [X₂₃]; rw [hC₃₁Eq, ncard_mate_mem_eq hμ]
    exact Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)
  have hC₂₀Card : C₂₀.ncard = b - X₂₃ := by
    have hdiff : U 1 \ C₂₀ = {v ∈ U 1 | mate v ∈ U 2} := by
      ext v; refine ⟨fun ⟨hv, hn⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hm⟩ ↦ ⟨hv, fun ⟨_, hl⟩ ↦ ?_⟩⟩
      · by_contra hm
        exact hn ⟨hv, by rw [hmateLab v, hv, pairLabelThree_1_eq_zero_iff]; exact hm⟩
      · rw [hmateLab v, hv, hm] at hl; exact absurd hl (by decide)
    have hsub := ncard_sub_sdiff_eq (S := U 1) (T := C₂₀) fun _ h ↦ h.1
    rwa [hU₁, hdiff, ncard_mate_mem_eq hμ, ← hC₃₁Eq] at hsub
  let NonCrit := {e : VertexPair (2 * M) | ¬ IsCriticalEdge (lamThree M) μ e}
  let E₃ := {e : VertexPair (2 * M) | ∀ v ∈ (e : Sym2 (Fin (2 * M))), v ∈ U 2}
  let E₂₃ := {e : VertexPair (2 * M) |
    ∃ u ∈ U 1, ∃ v ∈ C₃₀ ∪ C₃₁, (e : Sym2 (Fin (2 * M))) = s(u, v)}
  let E₁₂ := {e : VertexPair (2 * M) | ∀ v ∈ (e : Sym2 (Fin (2 * M))), v ∈ C₁₀ ∪ C₂₀}
  let E₁₃ := {e : VertexPair (2 * M) | ∃ u ∈ C₁₀, ∃ v ∈ C₃₀, (e : Sym2 (Fin (2 * M))) = s(u, v)}
  have hcover : NonCrit ⊆ E₃ ∪ E₂₃ ∪ E₁₂ ∪ E₁₃ := by
    refine not_isCriticalEdge_ordered hμ (clsThree M) pairLabelThree pairLabelThree_symm
      (fun x y hxy ↦ by
        change Sym2.lift _ (mkVertexPair x y hxy : Sym2 (Fin (2 * M))) = _
        rw [coe_mkVertexPair]; rfl) fun u v hle _ huL hvL hs ↦ ?_
    rcases hfin3 (clsThree M u) with hu | hu | hu <;>
      rcases hfin3 (clsThree M v) with hv | hv | hv
    all_goals try (exfalso; rw [hu, hv] at hle; revert hle; decide)
    all_goals (rw [hu, hv] at huL hvL; simp only [pairLabelThree, Fin.isValue] at huL hvL)
    · left; right; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
        exact .inl (hC₁₀Eq ▸ ‹_›)
    · left; right; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact .inl (hC₁₀Eq ▸ hu)
      · exact .inr ⟨hv, by omega⟩
    · right; exact ⟨u, hC₁₀Eq ▸ hu, v, ⟨hv, by omega⟩, rfl⟩
    · left; right; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
        exact .inr ⟨‹_›, by omega⟩
    · left; left; right
      have hv01 : lamThree M (matchedEdge hμ v) = 0 ∨ lamThree M (matchedEdge hμ v) = 1 := by
        omega
      exact ⟨u, hu, v, hv01.elim (fun h ↦ .inl ⟨hv, h⟩) (fun h ↦ .inr ⟨hv, h⟩), rfl⟩
    · left; left; left; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  have hE₃Le : (E₃.ncard : ℝ) ≤ (c : ℝ) ^ 2 / 2 := by
    simpa [E₃, hU₂] using ncard_pairs_within_le_sq_div_two (U 2)
  have hE₂₃Le : E₂₃.ncard = b * (X₁₃ + X₂₃) := by
    have hd1 : Disjoint (U 1) (C₃₀ ∪ C₃₁) := Set.disjoint_union_right.mpr
      ⟨(hUdisj (by decide)).mono_right fun _ h ↦ h.1,
        (hUdisj (by decide)).mono_right fun _ h ↦ h.1⟩
    have hd2 : Disjoint C₃₀ C₃₁ :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by have := h1.2.symm.trans h2.2; omega
    rw [ncard_pairs_between_eq hd1, hU₁, Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)]
  have hE₁₂Le : (E₁₂.ncard : ℝ) ≤ (((a + b - X₂₃ : ℕ) : ℝ) ^ 2) / 2 := by
    have hd : Disjoint C₁₀ C₂₀ := (hUdisj (by decide)).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    have hu : (C₁₀ ∪ C₂₀).ncard = a + b - X₂₃ := by
      rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hC₁₀Eq, hU₀, hC₂₀Card]; omega
    simpa [E₁₂, hu] using ncard_pairs_within_le_sq_div_two (C₁₀ ∪ C₂₀)
  have hE₁₃Le : E₁₃.ncard = a * X₁₃ := by
    have hd : Disjoint C₁₀ C₃₀ :=
      (hUdisj (by decide : (0 : Fin 3) ≠ 2)).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    rw [ncard_pairs_between_eq hd, hC₁₀Eq, hU₀]
  have hNonCritN : NonCrit.ncard ≤ E₃.ncard + E₂₃.ncard + E₁₂.ncard + E₁₃.ncard :=
    (Set.ncard_le_ncard hcover (Set.toFinite _)).trans
      (ncard_union_le_add (ncard_union_le_add (Set.ncard_union_le _ _) le_rfl) le_rfl)
  have hsub : ((a + b - X₂₃ : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) - (X₂₃ : ℝ) := by
    rw [Nat.cast_sub (hX₂₃Le.trans (Nat.le_add_left _ _)), Nat.cast_add]
  rw [hsub] at hE₁₂Le
  have h1 : (NonCrit.ncard : ℝ) ≤ (E₃.ncard : ℝ) + (E₂₃.ncard : ℝ) + (E₁₂.ncard : ℝ) +
      (E₁₃.ncard : ℝ) := by exact_mod_cast hNonCritN
  rw [hE₂₃Le, hE₁₃Le] at h1; push_cast at h1
  have haLt : (M : ℝ) < 4 * ((a : ℝ) + 1) := by
    exact_mod_cast (by dsimp [a]; omega : M < 4 * (a + 1))
  have hbLt : (M : ℝ) < 2 * ((b : ℝ) + 1) := by
    exact_mod_cast (by dsimp [b]; omega : M < 2 * (b + 1))
  have hopt := opt_ineq_three (a := (a : ℝ)) (b := (b : ℝ)) (c := (c : ℝ))
    (x₁₃ := (X₁₃ : ℝ)) (x₂₃ := (X₂₃ : ℝ)) (M := (M : ℝ)) (Nat.cast_nonneg _)
    (by linarith [show (4 : ℝ) * (a : ℝ) ≤ (M : ℝ) by exact_mod_cast Nat.mul_div_le M 4])
    (by linarith [show (2 : ℝ) * (b : ℝ) ≤ (M : ℝ) by exact_mod_cast Nat.mul_div_le M 2])
    (by linarith) (by linarith)
    (by exact_mod_cast (by dsimp [a, b]; omega : b ≤ 2 * a + 1))
    (by exact_mod_cast (by dsimp [a, b, c]; omega : a + b + c = 2 * M))
    ⟨Nat.cast_nonneg _, by exact_mod_cast hX₁₃Le⟩ ⟨Nat.cast_nonneg _, by exact_mod_cast hX₂₃Le⟩
  have hsum := ncard_crit_add_nonCrit (2 * M) (lamThree M) μ
  have hchooseEq : (((2 * M).choose 2 : ℕ) : ℝ) = 2 * (M : ℝ) ^ 2 - (M : ℝ) := by
    rw [cast_two_mul_choose_two_prod hM]; ring
  have h1leM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

/-- Convergence `gammaPrimeAt 3 M → 3 / 8` as `M → ∞`. -/
theorem tendsto_gammaPrimeAt_three : Tendsto (gammaPrimeAt 3) atTop (nhds (3 / 8)) := by
  obtain ⟨C, _, hC⟩ := gammaAt_le_of_three_le (ℓ := 3) le_rfl; norm_num at hC
  have hlower : ∀ M : ℕ, 1 ≤ M →
      (3 / 8 : ℝ) - (53 / 8 : ℝ) / (2 * (M : ℝ) - 1) ≤ gammaPrimeAt 3 M := fun M hM ↦ by
    have hdiv := div_choose_two_mul_ge hM (A := 3 / 4) (B := 7) (L := 3 / 4 * (M : ℝ) ^ 2 - 7 * M)
      le_rfl
    have hdiv' : (3 / 8 : ℝ) - (53 / 8 : ℝ) / (2 * (M : ℝ) - 1) ≤
        (3 / 4 * (M : ℝ) ^ 2 - 7 * M) / (((2 * M).choose 2 : ℕ) : ℝ) := by linarith
    exact hdiv'.trans (le_gammaPrimeAt_of_labeling hM (lamThree M) lamThree_lt
      fun _ hμ ↦ lamThree_critical_ge hM hμ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_sub_div_two_mul_sub_one (3 / 8) (53 / 8))
    (tendsto_add_div_two_mul_sub_one (3 / 8) C) (eventually_atTop.mpr ⟨1, hlower⟩)
    (eventually_atTop.mpr ⟨1, fun M hM ↦ (gammaPrimeAt_le_gammaAt 3 M).trans (hC M hM)⟩)

/-- Convergence `gammaAt 3 M → 3 / 8` as `M → ∞`. -/
theorem tendsto_gammaAt_three : Tendsto (gammaAt 3) atTop (nhds (3 / 8)) := by
  obtain ⟨C, _, hC⟩ := gammaAt_le_of_three_le (ℓ := 3) le_rfl; norm_num at hC
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_gammaPrimeAt_three
    (tendsto_add_div_two_mul_sub_one (3 / 8) C)
    (Eventually.of_forall (gammaPrimeAt_le_gammaAt 3)) (eventually_atTop.mpr ⟨1, hC⟩)

/-- Exact value `γ'(3) = 3 / 8`. -/
theorem gammaPrime_three : gammaPrime 3 = 3 / 8 := by
  rw [gammaPrime_of_one_le (by norm_num)]; exact tendsto_gammaPrimeAt_three.limsup_eq

/-- Exact value `γ(3) = 3 / 8`. -/
theorem gamma_three : gamma 3 = 3 / 8 := by
  rw [gamma_of_one_le (by norm_num)]; exact tendsto_gammaAt_three.limsup_eq

/-- Exact `ℓ = 3` case of Theorem `\label{thm:l-labels}`: `γ'(3) = 3 / 8 ∧ γ(3) = 3 / 8`. -/
theorem thm_l_labels_three : gammaPrime 3 = 3 / 8 ∧ gamma 3 = 3 / 8 :=
  ⟨gammaPrime_three, gamma_three⟩

/-- Theorem `\label{thm:l-labels}` (lines 448–457):
`γ'(2) = γ(2) = 1 / 4`, `γ'(3) = γ(3) = 3 / 8`, and
`γ'(ℓ) ≤ γ(ℓ) ≤ 1 / 2 - 1 / (3 * 2 ^ (ℓ - 1) - 4 * ℓ + 8)` for all `ℓ ≥ 4`. -/
theorem thm_l_labels :
    gammaPrime 2 = 1 / 4 ∧ gamma 2 = 1 / 4 ∧ gammaPrime 3 = 3 / 8 ∧ gamma 3 = 3 / 8 ∧
    ∀ ℓ : ℕ, 4 ≤ ℓ →
      gammaPrime (ℓ : ℕ∞) ≤ gamma (ℓ : ℕ∞) ∧
      gamma (ℓ : ℕ∞) ≤ 1 / 2 - 1 / (3 * (2 : ℝ) ^ (ℓ - 1) - 4 * (ℓ : ℝ) + 8) :=
  ⟨gammaPrime_two, gamma_two, gammaPrime_three, gamma_three, fun ℓ hℓ ↦
    ⟨gammaPrime_le_gamma _, gamma_le_of_three_le (by omega)⟩⟩

/-! #### Lower Bound for `ℓ = 4` (`γ(4) ≥ γ'(4) ≥ 5 / 12`) -/

private def clsFour (k : ℕ) (v : Fin (2 * (6 * k))) : Fin 4 :=
  if v.val < k then 0 else if v.val < 3 * k then 1 else if v.val < 5 * k then 2 else 3

private def pairLabelFour : Fin 4 → Fin 4 → ℕ
  | 3, 3 => 3
  | 2, 3 => 2
  | 3, 2 => 2
  | 1, 3 => 1
  | 3, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

private theorem pairLabelFour_symm (a b : Fin 4) : pairLabelFour a b = pairLabelFour b a := by
  fin_cases a <;> fin_cases b <;> rfl
private theorem pairLabelFour_lt (a b : Fin 4) : pairLabelFour a b < 4 := by
  fin_cases a <;> fin_cases b <;> decide
private theorem pairLabelFour_0_eq (b : Fin 4) : pairLabelFour 0 b = 0 := by fin_cases b <;> rfl
private theorem pairLabelFour_1_eq_zero_iff (b : Fin 4) : pairLabelFour 1 b = 0 ↔ b ≠ 3 := by
  fin_cases b <;> decide
private theorem pairLabelFour_2_eq_zero_iff (b : Fin 4) :
    pairLabelFour 2 b = 0 ↔ b = 0 ∨ b = 1 := by fin_cases b <;> decide
private theorem pairLabelFour_2_le_one_iff (b : Fin 4) : pairLabelFour 2 b ≤ 1 ↔ b ≠ 3 := by
  fin_cases b <;> decide
private theorem pairLabelFour_3_eq_zero_iff (b : Fin 4) : pairLabelFour 3 b = 0 ↔ b = 0 := by
  fin_cases b <;> decide
private theorem pairLabelFour_3_le_one_iff (b : Fin 4) :
    pairLabelFour 3 b ≤ 1 ↔ b = 0 ∨ b = 1 := by fin_cases b <;> decide
private theorem pairLabelFour_3_le_two_iff (b : Fin 4) :
    pairLabelFour 3 b ≤ 2 ↔ b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> decide

private def lamFour (k : ℕ) (e : VertexPair (2 * (6 * k))) : ℕ :=
  Sym2.lift ⟨fun u v : Fin (2 * (6 * k)) ↦ pairLabelFour (clsFour k u) (clsFour k v),
    fun _ _ ↦ pairLabelFour_symm _ _⟩ (e : Sym2 (Fin (2 * (6 * k))))

private theorem lamFour_lt {k : ℕ} (e : VertexPair (2 * (6 * k))) : lamFour k e < 4 := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ u v =>
    exact pairLabelFour_lt _ _

private theorem opt_ineq_four {a b c d e : ℝ}
    (hb : 0 ≤ b) (he : 0 ≤ e) (h1 : a + d ≤ 1) (h2 : b + e ≤ 2) (h3 : b + c ≤ 2)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    31 + 5 * d + e + e ^ 2 / 2 + c ^ 2 / 2 + (3 - e) * (a + b) ≤ 42 := by
  have he2 : e ≤ 2 := by linarith
  have had : 5 * d + (3 - e) * a ≤ 5 := by nlinarith
  have hc2 : c ^ 2 / 2 ≤ (2 - b) ^ 2 / 2 := by nlinarith
  have hpos : 0 ≤ (2 - b - e) * (4 + b + e) + 4 * b * e := by
    have : 0 ≤ 2 - b - e := by linarith
    positivity
  have hid : (2 - b - e) * (4 + b + e) + 4 * b * e =
      2 * (4 - b - b ^ 2 / 2 - (1 - b) * e - e ^ 2 / 2) := by ring
  linarith

private theorem opt_ineq_four_scaled {x₁₃ x₂₃ x₃₄ x₁₄ x₂₄ k : ℝ}
    (hk : 0 < k) (hx₁₃ : 0 ≤ x₁₃) (hx₂₃ : 0 ≤ x₂₃) (hx₃₄ : 0 ≤ x₃₄) (hx₂₄ : 0 ≤ x₂₄)
    (h1 : x₁₃ + x₁₄ ≤ k) (h2 : x₂₃ + x₂₄ ≤ 2 * k) (h3 : x₂₃ + x₃₄ ≤ 2 * k) :
    (7 * k) ^ 2 / 2 + 2 * k * (x₁₄ + x₂₄ + x₃₄) + (2 * k - x₃₄) ^ 2 / 2 +
      2 * k * (x₁₄ + x₂₄) + (3 * k - x₂₄) ^ 2 / 2 + (3 * k - x₂₄) * (x₁₃ + x₂₃) +
      k * x₁₄ ≤ 42 * k ^ 2 := by
  have hopt := opt_ineq_four (a := x₁₃ / k) (b := x₂₃ / k) (c := x₃₄ / k) (d := x₁₄ / k)
    (e := x₂₄ / k) (by positivity) (by positivity)
    (by rw [← add_div, div_le_one hk]; exact h1)
    (by rw [← add_div, div_le_iff₀ hk]; exact h2)
    (by rw [← add_div, div_le_iff₀ hk]; exact h3) (by positivity) (by positivity)
  have hmul : k ^ 2 * (31 + 5 * (x₁₄ / k) + (x₂₄ / k) + (x₂₄ / k) ^ 2 / 2 + (x₃₄ / k) ^ 2 / 2 +
      (3 - x₂₄ / k) * (x₁₃ / k + x₂₃ / k)) ≤ 42 * k ^ 2 := by nlinarith
  have hid : k ^ 2 * (31 + 5 * (x₁₄ / k) + (x₂₄ / k) + (x₂₄ / k) ^ 2 / 2 + (x₃₄ / k) ^ 2 / 2 +
      (3 - x₂₄ / k) * (x₁₃ / k + x₂₃ / k)) =
      (7 * k) ^ 2 / 2 + 2 * k * (x₁₄ + x₂₄ + x₃₄) + (2 * k - x₃₄) ^ 2 / 2 +
      2 * k * (x₁₄ + x₂₄) + (3 * k - x₂₄) ^ 2 / 2 + (3 * k - x₂₄) * (x₁₃ + x₂₃) + k * x₁₄ := by
    have hkne : k ≠ 0 := hk.ne'; field_simp; ring
  linarith

private theorem lamFour_critical_ge {k : ℕ} (hk : 1 ≤ k)
    {μ : (⊤ : SimpleGraph (Fin (2 * (6 * k)))).Subgraph} (hμ : μ.IsPerfectMatching) :
    30 * (k : ℝ) ^ 2 - 6 * (k : ℝ) ≤
      ({e : VertexPair (2 * (6 * k)) | IsCriticalEdge (lamFour k) μ e}.ncard : ℝ) := by
  classical
  let A : Fin 4 → Set (Fin (2 * (6 * k))) := fun i ↦ {v | clsFour k v = i}
  have hAdisj : ∀ {i j : Fin 4}, i ≠ j → Disjoint (A i) (A j) :=
    fun hij ↦ disjoint_fibers (clsFour k) hij
  have hA₀ : (A 0).ncard = k := by
    rw [show A 0 = {v : Fin (2 * (6 * k)) | 0 ≤ v.val ∧ v.val < k} by
      ext v; simp only [A, clsFour, Set.mem_ofPred_eq]; split_ifs <;> omega]
    exact ncard_Ico_fin (Nat.zero_le _) (by omega)
  have hA₁ : (A 1).ncard = 2 * k := by
    rw [show A 1 = {v : Fin (2 * (6 * k)) | k ≤ v.val ∧ v.val < 3 * k} by
      ext v; simp only [A, clsFour, Set.mem_ofPred_eq]; split_ifs <;>
        first | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩ | omega,
      ncard_Ico_fin (by omega) (by omega : 3 * k ≤ 2 * (6 * k))]; omega
  have hA₂ : (A 2).ncard = 2 * k := by
    rw [show A 2 = {v : Fin (2 * (6 * k)) | 3 * k ≤ v.val ∧ v.val < 5 * k} by
      ext v; simp only [A, clsFour, Set.mem_ofPred_eq]; split_ifs <;>
        first | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩ | omega,
      ncard_Ico_fin (by omega) (by omega : 5 * k ≤ 2 * (6 * k))]; omega
  have hA₃ : (A 3).ncard = 7 * k := by
    rw [show A 3 = {v : Fin (2 * (6 * k)) | 5 * k ≤ v.val ∧ v.val < 2 * (6 * k)} by
      ext v; simp only [A, clsFour, Set.mem_ofPred_eq]; split_ifs <;>
        first | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩ |
          exact ⟨fun _ ↦ ⟨by omega, v.isLt⟩, fun _ ↦ rfl⟩,
      ncard_Ico_fin (by omega) (le_rfl : 2 * (6 * k) ≤ 2 * (6 * k))]; omega
  let mate : Fin (2 * (6 * k)) → Fin (2 * (6 * k)) := fun v ↦ matchedNeighbor hμ.1 (hμ.2 v)
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hmateLab : ∀ v : Fin (2 * (6 * k)),
      lamFour k (matchedEdge hμ v) = pairLabelFour (clsFour k v) (clsFour k (mate v)) :=
    fun v ↦ by
      change Sym2.lift _ (matchedEdge hμ v : Sym2 (Fin (2 * (6 * k)))) = _
      rw [coe_matchedEdge]; rfl
  let x₁₃ := {v ∈ A 0 | mate v ∈ A 2}.ncard; let x₁₄ := {v ∈ A 0 | mate v ∈ A 3}.ncard
  let x₂₃ := {v ∈ A 1 | mate v ∈ A 2}.ncard; let x₂₄ := {v ∈ A 1 | mate v ∈ A 3}.ncard
  let x₃₄ := {v ∈ A 2 | mate v ∈ A 3}.ncard
  have hx₁ : x₁₃ + x₁₄ ≤ k :=
    hA₀ ▸ ncard_mate_union2_le mate (hAdisj (by decide : (2 : Fin 4) ≠ 3))
  have hx₂ : x₂₃ + x₂₄ ≤ 2 * k :=
    hA₁ ▸ ncard_mate_union2_le mate (hAdisj (by decide : (2 : Fin 4) ≠ 3))
  have hx₃ : x₂₃ + x₃₄ ≤ 2 * k := by
    dsimp [x₂₃]; rw [ncard_mate_mem_eq hμ (A 1) (A 2)]
    exact hA₂ ▸ ncard_mate_union2_le mate (hAdisj (by decide : (1 : Fin 4) ≠ 3))
  let C₁₂₀ : Set (Fin (2 * (6 * k))) := {v ∈ A 0 ∪ A 1 | lamFour k (matchedEdge hμ v) = 0}
  let C₃₀ : Set (Fin (2 * (6 * k))) := {v ∈ A 2 | lamFour k (matchedEdge hμ v) = 0}
  let C₃₀₁ : Set (Fin (2 * (6 * k))) := {v ∈ A 2 | lamFour k (matchedEdge hμ v) ≤ 1}
  let C₄₀ : Set (Fin (2 * (6 * k))) := {v ∈ A 3 | lamFour k (matchedEdge hμ v) = 0}
  let C₄₀₁ : Set (Fin (2 * (6 * k))) := {v ∈ A 3 | lamFour k (matchedEdge hμ v) ≤ 1}
  let C₄₀₁₂ : Set (Fin (2 * (6 * k))) := {v ∈ A 3 | lamFour k (matchedEdge hμ v) ≤ 2}
  have hC₁₂₀Card : C₁₂₀.ncard = 3 * k - x₂₄ := by
    have hdiff : (A 0 ∪ A 1) \ C₁₂₀ = {v ∈ A 1 | mate v ∈ A 3} := by
      ext v; simp only [Set.mem_sdiff, C₁₂₀, Set.mem_union, Set.mem_ofPred_eq]
      rcases hfin4 (clsFour k v) with hv | hv | hv | hv
      · simp [A, hv, hmateLab v, pairLabelFour_0_eq]
      · refine ⟨fun ⟨_, hn⟩ ↦ ⟨hv, ?_⟩, fun ⟨_, hm⟩ ↦ ⟨.inr hv, fun ⟨_, hl⟩ ↦ ?_⟩⟩
        · by_contra hm
          exact hn ⟨.inr hv, by rw [hmateLab v, hv, pairLabelFour_1_eq_zero_iff]; exact hm⟩
        · rw [hmateLab v, hv, hm] at hl; exact absurd hl (by decide)
      · simp [A, hv]
      · simp [A, hv]
    have hsub := ncard_sub_sdiff_eq (S := A 0 ∪ A 1) (T := C₁₂₀) fun _ h ↦ h.1
    rw [Set.ncard_union_eq (hAdisj (by decide : (0 : Fin 4) ≠ 1))
        (Set.toFinite _) (Set.toFinite _),
      hA₀, hA₁, hdiff] at hsub; change _ = k + 2 * k - x₂₄ at hsub; omega
  have hC₃₀Card : C₃₀.ncard = x₁₃ + x₂₃ :=
    ncard_mate_union2_eq hμ (hAdisj (by decide : (0 : Fin 4) ≠ 1)) (by
      ext v; refine ⟨fun ⟨hv, hl⟩ ↦ ?_, fun h ↦ h.elim
        (fun ⟨hv, hm⟩ ↦ ⟨hv, by rw [hmateLab v, hv, hm]; rfl⟩)
        (fun ⟨hv, hm⟩ ↦ ⟨hv, by rw [hmateLab v, hv, hm]; rfl⟩)⟩
      rw [hmateLab v, hv, pairLabelFour_2_eq_zero_iff] at hl
      exact hl.elim (fun h ↦ .inl ⟨hv, h⟩) (fun h ↦ .inr ⟨hv, h⟩))
  have hC₃₀₁Card : C₃₀₁.ncard = 2 * k - x₃₄ := by
    have hdiff : A 2 \ C₃₀₁ = {v ∈ A 2 | mate v ∈ A 3} := by
      ext v; refine ⟨fun ⟨hv, hn⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hm⟩ ↦ ⟨hv, fun ⟨_, hl⟩ ↦ ?_⟩⟩
      · by_contra hm
        exact hn ⟨hv, by rw [hmateLab v, hv, pairLabelFour_2_le_one_iff]; exact hm⟩
      · rw [hmateLab v, hv, hm] at hl; exact absurd hl (by decide)
    have hsub := ncard_sub_sdiff_eq (S := A 2) (T := C₃₀₁) fun _ h ↦ h.1; rwa [hA₂, hdiff] at hsub
  have hC₄₀Card : C₄₀.ncard = x₁₄ := by
    rw [show C₄₀ = {v ∈ A 3 | mate v ∈ A 0} from by
      ext v; exact ⟨fun ⟨hv, hl⟩ ↦ ⟨hv, by
          rw [hmateLab v, hv, pairLabelFour_3_eq_zero_iff] at hl; exact hl⟩,
        fun ⟨hv, hm⟩ ↦ ⟨hv, by rw [hmateLab v, hv, hm]; rfl⟩⟩, ncard_mate_mem_eq hμ (A 3) (A 0)]
  have hC₄₀₁Card : C₄₀₁.ncard = x₁₄ + x₂₄ :=
    ncard_mate_union2_eq hμ (hAdisj (by decide : (0 : Fin 4) ≠ 1)) (by
      ext v; refine ⟨fun ⟨hv, hl⟩ ↦ ?_, fun h ↦ h.elim
        (fun ⟨hv, hm⟩ ↦ ⟨hv, by rw [hmateLab v, hv, hm]; decide⟩)
        (fun ⟨hv, hm⟩ ↦ ⟨hv, by rw [hmateLab v, hv, hm]; decide⟩)⟩
      rw [hmateLab v, hv, pairLabelFour_3_le_one_iff] at hl
      exact hl.elim (fun h ↦ .inl ⟨hv, h⟩) (fun h ↦ .inr ⟨hv, h⟩))
  have hC₄₀₁₂Card : C₄₀₁₂.ncard = x₁₄ + x₂₄ + x₃₄ := by
    have heq : C₄₀₁₂ = C₄₀₁ ∪ {v ∈ A 3 | mate v ∈ A 2} := by
      ext v; refine ⟨fun ⟨hv, hl⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hv, hl⟩ ↦ ⟨hv, by omega⟩)
        fun ⟨hv, hm⟩ ↦ ⟨hv, by rw [hmateLab v, hv, hm]; decide⟩⟩
      rw [hmateLab v, hv, pairLabelFour_3_le_two_iff] at hl
      rcases hl with h | h | h
      · exact .inl ⟨hv, by rw [hmateLab v, hv, h]; decide⟩
      · exact .inl ⟨hv, by rw [hmateLab v, hv, h]; decide⟩
      · exact .inr ⟨hv, h⟩
    have hd2 : Disjoint C₄₀₁ {v ∈ A 3 | mate v ∈ A 2} :=
      Set.disjoint_left.mpr fun v ⟨hv, hl⟩ ⟨_, hm⟩ ↦ by
        rw [hmateLab v, hv, hm] at hl; exact absurd hl (by decide)
    rw [heq, Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _), hC₄₀₁Card,
      ncard_mate_mem_eq hμ (A 3) (A 2)]
  let NonCrit := {e : VertexPair (2 * (6 * k)) | ¬ IsCriticalEdge (lamFour k) μ e}
  let E₁ := {e : VertexPair (2 * (6 * k)) | ∀ v ∈ (e : Sym2 (Fin (2 * (6 * k)))), v ∈ A 3}
  let E₂ := {e : VertexPair (2 * (6 * k)) |
    ∃ u ∈ A 2, ∃ v ∈ C₄₀₁₂, (e : Sym2 (Fin (2 * (6 * k)))) = s(u, v)}
  let E₃ := {e : VertexPair (2 * (6 * k)) | ∀ v ∈ (e : Sym2 (Fin (2 * (6 * k)))), v ∈ C₃₀₁}
  let E₄ := {e : VertexPair (2 * (6 * k)) |
    ∃ u ∈ A 1, ∃ v ∈ C₄₀₁, (e : Sym2 (Fin (2 * (6 * k)))) = s(u, v)}
  let E₅ := {e : VertexPair (2 * (6 * k)) | ∀ v ∈ (e : Sym2 (Fin (2 * (6 * k)))), v ∈ C₁₂₀}
  let E₆ := {e : VertexPair (2 * (6 * k)) |
    ∃ u ∈ C₁₂₀, ∃ v ∈ C₃₀, (e : Sym2 (Fin (2 * (6 * k)))) = s(u, v)}
  let E₇ := {e : VertexPair (2 * (6 * k)) |
    ∃ u ∈ A 0, ∃ v ∈ C₄₀, (e : Sym2 (Fin (2 * (6 * k)))) = s(u, v)}
  have hcover : NonCrit ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ := by
    refine not_isCriticalEdge_ordered hμ (clsFour k) pairLabelFour pairLabelFour_symm
      (fun x y hxy ↦ by
        change Sym2.lift _ (mkVertexPair x y hxy : Sym2 (Fin (2 * (6 * k)))) = _
        rw [coe_mkVertexPair]; rfl) fun u v hle _ huL hvL hs ↦ ?_
    rcases hfin4 (clsFour k u) with hu | hu | hu | hu <;>
      rcases hfin4 (clsFour k v) with hv | hv | hv | hv
    all_goals try (exfalso; rw [hu, hv] at hle; revert hle; decide)
    all_goals (rw [hu, hv] at huL hvL; simp only [pairLabelFour, Fin.isValue] at huL hvL)
    · left; left; right; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
        exact ⟨.inl ‹_›, by omega⟩
    · left; left; right; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨.inl hu, by omega⟩
      · exact ⟨.inr hv, by omega⟩
    · left; right; exact ⟨u, ⟨.inl hu, by omega⟩, v, ⟨hv, by omega⟩, rfl⟩
    · right; exact ⟨u, hu, v, ⟨hv, by omega⟩, rfl⟩
    · left; left; right; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
        exact ⟨.inr ‹_›, by omega⟩
    · left; right; exact ⟨u, ⟨.inr hu, by omega⟩, v, ⟨hv, by omega⟩, rfl⟩
    · left; left; left; right; exact ⟨u, hu, v, ⟨hv, hvL⟩, rfl⟩
    · left; left; left; left; right; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
        exact ⟨‹_›, by omega⟩
    · left; left; left; left; left; right; exact ⟨u, hu, v, ⟨hv, hvL⟩, rfl⟩
    · left; left; left; left; left; left
      intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  have hsub3 : ((3 * k - x₂₄ : ℕ) : ℝ) = 3 * (k : ℝ) - (x₂₄ : ℝ) := by
    rw [Nat.cast_sub (by omega : x₂₄ ≤ 3 * k)]; push_cast; rfl
  have hE₁ : (E₁.ncard : ℝ) ≤ (7 * (k : ℝ)) ^ 2 / 2 := by
    simpa [E₁, hA₃] using ncard_pairs_within_le_sq_div_two (A 3)
  have hE₂ : (E₂.ncard : ℝ) = 2 * (k : ℝ) * ((x₁₄ : ℝ) + (x₂₄ : ℝ) + (x₃₄ : ℝ)) := by
    rw [ncard_pairs_between_eq ((hAdisj (by decide : (2 : Fin 4) ≠ 3)).mono_right
      (fun _ (h : _ ∈ C₄₀₁₂) ↦ h.1)), hA₂, hC₄₀₁₂Card]; push_cast; ring
  have hE₃ : (E₃.ncard : ℝ) ≤ (2 * (k : ℝ) - (x₃₄ : ℝ)) ^ 2 / 2 := by
    have hsub : ((2 * k - x₃₄ : ℕ) : ℝ) = 2 * (k : ℝ) - (x₃₄ : ℝ) := by
      rw [Nat.cast_sub (by omega : x₃₄ ≤ 2 * k)]; push_cast; rfl
    simpa [E₃, hC₃₀₁Card, hsub] using ncard_pairs_within_le_sq_div_two C₃₀₁
  have hE₄ : (E₄.ncard : ℝ) = 2 * (k : ℝ) * ((x₁₄ : ℝ) + (x₂₄ : ℝ)) := by
    rw [ncard_pairs_between_eq ((hAdisj (by decide : (1 : Fin 4) ≠ 3)).mono_right
      (fun _ (h : _ ∈ C₄₀₁) ↦ h.1)), hA₁, hC₄₀₁Card]; push_cast; ring
  have hE₅ : (E₅.ncard : ℝ) ≤ (3 * (k : ℝ) - (x₂₄ : ℝ)) ^ 2 / 2 := by
    simpa [E₅, hC₁₂₀Card, hsub3] using ncard_pairs_within_le_sq_div_two C₁₂₀
  have hE₆ : (E₆.ncard : ℝ) = (3 * (k : ℝ) - (x₂₄ : ℝ)) * ((x₁₃ : ℝ) + (x₂₃ : ℝ)) := by
    have hd : Disjoint C₁₂₀ C₃₀ := (Set.disjoint_union_left.mpr
      ⟨hAdisj (by decide : (0 : Fin 4) ≠ 2), hAdisj (by decide : (1 : Fin 4) ≠ 2)⟩).mono
      (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    rw [ncard_pairs_between_eq hd, hC₁₂₀Card, hC₃₀Card, Nat.cast_mul, hsub3, Nat.cast_add]
  have hE₇ : (E₇.ncard : ℝ) = (k : ℝ) * (x₁₄ : ℝ) := by
    rw [ncard_pairs_between_eq ((hAdisj (by decide : (0 : Fin 4) ≠ 3)).mono_right
      (fun _ (h : _ ∈ C₄₀) ↦ h.1)), hA₀, hC₄₀Card]; push_cast; rfl
  have hNonCritN : NonCrit.ncard ≤
      E₁.ncard + E₂.ncard + E₃.ncard + E₄.ncard + E₅.ncard + E₆.ncard + E₇.ncard :=
    (Set.ncard_le_ncard hcover (Set.toFinite _)).trans
      (ncard_union_le_add (ncard_union_le_add (ncard_union_le_add (ncard_union_le_add
        (ncard_union_le_add (Set.ncard_union_le _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
  have h1 : (NonCrit.ncard : ℝ) ≤ (E₁.ncard : ℝ) + (E₂.ncard : ℝ) + (E₃.ncard : ℝ) +
      (E₄.ncard : ℝ) + (E₅.ncard : ℝ) + (E₆.ncard : ℝ) + (E₇.ncard : ℝ) := by
    exact_mod_cast hNonCritN
  have hopt := opt_ineq_four_scaled (by positivity : (0 : ℝ) < k) (x₁₄ := (x₁₄ : ℝ))
    (Nat.cast_nonneg x₁₃) (Nat.cast_nonneg x₂₃) (Nat.cast_nonneg x₃₄) (Nat.cast_nonneg x₂₄)
    (by exact_mod_cast hx₁) (by exact_mod_cast hx₂) (by exact_mod_cast hx₃)
  have hsum := ncard_crit_add_nonCrit (2 * (6 * k)) (lamFour k) μ
  have hchooseEq : (((2 * (6 * k)).choose 2 : ℕ) : ℝ) = 72 * (k : ℝ) ^ 2 - 6 * (k : ℝ) := by
    rw [cast_two_mul_choose_two_prod (by omega : 1 ≤ 6 * k)]; push_cast; ring
  linarith

/-- Lower bound `5 / 12 ≤ γ'(4)` (lines 753–762). -/
theorem gammaPrime_four_ge : 5 / 12 ≤ gammaPrime 4 := by
  rw [gammaPrime_of_one_le (by norm_num)]
  have hbound : ∀ k : ℕ, 1 ≤ k →
      (5 / 12 : ℝ) - (7 / 12 : ℝ) / (2 * ((6 * k : ℕ) : ℝ) - 1) ≤ gammaPrimeAt 4 (6 * k) := by
    intro k hk
    have hdiv := div_choose_two_mul_ge (M := 6 * k) (A := (5 / 6 : ℝ)) (B := (1 : ℝ))
      (L := 30 * (k : ℝ) ^ 2 - 6 * (k : ℝ)) (by omega) (by push_cast; ring_nf; exact le_rfl)
    have hdiv' : (5 / 12 : ℝ) - (7 / 12 : ℝ) / (2 * ((6 * k : ℕ) : ℝ) - 1) ≤
        (30 * (k : ℝ) ^ 2 - 6 * (k : ℝ)) / (((2 * (6 * k)).choose 2 : ℕ) : ℝ) := by linarith
    exact hdiv'.trans (le_gammaPrimeAt_of_labeling (by omega) (lamFour k) lamFour_lt
      fun _ hμ ↦ lamFour_critical_ge hk hμ)
  have htend : Tendsto (fun k : ℕ ↦ (5 / 12 : ℝ) - (7 / 12 : ℝ) / (2 * ((6 * k : ℕ) : ℝ) - 1))
      atTop (nhds (5 / 12)) := (tendsto_sub_div_two_mul_sub_one (5 / 12) (7 / 12)).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  exact le_of_forall_lt_imp_le_of_dense fun y hy ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (Ici_mem_nhds hy))
    refine le_limsup_of_frequently_le (frequently_atTop.mpr fun M₀ ↦ ?_)
      (isBoundedUnder_le_gammaPrimeAt 4)
    let k := max 1 (max K M₀)
    exact ⟨6 * k, by omega,
      (hK k (le_trans (le_max_left _ _) (le_max_right _ _))).trans (hbound k (le_max_left _ _))⟩

/-- Lower bound `5 / 12 ≤ γ(4)` (lines 753–762). -/
theorem gamma_four_ge : 5 / 12 ≤ gamma 4 :=
  gammaPrime_four_ge.trans (gammaPrime_le_gamma 4)

end Papers.arxiv_2310_06826
