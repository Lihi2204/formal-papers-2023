module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cai fangzhou, "Feldman-Katok pseudo-orbits
   and topological pressure", arXiv:2305.04057, https://arxiv.org/abs/2305.04057. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04057.Common
public import Papers.arxiv_2305_04057.PseudoOrbits

/-!
# Feldman–Katok Pseudo-Orbit Partition Sums and Separated Characterization

Formalization of the definitions and Lemma 2.7 of Section 2.2 of Fangzhou Cai,
*Feldman-Katok pseudo-orbits and topological pressure* (`arXiv:2305.04057`): sequence
$(n, \varepsilon)$-spanning and $(n, \varepsilon)$-separated sets in $X^{\mathbb{N}}$,
Feldman–Katok pseudo-orbit partition sums `fkpoSpanSum` and `fkpoSepSum`, the pseudo-orbit
pressure `pfkpo`, its separated-set characterization (Lemma 2.7), the lower bound
$P(X, T, f) \le PFKPO(X, T, f)$, and submultiplicative covering sums `fkpoCovSum`.

## Main declarations

- `Papers.arxiv_2305_04057.IsSeqSeparated`, `Papers.arxiv_2305_04057.IsSeqSpanning`,
  `Papers.arxiv_2305_04057.seqBirkhoffSum`: sequence separation, spanning, and Birkhoff sums.
- `Papers.arxiv_2305_04057.fkpoSpanSum`, `Papers.arxiv_2305_04057.fkpoSepSum`,
  `Papers.arxiv_2305_04057.pfkpoEpsDelta`, `Papers.arxiv_2305_04057.pfkpoEps`,
  `Papers.arxiv_2305_04057.pfkpo`, `Papers.arxiv_2305_04057.tendsto_pfkpoEps_eq_pfkpo`:
  Feldman–Katok pseudo-orbit partition sums and topological pressure $PFKPO(X, T, f)$.
- `Papers.arxiv_2305_04057.pfkpo_eq_sep`: separated-set formula for $PFKPO(X, T, f)$
  (Lemma 2.7).
- `Papers.arxiv_2305_04057.topologicalPressure_le_pfkpo`: lower bound
  $P(X, T, f) \le PFKPO(X, T, f)$.
- `Papers.arxiv_2305_04057.IsSeqBowenCover`, `Papers.arxiv_2305_04057.fkpoCovSum`,
  `Papers.arxiv_2305_04057.expGrowthSup_fkpoCovSum_le_log_div`,
  `Papers.arxiv_2305_04057.fkpoSepSum_two_mul_le_fkpoCovSum`: submultiplicative sequence Bowen
  covering sums.

## Source correspondence

Corresponds to Section 2.2 (lines 264–332 and 423–428) of `main.tex`
(`arXiv:2305.04057`):
- Definitions of $(n, \varepsilon)$-separated/spanning sets, `FKPOsp`, `FKPOsr`, and `PFKPO`:
  `IsSeqSeparated`, `IsSeqSpanning`, `seqBirkhoffSum`, `fkpoSpanSum`, `fkpoSepSum`,
  `pfkpoEpsDelta`, `pfkpoEps`, `pfkpo`, `tendsto_pfkpoEps_eq_pfkpo`.
- Lemma 2.7: `pfkpo_eq_sep`.
- Lower bound and covering sum estimates for Theorem 2.8:
  `topologicalPressure_le_pfkpo`, `fkpoCovSum`, `expGrowthSup_fkpoCovSum_le_log_div`,
  `fkpoSepSum_two_mul_le_fkpoCovSum`.

## Formalization Notes

None.
-/

public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology
open scoped Topology NNReal

namespace Papers.arxiv_2305_04057

section SequencePressureDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Sequence $(n, \varepsilon)$-separated predicate on `Y : Set (ℕ → X)`: `E ⊆ Y` and distinct
sequences in `E` separate by strictly more than `ε` at some index `i < n`. -/
@[expose] def IsSeqSeparated (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) (E : Set (ℕ → X)) : Prop :=
  E ⊆ Y ∧ E.Pairwise fun x y ↦ ∃ i < n, ε < dist (x i) (y i)

/-- Definitional unfolding of `IsSeqSeparated`. -/
lemma isSeqSeparated_def (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) (E : Set (ℕ → X)) :
    IsSeqSeparated Y n ε E = (E ⊆ Y ∧ E.Pairwise fun x y ↦ ∃ i < n, ε < dist (x i) (y i)) := rfl

/-- Characterization of `IsSeqSeparated`. -/
@[simp, grind =]
lemma isSeqSeparated_iff {Y : Set (ℕ → X)} {n : ℕ} {ε : ℝ} {E : Set (ℕ → X)} :
    IsSeqSeparated Y n ε E ↔ E ⊆ Y ∧ E.Pairwise fun x y ↦ ∃ i < n, ε < dist (x i) (y i) :=
  Iff.rfl

/-- Sequence $(n, \varepsilon)$-spanning predicate for `Y : Set (ℕ → X)`: every `x ∈ Y` lies
strictly within `ε` of some `y ∈ F` at every coordinate `i < n`. -/
@[expose] def IsSeqSpanning (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) (F : Set (ℕ → X)) : Prop :=
  ∀ x ∈ Y, ∃ y ∈ F, ∀ i < n, dist (x i) (y i) < ε

/-- Definitional unfolding of `IsSeqSpanning`. -/
lemma isSeqSpanning_def (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) (F : Set (ℕ → X)) :
    IsSeqSpanning Y n ε F = (∀ x ∈ Y, ∃ y ∈ F, ∀ i < n, dist (x i) (y i) < ε) := rfl

/-- Characterization of `IsSeqSpanning`. -/
@[simp, grind =]
lemma isSeqSpanning_iff {Y : Set (ℕ → X)} {n : ℕ} {ε : ℝ} {F : Set (ℕ → X)} :
    IsSeqSpanning Y n ε F ↔ ∀ x ∈ Y, ∃ y ∈ F, ∀ i < n, dist (x i) (y i) < ε := Iff.rfl

/-- Finite Birkhoff sum $\sum_{i=0}^{n-1} f(x_i)$ along a sequence `x : ℕ → X`. -/
@[expose] def seqBirkhoffSum (f : X → ℝ) (n : ℕ) (x : ℕ → X) : ℝ :=
  ∑ i ∈ Finset.range n, f (x i)

omit [PseudoMetricSpace X] in
/-- Definitional unfolding of `seqBirkhoffSum`. -/
lemma seqBirkhoffSum_def (f : X → ℝ) (n : ℕ) (x : ℕ → X) :
    seqBirkhoffSum f n x = ∑ i ∈ Finset.range n, f (x i) := rfl

omit [PseudoMetricSpace X] in
/-- At horizon `0`, `seqBirkhoffSum` vanishes. -/
@[simp]
lemma seqBirkhoffSum_zero (f : X → ℝ) (x : ℕ → X) : seqBirkhoffSum f 0 x = 0 := by
  simp [seqBirkhoffSum_def]

omit [PseudoMetricSpace X] in
/-- Successor recurrence for `seqBirkhoffSum`. -/
@[simp]
lemma seqBirkhoffSum_succ (f : X → ℝ) (n : ℕ) (x : ℕ → X) :
    seqBirkhoffSum f (n + 1) x = seqBirkhoffSum f n x + f (x n) := by
  simp [seqBirkhoffSum_def, Finset.sum_range_succ]

omit [PseudoMetricSpace X] in
/-- Triangle-inequality bound `|seqBirkhoffSum f n x| ≤ n * C` from `∀ x, |f x| ≤ C`. -/
lemma abs_seqBirkhoffSum_le_mul (f : X → ℝ) {C : ℝ} (hC : ∀ x : X, |f x| ≤ C)
    (n : ℕ) (x : ℕ → X) : |seqBirkhoffSum f n x| ≤ (n : ℝ) * C := by
  rw [seqBirkhoffSum_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hC (x i)).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul]))

/-- Infimum spanning partition sum $FKPOsp_{n,\varepsilon;\alpha,\delta}(X, T, f)$ in `ℝ≥0∞`. -/
@[expose] noncomputable def fkpoSpanSum (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (F : Finset (ℕ → X)) (_ : IsSeqSpanning (fkPseudoOrbitSet T α δ Nδ) n ε F),
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x))

/-- Definitional unfolding of `fkpoSpanSum`. -/
lemma fkpoSpanSum_def (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ) (ε : ℝ) :
    fkpoSpanSum T f α δ Nδ n ε =
      ⨅ (F : Finset (ℕ → X)) (_ : IsSeqSpanning (fkPseudoOrbitSet T α δ Nδ) n ε F),
        ∑ x ∈ F, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x)) := rfl

/-- Any finite `(n, ε)`-spanning set bounds `fkpoSpanSum` from above. -/
lemma fkpoSpanSum_le_of_isSeqSpanning {T : X → X} {f : X → ℝ} {α δ : ℝ} {Nδ n : ℕ} {ε : ℝ}
    {F : Finset (ℕ → X)} (hF : IsSeqSpanning (fkPseudoOrbitSet T α δ Nδ) n ε F) :
    fkpoSpanSum T f α δ Nδ n ε ≤ ∑ x ∈ F, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x)) :=
  iInf₂_le (f := fun (G : Finset (ℕ → X)) (_ : IsSeqSpanning (fkPseudoOrbitSet T α δ Nδ) n ε G) ↦
    ∑ x ∈ G, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x))) F hF

/-- Antitonicity of `fkpoSpanSum` in the radius parameter `ε`. -/
lemma fkpoSpanSum_antitone_eps (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ) :
    Antitone fun ε : ℝ ↦ fkpoSpanSum T f α δ Nδ n ε := fun _ _ hε ↦
  biInf_mono fun _ hF x hx ↦
    let ⟨y, hy, hxy⟩ := hF x hx; ⟨y, hy, fun i hi ↦ (hxy i hi).trans_le hε⟩

/-- Supremum separated partition sum $FKPOsr_{n,\varepsilon;\alpha,\delta}(X, T, f)$ in `ℝ≥0∞`. -/
@[expose] noncomputable def fkpoSepSum (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨆ (E : Finset (ℕ → X)) (_ : IsSeqSeparated (fkPseudoOrbitSet T α δ Nδ) n ε E),
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x))

/-- Definitional unfolding of `fkpoSepSum`. -/
lemma fkpoSepSum_def (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ) (ε : ℝ) :
    fkpoSepSum T f α δ Nδ n ε =
      ⨆ (E : Finset (ℕ → X)) (_ : IsSeqSeparated (fkPseudoOrbitSet T α δ Nδ) n ε E),
        ∑ x ∈ E, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x)) := rfl

/-- Any finite `(n, ε)`-separated subset bounds `fkpoSepSum` from below. -/
lemma le_fkpoSepSum_of_isSeqSeparated {T : X → X} {f : X → ℝ} {α δ : ℝ} {Nδ n : ℕ} {ε : ℝ}
    {E : Finset (ℕ → X)} (hE : IsSeqSeparated (fkPseudoOrbitSet T α δ Nδ) n ε E) :
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x)) ≤ fkpoSepSum T f α δ Nδ n ε :=
  le_iSup₂ (f := fun (G : Finset (ℕ → X)) (_ : IsSeqSeparated (fkPseudoOrbitSet T α δ Nδ) n ε G) ↦
    ∑ x ∈ G, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x))) E hE

/-- Antitonicity of `fkpoSepSum` in the radius parameter `ε`. -/
lemma fkpoSepSum_antitone_eps (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ) :
    Antitone fun ε : ℝ ↦ fkpoSepSum T f α δ Nδ n ε := fun _ _ hε ↦
  biSup_mono fun _ hE ↦ ⟨hE.1, fun _ hx _ hy hne ↦
    let ⟨i, hi, hdist⟩ := hE.2 hx hy hne; ⟨i, hi, hε.trans_lt hdist⟩⟩

/-- Scale-level Feldman–Katok pseudo-orbit pressure $PFKPO(X, T, f, \varepsilon, \delta)$. -/
@[expose] noncomputable def pfkpoEpsDelta (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) (ε δ : ℝ) : EReal :=
  ⨅ (α : ℝ) (_ : 0 < α), expGrowthSup fun n ↦ fkpoSpanSum T f α δ (Nδ δ) n ε

/-- Definitional unfolding of `pfkpoEpsDelta`. -/
lemma pfkpoEpsDelta_def (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) (ε δ : ℝ) :
    pfkpoEpsDelta T f Nδ ε δ =
      ⨅ (α : ℝ) (_ : 0 < α), expGrowthSup fun n ↦ fkpoSpanSum T f α δ (Nδ δ) n ε := rfl

/-- Antitonicity of `pfkpoEpsDelta` in the radius parameter `ε`. -/
lemma pfkpoEpsDelta_antitone_eps (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) (δ : ℝ) :
    Antitone fun ε : ℝ ↦ pfkpoEpsDelta T f Nδ ε δ := fun _ _ hε ↦
  le_iInf₂ fun α hα ↦ (iInf₂_le α hα).trans
    (expGrowthSup_monotone fun n ↦ fkpoSpanSum_antitone_eps T f α δ (Nδ δ) n hε)

/-- Radius-level Feldman–Katok pseudo-orbit pressure $PFKPO(X, T, f, \varepsilon)$. -/
@[expose] noncomputable def pfkpoEps (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) (ε : ℝ) : EReal :=
  limsup (fun δ ↦ pfkpoEpsDelta T f Nδ ε δ) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `pfkpoEps`. -/
lemma pfkpoEps_def (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) (ε : ℝ) :
    pfkpoEps T f Nδ ε = limsup (fun δ ↦ pfkpoEpsDelta T f Nδ ε δ) (𝓝[>] (0 : ℝ)) := rfl

/-- Antitonicity of `pfkpoEps` in `ε`. -/
lemma pfkpoEps_antitone (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) :
    Antitone fun ε : ℝ ↦ pfkpoEps T f Nδ ε := fun _ _ hε ↦
  limsup_le_limsup (Eventually.of_forall fun δ ↦ pfkpoEpsDelta_antitone_eps T f Nδ δ hε)

/-- Topological pressure with respect to Feldman–Katok pseudo-orbits $PFKPO(X, T, f)$. -/
@[expose] noncomputable def pfkpo (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), pfkpoEps T f Nδ ε

/-- Definitional unfolding of `pfkpo`. -/
lemma pfkpo_def (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) :
    pfkpo T f Nδ = ⨆ (ε : ℝ) (_ : 0 < ε), pfkpoEps T f Nδ ε := rfl

/-- Monotone convergence `pfkpoEps T f Nδ ε → pfkpo T f Nδ` as `ε → 0⁺`. -/
theorem tendsto_pfkpoEps_eq_pfkpo (T : X → X) (f : X → ℝ) (Nδ : ℝ → ℕ) :
    Tendsto (fun ε : ℝ ↦ pfkpoEps T f Nδ ε) (𝓝[>] (0 : ℝ)) (𝓝 (pfkpo T f Nδ)) := by
  have hsSup : (⨆ (ε : ℝ) (_ : 0 < ε), pfkpoEps T f Nδ ε) =
      sSup ((fun ε : ℝ ↦ pfkpoEps T f Nδ ε) '' Set.Ioi (0 : ℝ)) := by
    simpa only [Set.mem_Ioi] using
      (sSup_image (f := fun ε : ℝ ↦ pfkpoEps T f Nδ ε) (s := Set.Ioi (0 : ℝ))).symm
  rw [pfkpo_def, hsSup]
  exact AntitoneOn.tendsto_nhdsGT (fun _ _ _ _ h ↦ pfkpoEps_antitone T f Nδ h) (OrderTop.bddAbove _)

end SequencePressureDefs

section SeparatedCharacterization

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Order characterization in `EReal`: `a ≤ b` whenever `a ≤ b + η` for every `η > 0`. -/
lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ η : ℝ, 0 < η → a ≤ b + (η : EReal)) : a ≤ b := by
  cases a <;> cases b <;> try exact le_rfl
  · exact bot_le
  · exact bot_le
  · have h1 := h 1 zero_lt_one; rw [EReal.bot_add] at h1
    exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
  · rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt; rename_i r s
    have h1 := h ((r - s) / 2) (half_pos (sub_pos.mpr hlt))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith
  · exact le_top
  · have h1 := h 1 zero_lt_one; rw [EReal.bot_add] at h1
    exact absurd h1 (not_le_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans (EReal.coe_lt_top 0)))
  · rename_i s; have h1 := h 1 zero_lt_one; rw [← EReal.coe_add] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top (s + 1)))

private lemma ereal_limsup_const_add_le {α : Type*} {l : Filter α} (c : ℝ) (g : α → EReal) :
    limsup (fun a ↦ (c : EReal) + g a) l ≤ (c : EReal) + limsup g l := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · simp
  · have : l.NeBot := ⟨hl⟩
    cases hlim : limsup g l with
    | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot c)]; exact le_top
    | bot =>
      simp only [EReal.add_bot]
      suffices h : ∀ M : ℝ, limsup (fun a ↦ (c : EReal) + g a) l ≤ (M : EReal) by
        cases hL : limsup (fun a ↦ (c : EReal) + g a) l with
        | bot => exact le_rfl
        | coe r => have := h (r - 1); rw [hL, EReal.coe_le_coe_iff] at this; linarith
        | top => exact absurd (h 0) (by rw [hL]; exact not_le_of_gt (EReal.coe_lt_top 0))
      intro M
      refine limsup_le_of_le (by isBoundedDefault)
        ((eventually_lt_of_limsup_lt (hlim ▸ EReal.bot_lt_coe (M - c))).mono fun a ha ↦ ?_)
      cases hga : g a with
      | bot => simp
      | coe r =>
        rw [hga, EReal.coe_lt_coe_iff] at ha; rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      | top => rw [hga] at ha; exact absurd ha (not_lt.mpr le_top)
    | coe L =>
      refine ereal_le_of_forall_pos_le_add fun η hη ↦ ?_
      rw [← EReal.coe_add, ← EReal.coe_add, add_assoc]
      have hlt : limsup g l < ((L + η : ℝ) : EReal) := by rw [hlim, EReal.coe_lt_coe_iff]; linarith
      refine limsup_le_of_le (by isBoundedDefault)
        ((eventually_lt_of_limsup_lt hlt).mono fun a ha ↦ ?_)
      cases hga : g a with
      | bot => simp
      | coe r =>
        rw [hga, EReal.coe_lt_coe_iff] at ha; rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      | top => rw [hga] at ha; exact absurd ha (not_lt.mpr le_top)

/-- Commuting an additive constant `c : ℝ` past a nonempty `⨅` in `EReal`. -/
lemma ereal_le_const_add_iInf₂ {ι : Type*} {P : ι → Prop} (_hne : ∃ x, P x)
    {a : EReal} (c : ℝ) {f : ι → EReal} (h : ∀ x, P x → a ≤ (c : EReal) + f x) :
    a ≤ (c : EReal) + ⨅ (x : ι) (_ : P x), f x := by
  have hlt_imp : ∀ M : ℝ, (⨅ (x : ι) (_ : P x), f x) < (M : EReal) →
      a ≤ ((c + M : ℝ) : EReal) := fun M hlt ↦ by
    obtain ⟨x, hx1⟩ := iInf_lt_iff.mp hlt; obtain ⟨hx, hx2⟩ := iInf_lt_iff.mp hx1
    exact (h x hx).trans ((add_le_add le_rfl hx2.le).trans_eq (EReal.coe_add c M).symm)
  cases hinf : ⨅ (x : ι) (_ : P x), f x with
  | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot c)]; exact le_top
  | bot =>
    rw [EReal.add_bot]
    have hM : ∀ M : ℝ, a ≤ (M : EReal) := fun M ↦ by
      have := hlt_imp (M - c) (hinf ▸ EReal.bot_lt_coe (M - c)); rwa [add_sub_cancel] at this
    cases ha : a with
    | bot => exact le_rfl
    | coe r => have := hM (r - 1); rw [ha, EReal.coe_le_coe_iff] at this; linarith
    | top => exact absurd (hM 0) (by rw [ha]; exact not_le_of_gt (EReal.coe_lt_top 0))
  | coe s =>
    refine ereal_le_of_forall_pos_le_add fun κ hκ ↦ ?_
    rw [← EReal.coe_add, ← EReal.coe_add, add_assoc]
    exact hlt_imp (s + κ) (by rw [hinf, EReal.coe_lt_coe_iff]; linarith)

/-- Choosing `0 < r ≤ ε` so that the oscillation of `f` at scale `r / 2` is at most `η`. -/
lemma exists_uniform_osc_radius (f : C(X, ℝ)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (ω : ℝ → ℝ) (r : ℝ), 0 < r ∧ r ≤ ε ∧ ω (r / 2) ≤ η ∧
      ∀ ⦃x y : X⦄ {s : ℝ}, dist x y ≤ s → |f x - f y| ≤ ω s := by
  obtain ⟨ω, hω_nonneg, hω0, hω_bd⟩ := Dynamics.exists_uniform_osc_tendsto_zero f
  obtain ⟨r₀, hr₀, hr_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω0 η hη
  refine ⟨ω, min ε r₀, lt_min hε hr₀, min_le_left ε r₀, ?_, hω_bd⟩
  have hlt : |min ε r₀ / 2 - 0| < r₀ := by
    rw [sub_zero, abs_of_pos (half_pos (lt_min hε hr₀))]
    exact (half_lt_self (lt_min hε hr₀)).trans_le (min_le_right ε r₀)
  have hdist : dist (ω (min ε r₀ / 2)) 0 < η := hr_lt (half_pos (lt_min hε hr₀)) hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nonneg _)] at hdist; exact hdist.le

private lemma exists_card_base_isSeqSeparated {Y : Set (ℕ → X)} {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, 1 ≤ l ∧
      ∀ (n : ℕ) (E : Finset (ℕ → X)), IsSeqSeparated Y n ε E → E.card ≤ l ^ n := by
  rcases isEmpty_or_nonempty X with hX | _
  · refine ⟨1, le_rfl, fun _ E _ ↦ ?_⟩
    have hE0 : E = ∅ := Finset.eq_empty_of_forall_notMem fun (x : ℕ → X) _ ↦ hX.false (x 0)
    simp [hE0]
  · obtain ⟨l, hl_pos, cell, rep, hcell⟩ := exists_finite_ball_partition (X := X) (half_pos hε)
    refine ⟨l, hl_pos, fun n E hE ↦ ?_⟩
    let sig : (ℕ → X) → (Fin n → Fin l) := fun x i ↦ cell (x i.1)
    have hinj : Set.InjOn sig (E : Set (ℕ → X)) := fun x hx y hy hxy ↦ by
      by_contra hne; obtain ⟨i, hi, hdist⟩ := hE.2 hx hy hne
      have hcell_eq : cell (x i) = cell (y i) := congrFun hxy ⟨i, hi⟩
      have h1 : dist (x i) (rep (cell (x i))) < ε / 2 := hcell (x i)
      have h2 : dist (y i) (rep (cell (x i))) < ε / 2 := by rw [hcell_eq]; exact hcell (y i)
      linarith [dist_triangle_right (x i) (y i) (rep (cell (x i)))]
    simpa [Fintype.card_fun, Fintype.card_fin] using
      Finset.card_le_card_of_injOn sig (fun _ _ ↦ mem_univ _) hinj

private lemma exists_maximal_isSeqSeparated {Y : Set (ℕ → X)} (n : ℕ) {ε' ε : ℝ}
    (hε' : 0 < ε') (hlt : ε' < ε) :
    ∃ E : Finset (ℕ → X), IsSeqSeparated Y n ε' E ∧ IsSeqSpanning Y n ε E := by
  classical
  obtain ⟨l, _, hl⟩ := exists_card_base_isSeqSeparated (Y := Y) hε'
  let S : Set ℕ := {k : ℕ | ∃ E : Finset (ℕ → X), IsSeqSeparated Y n ε' E ∧ E.card = k}
  have hS_ne : S.Nonempty := ⟨0, ∅, ⟨Finset.coe_empty ▸ Set.empty_subset Y, by simp⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨l ^ n, fun k ⟨E, hE, heq⟩ ↦ heq ▸ hl n E hE⟩
  obtain ⟨E, hE_sep, hE_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨E, hE_sep, fun x hxY ↦ ?_⟩
  by_contra! hnot
  have hx_not_mem : x ∉ E := fun hxE ↦ by
    obtain ⟨i, _, hi⟩ := hnot x hxE; rw [dist_self] at hi; linarith [hε'.trans hlt]
  have hpair : ∀ y ∈ (E : Set (ℕ → X)), ∃ i < n, ε' < dist (x i) (y i) := fun y hy ↦ by
    obtain ⟨i, hi, hdist⟩ := hnot y hy; exact ⟨i, hi, hlt.trans_le hdist⟩
  have h_ins : IsSeqSeparated Y n ε' (↑(insert x E) : Set (ℕ → X)) := by
    rw [isSeqSeparated_iff, Finset.coe_insert, Set.insert_subset_iff, Set.pairwise_insert]
    refine ⟨⟨hxY, hE_sep.1⟩, hE_sep.2, fun y hy _ ↦ ⟨hpair y hy, ?_⟩⟩
    obtain ⟨i, hi, hdist⟩ := hpair y hy; exact ⟨i, hi, by simpa [dist_comm] using hdist⟩
  have hle : (insert x E).card ≤ sSup S := le_csSup hS_bdd ⟨insert x E, h_ins, rfl⟩
  rw [Finset.card_insert_of_notMem hx_not_mem, hE_card] at hle; omega

/-- Maximal `(n, ε')`-separated sets are `(n, ε)`-spanning whenever `0 < ε' < ε`, yielding
`fkpoSpanSum ≤ fkpoSepSum`. -/
theorem fkpoSpanSum_le_fkpoSepSum_of_lt (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ)
    {ε' ε : ℝ} (hε' : 0 < ε') (hlt : ε' < ε) :
    fkpoSpanSum T f α δ Nδ n ε ≤ fkpoSepSum T f α δ Nδ n ε' := by
  obtain ⟨E, hE_sep, hE_span⟩ :=
    exists_maximal_isSeqSeparated (Y := fkPseudoOrbitSet T α δ Nδ) n hε' hlt
  exact (fkpoSpanSum_le_of_isSeqSpanning hE_span).trans (le_fkpoSepSum_of_isSeqSeparated hE_sep)

/-- Half-scale spanning-to-separated bound `fkpoSpanSum ... ε ≤ fkpoSepSum ... (ε / 2)`. -/
theorem fkpoSpanSum_le_fkpoSepSum_half (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    fkpoSpanSum T f α δ Nδ n ε ≤ fkpoSepSum T f α δ Nδ n (ε / 2) :=
  fkpoSpanSum_le_fkpoSepSum_of_lt T f α δ Nδ n (half_pos hε) (half_lt_self hε)

omit [CompactSpace X] in
/-- Oscillation-controlled upper bound relating `(n, ε)`-separated sums to `(n, ε / 2)`-spanning
sums on `fkPseudoOrbitSet`. -/
theorem fkpoSepSum_le_exp_mul_fkpoSpanSum_half (T : X → X) (f : X → ℝ) (α δ : ℝ) (Nδ n : ℕ)
    {ε osc : ℝ} (hosc : ∀ ⦃u v : X⦄, dist u v ≤ ε / 2 → |f u - f v| ≤ osc) :
    fkpoSepSum T f α δ Nδ n ε ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * osc)) * fkpoSpanSum T f α δ Nδ n (ε / 2) := by
  classical
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * osc))
  have hK_ne_zero : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hK_ne_top : K ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_le_iff hK_ne_zero hK_ne_top, fkpoSpanSum_def]
  refine le_iInf₂ fun F hF ↦ ?_
  rw [ENNReal.inv_mul_le_iff hK_ne_zero hK_ne_top]
  refine iSup₂_le fun E hE ↦ ?_
  have hex : ∀ x : ℕ → X, ∃ y : ℕ → X, x ∈ E → y ∈ F ∧ ∀ i < n, dist (x i) (y i) < ε / 2 :=
    fun x ↦ by
      by_cases hx : x ∈ E
      · obtain ⟨y, hy, hd⟩ := hF x (hE.1 hx); exact ⟨y, fun _ ↦ ⟨hy, hd⟩⟩
      · exact ⟨x, fun h ↦ absurd h hx⟩
  choose φ hφ using hex
  have hinj : Set.InjOn φ (E : Set (ℕ → X)) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    by_contra hne; obtain ⟨i, hi, hsep⟩ := hE.2 hx₁ hx₂ hne
    have h1 : dist (x₁ i) (φ x₁ i) < ε / 2 := (hφ x₁ hx₁).2 i hi
    have h2 : dist (x₂ i) (φ x₁ i) < ε / 2 := by rw [heq]; exact (hφ x₂ hx₂).2 i hi
    linarith [dist_triangle_right (x₁ i) (x₂ i) (φ x₁ i)]
  have hpt : ∀ x ∈ E,
      ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x)) ≤
        K * ENNReal.ofReal (Real.exp (seqBirkhoffSum f n (φ x))) := fun x hx ↦ by
    dsimp only [K]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdiff : seqBirkhoffSum f n x - seqBirkhoffSum f n (φ x) ≤ (n : ℝ) * osc := by
      rw [seqBirkhoffSum_def, seqBirkhoffSum_def, ← Finset.sum_sub_distrib]
      exact ((Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans
        (Finset.sum_le_sum fun i hi ↦
          hosc ((hφ x hx).2 i (Finset.mem_range.mp hi)).le)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul])
    linarith
  calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n x))
      ≤ K * ∑ x ∈ E, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n (φ x))) :=
        (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
    _ = K * ∑ y ∈ E.image φ, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n y)) := by
        rw [Finset.sum_image fun _ ha _ hb hab ↦ hinj ha hb hab]
    _ ≤ K * ∑ y ∈ F, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n y)) := by
        gcongr; intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (hφ x hx).1

omit [CompactSpace X] in
/-- Exponential growth rate comparison between `fkpoSepSum` and `fkpoSpanSum`. -/
lemma expGrowthSup_fkpoSepSum_le_const_add_spanSum (T : X → X) (f : X → ℝ) (α δ : ℝ)
    (Nδ : ℕ) {ω : ℝ → ℝ} {ε r η : ℝ} (hr_le : r ≤ ε) (hω_le : ω (r / 2) ≤ η)
    (hω_bd : ∀ ⦃u v : X⦄, dist u v ≤ r / 2 → |f u - f v| ≤ ω (r / 2)) :
    expGrowthSup (fun n ↦ fkpoSepSum T f α δ Nδ n ε) ≤
      (η : EReal) + expGrowthSup (fun n ↦ fkpoSpanSum T f α δ Nδ n (r / 2)) := by
  calc expGrowthSup (fun n ↦ fkpoSepSum T f α δ Nδ n ε)
      ≤ expGrowthSup (fun n ↦ fkpoSepSum T f α δ Nδ n r) :=
        expGrowthSup_monotone fun n ↦ fkpoSepSum_antitone_eps T f α δ Nδ n hr_le
    _ ≤ expGrowthSup (fun n ↦ ENNReal.ofReal (Real.exp (η * (n : ℝ))) *
          fkpoSpanSum T f α δ Nδ n (r / 2)) := by
        refine expGrowthSup_monotone fun n ↦ ?_
        have hexp_le : ENNReal.ofReal (Real.exp ((n : ℝ) * ω (r / 2))) ≤
            ENNReal.ofReal (Real.exp (η * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
        exact (fkpoSepSum_le_exp_mul_fkpoSpanSum_half T f α δ Nδ n hω_bd).trans
          (mul_le_mul_of_nonneg_right hexp_le bot_le)
    _ ≤ (η : EReal) + expGrowthSup (fun n ↦ fkpoSpanSum T f α δ Nδ n (r / 2)) := by
        have hmul := expGrowthSup_mul_le
          (u := fun n : ℕ ↦ ENNReal.ofReal (Real.exp (η * (n : ℝ))))
          (v := fun n : ℕ ↦ fkpoSpanSum T f α δ Nδ n (r / 2))
        rw [Dynamics.expGrowthSup_ofReal_exp] at hmul
        exact hmul (Or.inl (EReal.coe_ne_bot η)) (Or.inl (EReal.coe_ne_top η))

/-- Lemma 2.7: $PFKPO(X, T, f)$ can be computed equivalently using $(n, \varepsilon)$-separated
subsets of $FKPO_{\alpha,\delta}$. -/
theorem pfkpo_eq_sep (T : X → X) (f : C(X, ℝ)) (Nδ : ℝ → ℕ) :
    pfkpo T f Nδ = ⨆ (ε : ℝ) (_ : 0 < ε),
      limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
        expGrowthSup fun n ↦ fkpoSepSum T f α δ (Nδ δ) n ε) (𝓝[>] (0 : ℝ)) := by
  let sepEps : ℝ → EReal := fun ε ↦
    limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
      expGrowthSup fun n ↦ fkpoSepSum T f α δ (Nδ δ) n ε) (𝓝[>] (0 : ℝ))
  change pfkpo T f Nδ = ⨆ (ε : ℝ) (_ : 0 < ε), sepEps ε
  rw [pfkpo_def]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup₂_le fun ε hε ↦ ?_)
  · have hle : pfkpoEps T f Nδ ε ≤ sepEps (ε / 2) :=
      limsup_le_limsup (Eventually.of_forall fun δ ↦ le_iInf₂ fun α hα ↦
        (iInf₂_le α hα).trans
          (expGrowthSup_monotone fun n ↦ fkpoSpanSum_le_fkpoSepSum_half T f α δ (Nδ δ) n hε))
    exact hle.trans (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ sepEps r) (ε / 2) (half_pos hε))
  · refine ereal_le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨ω, r, hr, hr_le, hω_le, hω_bd⟩ := exists_uniform_osc_radius f hε hη
    have hinf : ∀ δ : ℝ,
        (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup fun n ↦ fkpoSepSum T f α δ (Nδ δ) n ε) ≤
          (η : EReal) + pfkpoEpsDelta T f Nδ (r / 2) δ := fun δ ↦
      ereal_le_const_add_iInf₂ ⟨1, zero_lt_one⟩ η fun α hα ↦ (iInf₂_le α hα).trans
        (expGrowthSup_fkpoSepSum_le_const_add_spanSum T f α δ (Nδ δ) hr_le hω_le
          (fun _ _ hxy ↦ hω_bd hxy))
    have hlim : sepEps ε ≤ (η : EReal) + pfkpoEps T f Nδ (r / 2) :=
      (limsup_le_limsup (Eventually.of_forall hinf)).trans (ereal_limsup_const_add_le η _)
    exact hlim.trans (by
      rw [add_comm]
      exact add_le_add_left
        (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ pfkpoEps T f Nδ ε') (r / 2) (half_pos hr)) _)

end SeparatedCharacterization

section PressureEquality

variable {X : Type*} [MetricSpace X] [CompactSpace X]

omit [CompactSpace X] in
/-- Embedding true orbits `x ↦ (fun k ↦ T^[k] x)` gives `metricBowenSepSum ≤ fkpoSepSum`. -/
theorem metricBowenSepSum_le_fkpoSepSum (T : X → X) (f : X → ℝ) {α δ : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) {Nδ : ℕ} (hN : 1 ≤ Nδ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Dynamics.metricBowenSepSum T f Set.univ 1 ε n ≤ fkpoSepSum T f α δ Nδ n ε := by
  classical
  let orb : X → (ℕ → X) := fun x k ↦ T^[k] x
  have horb_inj : Function.Injective orb := fun _ _ hxy ↦ by simpa [orb] using congrFun hxy 0
  have horb_mem : ∀ x : X, orb x ∈ fkPseudoOrbitSet T α δ Nδ := fun x ↦
    alphaPseudoOrbitSet_subset_fkPseudoOrbitSet T α hδ hN (isAlphaPseudoOrbit_orbit T hα.le x)
  refine iSup₂_le fun u hu ↦ ?_
  have hE_sep : IsSeqSeparated (fkPseudoOrbitSet T α δ Nδ) n ε (u.image orb) := by
    refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ hne ↦ ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, _, rfl⟩; exact horb_mem x
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨y, hy, rfl⟩
      have hbw := hu.2 hx hy (fun h ↦ hne (congrArg orb h))
      cases n with
      | zero => rw [Dynamics.bowenDist_zero] at hbw; linarith
      | succ m =>
        rw [Dynamics.bowenDist_succ, Finset.lt_sup'_iff] at hbw
        obtain ⟨k, _, hk⟩ := hbw; exact ⟨k.1, k.2, hk⟩
  calc ∑ x ∈ u, ENNReal.ofReal (Real.exp (1 * ∑ i ∈ Finset.range n, f (T^[i] x)))
      = ∑ x ∈ u, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n (orb x))) := by
        simp only [one_mul, seqBirkhoffSum_def, orb]
    _ = ∑ y ∈ u.image orb, ENNReal.ofReal (Real.exp (seqBirkhoffSum f n y)) := by
        rw [Finset.sum_image fun _ _ _ _ hab ↦ horb_inj hab]
    _ ≤ fkpoSepSum T f α δ Nδ n ε := le_fkpoSepSum_of_isSeqSeparated hE_sep

/-- Lower bound in Theorem 2.8: `Dynamics.topologicalPressure T f Set.univ ≤ pfkpo T f Nδ`. -/
theorem topologicalPressure_le_pfkpo (T : X → X) (f : C(X, ℝ)) (Nδ : ℝ → ℕ)
    (hN : ∀ δ > 0, 1 ≤ Nδ δ) :
    Dynamics.topologicalPressure T f Set.univ ≤ pfkpo T f Nδ := by
  rw [Dynamics.topologicalPressure_eq_iSup_metricBowenSepSum T f, pfkpo_eq_sep T f Nδ]
  refine iSup₂_le fun ε hε ↦ ?_
  have hstep : ∀ δ > (0 : ℝ),
      expGrowthSup (Dynamics.metricBowenSepSum T f Set.univ 1 ε) ≤
        ⨅ (α : ℝ) (_ : 0 < α), expGrowthSup fun n ↦ fkpoSepSum T f α δ (Nδ δ) n ε := fun δ hδ ↦
    le_iInf₂ fun α hα ↦ expGrowthSup_monotone fun n ↦
      metricBowenSepSum_le_fkpoSepSum T f hα hδ (hN δ hδ) hε n
  calc expGrowthSup (Dynamics.metricBowenSepSum T f Set.univ 1 ε)
      = limsup (fun _ : ℝ ↦ expGrowthSup (Dynamics.metricBowenSepSum T f Set.univ 1 ε))
          (𝓝[>] (0 : ℝ)) := (Filter.limsup_const (f := 𝓝[>] (0 : ℝ)) _).symm
    _ ≤ limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
          expGrowthSup fun n ↦ fkpoSepSum T f α δ (Nδ δ) n ε) (𝓝[>] (0 : ℝ)) :=
        limsup_le_limsup (eventually_nhdsWithin_of_forall fun δ hδ ↦ hstep δ hδ)
    _ ≤ ⨆ (r : ℝ) (_ : 0 < r), limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
          expGrowthSup fun n ↦ fkpoSepSum T f α δ (Nδ δ) n r) (𝓝[>] (0 : ℝ)) :=
        le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
          expGrowthSup fun n ↦ fkpoSepSum T f α δ (Nδ δ) n r) (𝓝[>] (0 : ℝ))) ε hε

/-- Sequence Bowen cover of `Y ⊆ X^ℕ` at horizon `m` and radius `ε`. -/
@[expose] def IsSeqBowenCover (Y : Set (ℕ → X)) (m : ℕ) (ε : ℝ)
    (G : Set (Fin m → (ℕ → X))) : Prop :=
  ∀ z ∈ Y, ∃ v ∈ G, ∀ r : Fin m, seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε

/-- Sequence Bowen covering partition sum `Cov_{m,ε}(β, δ)` on `fkPseudoOrbitSet`. -/
@[expose] noncomputable def fkpoCovSum (T : X → X) (f : X → ℝ) (β δ : ℝ) (Nδ m : ℕ) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (G : Finset (Fin m → (ℕ → X))) (_ : IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) m ε G),
    ∑ v ∈ G, ⨆ (z : ℕ → X) (_ : ∀ r : Fin m,
      seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε),
      ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z))

omit [CompactSpace X] in
/-- Upper bound on `fkpoCovSum` from a finite sequence Bowen cover. -/
lemma fkpoCovSum_le_of_isSeqBowenCover {T : X → X} {f : X → ℝ} {β δ : ℝ} {Nδ m : ℕ}
    {ε : ℝ} {G : Finset (Fin m → (ℕ → X))}
    (hG : IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) m ε G) :
    fkpoCovSum T f β δ Nδ m ε ≤
      ∑ v ∈ G, ⨆ (z : ℕ → X) (_ : ∀ r : Fin m,
        seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε),
        ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z)) :=
  iInf₂_le (f := fun (H : Finset (Fin m → (ℕ → X)))
    (_ : IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) m ε H) ↦
    ∑ v ∈ H, ⨆ (z : ℕ → X) (_ : ∀ r : Fin m,
      seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε),
      ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z))) G hG

/-- Bound a sum over `s.image f` in `ℝ≥0∞` by the indexed sum over `s`. -/
lemma sum_image_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (g : β → ℝ≥0∞) : ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    refine (?_ : ∑ b ∈ insert (f a) (s.image f), g b ≤ g (f a) + ∑ b ∈ s.image f, g b).trans
      (add_le_add_right ih _)
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]; exact le_add_self
    · rw [Finset.sum_insert hmem]

/-- Bound a sum over `s.biUnion t` in `ℝ≥0∞` by the double sum over `s` and `t`. -/
lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (g : β → ℝ≥0∞) : ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    refine (?_ : ∑ b ∈ t a ∪ s.biUnion t, g b ≤ (∑ b ∈ t a, g b) + ∑ b ∈ s.biUnion t, g b).trans
      (add_le_add_right ih _)
    rw [← Finset.sum_union_inter]; exact le_self_add

/-- Geometric tail bound `2 * D < ε * 2 ^ (max 1 n₀ - 1)` once `2 * D / ε + 1 < n₀`. -/
lemma exists_tail_pow_bound {D ε : ℝ} (hε : 0 < ε) (n₀ : ℕ)
    (hn₀ : 2 * D / ε + 1 < (n₀ : ℝ)) : 2 * D < ε * (2 : ℝ) ^ (max 1 n₀ - 1) := by
  have h1 : 2 * D / ε + 1 < ((max 1 n₀ : ℕ) : ℝ) :=
    hn₀.trans_le (by exact_mod_cast le_max_right 1 n₀)
  have h2 : 2 * D < ε * (((max 1 n₀ : ℕ) : ℝ) - 1) := by
    have := (div_lt_iff₀ hε).mp (by linarith : 2 * D / ε < ((max 1 n₀ : ℕ) : ℝ) - 1)
    linarith [mul_comm (((max 1 n₀ : ℕ) : ℝ) - 1) ε]
  have hpow : (((max 1 n₀ : ℕ) : ℝ) - 1) ≤ (2 : ℝ) ^ (max 1 n₀ - 1) := by
    have hnat : ((max 1 n₀ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (max 1 n₀ - 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := max 1 n₀ - 1)).le
    rwa [Nat.cast_sub (le_max_left 1 n₀), Nat.cast_one] at hnat
  exact h2.trans_le (mul_le_mul_of_nonneg_left hpow hε.le)

private lemma exists_isSeqBowenCover [Nonempty X] (T : X → X) (β δ : ℝ) (Nδ m : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ G : Finset (Fin m → (ℕ → X)),
      IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) m ε G := by
  classical
  obtain ⟨l, hl_pos, cell, rep, hcell⟩ :=
    exists_finite_ball_partition (X := X) (by positivity : 0 < ε / 4)
  obtain ⟨D, _, hD⟩ := exists_dist_le_of_compactSpace (X := X)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * D / ε + 1)
  let K : ℕ := max 1 n₀
  let liftWord : (Fin (m + K) → Fin l) → (ℕ → X) := fun w i ↦
    if hi : i < m + K then rep (w ⟨i, hi⟩) else rep ⟨0, hl_pos⟩
  let G : Finset (Fin m → (ℕ → X)) := Finset.univ.image fun w : Fin (m + K) → Fin l ↦
    fun r : Fin m ↦ Dynamics.oneSidedShift^[r.1] (liftWord w)
  refine ⟨G, fun z _ ↦ ?_⟩
  let w : Fin (m + K) → Fin l := fun i ↦ cell (z i.1)
  refine ⟨fun r : Fin m ↦ Dynamics.oneSidedShift^[r.1] (liftWord w),
    Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, fun r ↦ ?_⟩
  exact seqMetric_iterate_shift_lt_of_prefix (x := z) (y := liftWord w) (le_max_left 1 n₀) hε
    (fun i hi ↦ by dsimp only [liftWord, w, K]; rw [dite_eq_left hi]; exact (hcell (z i)).le)
    (fun i ↦ hD _ _) (exists_tail_pow_bound hε n₀ hn₀) r.1 r.2

private lemma fkpoCovSum_submultiplicative [Nonempty X] (T : X → X) (f : C(X, ℝ)) (β δ : ℝ)
    (Nδ : ℕ) {ε : ℝ} (hε : 0 < ε) (m₁ m₂ : ℕ) :
    fkpoCovSum T f β δ Nδ (m₁ + m₂) ε ≤
      fkpoCovSum T f β δ Nδ m₁ ε * fkpoCovSum T f β δ Nδ m₂ ε := by
  classical
  obtain ⟨M, _, hM⟩ := Dynamics.exists_abs_le_of_continuous f
  obtain ⟨G₁₀, hG₁₀⟩ := exists_isSeqBowenCover T β δ Nδ m₁ hε
  obtain ⟨G₂₀, hG₂₀⟩ := exists_isSeqBowenCover T β δ Nδ m₂ hε
  let W (m : ℕ) (v : Fin m → (ℕ → X)) : ℝ≥0∞ :=
    ⨆ (z : ℕ → X) (_ : ∀ r : Fin m, seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε),
      ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z))
  have hW_lt_top : ∀ (m : ℕ) (v : Fin m → (ℕ → X)), W m v < ⊤ := fun m v ↦
    (iSup₂_le fun z _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      ((le_abs_self _).trans (abs_seqBirkhoffSum_le_mul f hM m z)))).trans_lt
      ENNReal.ofReal_lt_top
  have hshift : ∀ (z : ℕ → X) (j : ℕ), Dynamics.oneSidedShift^[m₁ + j] z =
      Dynamics.oneSidedShift^[j] (Dynamics.oneSidedShift^[m₁] z) := fun z j ↦ by
    rw [add_comm, Function.iterate_add_apply]
  have h1 : fkpoCovSum T f β δ Nδ (m₁ + m₂) ε ≤
      ⨅ (G₁ : Finset (Fin m₁ → (ℕ → X)))
        (_ : IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) m₁ ε G₁),
        (∑ v₁ ∈ G₁, W m₁ v₁) * fkpoCovSum T f β δ Nδ m₂ ε := by
    refine le_iInf₂ fun G₁ hG₁ ↦ ?_
    have hsum_ne_top : (∑ v₁ ∈ G₁, W m₁ v₁) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun v₁ _ ↦ hW_lt_top m₁ v₁).ne
    have h2 : fkpoCovSum T f β δ Nδ (m₁ + m₂) ε ≤
        ⨅ (G₂ : Finset (Fin m₂ → (ℕ → X)))
          (_ : IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) m₂ ε G₂),
          (∑ v₁ ∈ G₁, W m₁ v₁) * (∑ v₂ ∈ G₂, W m₂ v₂) := by
      refine le_iInf₂ fun G₂ hG₂ ↦ ?_
      let G : Finset (Fin (m₁ + m₂) → (ℕ → X)) :=
        G₁.biUnion fun v₁ ↦ G₂.image fun v₂ ↦ Fin.append v₁ v₂
      have hG_cov : IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) (m₁ + m₂) ε G := fun z hz ↦ by
        obtain ⟨v₁, hv₁, hz₁⟩ := hG₁ z hz
        obtain ⟨v₂, hv₂, hz₂⟩ :=
          hG₂ (Dynamics.oneSidedShift^[m₁] z) (iterate_oneSidedShift_mem_fkPseudoOrbitSet hz m₁)
        refine ⟨Fin.append v₁ v₂, Finset.mem_biUnion.mpr
          ⟨v₁, hv₁, Finset.mem_image.mpr ⟨v₂, hv₂, rfl⟩⟩, fun r ↦ ?_⟩
        refine Fin.addCases (fun i ↦ by simpa using hz₁ i) (fun j ↦ ?_) r
        simpa [hshift z j.1] using hz₂ j
      have hW_append : ∀ v₁ v₂, W (m₁ + m₂) (Fin.append v₁ v₂) ≤ W m₁ v₁ * W m₂ v₂ := by
        intro v₁ v₂; refine iSup₂_le fun z hz ↦ ?_
        have hz₁ : ∀ i : Fin m₁, seqMetric (Dynamics.oneSidedShift^[i.1] z) (v₁ i) < ε :=
          fun i ↦ by simpa using hz (Fin.castAdd m₂ i)
        have hz₂ : ∀ j : Fin m₂,
            seqMetric (Dynamics.oneSidedShift^[j.1] (Dynamics.oneSidedShift^[m₁] z)) (v₂ j) < ε :=
          fun j ↦ by simpa [hshift z j.1] using hz (Fin.natAdd m₁ j)
        have hsum_split : ENNReal.ofReal (Real.exp (seqBirkhoffSum f (m₁ + m₂) z)) =
            ENNReal.ofReal (Real.exp (seqBirkhoffSum f m₁ z)) *
              ENNReal.ofReal (Real.exp (seqBirkhoffSum f m₂ (Dynamics.oneSidedShift^[m₁] z))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2
          rw [seqBirkhoffSum_def, seqBirkhoffSum_def, seqBirkhoffSum_def, Finset.sum_range_add]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Dynamics.oneSidedShift_iterate_apply, add_comm]
        rw [hsum_split]
        exact mul_le_mul' (le_iSup₂ (f := fun (w : ℕ → X) (_ : ∀ i : Fin m₁,
          seqMetric (Dynamics.oneSidedShift^[i.1] w) (v₁ i) < ε) ↦
          ENNReal.ofReal (Real.exp (seqBirkhoffSum f m₁ w))) z hz₁)
          (le_iSup₂ (f := fun (w : ℕ → X) (_ : ∀ j : Fin m₂,
            seqMetric (Dynamics.oneSidedShift^[j.1] w) (v₂ j) < ε) ↦
            ENNReal.ofReal (Real.exp (seqBirkhoffSum f m₂ w))) (Dynamics.oneSidedShift^[m₁] z) hz₂)
      calc fkpoCovSum T f β δ Nδ (m₁ + m₂) ε
          ≤ ∑ v ∈ G, W (m₁ + m₂) v := fkpoCovSum_le_of_isSeqBowenCover hG_cov
        _ ≤ ∑ v₁ ∈ G₁, ∑ v₂ ∈ G₂, W (m₁ + m₂) (Fin.append v₁ v₂) :=
            (sum_biUnion_le_sum_sum G₁ _ _).trans
              (Finset.sum_le_sum fun v₁ _ ↦ sum_image_le_sum G₂ _ _)
        _ ≤ ∑ v₁ ∈ G₁, ∑ v₂ ∈ G₂, W m₁ v₁ * W m₂ v₂ :=
            Finset.sum_le_sum fun v₁ _ ↦ Finset.sum_le_sum fun v₂ _ ↦ hW_append v₁ v₂
        _ = (∑ v₁ ∈ G₁, W m₁ v₁) * (∑ v₂ ∈ G₂, W m₂ v₂) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun v₁ _ ↦ (Finset.mul_sum G₂ (W m₂) (W m₁ v₁)).symm
    refine h2.trans ?_
    by_cases hzero : (∑ v₁ ∈ G₁, W m₁ v₁) = 0
    · rw [hzero, zero_mul]; exact (iInf₂_le G₂₀ hG₂₀).trans_eq (zero_mul _)
    · rw [fkpoCovSum, ENNReal.mul_iInf (fun h ↦ absurd h hsum_ne_top)]
      refine iInf_mono fun G₂ ↦ ?_
      by_cases hG₂ : IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) m₂ ε G₂
      · simp only [hG₂, iInf_pos, W, le_rfl]
      · simp only [hG₂, iInf_false, ENNReal.mul_top hzero, le_rfl]
  refine h1.trans ?_
  by_cases hzero : fkpoCovSum T f β δ Nδ m₂ ε = 0
  · rw [hzero, mul_zero]; exact (iInf₂_le G₁₀ hG₁₀).trans_eq (mul_zero _)
  · have hcov₂ : fkpoCovSum T f β δ Nδ m₂ ε ≠ ⊤ :=
      ((fkpoCovSum_le_of_isSeqBowenCover hG₂₀).trans_lt
        (ENNReal.sum_lt_top.mpr fun v₂ _ ↦ hW_lt_top m₂ v₂)).ne
    conv_rhs => rw [fkpoCovSum]
    rw [ENNReal.iInf_mul (fun h ↦ absurd h hcov₂)]
    refine iInf_mono fun G₁ ↦ ?_
    by_cases hG₁ : IsSeqBowenCover (fkPseudoOrbitSet T β δ Nδ) m₁ ε G₁
    · simp only [hG₁, iInf_pos, W, le_rfl]
    · simp only [hG₁, iInf_false, ENNReal.top_mul hzero, le_rfl]

/-- Positivity of the sequence Bowen covering sum `fkpoCovSum`. -/
lemma fkpoCovSum_pos [Nonempty X] (T : X → X) (f : C(X, ℝ)) {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) {Nδ : ℕ} (hN : 1 ≤ Nδ) (m : ℕ) (ε : ℝ) :
    0 < fkpoCovSum T f β δ Nδ m ε := by
  obtain ⟨M, _, hM⟩ := Dynamics.exists_abs_le_of_continuous f
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let z₀ : ℕ → X := fun k ↦ T^[k] x₀
  have hz₀_mem : z₀ ∈ fkPseudoOrbitSet T β δ Nδ :=
    alphaPseudoOrbitSet_subset_fkPseudoOrbitSet T β hδ hN (isAlphaPseudoOrbit_orbit T hβ.le x₀)
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos (-((m : ℝ) * M))))
    (le_iInf₂ fun G hG ↦ ?_)
  obtain ⟨v₀, hv₀, hz₀_cov⟩ := hG z₀ hz₀_mem
  have hpt : ENNReal.ofReal (Real.exp (-((m : ℝ) * M))) ≤
      ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z₀)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_of_abs_le (abs_seqBirkhoffSum_le_mul f hM m z₀)))
  exact hpt.trans ((le_iSup₂ (f := fun (z : ℕ → X) (_ : ∀ r : Fin m,
    seqMetric (Dynamics.oneSidedShift^[r.1] z) (v₀ r) < ε) ↦
    ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z))) z₀ hz₀_cov).trans
    (Finset.single_le_sum (f := fun v ↦ ⨆ (z : ℕ → X) (_ : ∀ r : Fin m,
      seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε),
      ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z))) (fun _ _ ↦ bot_le) hv₀))

/-- Finiteness of the sequence Bowen covering sum `fkpoCovSum` at positive scale `ε > 0`. -/
lemma fkpoCovSum_lt_top [Nonempty X] (T : X → X) (f : C(X, ℝ)) (β δ : ℝ) (Nδ m : ℕ)
    {ε : ℝ} (hε : 0 < ε) : fkpoCovSum T f β δ Nδ m ε < ⊤ := by
  obtain ⟨M, _, hM⟩ := Dynamics.exists_abs_le_of_continuous f
  obtain ⟨G, hG⟩ := exists_isSeqBowenCover T β δ Nδ m hε
  have hle : fkpoCovSum T f β δ Nδ m ε ≤
      (G.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((m : ℝ) * M)) := by
    refine (fkpoCovSum_le_of_isSeqBowenCover hG).trans ?_
    calc ∑ v ∈ G, ⨆ (z : ℕ → X) (_ : ∀ r : Fin m,
            seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε),
            ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z))
        ≤ ∑ _v ∈ G, ENNReal.ofReal (Real.exp ((m : ℝ) * M)) :=
          Finset.sum_le_sum fun _ _ ↦ iSup₂_le fun z _ ↦
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              ((le_abs_self _).trans (abs_seqBirkhoffSum_le_mul f hM m z)))
      _ = (G.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((m : ℝ) * M)) := by simp
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top G.card) ENNReal.ofReal_lt_top)

/-- Fekete upper bound on the exponential growth rate of `fkpoCovSum`. -/
lemma expGrowthSup_fkpoCovSum_le_log_div [Nonempty X] (T : X → X) (f : C(X, ℝ)) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) {Nδ : ℕ} (hN : 1 ≤ Nδ) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    expGrowthSup (fun n ↦ fkpoCovSum T f β δ Nδ n ε) ≤
      ((Real.log (fkpoCovSum T f β δ Nδ m ε).toReal / (m : ℝ) : ℝ) : EReal) := by
  let a : ℕ → ℝ := fun n ↦ (fkpoCovSum T f β δ Nδ n ε).toReal
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦
    ENNReal.toReal_pos (fkpoCovSum_pos T f hβ hδ hN n ε).ne' (fkpoCovSum_lt_top T f β δ Nδ n hε).ne
  have ha_sub : Submultiplicative a := fun m₁ m₂ ↦ by
    dsimp [a]; rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (fkpoCovSum_lt_top T f β δ Nδ m₁ hε).ne
      (fkpoCovSum_lt_top T f β δ Nδ m₂ hε).ne)
      (fkpoCovSum_submultiplicative T f β δ Nδ hε m₁ m₂)
  rw [show (fun n ↦ fkpoCovSum T f β δ Nδ n ε) = fun n ↦ ENNReal.ofReal (a n) from
    funext fun n ↦ (ENNReal.ofReal_toReal (fkpoCovSum_lt_top T f β δ Nδ n hε).ne).symm]
  exact expGrowthSup_ofReal_le_log_div_of_submultiplicative ha_pos ha_sub hm

/-- Separated partition sum at scale `2 * ε` bounded by covering sum at scale `ε`. -/
lemma fkpoSepSum_two_mul_le_fkpoCovSum (T : X → X) (f : X → ℝ) (β δ : ℝ) (Nδ m : ℕ)
    {ε : ℝ} (_hε : 0 < ε) :
    fkpoSepSum T f β δ Nδ m (2 * ε) ≤ fkpoCovSum T f β δ Nδ m ε := by
  classical
  rw [fkpoCovSum]
  refine le_iInf₂ fun G hG ↦ iSup₂_le fun E hE ↦ ?_
  have hex : ∀ z : ℕ → X, ∃ v : Fin m → (ℕ → X),
      z ∈ E → v ∈ G ∧ ∀ r : Fin m, seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε :=
    fun z ↦ by
      by_cases hz : z ∈ E
      · obtain ⟨v, hv, hzv⟩ := hG z (hE.1 hz); exact ⟨v, fun _ ↦ ⟨hv, hzv⟩⟩
      · exact ⟨fun _ ↦ z, fun h ↦ absurd h hz⟩
  choose φ hφ using hex
  have hinj : Set.InjOn φ (E : Set (ℕ → X)) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    by_contra hne; obtain ⟨r, hr, hsep⟩ := hE.2 hz₁ hz₂ hne
    have h1 : dist (z₁ r) (φ z₁ ⟨r, hr⟩ 0) < ε := by
      have hm1 := (hφ z₁ hz₁).2 ⟨r, hr⟩
      have hd1 := dist_apply_le_two_pow_mul_seqMetric
        (Dynamics.oneSidedShift^[r] z₁) (φ z₁ ⟨r, hr⟩) 0
      rw [Dynamics.oneSidedShift_iterate_apply, zero_add, pow_zero, one_mul] at hd1; linarith
    have h2 : dist (z₂ r) (φ z₁ ⟨r, hr⟩ 0) < ε := by
      rw [heq]; have hm2 := (hφ z₂ hz₂).2 ⟨r, hr⟩
      have hd2 := dist_apply_le_two_pow_mul_seqMetric
        (Dynamics.oneSidedShift^[r] z₂) (φ z₂ ⟨r, hr⟩) 0
      rw [Dynamics.oneSidedShift_iterate_apply, zero_add, pow_zero, one_mul] at hd2; linarith
    linarith [dist_triangle_right (z₁ r) (z₂ r) (φ z₁ ⟨r, hr⟩ 0)]
  calc ∑ z ∈ E, ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z))
      ≤ ∑ z ∈ E, ⨆ (w : ℕ → X) (_ : ∀ r : Fin m,
          seqMetric (Dynamics.oneSidedShift^[r.1] w) (φ z r) < ε),
          ENNReal.ofReal (Real.exp (seqBirkhoffSum f m w)) :=
        Finset.sum_le_sum fun z hz ↦ le_iSup₂ (f := fun (w : ℕ → X) (_ : ∀ r : Fin m,
          seqMetric (Dynamics.oneSidedShift^[r.1] w) (φ z r) < ε) ↦
          ENNReal.ofReal (Real.exp (seqBirkhoffSum f m w))) z (hφ z hz).2
    _ = ∑ v ∈ E.image φ, ⨆ (w : ℕ → X) (_ : ∀ r : Fin m,
          seqMetric (Dynamics.oneSidedShift^[r.1] w) (v r) < ε),
          ENNReal.ofReal (Real.exp (seqBirkhoffSum f m w)) := by
        rw [Finset.sum_image fun _ ha _ hb hab ↦ hinj ha hb hab]
    _ ≤ ∑ v ∈ G, ⨆ (w : ℕ → X) (_ : ∀ r : Fin m,
          seqMetric (Dynamics.oneSidedShift^[r.1] w) (v r) < ε),
          ENNReal.ofReal (Real.exp (seqBirkhoffSum f m w)) := by
        refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
        rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩; exact (hφ z hz).1


end PressureEquality

end Papers.arxiv_2305_04057
