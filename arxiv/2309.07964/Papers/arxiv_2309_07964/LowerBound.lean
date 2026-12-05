module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v1),
   https://arxiv.org/abs/2309.07964v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.GluedGadget

/-!
# Lower Bounds on Fault-Tolerance and Subpath Trade-offs (`arXiv:2309.07964v1`, Section 3)

Pigeonhole cut-index analysis on `gluedGraph` and `gluedCanonicalWalk`, establishing tightness
of the Original Restoration Lemma at `k = 1`, the general multiplicative
lower bound against `(2k, ⌊f/k⌋ - 2)` restorability (Section 3 multi-`k` Proposition and
Theorem `\label{thm:intromain}` Lower Bound), and the odd-subpath `(2k - 1, ⌊f/k⌋ - 2)`
corollary.

## Main declarations

- `Papers.arxiv_2309_07964.gluedCanonicalWalk_not_restorable_zero`: `gluedCanonicalWalk` fails
  to partition into `2 * k` `r`-fault replacement subwalks when `∀ j, r + 2 ≤ ms j` and
  `∀ j, ms j ≤ M`.
- `Papers.arxiv_2309_07964.isRestorable_two_sub_two_false` and
  `Papers.arxiv_2309_07964.isRestorableNat_two_sub_two_false`: `(2, f - 2)` is not restorable
  for any `f ≥ 2`.
- `Papers.arxiv_2309_07964.isRestorable_two_mul_div_sub_two_false` and
  `Papers.arxiv_2309_07964.isRestorableNat_two_mul_div_sub_two_false`: `(2k, ⌊f/k⌋ - 2)` is
  not restorable (`k ≥ 1`, with `2k ≤ f` for `ℕ`-truncated subtraction).
- `Papers.arxiv_2309_07964.isRestorable_two_mul_sub_one_div_sub_two_false` and
  `Papers.arxiv_2309_07964.isRestorableNat_two_mul_sub_one_div_sub_two_false`: odd-subpath
  lower bound `(2k - 1, ⌊f/k⌋ - 2)` via monotonicity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v1`, Section 3):
- Section 3 `\label{2subpath}`: `isRestorable_two_sub_two_false`,
  `isRestorableNat_two_sub_two_false`.
- Section 3 multi-`k` Proposition and `\label{thm:intromain}` Lower Bound:
  `isRestorable_two_mul_div_sub_two_false`, `isRestorableNat_two_mul_div_sub_two_false`.
- Section 3 odd-subpath Corollary: `isRestorable_two_mul_sub_one_div_sub_two_false`,
  `isRestorableNat_two_mul_sub_one_div_sub_two_false`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2309_07964/Errata.lean` for the
Section 3 lower-bound graph indexing and spine-multiplicity repairs.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section PigeonholeAndRestorability

private lemma strictMono_chain_le (H : ℕ → ℕ) {m : ℕ}
    (hH_strict : ∀ t < m, H t < H (t + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    H a ≤ H b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega) (by omega)).trans (hH_strict (a + d) (by omega)).le

private lemma partition_cut_pigeonhole (q m N : ℕ) (hq_pos : 1 ≤ q) (hq : q ≤ m)
    (c : ℕ → ℕ) (hc0 : c 0 = 0) (hcq : c q = N) (hc_mono : ∀ j < q, c j ≤ c (j + 1))
    (H : ℕ → ℕ) (hHm : H m = N) (hH_strict : ∀ t < m, H t < H (t + 1)) :
    ∃ t < m, ∃ j < q, c j ≤ H t ∧ H (t + 1) ≤ c (j + 1) := by
  have huncovered : ∃ t < m, ∀ j ≤ q, c j ≤ H t ∨ H (t + 1) ≤ c j := by
    by_contra! hall
    have hex : ∀ t : Fin m,
        ∃ j : Fin (q - 1), H t.1 < c (j.1 + 1) ∧ c (j.1 + 1) < H (t.1 + 1) := by
      intro t
      obtain ⟨j, hjq, hlt1, hlt2⟩ := hall t.1 t.2
      have hj0 : j ≠ 0 := by rintro rfl; omega
      have hj_lt : j < q := by
        by_contra hge
        have hjeq : j = q := by omega
        subst hjeq
        have hHm_le : H (t.1 + 1) ≤ H m := strictMono_chain_le H hH_strict t.2 le_rfl
        omega
      have hj_sub : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
      exact ⟨⟨j - 1, by omega⟩, by simpa [hj_sub] using hlt1, by simpa [hj_sub] using hlt2⟩
    choose g hg using hex
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : H (t₁.1 + 1) ≤ H t₂.1 :=
          strictMono_chain_le H hH_strict hlt t₂.2.le
        have h1 := (hg t₁).2
        have h2 := (hg t₂).1
        rw [heq] at h1
        omega
      · have hle : H (t₂.1 + 1) ≤ H t₁.1 :=
          strictMono_chain_le H hH_strict hgt t₁.2.le
        have h1 := (hg t₂).2
        have h2 := (hg t₁).1
        rw [← heq] at h1
        omega
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨t, ht, hsep⟩ := huncovered
  let S : Finset ℕ := (Finset.range (q + 1)).filter fun j ↦ c j ≤ H t
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
  let j := S.max' hS_ne
  have hj_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  have hj_le_q : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
  have hcj_le : c j ≤ H t := hj_mem.2
  have hj_lt_q : j < q := by
    by_contra hge
    have hjeq : j = q := by omega
    rw [hjeq] at hcj_le
    have hlt := hH_strict t ht
    have hHm_le : H (t + 1) ≤ H m := strictMono_chain_le H hH_strict ht le_rfl
    omega
  have hnot_le : ¬ c (j + 1) ≤ H t := fun hle ↦ by
    have hle_max := S.le_max' (j + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    omega
  rcases hsep (j + 1) (by omega) with hle | hge
  · exact absurd hle hnot_le
  · exact ⟨t, ht, j, hj_lt_q, hcj_le, hge⟩

/-- Every `f`-fault replacement path in `gluedGraph ms hms M` fails to partition into `2 * k`
segments each avoiding `r` faults whenever `∀ j, r + 2 ≤ ms j` and `∀ j, ms j ≤ M`. -/
theorem gluedCanonicalWalk_not_restorable_zero {k r M : ℕ} (hk : 1 ≤ k)
    (ms : Fin k → ℕ) (hms_ge : ∀ j, r + 2 ≤ ms j) (hM : ∀ j, ms j ≤ M) :
    ¬ (∃ part : WalkPartition (gluedGraph ms (fun j ↦ by have := hms_ge j; omega) M)
        (gluedCanonicalWalk ms (fun j ↦ by have := hms_ge j; omega) M),
      part.length = 2 * k ∧
      part.All (fun {_ _} sub ↦ IsIntFaultReplacementPath
        (gluedGraph ms (fun j ↦ by have := hms_ge j; omega) M) (r : ℤ) sub)) := by
  classical
  let hms : ∀ j, 2 ≤ ms j := fun j ↦ by have := hms_ge j; omega
  rintro ⟨part, hlen, hall⟩
  have hP_sub : ∀ {x y u v : GluedVert ms (M + 1)}
      {p : (gluedGraph ms hms M).Walk x y} {q : (gluedGraph ms hms M).Walk u v},
      IsIntFaultReplacementPath (gluedGraph ms hms M) (r : ℤ) p → q.IsSubwalk p →
      IsIntFaultReplacementPath (gluedGraph ms hms M) (r : ℤ) q := fun hp hq ↦ by
    rw [isIntFaultReplacementPath_natCast] at hp ⊢
    exact hp.of_isSubwalk hq
  have hP_copy : ∀ {x y x' y' : GluedVert ms (M + 1)} (hx : x = x') (hy : y = y')
      (p : (gluedGraph ms hms M).Walk x y),
      IsIntFaultReplacementPath (gluedGraph ms hms M) (r : ℤ) (p.copy hx hy) ↔
      IsIntFaultReplacementPath (gluedGraph ms hms M) (r : ℤ) p := fun hx hy p ↦ by
    subst hx hy
    rfl
  obtain ⟨c, hc0, hclen, hcmono, hcseg⟩ :=
    WalkPartition.exists_segment_of_partition (fun {_ _} sub ↦
      IsIntFaultReplacementPath (gluedGraph ms hms M) (r : ℤ) sub) hP_sub hP_copy part hall
  rw [hlen, length_gluedCanonicalWalk] at hclen
  rw [hlen] at hcmono hcseg
  obtain ⟨t, ht, j, hj, hcj, htc⟩ := partition_cut_pigeonhole (2 * k) (2 * k)
    (2 * gluedOffset ms k) (by omega) le_rfl c hc0 hclen hcmono (gluedHalfArcIdx ms)
    (gluedHalfArcIdx_two_mul ms) (gluedHalfArcIdx_strictMono ms hms)
  have hseg := hcseg j hj (gluedHalfArcIdx ms t) (gluedHalfArcIdx ms (t + 1)) hcj
    (gluedHalfArcIdx_strictMono ms hms t ht).le htc
  rw [isIntFaultReplacementPath_natCast] at hseg
  obtain ⟨F', hF'_le, _, hrep⟩ := hseg
  have hF'_M : F'.card ≤ M := by
    have h1 := hms_ge ⟨0, hk⟩
    have h2 := hM ⟨0, hk⟩
    omega
  have hht_le : gluedHalfArcIdx ms (t + 1) ≤ 2 * gluedOffset ms k := by
    rw [← gluedHalfArcIdx_two_mul ms]
    exact strictMono_chain_le (gluedHalfArcIdx ms) (gluedHalfArcIdx_strictMono ms hms)
      (by omega) le_rfl
  have hge := gluedHalfArc_faults_ge ms hms F' hF'_M hht_le hrep t ht le_rfl le_rfl
  have hmsj := hms_ge ⟨t / 2, by omega⟩
  omega

private def liftWalkIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : ∀ {s t : V}, G.Walk s t → H.Walk (φ s) (φ t)
  | _, _, .nil => .nil
  | _, _, .cons hadj w => .cons (φ.map_rel_iff.mpr hadj) (liftWalkIso φ w)

@[simp]
private lemma length_liftWalkIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : ∀ {s t : V} (w : G.Walk s t), (liftWalkIso φ w).length = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => congrArg Nat.succ (length_liftWalkIso φ w)

@[simp]
private lemma edges_liftWalkIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : ∀ {s t : V} (w : G.Walk s t),
      (liftWalkIso φ w).edges = w.edges.map (Sym2.map φ)
  | _, _, .nil => rfl
  | _, _, .cons _ w => congrArg (List.cons _) (edges_liftWalkIso φ w)

private lemma liftWalkIso_append {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : ∀ {s m t : V} (w₁ : G.Walk s m) (w₂ : G.Walk m t),
      liftWalkIso φ (w₁.append w₂) = (liftWalkIso φ w₁).append (liftWalkIso φ w₂)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ w₁, w₂ => congrArg (Walk.cons _) (liftWalkIso_append φ w₁ w₂)

private def liftPartitionIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : ∀ {s t : V} {p : G.Walk s t},
      WalkPartition G p → WalkPartition H (liftWalkIso φ p)
  | _, _, _, .nil s => WalkPartition.nil (φ s)
  | _, _, _, .cons sub tail =>
    (WalkPartition.cons (liftWalkIso φ sub) (liftPartitionIso φ tail)).cast
      (liftWalkIso_append φ sub _).symm

private lemma length_liftPartitionIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : ∀ {s t : V} {p : G.Walk s t} (part : WalkPartition G p),
      (liftPartitionIso φ part).length = part.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ tail => by
    rw [liftPartitionIso, WalkPartition.length_cast, WalkPartition.length,
      length_liftPartitionIso φ tail, WalkPartition.length]

private lemma isFaultReplacementPath_liftIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {f : ℕ} {s t : V} (p : G.Walk s t)
    (hp : IsFaultReplacementPath G f p) :
    IsFaultReplacementPath H f (liftWalkIso φ p) := by
  classical
  obtain ⟨F, hF_le, hF_edge, hrep⟩ := hp
  rw [isReplacementPathFor_iff_forall_le] at hrep
  refine ⟨F.image (Sym2.map φ), Finset.card_image_le.trans hF_le, ?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with
    | _ u v => exact φ.map_rel_iff.mpr (hF_edge s(u, v) he₀)
  · rw [isReplacementPathFor_iff_forall_le]
    refine ⟨fun e he heF ↦ ?_, fun r hr ↦ ?_⟩
    · rw [edges_liftWalkIso, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      obtain ⟨e₁, he₁, heq⟩ := Finset.mem_image.mp (by simpa using heF)
      have heq' : e₁ = e₀ := (Sym2.map.injective φ.injective) heq
      exact hrep.1 e₀ he₀ (heq' ▸ he₁)
    · let r₀ : G.Walk s t :=
          (liftWalkIso φ.symm r).copy (φ.symm_apply_apply s) (φ.symm_apply_apply t)
      have hr₀ : ∀ e ∈ r₀.edges, e ∉ (F : Set (Sym2 V)) := fun e he heF ↦ by
        rw [Walk.edges_copy, edges_liftWalkIso, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        have hin : Sym2.map φ (Sym2.map φ.symm e') ∈ F.image (Sym2.map φ) :=
          Finset.mem_image_of_mem _ heF
        have hcomp : Sym2.map φ (Sym2.map φ.symm e') = e' := by
          induction e' using Sym2.ind with
          | _ x y => simp
        rw [hcomp] at hin
        exact hr e' he' (by simpa using hin)
      have hle := hrep.2 r₀ hr₀
      simpa [r₀] using hle

private lemma walk_copy_heq_local {V : Type*} {G : SimpleGraph V} {s t s' t' : V}
    (hs : s = s') (ht : t = t') (w : G.Walk s t) : w.copy hs ht ≍ w := by
  subst hs ht; rfl

private lemma walk_nil_heq {V : Type*} {G : SimpleGraph V} {s s' : V} (hs : s = s') :
    (Walk.nil : G.Walk s s) ≍ (Walk.nil : G.Walk s' s') := by
  subst hs; rfl

private lemma walk_cons_heq_endpoints {V : Type*} {G : SimpleGraph V}
    {s s' v v' t t' : V} (hs : s = s') (hv : v = v') (ht : t = t')
    {h1 : G.Adj s v} {h2 : G.Adj s' v'}
    {w₁ : G.Walk v t} {w₂ : G.Walk v' t'} (hw : w₁ ≍ w₂) :
    Walk.cons h1 w₁ ≍ Walk.cons h2 w₂ := by
  subst hs hv ht
  cases eq_of_heq hw
  rfl

private lemma liftWalkIso_symm_self_heq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : ∀ {s t : W} (p : H.Walk s t),
      liftWalkIso φ (liftWalkIso φ.symm p) ≍ p
  | s, _, .nil => walk_nil_heq (φ.apply_symm_apply s)
  | s, _, .cons (v := v) _ w =>
    walk_cons_heq_endpoints (φ.apply_symm_apply s) (φ.apply_symm_apply v)
      (φ.apply_symm_apply _) (liftWalkIso_symm_self_heq φ w)

private lemma all_liftPartitionIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {r : ℤ} :
    ∀ {s t : V} {p : G.Walk s t} (part : WalkPartition G p),
      part.All (fun {_ _} sub ↦ IsIntFaultReplacementPath G r sub) →
      (liftPartitionIso φ part).All (fun {_ _} sub ↦ IsIntFaultReplacementPath H r sub)
  | _, _, _, .nil _, _ => trivial
  | _, _, _, .cons sub tail, h => by
    rw [liftPartitionIso, WalkPartition.all_cast, WalkPartition.all_cons]
    have h1 := ((WalkPartition.all_cons _ sub tail).mp h).1
    have h2 := ((WalkPartition.all_cons _ sub tail).mp h).2
    refine ⟨?_, all_liftPartitionIso φ tail h2⟩
    rcases lt_or_ge r 0 with hr_neg | hr_nonneg
    · exact absurd h1.nonneg (by omega)
    · obtain ⟨rn, hrn⟩ := Int.eq_ofNat_of_zero_le hr_nonneg
      subst hrn
      rw [isIntFaultReplacementPath_natCast] at h1 ⊢
      exact isFaultReplacementPath_liftIso φ sub h1

private lemma not_isRestorable_ulift {V : Type} (G : SimpleGraph V) {f q : ℕ} {r : ℤ}
    {s t : V} (p : G.Walk s t) (hp : IsFaultReplacementPath G f p)
    (hno : ¬ ∃ part : WalkPartition G p,
      part.length = q ∧ part.All (fun {_ _} sub ↦ IsIntFaultReplacementPath G r sub)) :
    ¬ IsRestorable.{u} f q r := by
  intro hrest
  let G' : SimpleGraph (ULift.{u} V) := SimpleGraph.comap ULift.down G
  let φ : G' ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
  let p' : G'.Walk (φ.symm s) (φ.symm t) := liftWalkIso φ.symm p
  have hp' : IsFaultReplacementPath G' f p' := isFaultReplacementPath_liftIso φ.symm p hp
  obtain ⟨part', hlen', hall'⟩ := hrest G' p' hp'
  have hs' : φ (φ.symm s) = s := φ.apply_symm_apply s
  have ht' : φ (φ.symm t) = t := φ.apply_symm_apply t
  have hmap_p : (liftWalkIso φ p').copy hs' ht' = p :=
    eq_of_heq ((walk_copy_heq_local hs' ht' _).trans (liftWalkIso_symm_self_heq φ p))
  refine hno ⟨((liftPartitionIso φ part').copy hs' ht').cast hmap_p, ?_, ?_⟩
  · rw [WalkPartition.length_cast, WalkPartition.length_copy, length_liftPartitionIso, hlen']
  · rw [WalkPartition.all_cast, WalkPartition.all_copy]
    exact all_liftPartitionIso φ part' hall'

private lemma not_isRestorable_two_mul_of_ge {f k : ℕ}
    (hk : 1 ≤ k) (hfk : 2 * k ≤ f) :
    ¬ IsRestorable.{u} f (2 * k) (((f / k : ℕ) : ℤ) - 2) := by
  set q := f / k
  set a := f % k
  have hq_ge : 2 ≤ q := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have ha_lt : a < k := Nat.mod_lt f hk
  let ms : Fin k → ℕ := fun j ↦ if j.1 < a then q + 1 else q
  have hms_ge : ∀ j : Fin k, (q - 2) + 2 ≤ ms j := fun j ↦ by
    dsimp only [ms]
    split_ifs <;> omega
  have hM : ∀ j : Fin k, ms j ≤ f := fun j ↦ by
    have hq_le : q ≤ f := Nat.div_le_self f k
    dsimp only [ms]
    split_ifs
    · have ha_pos : 1 ≤ a := by omega
      have hkq : q ≤ k * q := Nat.le_mul_of_pos_left q hk
      have hdiv : k * q + a = f := Nat.div_add_mod f k
      omega
    · exact hq_le
  have hsum : ∑ j : Fin k, ms j ≤ f := by
    have hsplit : ∑ j : Fin k, ms j =
        ∑ j : Fin k, ((if j.1 < a then 1 else 0) + q) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [ms]; split_ifs <;> omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hfilter : ∑ j : Fin k, (if j.1 < a then 1 else 0) = a := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have himg : (Finset.univ.filter fun j : Fin k ↦ j.1 < a) =
          (Finset.range a).attach.map
            ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans ha_lt⟩,
              fun x y h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    rw [hfilter, Nat.add_comm, Nat.div_add_mod f k]
  have hcast : ((q : ℕ) : ℤ) - 2 = (((q - 2 : ℕ) : ℕ) : ℤ) := by omega
  rw [hcast]
  exact not_isRestorable_ulift
    (gluedGraph ms (fun j ↦ by have := hms_ge j; omega) f)
    (gluedCanonicalWalk ms (fun j ↦ by have := hms_ge j; omega) f)
    (gluedCanonicalWalk_isFaultReplacement ms (fun j ↦ by have := hms_ge j; omega) hsum)
    (gluedCanonicalWalk_not_restorable_zero hk ms hms_ge hM)

/-- **Proposition**: For all `f ≥ 2`, `(2, f - 2)` is not restorable in
any universe `u`. -/
theorem isRestorable_two_sub_two_false {f : ℕ} (hf : 2 ≤ f) :
    ¬ IsRestorable.{u} f 2 ((f : ℤ) - 2) := by
  have h := not_isRestorable_two_mul_of_ge.{u} (f := f) (k := 1) le_rfl (by omega)
  simpa using h

/-- Natural-number version of Proposition `\label{2subpath}`: for all `f ≥ 2`, `(2, f - 2)` is
not restorable in `IsRestorableNat`. -/
theorem isRestorableNat_two_sub_two_false {f : ℕ} (hf : 2 ≤ f) :
    ¬ IsRestorableNat.{u} f 2 (f - 2) := by
  rw [isRestorableNat_def, Int.ofNat_sub hf]
  exact isRestorable_two_sub_two_false hf

/-- **General Lower Bound (Section 3 multi-`k` Proposition and Theorem `\label{thm:intromain}`
Lower Bound)**: For any `k ≥ 1` and `f : ℕ`, `(2k, ⌊f/k⌋ - 2)` is not restorable in `ℤ`. -/
theorem isRestorable_two_mul_div_sub_two_false {f k : ℕ} (hk : 1 ≤ k) :
    ¬ IsRestorable.{u} f (2 * k) (((f / k : ℕ) : ℤ) - 2) := by
  by_cases hfk : 2 * k ≤ f
  · exact not_isRestorable_two_mul_of_ge hk hfk
  · intro hrest
    have hdiv : f / k < 2 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have hnonneg := nonneg_of_isRestorable hrest
    omega

/-- Natural-number version of the Section 3 multi-`k` Proposition: for any `k ≥ 1` and
`2k ≤ f`, `(2k, f / k - 2)` is not restorable in `IsRestorableNat`. -/
theorem isRestorableNat_two_mul_div_sub_two_false {f k : ℕ} (hk : 1 ≤ k) (hfk : 2 * k ≤ f) :
    ¬ IsRestorableNat.{u} f (2 * k) (f / k - 2) := by
  have hge : 2 ≤ f / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  rw [isRestorableNat_def, Int.ofNat_sub hge]
  exact isRestorable_two_mul_div_sub_two_false hk

/-- **Section 3 Odd-Subpath Corollary**: For any `k ≥ 1` and `f : ℕ`, `(2k - 1, ⌊f/k⌋ - 2)` is
not restorable in `ℤ`. -/
theorem isRestorable_two_mul_sub_one_div_sub_two_false {f k : ℕ} (hk : 1 ≤ k) :
    ¬ IsRestorable.{u} f (2 * k - 1) (((f / k : ℕ) : ℤ) - 2) := by
  have heq : (2 * k - 1) + 1 = 2 * k := by omega
  refine not_isRestorable_of_not_add_one_left ?_
  rw [heq]
  exact isRestorable_two_mul_div_sub_two_false hk

/-- Natural-number version of the Section 3 Odd-Subpath Corollary: for `k ≥ 1` and `2k ≤ f`,
`(2k - 1, f / k - 2)` is not restorable in `IsRestorableNat`. -/
theorem isRestorableNat_two_mul_sub_one_div_sub_two_false {f k : ℕ}
    (hk : 1 ≤ k) (hfk : 2 * k ≤ f) :
    ¬ IsRestorableNat.{u} f (2 * k - 1) (f / k - 2) := by
  have hge : 2 ≤ f / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  rw [isRestorableNat_def, Int.ofNat_sub hge]
  exact isRestorable_two_mul_sub_one_div_sub_two_false hk

end PigeonholeAndRestorability

end

end Papers.arxiv_2309_07964
