module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00132.SpliceInvariance

/-!
# Takahashi-Satsuma Soliton Type and Recursive Extraction

Defines the bundled soliton type `Soliton`, coordinates `Soliton.coords`, and recursive
Takahashi-Satsuma soliton decomposition `tsSolitons` with disjointness and record-site properties.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 4. Bundled Solitons, Iterative TS Extraction, and Slot Configuration -/

/-- A Takahashi-Satsuma $k$-soliton $\gamma \subset \mathbb{N}_{\ge 1}$ of size $k \ge 1$. -/
structure Soliton : Type where
  /-- Amplitude $k \ge 1$. -/
  size : ℕ
  /-- Set of $2k$ positive lattice sites occupied by the soliton. -/
  sites : Finset ℕ
  one_le_size : 1 ≤ size
  card_sites : sites.card = 2 * size
  one_le_mem : ∀ x ∈ sites, 1 ≤ x
  deriving DecidableEq

/-- Extensionality of `Soliton` by its underlying `sites`. -/
@[ext] theorem Soliton.ext {γ₁ γ₂ : Soliton} (h : γ₁.sites = γ₂.sites) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨s₁, sites, _, hc₁, _⟩; rcases γ₂ with ⟨s₂, _, _, hc₂, _⟩
  cases h; obtain rfl : s₁ = s₂ := (by omega); rfl

theorem Soliton.sites_nonempty (γ : Soliton) : γ.sites.Nonempty :=
  Finset.card_pos.mp (by rw [γ.card_sites]; have := γ.one_le_size; omega)
theorem Soliton.zero_notMem_sites (γ : Soliton) : 0 ∉ γ.sites := fun h0 ↦ by
  have := γ.one_le_mem 0 h0; omega

/-- Connected $k$-soliton occupying `[a, a + 2 * k - 1]`. -/
def Soliton.ofIcc (a k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) : Soliton where
  size := k; sites := Finset.Icc a (a + 2 * k - 1); one_le_size := hk
  card_sites := by rw [Nat.card_Icc]; omega
  one_le_mem := fun _ hx ↦ by rw [Finset.mem_Icc] at hx; omega

theorem Soliton.ofIcc_def (a k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    Soliton.ofIcc a k ha hk = ⟨k, Finset.Icc a (a + 2 * k - 1), hk, by rw [Nat.card_Icc]; omega,
      fun _ hx ↦ by rw [Finset.mem_Icc] at hx; omega⟩ := rfl
@[simp, grind =] theorem Soliton.ofIcc_size (a k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    (Soliton.ofIcc a k ha hk).size = k := rfl
@[simp, grind =] theorem Soliton.ofIcc_sites (a k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    (Soliton.ofIcc a k ha hk).sites = Finset.Icc a (a + 2 * k - 1) := rfl

/-- Non-vacuity instance: solitons of sizes `1` and `2` are distinct. -/
instance instNontrivialSoliton : Nontrivial Soliton :=
  ⟨Soliton.ofIcc 1 1 le_rfl le_rfl, Soliton.ofIcc 1 2 le_rfl (by omega),
    fun h ↦ by have := congrArg Soliton.size h; simp at this⟩

/-- Image of a soliton under `liftSiteEmb a len`. -/
def Soliton.lift (a len : ℕ) (γ : Soliton) : Soliton where
  size := γ.size; sites := γ.sites.map (liftSiteEmb a len); one_le_size := γ.one_le_size
  card_sites := by rw [Finset.card_map, γ.card_sites]
  one_le_mem := fun _ hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩; exact one_le_liftSite (γ.one_le_mem y hy)

theorem Soliton.lift_def (a len : ℕ) (γ : Soliton) :
    γ.lift a len = ⟨γ.size, γ.sites.map (liftSiteEmb a len), γ.one_le_size,
      by rw [Finset.card_map, γ.card_sites], fun _ hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact one_le_liftSite (γ.one_le_mem y hy)⟩ := rfl
@[simp, grind =] theorem Soliton.lift_size (a len : ℕ) (γ : Soliton) :
    (γ.lift a len).size = γ.size := rfl
@[simp, grind =] theorem Soliton.lift_sites (a len : ℕ) (γ : Soliton) :
    (γ.lift a len).sites = γ.sites.map (liftSiteEmb a len) := rfl
@[grind =] theorem Soliton.mem_lift_sites {a len x : ℕ} {γ : Soliton} :
    x ∈ (γ.lift a len).sites ↔ ∃ y ∈ γ.sites, liftSite a len y = x := by simp [Soliton.lift_sites]

/-- Strictly increasing coordinate list $z(\gamma)_1 < \dots < z(\gamma)_{2k}$ of `γ`. -/
def Soliton.coords (γ : Soliton) : List ℕ := γ.sites.sort (· ≤ ·)

theorem Soliton.coords_def (γ : Soliton) : γ.coords = γ.sites.sort (· ≤ ·) := rfl
@[simp, grind =] theorem Soliton.length_coords (γ : Soliton) : γ.coords.length = 2 * γ.size := by
  rw [Soliton.coords_def, Finset.length_sort, γ.card_sites]
@[simp, grind =] theorem Soliton.mem_coords {γ : Soliton} {x : ℕ} : x ∈ γ.coords ↔ x ∈ γ.sites :=
  Finset.mem_sort (· ≤ ·)
theorem Soliton.nodup_coords (γ : Soliton) : γ.coords.Nodup := γ.sites.sort_nodup (· ≤ ·)

theorem Soliton.pairwise_lt_coords (γ : Soliton) : γ.coords.Pairwise (· < ·) := by
  have hle := γ.sites.pairwise_sort (· ≤ ·)
  rw [← Soliton.coords_def] at hle
  rw [List.pairwise_iff_getElem] at hle ⊢; intro i j hi hj hij
  have hne : γ.coords[i] ≠ γ.coords[j] :=
    (γ.nodup_coords.getElem_inj_iff (hi := hi) (hj := hj)).ne.mpr (by omega)
  have := hle i j hi hj hij; omega

private lemma eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => by
    have : b ∈ ([] : List ℕ) := (hm b).mpr List.mem_cons_self; simp at this
  | a :: _, [], _, _, hm => by
    have : a ∈ ([] : List ℕ) := (hm a).mp List.mem_cons_self; simp at this
  | a :: t₁, b :: t₂, hp₁, hp₂, hm => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with rfl | h1
      · rfl
      · rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with rfl | h2
        · rfl
        · have := hp₂.1 a h1; have := hp₁.1 b h2; omega
    subst hab; congr 1
    exact eq_of_pairwise_lt_of_mem_iff hp₁.2 hp₂.2 fun x ↦ ⟨fun hx ↦
      (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx))).resolve_left
        (by have := hp₁.1 x hx; omega), fun hx ↦
      (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx))).resolve_left
        (by have := hp₂.1 x hx; omega)⟩

private lemma pairwise_lt_range' (s : ℕ) : ∀ n, (List.range' s n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => List.pairwise_cons.mpr ⟨fun _ hx ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_range'.mp hx; omega, pairwise_lt_range' (s + 1) n⟩

private lemma idxOf_getElem_of_pairwise_lt :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {idx : ℕ} (hidx : idx < l.length),
      l.idxOf l[idx] = idx
  | [], _, _, hidx => by simp at hidx
  | _ :: _, _, 0, _ => by simp
  | a :: t, hp, j + 1, hidx => by
    rw [List.pairwise_cons] at hp
    have hj : j < t.length := by simpa using hidx
    have hlt : a < t[j]'hj := hp.1 t[j] (List.getElem_mem hj)
    have hne : (a == t[j]) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [List.getElem_cons_succ, List.idxOf_cons, hne]
    simpa using idxOf_getElem_of_pairwise_lt hp.2 hj

@[simp, grind =] theorem Soliton.idxOf_coords_getElem (γ : Soliton) {idx : ℕ}
    (hidx : idx < γ.coords.length) : γ.coords.idxOf γ.coords[idx] = idx :=
  idxOf_getElem_of_pairwise_lt γ.pairwise_lt_coords hidx

@[simp, grind =] theorem Soliton.coords_ofIcc (a k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    (Soliton.ofIcc a k ha hk).coords = List.range' a (2 * k) :=
  eq_of_pairwise_lt_of_mem_iff (Soliton.ofIcc a k ha hk).pairwise_lt_coords
    (pairwise_lt_range' a (2 * k)) fun x ↦ by
    rw [Soliton.mem_coords, Soliton.ofIcc_sites, Finset.mem_Icc, List.mem_range'_1]; omega

@[simp, grind =] theorem Soliton.coords_lift (a len : ℕ) (γ : Soliton) :
    (γ.lift a len).coords = γ.coords.map (liftSite a len) :=
  eq_of_pairwise_lt_of_mem_iff (γ.lift a len).pairwise_lt_coords
    (List.Pairwise.map (liftSite a len) (fun _ _ h ↦ strictMono_liftSite a len h)
      γ.pairwise_lt_coords) fun x ↦ by
    rw [Soliton.mem_coords, Soliton.mem_lift_sites, List.mem_map]; simp only [Soliton.mem_coords]

/-- Iterative Takahashi-Satsuma soliton decomposition of `(η, h)`. -/
noncomputable def tsSolitons (η : BBSConfig) (h : η.HasFiniteBalls) : List Soliton :=
  if hpos : 0 < η.totalBalls h then
    Soliton.ofIcc (firstSolitonStart η h) (firstSolitonSize η h)
        (firstSolitonStart_one_le h hpos) (firstSolitonSize_one_le h hpos) ::
      (tsSolitons (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h))
        (h.spliceOut (firstSolitonStart η h) (2 * firstSolitonSize η h))).map
        (Soliton.lift (firstSolitonStart η h) (2 * firstSolitonSize η h))
  else []
termination_by η.totalBalls h
decreasing_by exact totalBalls_spliceOut_firstSoliton_lt h hpos

theorem tsSolitons_of_totalBalls_eq_zero {η : BBSConfig} (h : η.HasFiniteBalls)
    (h0 : η.totalBalls h = 0) : tsSolitons η h = [] := by rw [tsSolitons]; simp [h0]

theorem tsSolitons_of_totalBalls_pos {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) :
    tsSolitons η h =
      Soliton.ofIcc (firstSolitonStart η h) (firstSolitonSize η h)
          (firstSolitonStart_one_le h hpos) (firstSolitonSize_one_le h hpos) ::
        (tsSolitons (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h))
          (h.spliceOut (firstSolitonStart η h) (2 * firstSolitonSize η h))).map
          (Soliton.lift (firstSolitonStart η h) (2 * firstSolitonSize η h)) := by
  rw [tsSolitons]; simp [hpos]

/-- Custom induction principle along the recursive extraction of `tsSolitons`. -/
theorem tsSolitons_induction {P : ∀ (η : BBSConfig), η.HasFiniteBalls → Prop}
    (hbase : ∀ η (h : η.HasFiniteBalls), η.totalBalls h = 0 → P η h)
    (hstep : ∀ η (h : η.HasFiniteBalls) (_hpos : 0 < η.totalBalls h),
      P (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h))
        (h.spliceOut (firstSolitonStart η h) (2 * firstSolitonSize η h)) → P η h)
    (η : BBSConfig) (h : η.HasFiniteBalls) : P η h := by
  by_cases hpos : 0 < η.totalBalls h
  · exact hstep η h hpos (tsSolitons_induction hbase hstep _ _)
  · exact hbase η h (by omega)
termination_by η.totalBalls h
decreasing_by exact totalBalls_spliceOut_firstSoliton_lt h hpos

theorem tsSolitons_pairwise_disjoint {η : BBSConfig} (h : η.HasFiniteBalls) :
    (tsSolitons η h).Pairwise (fun γ₁ γ₂ ↦ Disjoint γ₁.sites γ₂.sites) :=
  tsSolitons_induction (P := fun η₀ h₀ ↦
      (tsSolitons η₀ h₀).Pairwise (fun γ₁ γ₂ ↦ Disjoint γ₁.sites γ₂.sites))
    (fun η₀ h₀ hz ↦ by rw [tsSolitons_of_totalBalls_eq_zero h₀ hz]; exact List.Pairwise.nil)
    (fun η₀ h₀ hpos ih ↦ by
      rw [tsSolitons_of_totalBalls_pos h₀ hpos, List.pairwise_cons]
      refine ⟨fun γ hγ ↦ ?_, List.pairwise_map.mpr (List.Pairwise.imp (fun {γ₁ γ₂} hd ↦ by
        rw [Soliton.lift_sites, Soliton.lift_sites, Finset.disjoint_map]; exact hd) ih)⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hγ
      rw [Soliton.ofIcc_sites, Soliton.lift_sites, Finset.disjoint_right]
      intro x hx; rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
      exact liftSite_notMem_Icc (firstSolitonStart_one_le h₀ hpos))
    η h

theorem tsSolitons_nodup {η : BBSConfig} (h : η.HasFiniteBalls) : (tsSolitons η h).Nodup :=
  List.Pairwise.imp (fun {γ₁ _} hd heq ↦ by
    subst heq; obtain ⟨x, hx⟩ := γ₁.sites_nonempty; exact Finset.disjoint_left.mp hd hx hx)
    (tsSolitons_pairwise_disjoint h)

theorem eq_of_mem_tsSolitons_of_mem_sites {η : BBSConfig} {h : η.HasFiniteBalls} {γ₁ γ₂ : Soliton}
    {x : ℕ} (h₁ : γ₁ ∈ tsSolitons η h) (h₂ : γ₂ ∈ tsSolitons η h) (hx₁ : x ∈ γ₁.sites)
    (hx₂ : x ∈ γ₂.sites) : γ₁ = γ₂ := by
  have hp := tsSolitons_pairwise_disjoint h; rw [List.pairwise_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd hx₂ (Finset.disjoint_left.mp (hp i j hi hj hij) hx₁)
  · rfl
  · exact absurd hx₁ (Finset.disjoint_left.mp (hp j i hj hi hji) hx₂)

theorem sum_size_tsSolitons {η : BBSConfig} (h : η.HasFiniteBalls) :
    ((tsSolitons η h).map Soliton.size).sum = η.totalBalls h :=
  tsSolitons_induction
    (P := fun η₀ h₀ ↦ ((tsSolitons η₀ h₀).map Soliton.size).sum = η₀.totalBalls h₀)
    (fun η₀ h₀ hz ↦ by rw [tsSolitons_of_totalBalls_eq_zero h₀ hz, hz]; rfl)
    (fun η₀ h₀ hpos ih ↦ by
      rw [tsSolitons_of_totalBalls_pos h₀ hpos, List.map_cons, List.sum_cons, List.map_map]
      have hcomp : Soliton.size ∘ Soliton.lift (firstSolitonStart η₀ h₀)
          (2 * firstSolitonSize η₀ h₀) = Soliton.size := by funext _; rfl
      rw [hcomp, ih, Soliton.ofIcc_size, Nat.add_comm]
      exact totalBalls_spliceOut_firstSoliton h₀ hpos)
    η h

/-- A positive site `x ≥ 1` is a record iff it belongs to no soliton in `tsSolitons η h`. -/
theorem isRecord_eq_true_iff_forall_notMem_tsSolitons {η : BBSConfig} (h : η.HasFiniteBalls)
    {x : ℕ} (hx : 1 ≤ x) : isRecord η x = true ↔ ∀ γ ∈ tsSolitons η h, x ∉ γ.sites :=
  tsSolitons_induction (P := fun η₀ h₀ ↦
      ∀ x, 1 ≤ x → (isRecord η₀ x = true ↔ ∀ γ ∈ tsSolitons η₀ h₀, x ∉ γ.sites))
    (fun η₀ h₀ hzero x hx ↦ by
      rw [tsSolitons_of_totalBalls_eq_zero h₀ hzero]
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, iff_true]
      have hall := (totalBalls_eq_zero_iff_forall_false h₀).mp hzero
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
      have hW0 : carrierLoad ⊤ η₀ y = 0 := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · rw [← carrierLoad_coe_eq_top_of_le (l := y) η₀ le_rfl]
          simpa using carrierLoad_coe_run_false y η₀ (s := 1) le_rfl y fun z hz ↦
            hall z (Finset.mem_Icc.mp hz).1
      rw [isRecord_succ, hall (y + 1) (by omega), hW0]; rfl)
    (fun η₀ h₀ hpos ih x hx ↦ by
      rw [tsSolitons_of_totalBalls_pos h₀ hpos]
      let a := firstSolitonStart η₀ h₀; let k := firstSolitonSize η₀ h₀
      have ha1 := firstSolitonStart_one_le h₀ hpos; have hk1 := firstSolitonSize_one_le h₀ hpos
      by_cases hx_in : x ∈ Finset.Icc a (a + 2 * k - 1)
      · have hrec_f : isRecord η₀ x = false := by
          rw [Finset.mem_Icc] at hx_in
          by_cases hxhalf : x ≤ a + k - 1
          · let l := x - a + 1
            have := isSeat_inside_firstSoliton h₀ hpos (l := l) (by omega) (by omega)
            rw [show a + l - 1 = x by omega] at this; exact not_isRecord_of_isSeat this.1
          · let l := x - (a + k) + 1
            have := isSeat_inside_firstSoliton h₀ hpos (l := l) (by omega) (by omega)
            rw [show a + k + l - 1 = x by omega] at this; exact not_isRecord_of_isSeat this.2
        rw [hrec_f]; simp only [Bool.false_eq_true, false_iff, not_forall, Decidable.not_not]
        exact ⟨Soliton.ofIcc a k ha1 hk1, List.mem_cons_self, hx_in⟩
      · obtain ⟨y, hy1, hxy⟩ := exists_liftSite_eq_of_notMem_Icc ha1 hx hx_in
        rw [← hxy, ← isRecord_spliceOut_eq h₀ hpos hy1, ih y hy1]
        refine ⟨fun hall γ hγ hxγ ↦ ?_, fun hall γ' hγ' hy' ↦
          hall (γ'.lift a (2 * k)) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨γ', hγ', rfl⟩))
            (Soliton.mem_lift_sites.mpr ⟨y, hy', rfl⟩)⟩
        rcases List.mem_cons.mp hγ with rfl | hγ_map
        · rw [Soliton.ofIcc_sites, hxy] at hxγ; exact hx_in hxγ
        · obtain ⟨γ', hγ', rfl⟩ := List.mem_map.mp hγ_map
          obtain ⟨y', hy', hy'eq⟩ := Soliton.mem_lift_sites.mp hxγ
          exact hall γ' hγ' ((injective_liftSite a (2 * k) hy'eq) ▸ hy'))
    η h x hx

theorem isRecord_eq_false_iff_existsUnique_tsSolitons {η : BBSConfig} (h : η.HasFiniteBalls)
    {x : ℕ} (hx : 1 ≤ x) :
    isRecord η x = false ↔ ∃! γ, γ ∈ tsSolitons η h ∧ x ∈ γ.sites := by
  have hiff := (isRecord_eq_true_iff_forall_notMem_tsSolitons h hx).not
  rw [Bool.not_eq_true] at hiff; rw [hiff]; push Not
  exact ⟨fun ⟨γ, hγ, hxγ⟩ ↦ ⟨γ, ⟨hγ, hxγ⟩, fun _ ⟨hγ', hxγ'⟩ ↦
      eq_of_mem_tsSolitons_of_mem_sites hγ' hγ hxγ' hxγ⟩,
    fun ⟨γ, ⟨hγ, hxγ⟩, _⟩ ↦ ⟨γ, hγ, hxγ⟩⟩


/-- One-step unfolding of `tsSolitons` at an explicit first soliton run. -/
theorem tsSolitons_step_eq {η : BBSConfig} (h : η.HasFiniteBalls) {a k len : ℕ}
    (ha1 : 1 ≤ a) (hk1 : 1 ≤ k) (hpos : 0 < η.totalBalls h)
    (ha : firstSolitonStart η h = a) (hk : firstSolitonSize η h = k) (hlen : len = 2 * k) :
    tsSolitons η h =
      Soliton.ofIcc a k ha1 hk1 ::
        (tsSolitons (spliceOut η a len) (h.spliceOut a len)).map (Soliton.lift a len) := by
  subst hlen
  rw [tsSolitons_of_totalBalls_pos h hpos]
  have heq_sub : tsSolitons (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h))
      (h.spliceOut (firstSolitonStart η h) (2 * firstSolitonSize η h)) =
      tsSolitons (spliceOut η a (2 * k)) (h.spliceOut a (2 * k)) := by
    congr 1; simp [ha, hk]
  rw [heq_sub]
  refine congrArg₂ List.cons (by apply Soliton.ext; simp [ha, hk]) ?_
  congr 1; funext γ; apply Soliton.ext; simp [ha, hk]

end Papers.arxiv_2301_00132
