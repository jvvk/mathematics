import SawBound.Mirror
open scoped ENNReal
namespace SawBound

-- Absolute seam positions. An empty schedule includes all short bridges.
def schedule (w : Word) (width : ℕ) : ℕ → ℕ → ℕ → List ℕ → Prop
  | start, _, _, [] => width - start ≤ 17
  | start, lo, hi, i :: rest =>
    17 < width - start ∧ start + lo ≤ i ∧ i ≤ start + hi ∧
    seam w i ∧ (∀ j, start + lo ≤ j → j < i → ¬ seam w j) ∧
    schedule w width i 1 10 rest

def SeamChain (w : Irred) (xs : List ℕ) : Prop :=
  schedule w.val (endX w.val).toNat 0 7 17 xs

theorem schedule_unique {w : Word} {d a lo hi : ℕ} {u v : List ℕ}
    (hu : schedule w d a lo hi u) (hv : schedule w d a lo hi v) : u = v := by
  induction u generalizing v a lo hi with
  | nil =>
    cases v with
    | nil => rfl
    | cons i r =>
      rw [schedule] at hu
      rw [schedule] at hv
      exact (not_lt.mpr hu hv.1).elim
  | cons i r ih =>
    rw [schedule] at hu
    cases v with
    | nil =>
      rw [schedule] at hv
      exact (not_lt.mpr hv hu.1).elim
    | cons j s =>
      rw [schedule] at hv
      obtain ⟨_,hi,_,ei,mi,si⟩ := hu
      obtain ⟨_,hj,_,ej,mj,sj⟩ := hv
      rcases lt_trichotomy i j with h|h|h
      · exact (mj i hi h ei).elim
      · subst j
        exact congrArg _ (ih si sj)
      · exact (mi j hj h ej).elim

theorem no_duplicate {w : Irred} {u v : List ℕ} (a : SeamChain w u) (b : SeamChain w v) :
    u = v := schedule_unique a b

theorem schedule_interior {w : Word} {d a lo hi : ℕ} {u : List ℕ}
    (h : schedule w d a lo hi u) (hl : 1 ≤ lo) (hh : hi ≤ 17) :
    ∀ i ∈ u, a < i ∧ i < d := by
  induction u generalizing a lo hi with
  | nil => simp
  | cons i r ih =>
    rw [schedule] at h
    obtain ⟨h₁,h₂,h₃,_,_,hr⟩ := h
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    have := ih hr le_rfl (by decide) j hj
    omega

theorem last_suffix {a i d : ℕ} (ha : a < i) (hi : i ≤ a+17) :
    17 < d-a ∧ d-i ≤ 17 ↔ ∃ n ∈ Finset.range (i-a), d-i = n+18-(i-a) := by
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨d-a-18,by omega,by omega⟩
  · rintro ⟨n,hn,e⟩
    omega

theorem width_one_check : unit (Blo 1) ≤ B X 1 ∧ B X 1 ≤ unit (Bhi 1) := by
  rw [B_one]
  have e : X * (1+X) / (1-X) = ENNReal.ofReal (point * (1+point) / (1-point)) := by
    have h : 0 ≤ point := by norm_num [point]
    rw [ENNReal.ofReal_div_of_pos (by norm_num [point]), ENNReal.ofReal_mul h,
      ENNReal.ofReal_add (by norm_num) h, ENNReal.ofReal_sub _ h, ENNReal.ofReal_one]
    rfl
  rw [e]
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> norm_num [Blo,Bhi,S,point]
end SawBound
