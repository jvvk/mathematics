import Mathlib

namespace IG

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Cancellation of the factor `xd - xe` in a domain. -/
theorem cancel_aux {xd xe a b : R} (hne : xd ≠ xe)
    (h : (xd - xe) * a = (xd - xe) * b) : a = b :=
  mul_left_cancel₀ (sub_ne_zero.mpr hne) h

/-- Far case: `Fv = Fw = A`, minus side transfers by `D`, plus side by `D`. -/
theorem far (β xd xe A : R) (hne : xd ≠ xe) (D : R →+ R) (s : R →+* R)
    (hD : ∀ f, (xd - xe) * D f = (1 + β * xe) * f - (1 + β * xd) * s f)
    (hA : s A = A) (hxd : s xd = xe) (hxe : s xe = xd) (hβ : s β = β)
    (Pm Pp Qm Qp : R)
    (hP : Pp = A * Pm) (h1 : D Pm = Qm) (h2 : D Pp = Qp) :
    A * Qm = Qp := by
  subst hP h1 h2
  apply cancel_aux hne
  have h0 := hD Pm
  have h3 := hD (A * Pm)
  simp only [map_mul, hA] at h3
  linear_combination A * h0 - h3

/-- `d` marked: `Fv = A*(1+β xd)`, `Fw = A*(1+β xe)`;
minus side transfers by `D+β`, plus side by `D`. -/
theorem marked_d (β xd xe A : R) (hne : xd ≠ xe) (D : R →+ R) (s : R →+* R)
    (hD : ∀ f, (xd - xe) * D f = (1 + β * xe) * f - (1 + β * xd) * s f)
    (hA : s A = A) (hxd : s xd = xe) (hxe : s xe = xd) (hβ : s β = β)
    (Pm Pp Qm Qp : R)
    (hP : Pp = (A * (1 + β * xd)) * Pm)
    (h1 : D Pm + β * Pm = Qm) (h2 : D Pp = Qp) :
    (A * (1 + β * xe)) * Qm = Qp := by
  subst hP h1 h2
  apply cancel_aux hne
  have h0 := hD Pm
  have h3 := hD ((A * (1 + β * xd)) * Pm)
  simp only [map_mul, map_add, map_one, hA, hβ, hxd, hxe] at h3
  linear_combination (A * (1 + β * xe)) * h0 - h3

/-- `e` marked: `Fv = A*(1+β xe)`, `Fw = A*(1+β xd)`;
minus side transfers by `D`, plus side by `D+β`. -/
theorem marked_e (β xd xe A : R) (hne : xd ≠ xe) (D : R →+ R) (s : R →+* R)
    (hD : ∀ f, (xd - xe) * D f = (1 + β * xe) * f - (1 + β * xd) * s f)
    (hA : s A = A) (hxd : s xd = xe) (hxe : s xe = xd) (hβ : s β = β)
    (Pm Pp Qm Qp : R)
    (hP : Pp = (A * (1 + β * xe)) * Pm)
    (h1 : D Pm = Qm) (h2 : D Pp + β * Pp = Qp) :
    (A * (1 + β * xd)) * Qm = Qp := by
  subst hP h1 h2
  apply cancel_aux hne
  have h0 := hD Pm
  have h3 := hD ((A * (1 + β * xe)) * Pm)
  simp only [map_mul, map_add, map_one, hA, hβ, hxd, hxe] at h3
  linear_combination (A * (1 + β * xd)) * h0 - h3

#print axioms far
#print axioms marked_d
#print axioms marked_e

end IG
