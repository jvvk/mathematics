import Quadrature
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def edgeError (b c B C R : ℝ) : ℝ :=
  (B*R^3 - 5*B*R^2 + B*R + B - C*R^3 + C*R^2 + C*R + C + R^3*b - R^3*c - 5*R^2*b + R^2*c + R*b + R*c + b + c)/24
def innerError (b c d B C D z R : ℝ) : ℝ :=
  z^0*(R*(B*R^2*b - B*R^2*c - 6*B*R*b + 3*B*R*c - 6*B*R + 6*B*b + 6*B - C*R^2*b + C*R^2*c + 3*C*R*b - 2*D*R^2 + 3*D*R - 2*R^2*d - 6*R*b + 3*R*d + 4*R + 6*b - 4)/12) +
  z^1*(-(3*B*R^2*d + 2*B*R^2 + 12*B*R*b - 6*B*R*c - 6*B*R*d - 12*B*b - 3*C*R^2*d - 2*C*R^2 - 6*C*R*b + 4*C*R + 3*D*R^2*b - 3*D*R^2*c + 6*D*R^2 - 6*D*R*b - 6*D*R + 2*R^2*b - 2*R^2*c + 6*R^2*d + 4*R*c - 6*R*d)/12) +
  z^2*(-(10*B*R*b - 10*B*R*c + 15*B*R*d - 30*B*d - 10*C*R*b + 10*C*R*c - 15*C*R*d + 15*D*R*b - 15*D*R*c - 15*D*R*d + 10*D*R - 30*D*b + 10*R*d + 8*R)/30) +
  z^3*(D*d)
lemma expansion (b c d B C D z R : ℝ) :
    conv b c d B C D z R =
      overlap (1-R)/60 + z*(b+c+B+C)/24 +
      z*(R-1)*edgeError b c B C R + z^2*innerError b c d B C D z R := by
  unfold conv
  dsimp only
  unfold Q primitive edgeError innerError overlap
  ring
#print axioms expansion
end Corner.Mesh
