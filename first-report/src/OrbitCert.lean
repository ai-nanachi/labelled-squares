import TestOrbit
namespace FourByFour.Schedule
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Only one loop for each centred bent pairing requires evaluation. -/
theorem audit_all : records.all audit=true := by decide +kernel

#print axioms audit_all
end FourByFour.Schedule
