import Erdos65Wave3
open Erdos65Wave3
-- Poisoned control: falsely claims T_heavy(82800, 209, 0) > 82805 (actually 82804.5868!)
theorem poisoned_order_82806 : RatQ.lt (RatQ.ofInt 82805) T_H_82800 := by decide
