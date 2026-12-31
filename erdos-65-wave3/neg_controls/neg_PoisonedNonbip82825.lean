import Erdos65Wave3
open Erdos65Wave3
-- Poisoned control: falsely claims T_H_82800 + min_loss > 82824 (actually 82823.5066!)
theorem poisoned_nonbip_82825 : RatQ.lt (RatQ.ofInt 82824) (RatQ.add T_H_82800 (RatQ.mkPos 7833273 414025)) := by decide
