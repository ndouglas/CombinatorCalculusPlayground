# positive controls: break d4_inv's unfolding in three ways and rerun the typing + pairs attacks
import sys, runpy
sys.path.insert(0, '/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad')
import d4_inv
which = sys.argv[1]; orig = d4_inv.Ctx.items_of
def mut(self, atom):
    if which == 'w0swap' and atom == 'W0': return [[self.a, self.yza]]
    if which == 'nopalt' and atom == 'Wp': return [list(reversed(self.slots('Wp')))]
    if which == 'zW0' and atom == 'Z': return [list(reversed(self.slots('W0')))]
    return orig(self, atom)
d4_inv.Ctx.items_of = mut
sys.argv = ['e5_attack.py'] + sys.argv[2:]
runpy.run_path('e5_attack.py', run_name='__main__')
