"""Complete the threshold survey, exact Carlson optimisation and its independent replay."""
from argparse import ArgumentParser
from grafts import HERE,read,run
from endpoint_replay import main as endpoints


if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('stage',choices=['carlson','catalogue','attainment'])
    stage=ap.parse_args().stage
    if stage=='carlson':
        run('carlson',192)
        endpoints('carlson-192.json',1)
    elif stage=='attainment':
        maxima=read(HERE/'endpoint-carlson-192-1.json')['maximum']
        best=min(r['edges'] for r in maxima.values())
        run('carlson',best)
        replay=read(HERE/f'carlson-{best}.json')
        complete=max(w['edges'] for w in replay['witnesses'] if w['both_fragments_complete'])
        trimmed=max(w['edges'] for w in replay['witnesses'])
        assert complete==maxima['whole']['edges'] and trimmed==maxima['terminal_trim']['edges']
        print('Independent maxima agree',complete,trimmed,flush=True)
    else:
        run('97plus',192)
        run('96plus',192)
